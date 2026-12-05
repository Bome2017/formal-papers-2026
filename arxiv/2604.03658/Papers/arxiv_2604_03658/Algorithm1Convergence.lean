/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Rahimi Baghbadorani, Peyman Mohajerin
   Esfahani, Sergio Grammatico, "A Hybrid Algorithm for Monotone Variational Inequalities",
   arXiv:2604.03658 (v1), https://arxiv.org/abs/2604.03658. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03658.VariableMomentum

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Cluster-Point Convergence, Finite-Restart Obstruction, and Convergence of Algorithm 1

Cluster-point characterization and Bolzano–Weierstrass sequence convergence in finite-dimensional
real normed spaces, harmonic-series finite-restart analysis for Algorithm 1, and full iterate and
proximal-residual convergence of Algorithm 1 to a solution of the mixed variational inequality.

## Main declarations

- **Cluster points and Bolzano–Weierstrass convergence**: `IsClusterPoint`, `isClusterPoint_def`,
  `isClusterPoint_iff`, `isClusterPoint_iff_mapClusterPt`, `exists_isClusterPoint_of_isBounded`,
  `tendsto_of_isClusterPoint_of_tendsto_norm_sub`, `tendsto_of_isClusterPoint_of_tendsto_sub`.
- **Finite-restart property of Algorithm 1**: `alg1Orbit_minRes_nonneg`,
  `alg1Orbit_minRes_succ_le`, `alg1Orbit_minRes_anti`, `alg1Orbit_kBar_mono`,
  `alg1Orbit_kBar_succ_of_not_useMomentum`,
  `alg1Orbit_minRes_add_inv_kBar_le_of_not_useMomentum`, `alg1Orbit_minRes_add_harmonic_kBar_le`,
  `alg1Orbit_kBar_bddAbove`, `alg1Orbit_eventually_useMomentum`.
- **Lyapunov descent, boundedness, and convergence of Algorithm 1**: `alg1Lyapunov`,
  `alg1Lyapunov_def`, `alg1Lyapunov_apply`, `alg1Lyapunov_nonneg`, `alg1Orbit_lyapunov_step_le`,
  `alg1Orbit_lyapunov_antitone_from`, `alg1Orbit_isBounded`,
  `alg1Orbit_tendsto_proxResidualNorm_zero`, `alg1Orbit_converges`,
  `alg1Orbit_converges_of_lipschitzWith`.

## Source correspondence

Read against `main.tex` (`arXiv:2604.03658v1`):

- Section V (Appendix), Definition 5.1 (lines 876–878) and Lemma 5.2 (lines 879–881):
  `IsClusterPoint`, `isClusterPoint_iff_mapClusterPt`, `exists_isClusterPoint_of_isBounded`,
  `tendsto_of_isClusterPoint_of_tendsto_norm_sub`, `tendsto_of_isClusterPoint_of_tendsto_sub`.
- Section II, Algorithm 1 (lines 197–218, 385–424): finite-restart harmonic bound
  (`alg1Orbit_minRes_add_harmonic_kBar_le`, `alg1Orbit_kBar_bddAbove`,
  `alg1Orbit_eventually_useMomentum`), Lyapunov descent (`alg1Lyapunov`,
  `alg1Orbit_lyapunov_step_le`, `alg1Orbit_lyapunov_antitone_from`), boundedness
  (`alg1Orbit_isBounded`), vanishing proximal residual (`alg1Orbit_tendsto_proxResidualNorm_zero`),
  and full convergence to a mixed variational inequality solution (`alg1Orbit_converges`,
  `alg1Orbit_converges_of_lipschitzWith`).

## Formalization notes

- Lemma 5.2 (line 880) omits norm bars in $\lim_{k \to \infty} (x^k - x)$; both the intended
  scalar norm-difference version (`tendsto_of_isClusterPoint_of_tendsto_norm_sub`) and the literal
  vector-difference corollary (`tendsto_of_isClusterPoint_of_tendsto_sub`) are formalized.
-/

public section

open Filter Set Topology
open scoped BigOperators NNReal InnerProductSpace

namespace Papers.arxiv_2604_03658

open VariationalAnalysis

/-! ### 1. Cluster points and Bolzano–Weierstrass sequence convergence -/

section ClusterPoints

/-- A point $x \in X$ is a *cluster point* of a sequence $(x^k)_{k \in \mathbb{N}}$ if there exists
a strictly increasing index subsequence $\varphi : \mathbb{N} \to \mathbb{N}$ such that
$x^{\varphi(j)} \to x$ as $j \to \infty$. -/
@[expose] def IsClusterPoint {X : Type*} [TopologicalSpace X] (seq : ℕ → X) (x : X) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (seq ∘ φ) atTop (𝓝 x)

/-- Definitional unfolding of `IsClusterPoint`. -/
theorem isClusterPoint_def {X : Type*} [TopologicalSpace X] (seq : ℕ → X) (x : X) :
    IsClusterPoint seq x = ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (seq ∘ φ) atTop (𝓝 x) := rfl

/-- Subsequence characterization of `IsClusterPoint`. -/
@[grind =] theorem isClusterPoint_iff {X : Type*} [TopologicalSpace X] {seq : ℕ → X} {x : X} :
    IsClusterPoint seq x ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (seq ∘ φ) atTop (𝓝 x) := Iff.rfl

/-- In a first-countable topological space, `IsClusterPoint seq x` is equivalent to
`MapClusterPt x atTop seq`. -/
theorem isClusterPoint_iff_mapClusterPt {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {seq : ℕ → X} {x : X} :
    IsClusterPoint seq x ↔ MapClusterPt x atTop seq := by
  refine ⟨fun ⟨φ, hφ_mono, hφ_lim⟩ ↦ ?_, fun hcl ↦ hcl.tendsto_subseq⟩
  have h1 : MapClusterPt x atTop (seq ∘ φ) := hφ_lim.mapClusterPt
  rw [mapClusterPt_comp] at h1
  exact h1.mono (Filter.map_le_iff_le_comap.mpr hφ_mono.tendsto_atTop.le_comap)

/-- Every bounded sequence in a finite-dimensional real normed space admits a cluster point. -/
theorem exists_isClusterPoint_of_isBounded {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {seq : ℕ → V} (hbdd : Bornology.IsBounded (Set.range seq)) :
    ∃ x : V, IsClusterPoint seq x := by
  obtain ⟨x, _, φ, hφ_mono, hφ_lim⟩ :=
    tendsto_subseq_of_bounded hbdd (fun n ↦ Set.mem_range_self n)
  exact ⟨x, φ, hφ_mono, hφ_lim⟩

/-- If $x$ is a cluster point of $(x^k)$ and $\lim_{k \to \infty} \|x^k - x\|$ exists, then
$x^k \to x$. -/
theorem tendsto_of_isClusterPoint_of_tendsto_norm_sub {V : Type*} [NormedAddCommGroup V]
    {seq : ℕ → V} {x : V} (hcl : IsClusterPoint seq x)
    (hnorm : ∃ L : ℝ, Tendsto (fun k ↦ ‖seq k - x‖) atTop (𝓝 L)) :
    Tendsto seq atTop (𝓝 x) := by
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hcl
  obtain ⟨L, hL⟩ := hnorm
  have hsub1 : Tendsto (fun j ↦ ‖seq (φ j) - x‖) atTop (𝓝 0) := by
    have h0 := (hφ_lim.sub (tendsto_const_nhds (x := x))).norm
    rwa [sub_self, norm_zero] at h0
  have hsub2 : Tendsto (fun j ↦ ‖seq (φ j) - x‖) atTop (𝓝 L) :=
    hL.comp hφ_mono.tendsto_atTop
  have hL0 : L = 0 := tendsto_nhds_unique hsub2 hsub1
  rw [hL0] at hL
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hL

/-- **Bolzano–Weierstrass sequence convergence lemma**: if $x$ is a cluster point of $(x^k)$
and $\lim_{k \to \infty} (x^k - x)$ exists, then $x^k \to x$. -/
theorem tendsto_of_isClusterPoint_of_tendsto_sub {V : Type*} [NormedAddCommGroup V]
    {seq : ℕ → V} {x : V} (hcl : IsClusterPoint seq x)
    (hsub : ∃ v : V, Tendsto (fun k ↦ seq k - x) atTop (𝓝 v)) :
    Tendsto seq atTop (𝓝 x) := by
  obtain ⟨v, hv⟩ := hsub
  exact tendsto_of_isClusterPoint_of_tendsto_norm_sub hcl ⟨‖v‖, hv.norm⟩

end ClusterPoints

/-! ### 2. Finite-restart property of Algorithm 1 -/

section Algorithm1FiniteRestart

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every state along `alg1Orbit` maintains a nonnegative running minimum residual `minRes`. -/
theorem alg1Orbit_minRes_nonneg (F : V → V) (g : V → EReal) (phi lamBar lam0 : ℝ)
    (x0 x1 xBar0 : V) (k : ℕ) :
    0 ≤ (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) k).minRes := by
  induction k with
  | zero =>
    rw [alg1Orbit_zero, alg1Init_def]
    exact proxResidualNorm_nonneg F g 1 x0
  | succ k ih =>
    rw [alg1Orbit_succ, alg1Step_def]
    exact le_min ih (proxResidualNorm_nonneg F g 1 _)

/-- Single-step monotonicity of `minRes` along `alg1Orbit`. -/
theorem alg1Orbit_minRes_succ_le (F : V → V) (g : V → EReal) (phi lamBar lam0 : ℝ)
    (x0 x1 xBar0 : V) (k : ℕ) :
    (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) (k + 1)).minRes ≤
      (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) k).minRes := by
  rw [alg1Orbit_succ, alg1Step_def]
  exact min_le_left _ _

/-- Running minimum residual `minRes` along `alg1Orbit` is antitone in the iteration index. -/
theorem alg1Orbit_minRes_anti (F : V → V) (g : V → EReal) (phi lamBar lam0 : ℝ)
    (x0 x1 xBar0 : V) {k m : ℕ} (hkm : k ≤ m) :
    (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) m).minRes ≤
      (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) k).minRes :=
  antitone_nat_of_succ_le
    (f := fun n ↦ (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) n).minRes)
    (alg1Orbit_minRes_succ_le F g phi lamBar lam0 x0 x1 xBar0) hkm

/-- Reset counter `kBar` along `alg1Orbit` is monotone in the iteration index. -/
theorem alg1Orbit_kBar_mono (F : V → V) (g : V → EReal) (phi lamBar lam0 : ℝ)
    (x0 x1 xBar0 : V) {k m : ℕ} (hkm : k ≤ m) :
    (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) k).kBar ≤
      (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) m).kBar := by
  refine monotone_nat_of_le_succ
    (f := fun n ↦ (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) n).kBar)
    (fun n ↦ ?_) hkm
  rw [alg1Orbit_succ, alg1Step_def]
  dsimp only
  split_ifs <;> omega

/-- When step `k` of Algorithm 1 takes the restart (`else`) branch, `kBar` increments by `1`. -/
theorem alg1Orbit_kBar_succ_of_not_useMomentum {F : V → V} {g : V → EReal}
    {phi lamBar lam0 : ℝ} {x0 x1 xBar0 : V} {k : ℕ}
    (hnot : alg1UseMomentum F g
      (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) k) = false) :
    (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) (k + 1)).kBar =
      (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) k).kBar + 1 := by
  rw [alg1Orbit_succ, alg1Step_def]
  simp [hnot]

/-- When step `k` of Algorithm 1 takes the restart (`else`) branch, `minRes` decreases by at
least `1 / kBar`. -/
theorem alg1Orbit_minRes_add_inv_kBar_le_of_not_useMomentum {F : V → V} {g : V → EReal}
    {phi lamBar lam0 : ℝ} {x0 x1 xBar0 : V} {k : ℕ}
    (hnot : alg1UseMomentum F g
      (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) k) = false) :
    let s := alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0)
    (s (k + 1)).minRes + 1 / ((s k).kBar : ℝ) ≤ (s k).minRes := by
  intro s
  have hst_k : s (k + 1) = alg1Step F g phi lamBar (s k) := alg1Orbit_succ F g phi lamBar _ k
  have hfalse : ¬ alg1UseMomentum F g (s k) = true := by
    intro h
    rw [show alg1UseMomentum F g (s k) = false from hnot] at h
    exact Bool.false_ne_true h
  rw [alg1UseMomentum_eq_true_iff, not_or] at hfalse
  have hle : proxResidualNorm F g 1 (s k).xCurr + 1 / ((s k).kBar : ℝ) ≤ (s k).minRes :=
    not_lt.mp hfalse.2
  have hmin : (s (k + 1)).minRes ≤ proxResidualNorm F g 1 (s k).xCurr := by
    rw [hst_k, alg1Step_def]
    exact min_le_right _ _
  linarith

/-- **Harmonic-sum invariant of Algorithm 1**: at every iteration `k`, the running minimum
residual plus the partial harmonic sum up to `kBar - 1` is bounded above by the initial residual. -/
theorem alg1Orbit_minRes_add_harmonic_kBar_le (F : V → V) (g : V → EReal) (phi lamBar lam0 : ℝ)
    (x0 x1 xBar0 : V) (k : ℕ) :
    let s := alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0)
    (s k).minRes + ∑ m ∈ Finset.Icc 1 ((s k).kBar - 1), (1 / (m : ℝ)) ≤ (s 0).minRes := by
  intro s
  induction k with
  | zero =>
    simp [s, alg1Init_def]
  | succ k ih =>
    have hkBar_pos : 1 ≤ (s k).kBar := alg1Orbit_kBar_pos F g phi lamBar lam0 x0 x1 xBar0 k
    have hst_k : s (k + 1) = alg1Step F g phi lamBar (s k) := alg1Orbit_succ F g phi lamBar _ k
    cases hmom : alg1UseMomentum F g (s k)
    · have hkBar_succ : (s (k + 1)).kBar = (s k).kBar + 1 :=
        alg1Orbit_kBar_succ_of_not_useMomentum (F := F) (g := g)
          (phi := phi) (lamBar := lamBar) (lam0 := lam0) (x0 := x0) (x1 := x1) (xBar0 := xBar0)
          hmom
      have hdec : (s (k + 1)).minRes + 1 / ((s k).kBar : ℝ) ≤ (s k).minRes :=
        alg1Orbit_minRes_add_inv_kBar_le_of_not_useMomentum (F := F) (g := g)
          (phi := phi) (lamBar := lamBar) (lam0 := lam0) (x0 := x0) (x1 := x1) (xBar0 := xBar0)
          hmom
      have hsub : (s (k + 1)).kBar - 1 = ((s k).kBar - 1) + 1 := by omega
      have hsum : ∑ m ∈ Finset.Icc 1 ((s (k + 1)).kBar - 1), (1 / (m : ℝ)) =
          (∑ m ∈ Finset.Icc 1 ((s k).kBar - 1), (1 / (m : ℝ))) + 1 / ((s k).kBar : ℝ) := by
        rw [hsub, Finset.sum_Icc_succ_top (by omega)]
        have hcast : (((s k).kBar - 1 + 1 : ℕ) : ℝ) = ((s k).kBar : ℝ) := by
          congr 1; omega
        rw [hcast]
      linarith
    · have hkBar_eq : (s (k + 1)).kBar = (s k).kBar := by
        rw [hst_k, alg1Step_def]; simp [hmom]
      have hmin_le : (s (k + 1)).minRes ≤ (s k).minRes :=
        alg1Orbit_minRes_succ_le F g phi lamBar lam0 x0 x1 xBar0 k
      rw [hkBar_eq]
      linarith

/-- By divergence of the harmonic series, the restart counter `kBar` along `alg1Orbit` is
uniformly bounded above. -/
theorem alg1Orbit_kBar_bddAbove (F : V → V) (g : V → EReal) (phi lamBar lam0 : ℝ)
    (x0 x1 xBar0 : V) :
    ∃ B : ℕ, ∀ k : ℕ,
      (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) k).kBar ≤ B := by
  let s := alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0)
  by_contra hunbdd
  push Not at hunbdd
  have hsum_bdd : ∀ N : ℕ, ∑ m ∈ Finset.range N, (1 / (m : ℝ)) ≤ (s 0).minRes := by
    intro N
    obtain ⟨k, hk⟩ := hunbdd N
    have hk_pos : 1 ≤ (s k).kBar := alg1Orbit_kBar_pos F g phi lamBar lam0 x0 x1 xBar0 k
    have hsub : Finset.range N ⊆ insert 0 (Finset.Icc 1 ((s k).kBar - 1)) := by
      intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_insert, Finset.mem_Icc]
      dsimp only [s] at hk ⊢
      omega
    have hle1 : ∑ m ∈ Finset.range N, (1 / (m : ℝ)) ≤
        ∑ m ∈ insert 0 (Finset.Icc 1 ((s k).kBar - 1)), (1 / (m : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ ↦ by positivity)
    have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 ((s k).kBar - 1) := by simp
    rw [Finset.sum_insert h0_not_mem, Nat.cast_zero, div_zero, zero_add] at hle1
    have hinv := alg1Orbit_minRes_add_harmonic_kBar_le F g phi lamBar lam0 x0 x1 xBar0 k
    have hnonneg := alg1Orbit_minRes_nonneg F g phi lamBar lam0 x0 x1 xBar0 k
    dsimp only [s] at hle1 ⊢
    linarith
  exact Real.not_summable_one_div_natCast
    (summable_of_sum_range_le (fun n ↦ by positivity) hsum_bdd)

/-- **Finite-restart property of Algorithm 1**: there exists an iteration index $K_0$ from which
Algorithm 1 never triggers a restart (`alg1UseMomentum` remains `true` for all $k \ge K_0$). -/
theorem alg1Orbit_eventually_useMomentum (F : V → V) (g : V → EReal) (phi lamBar lam0 : ℝ)
    (x0 x1 xBar0 : V) :
    let s := alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0)
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → alg1UseMomentum F g (s k) = true := by
  intro s
  obtain ⟨B, hB⟩ := alg1Orbit_kBar_bddAbove F g phi lamBar lam0 x0 x1 xBar0
  have haux : ∀ d k : ℕ, B - (s k).kBar ≤ d →
      ∃ K₀ : ℕ, k ≤ K₀ ∧ ∀ m : ℕ, K₀ ≤ m → alg1UseMomentum F g (s m) = true := by
    intro d
    induction d with
    | zero =>
      intro k hd
      refine ⟨k, le_rfl, fun m hm ↦ ?_⟩
      cases hmom : alg1UseMomentum F g (s m)
      · exfalso
        have hsucc : (s (m + 1)).kBar = (s m).kBar + 1 :=
          alg1Orbit_kBar_succ_of_not_useMomentum (F := F) (g := g)
            (phi := phi) (lamBar := lamBar) (lam0 := lam0) (x0 := x0) (x1 := x1) (xBar0 := xBar0)
            hmom
        have hmono : (s k).kBar ≤ (s m).kBar :=
          alg1Orbit_kBar_mono F g phi lamBar lam0 x0 x1 xBar0 hm
        have hB1 : (s (m + 1)).kBar ≤ B := hB (m + 1)
        omega
      · rfl
    | succ d ih =>
      intro k hd
      by_cases hall : ∀ m : ℕ, k ≤ m → alg1UseMomentum F g (s m) = true
      · exact ⟨k, le_rfl, hall⟩
      · push Not at hall
        obtain ⟨m, hkm, hnot_true⟩ := hall
        have hnot : alg1UseMomentum F g (s m) = false := Bool.eq_false_iff.mpr hnot_true
        have hsucc : (s (m + 1)).kBar = (s m).kBar + 1 :=
          alg1Orbit_kBar_succ_of_not_useMomentum (F := F) (g := g)
            (phi := phi) (lamBar := lamBar) (lam0 := lam0) (x0 := x0) (x1 := x1) (xBar0 := xBar0)
            hnot
        have hmono : (s k).kBar ≤ (s m).kBar :=
          alg1Orbit_kBar_mono F g phi lamBar lam0 x0 x1 xBar0 hkm
        have hB1 : (s (m + 1)).kBar ≤ B := hB (m + 1)
        obtain ⟨K₀, hmK, hK⟩ := ih (m + 1) (by omega)
        exact ⟨K₀, by omega, hK⟩
  obtain ⟨K₀, _, hK⟩ := haux B 0 (Nat.sub_le B _)
  exact ⟨K₀, hK⟩

end Algorithm1FiniteRestart

/-! ### 3. Lyapunov descent, boundedness, and convergence of Algorithm 1 -/

section Algorithm1Convergence

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Lyapunov function for Algorithm 1 relative to a target point `xStar` at iteration `k`:
$\mathcal{L}_k(x^*) := \frac{\phi}{\phi - 1}\|\bar{x}^{k+1} - x^*\|^2 +
\frac{\theta_k}{2}\|x^k - x^{k-1}\|^2$. -/
@[expose] noncomputable def alg1Lyapunov (F : V → V) (g : V → EReal) (phi lamBar lam0 : ℝ)
    (x0 x1 xBar0 xStar : V) (k : ℕ) : ℝ :=
  let s := alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0)
  (phi / (phi - 1)) * ‖(s (k + 1)).xBarPrev - xStar‖ ^ 2 +
    ((s k).thetaPrev / 2) * ‖(s k).xCurr - (s k).xPrev‖ ^ 2

/-- Definitional unfolding of `alg1Lyapunov`. -/
theorem alg1Lyapunov_def (F : V → V) (g : V → EReal) (phi lamBar lam0 : ℝ)
    (x0 x1 xBar0 xStar : V) (k : ℕ) :
    alg1Lyapunov F g phi lamBar lam0 x0 x1 xBar0 xStar k =
      let s := alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0)
      (phi / (phi - 1)) * ‖(s (k + 1)).xBarPrev - xStar‖ ^ 2 +
        ((s k).thetaPrev / 2) * ‖(s k).xCurr - (s k).xPrev‖ ^ 2 := rfl

/-- Pointwise evaluation formula for `alg1Lyapunov`. -/
@[grind =] theorem alg1Lyapunov_apply (F : V → V) (g : V → EReal) (phi lamBar lam0 : ℝ)
    (x0 x1 xBar0 xStar : V) (k : ℕ) :
    alg1Lyapunov F g phi lamBar lam0 x0 x1 xBar0 xStar k =
      let s := alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0)
      (phi / (phi - 1)) * ‖(s (k + 1)).xBarPrev - xStar‖ ^ 2 +
        ((s k).thetaPrev / 2) * ‖(s k).xCurr - (s k).xPrev‖ ^ 2 := rfl

/-- Nonnegativity of `alg1Lyapunov` when $\phi > 1$, $\lambda_0 > 0$, and $\bar{\lambda} > 0$. -/
theorem alg1Lyapunov_nonneg (F : V → V) (g : V → EReal) {phi lamBar lam0 : ℝ}
    (hphi : 1 < phi) (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar)
    (x0 x1 xBar0 xStar : V) (k : ℕ) :
    0 ≤ alg1Lyapunov F g phi lamBar lam0 x0 x1 xBar0 xStar k := by
  rw [alg1Lyapunov_apply]
  have hphi_pos : 0 < phi := zero_lt_one.trans hphi
  have hphi1_pos : 0 < phi - 1 := sub_pos.mpr hphi
  have htheta_pos : 0 < (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) k).thetaPrev :=
    alg1Orbit_thetaPrev_pos F g hphi_pos hlam0 hlamBar x0 x1 xBar0 k
  positivity

/-- **One-step Lyapunov dissipation inequality for Algorithm 1**: once momentum steps are
active at iterations `k ≥ 1` and `k + 1`, `alg1Lyapunov` decreases by at least the merit term and
the extrapolation dissipation term. -/
theorem alg1Orbit_lyapunov_step_le [CompleteSpace V] {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    {phi lamBar lam0 : ℝ} (hphi : 1 < phi) (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar)
    {x0 x1 xBar0 : V} {k : ℕ} (hk : 1 ≤ k)
    (hm1 : alg1UseMomentum F g
      (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) k) = true)
    (hm2 : alg1UseMomentum F g
      (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) (k + 1)) = true)
    {xStar : V} (hxStar : IsMixedVISolution F g xStar) :
    let s := alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0)
    alg1Lyapunov F g phi lamBar lam0 x0 x1 xBar0 xStar (k + 1) +
        (s (k + 1)).thetaPrev * ‖(s k).xCurr - (s (k + 1)).xBarPrev‖ ^ 2 ≤
      alg1Lyapunov F g phi lamBar lam0 x0 x1 xBar0 xStar k := by
  intro s
  have hs_succ (n : ℕ) : s (n + 1) = alg1Step F g phi lamBar (s n) :=
    alg1Orbit_succ F g phi lamBar _ n
  have hphi_pos : 0 < phi := zero_lt_one.trans hphi
  have hlam_k_pos : 0 < (s k).lamPrev :=
    alg1Orbit_lamPrev_pos F g hphi_pos hlam0 hlamBar x0 x1 xBar0 k
  have hlam_k1_pos : 0 < (s (k + 1)).lamPrev :=
    alg1Orbit_lamPrev_pos F g hphi_pos hlam0 hlamBar x0 x1 xBar0 (k + 1)
  have hstep := alg1Orbit_momentum_step_ineq hg hF hphi hlam0 hlamBar (Or.inl hk) hm1 hm2 hxStar.1
  have hlam_le : (s (k + 1)).lamPrev ≤ (1 / phi + 1 / phi ^ 2) * (s k).lamPrev := by
    rw [hs_succ, alg1Step_def]
    exact adaptiveStepSize_le_rho_mul F phi _ _ _ _ _
  have htheta_eq : (s (k + 1)).thetaPrev = phi * (s (k + 1)).lamPrev / (s k).lamPrev := by
    rw [hs_succ, alg1Step_def]
  have hterm13 := alg2Term13_le_neg_theta_norm_sq hphi_pos hlam_k_pos hlam_le htheta_eq
    (s k).xCurr (s (k + 1)).xCurr (s (k + 1)).xBarPrev
  have hx_dom : (s k).xCurr ∈ effectiveDom g :=
    alg1Orbit_xCurr_mem_effectiveDom hg hphi_pos hlam0 hlamBar x0 x1 xBar0 hk
  have hpsi_nonneg : 0 ≤ meritPsi F g xStar (s k).xCurr := hxStar.meritPsi_nonneg hx_dom
  have hxPrev_eq : (s (k + 1)).xPrev = (s k).xCurr := by
    rw [hs_succ, alg1Step_def]
  rw [alg1Lyapunov_apply, alg1Lyapunov_apply]
  dsimp only [s] at hstep hterm13 hxPrev_eq ⊢
  rw [hxPrev_eq]
  nlinarith

/-- From any index `K₁ ≥ 1` after which `alg1UseMomentum` remains `true`, the Lyapunov sequence
`k ↦ alg1Lyapunov ... xStar k` is antitone on `{k | K₁ ≤ k}`. -/
theorem alg1Orbit_lyapunov_antitone_from [CompleteSpace V] {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    {phi lamBar lam0 : ℝ} (hphi : 1 < phi) (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar)
    {x0 x1 xBar0 : V} {K₁ : ℕ} (hK₁ : 1 ≤ K₁)
    (hm : ∀ k : ℕ, K₁ ≤ k →
      alg1UseMomentum F g (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) k) = true)
    {xStar : V} (hxStar : IsMixedVISolution F g xStar) {k m : ℕ} (hKk : K₁ ≤ k) (hkm : k ≤ m) :
    alg1Lyapunov F g phi lamBar lam0 x0 x1 xBar0 xStar m ≤
      alg1Lyapunov F g phi lamBar lam0 x0 x1 xBar0 xStar k := by
  have hshift : ∀ n : ℕ,
      alg1Lyapunov F g phi lamBar lam0 x0 x1 xBar0 xStar (k + (n + 1)) ≤
        alg1Lyapunov F g phi lamBar lam0 x0 x1 xBar0 xStar (k + n) := by
    intro n
    have hphi_pos : 0 < phi := zero_lt_one.trans hphi
    have hstep := alg1Orbit_lyapunov_step_le hg hF hphi hlam0 hlamBar (x0 := x0) (x1 := x1)
      (xBar0 := xBar0) (by omega : 1 ≤ k + n) (hm (k + n) (by omega))
      (hm (k + n + 1) (by omega)) hxStar
    have htheta_pos : 0 <
        (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) (k + n + 1)).thetaPrev :=
      alg1Orbit_thetaPrev_pos F g hphi_pos hlam0 hlamBar x0 x1 xBar0 (k + n + 1)
    have hnonneg : 0 ≤
        (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) (k + n + 1)).thetaPrev *
          ‖(alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) (k + n)).xCurr -
            (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) (k + n + 1)).xBarPrev‖ ^ 2 :=
      mul_nonneg htheta_pos.le (sq_nonneg _)
    dsimp only at hstep
    rw [← Nat.add_assoc]
    linarith
  have hanti : Antitone (fun n : ℕ ↦ alg1Lyapunov F g phi lamBar lam0 x0 x1 xBar0 xStar (k + n)) :=
    antitone_nat_of_succ_le hshift
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  simpa using hanti (Nat.zero_le d)

/-- **Boundedness of Algorithm 1 iterates**: whenever $g \in \Gamma_0(V)$, $F$ is monotone on
$\mathrm{dom}\, g$, the solution set is nonempty, $\phi > 1$, $\lambda_0 > 0$, and
$\bar{\lambda} > 0$, the iterate sequence $(x^k)_{k \in \mathbb{N}}$ is bounded. -/
theorem alg1Orbit_isBounded [CompleteSpace V] {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    (hsol : ∃ xStar : V, IsMixedVISolution F g xStar)
    {phi lamBar lam0 : ℝ} (hphi : 1 < phi) (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar)
    (x0 x1 xBar0 : V) :
    Bornology.IsBounded
      (Set.range fun k : ℕ ↦
        (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) k).xCurr) := by
  obtain ⟨xStar, hxStar⟩ := hsol
  obtain ⟨K₀, hK₀⟩ := alg1Orbit_eventually_useMomentum F g phi lamBar lam0 x0 x1 xBar0
  let s := alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0)
  have hs_succ (n : ℕ) : s (n + 1) = alg1Step F g phi lamBar (s n) :=
    alg1Orbit_succ F g phi lamBar _ n
  let K₁ : ℕ := max K₀ 1
  have hK₁_ge : 1 ≤ K₁ := le_max_right K₀ 1
  have hm : ∀ k : ℕ, K₁ ≤ k → alg1UseMomentum F g (s k) = true :=
    fun k hk ↦ hK₀ k ((le_max_left K₀ 1).trans hk)
  have hphi_pos : 0 < phi := zero_lt_one.trans hphi
  have hphi1_pos : 0 < phi - 1 := sub_pos.mpr hphi
  have hcoef_pos : 0 < phi / (phi - 1) := div_pos hphi_pos hphi1_pos
  let L₀ : ℝ := alg1Lyapunov F g phi lamBar lam0 x0 x1 xBar0 xStar K₁
  have hL₀_nonneg : 0 ≤ L₀ := alg1Lyapunov_nonneg F g hphi hlam0 hlamBar x0 x1 xBar0 xStar K₁
  let R_bar : ℝ := Real.sqrt (L₀ / (phi / (phi - 1)))
  have hbar_bound : ∀ k : ℕ, K₁ ≤ k → ‖(s (k + 1)).xBarPrev - xStar‖ ≤ R_bar := by
    intro k hk
    have hlyap := alg1Orbit_lyapunov_antitone_from hg hF hphi hlam0 hlamBar hK₁_ge hm hxStar
      le_rfl hk
    have htheta_pos : 0 < (s k).thetaPrev :=
      alg1Orbit_thetaPrev_pos F g hphi_pos hlam0 hlamBar x0 x1 xBar0 k
    have hterm_le : (phi / (phi - 1)) * ‖(s (k + 1)).xBarPrev - xStar‖ ^ 2 ≤ L₀ := by
      have hkin : 0 ≤ ((s k).thetaPrev / 2) * ‖(s k).xCurr - (s k).xPrev‖ ^ 2 :=
        mul_nonneg (half_pos htheta_pos).le (sq_nonneg _)
      conv_lhs at hlyap => rw [alg1Lyapunov_apply]
      dsimp only [L₀, s] at hlyap hkin ⊢
      linarith only [hlyap, hkin]
    have hsq_le : ‖(s (k + 1)).xBarPrev - xStar‖ ^ 2 ≤ L₀ / (phi / (phi - 1)) :=
      (le_div_iff₀' hcoef_pos).mpr hterm_le
    calc ‖(s (k + 1)).xBarPrev - xStar‖
        = Real.sqrt (‖(s (k + 1)).xBarPrev - xStar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ R_bar := Real.sqrt_le_sqrt hsq_le
  let R_tail : ℝ := ((phi + 1) / (phi - 1)) * R_bar
  have hx_tail : ∀ k : ℕ, K₁ + 1 ≤ k → ‖(s k).xCurr - xStar‖ ≤ R_tail := by
    intro k hk
    have hkm : K₁ ≤ k - 1 := by omega
    have hm_step : alg1UseMomentum F g (s k) = true := hm k (by omega)
    have hxBar_eq : (s (k + 1)).xBarPrev = phi⁻¹ • ((phi - 1) • (s k).xCurr + (s k).xBarPrev) := by
      rw [hs_succ, alg1Step_def]
      simp only [hm_step, ↓reduceIte]
    have hsolve : (s k).xCurr - xStar =
        (phi / (phi - 1)) • ((s (k + 1)).xBarPrev - xStar) -
          (1 / (phi - 1)) • ((s k).xBarPrev - xStar) := by
      have h1 : phi • (s (k + 1)).xBarPrev = (phi - 1) • (s k).xCurr + (s k).xBarPrev := by
        rw [hxBar_eq, smul_smul, mul_inv_cancel₀ hphi_pos.ne', one_smul]
      have h2 : (phi - 1) • ((s k).xCurr - xStar) =
          phi • ((s (k + 1)).xBarPrev - xStar) - ((s k).xBarPrev - xStar) := by
        rw [smul_sub, smul_sub, h1, sub_smul, sub_smul, one_smul]; abel_nf; rw [one_smul]
      have h3 := congrArg (fun z : V ↦ (phi - 1)⁻¹ • z) h2
      rw [smul_smul, inv_mul_cancel₀ hphi1_pos.ne', one_smul, smul_sub, smul_smul] at h3
      rw [div_eq_inv_mul, one_div]
      exact h3
    have hb1 : ‖(s (k + 1)).xBarPrev - xStar‖ ≤ R_bar := hbar_bound k (by omega)
    have hb0 : ‖(s k).xBarPrev - xStar‖ ≤ R_bar := by
      have hsub_succ : (k - 1) + 1 = k := by omega
      simpa only [hsub_succ] using hbar_bound (k - 1) hkm
    calc ‖(s k).xCurr - xStar‖
        = ‖(phi / (phi - 1)) • ((s (k + 1)).xBarPrev - xStar) -
            (1 / (phi - 1)) • ((s k).xBarPrev - xStar)‖ := by rw [hsolve]
      _ ≤ ‖(phi / (phi - 1)) • ((s (k + 1)).xBarPrev - xStar)‖ +
            ‖(1 / (phi - 1)) • ((s k).xBarPrev - xStar)‖ := norm_sub_le _ _
      _ = (phi / (phi - 1)) * ‖(s (k + 1)).xBarPrev - xStar‖ +
            (1 / (phi - 1)) * ‖(s k).xBarPrev - xStar‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hcoef_pos.le,
            Real.norm_of_nonneg (div_nonneg zero_le_one hphi1_pos.le)]
      _ ≤ (phi / (phi - 1)) * R_bar + (1 / (phi - 1)) * R_bar := by
          nlinarith [div_nonneg zero_le_one hphi1_pos.le]
      _ = R_tail := by dsimp only [R_tail]; ring
  let R_init : ℝ := (Finset.range (K₁ + 1)).sup' Finset.nonempty_range_add_one
    (fun k ↦ ‖(s k).xCurr - xStar‖)
  refine isBounded_iff_forall_norm_le.mpr ⟨max R_init R_tail + ‖xStar‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hle_R : ‖(s k).xCurr - xStar‖ ≤ max R_init R_tail := by
    by_cases hk : k < K₁ + 1
    · exact (Finset.le_sup' (fun j ↦ ‖(s j).xCurr - xStar‖) (Finset.mem_range.mpr hk)).trans
        (le_max_left _ _)
    · exact (hx_tail k (not_lt.mp hk)).trans (le_max_right _ _)
  calc ‖(s k).xCurr‖ = ‖((s k).xCurr - xStar) + xStar‖ := by rw [sub_add_cancel]
    _ ≤ ‖(s k).xCurr - xStar‖ + ‖xStar‖ := norm_add_le _ _
    _ ≤ max R_init R_tail + ‖xStar‖ := by linarith

private lemma proximalOp_nonexpansive [CompleteSpace V] {g : V → EReal} (hg : TauCeti.InGamma0 g)
    {τ : ℝ≥0} (hτ : 0 < τ) (u v : V) :
    ‖proximalOp g τ u - proximalOp g τ v‖ ≤ ‖u - v‖ := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have h1 := inner_proximalOp_ge_sub hg hτ u (proximalOp_mem_effectiveDom hg hτ v)
  have h2 := inner_proximalOp_ge_sub hg hτ v (proximalOp_mem_effectiveDom hg hτ u)
  have hsum : 0 ≤ ⟪proximalOp g τ u - u, proximalOp g τ v - proximalOp g τ u⟫_ℝ +
      ⟪proximalOp g τ v - v, proximalOp g τ u - proximalOp g τ v⟫_ℝ := by linarith
  have hid : ⟪proximalOp g τ u - u, proximalOp g τ v - proximalOp g τ u⟫_ℝ +
      ⟪proximalOp g τ v - v, proximalOp g τ u - proximalOp g τ v⟫_ℝ =
      ⟪u - v, proximalOp g τ u - proximalOp g τ v⟫_ℝ -
        ‖proximalOp g τ u - proximalOp g τ v‖ ^ 2 := by
    rw [show proximalOp g τ u - u = (proximalOp g τ u - proximalOp g τ v) +
          (proximalOp g τ v - v) - (u - v) by abel,
      show proximalOp g τ v - proximalOp g τ u = -(proximalOp g τ u - proximalOp g τ v) by abel,
      inner_neg_right, inner_sub_left, inner_add_left,
      real_inner_self_eq_norm_sq]
    ring
  have hsq : ‖proximalOp g τ u - proximalOp g τ v‖ ^ 2 ≤
      ‖u - v‖ * ‖proximalOp g τ u - proximalOp g τ v‖ := by
    nlinarith [real_inner_le_norm (u - v) (proximalOp g τ u - proximalOp g τ v)]
  by_cases hzero : ‖proximalOp g τ u - proximalOp g τ v‖ = 0
  · rw [hzero]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by linarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))

private lemma tendsto_zero_of_step_contraction {d ε : ℕ → ℝ} {c : ℝ}
    (hd_nonneg : ∀ k : ℕ, 0 ≤ d k) (hd_bdd : ∃ D : ℝ, ∀ k : ℕ, d k ≤ D)
    (hc_nonneg : 0 ≤ c) (hc_lt : c < 1)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    {K : ℕ} (hrec : ∀ k : ℕ, K ≤ k → d (k + 1) ≤ ε k + c * d k) :
    Tendsto d atTop (𝓝 0) := by
  obtain ⟨D, hD⟩ := hd_bdd
  have hD_nonneg : 0 ≤ D := (hd_nonneg 0).trans (hD 0)
  rw [Metric.tendsto_atTop]
  intro η hη
  have h1c : 0 < 1 - c := sub_pos.mpr hc_lt
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hε_lim ((1 - c) * (η / 2)) (by positivity)
  let N₀ : ℕ := max K N₁
  have hpow : Tendsto (fun m : ℕ ↦ c ^ m * D) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nonneg hc_lt).mul_const D
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hpow (η / 2) (half_pos hη)
  refine ⟨N₀ + M, fun n hn ↦ ?_⟩
  have hiter : ∀ m : ℕ, d (N₀ + m) ≤ c ^ m * D + η / 2 := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul]
      linarith [hD N₀, half_pos hη]
    | succ m ih =>
      have hεm : ε (N₀ + m) ≤ (1 - c) * (η / 2) := by
        have hm1 := hN₁ (N₀ + m) (by omega)
        rw [Real.dist_eq, sub_zero] at hm1
        exact (le_abs_self _).trans hm1.le
      have hstep := hrec (N₀ + m) (by omega)
      have hmul : c * d (N₀ + m) ≤ c * (c ^ m * D + η / 2) :=
        mul_le_mul_of_nonneg_left ih hc_nonneg
      rw [← Nat.add_assoc]
      calc d (N₀ + m + 1) ≤ ε (N₀ + m) + c * d (N₀ + m) := hstep
        _ ≤ (1 - c) * (η / 2) + c * (c ^ m * D + η / 2) := by linarith
        _ = c ^ (m + 1) * D + η / 2 := by rw [pow_succ']; ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show N₀ ≤ n by omega)
  have hmM : M ≤ m := by omega
  have hpow_m : c ^ m * D < η / 2 := by
    have h1 := hM m hmM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hc_nonneg m) hD_nonneg)] at h1
    exact h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nonneg (N₀ + m))]
  linarith [hiter m]

private lemma locallyLipschitz_lipschitzOnWith_closedBall [FiniteDimensional ℝ V] {F : V → V}
    (hF : LocallyLipschitz F) (c : V) (R : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L F (Metric.closedBall c R) := by
  have hex : ∀ z : V, ∃ (K : ℝ≥0) (r : ℝ), 0 < r ∧ LipschitzOnWith K F (Metric.ball z r) := by
    intro z
    obtain ⟨K, t, ht, hKt⟩ := hF z
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp ht
    exact ⟨K, r, hr_pos, hKt.mono hr_sub⟩
  choose K r hr_pos hKr using hex
  have hcomp_ball : IsCompact (Metric.closedBall c R) := isCompact_closedBall c R
  obtain ⟨s, hs⟩ := hcomp_ball.elim_nhds_subcover
    (fun z : V ↦ Metric.ball z (r z)) (fun z _ ↦ Metric.ball_mem_nhds z (hr_pos z))
  let L : ℝ≥0 := s.sup K
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  let γ : ℝ → V := fun t ↦ x + t • (y - x)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall c R := by
    intro t ht
    have hcomb : (1 - t) • x + t • y = γ t := by
      dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [← hcomb]
    exact (convex_closedBall c R) hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_cont : Continuous γ :=
    continuous_const.add ((@continuous_id ℝ _).smul continuous_const)
  let S : Set ℝ :=
    {t ∈ Set.Icc (0 : ℝ) 1 | dist (F (γ t)) (F x) ≤ (L : ℝ) * (t * dist y x)}
  have h0_mem : (0 : ℝ) ∈ S := by
    simp [S, γ]
  have hS_closed : IsClosed S := by
    refine isClosed_Icc.inter (isClosed_le (α := ℝ) (β := ℝ) ?_ ?_)
    · exact (hF.continuous.comp hγ_cont).dist continuous_const
    · exact continuous_const.mul ((@continuous_id ℝ _).mul continuous_const)
  have hS_bdd : BddAbove S := ⟨1, fun t ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0_mem⟩ hS_bdd
  have ht₀_eq : t₀ = 1 := by
    by_contra hne
    have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 hne
    obtain ⟨z, hzs, hz_ball⟩ := Set.mem_iUnion₂.mp (hs.2 (hγ_mem t₀ ht₀_mem.1))
    have hopen : IsOpen {t : ℝ | γ t ∈ Metric.ball z (r z)} :=
      Metric.isOpen_ball.preimage hγ_cont
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (hopen.mem_nhds hz_ball)
    let δ : ℝ := min (ε / 2) ((1 - t₀) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr ht₀_lt))
    have ht₁_le1 : t₀ + δ ≤ 1 := by
      have := min_le_right (ε / 2) ((1 - t₀) / 2); linarith
    have ht₁_ball : γ (t₀ + δ) ∈ Metric.ball z (r z) := by
      refine hε_sub ?_
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε_pos)
    have hstep_dist : dist (F (γ (t₀ + δ))) (F (γ t₀)) ≤ (L : ℝ) * (δ * dist y x) := by
      have hKz := (hKr z).dist_le_mul (γ (t₀ + δ)) ht₁_ball (γ t₀) hz_ball
      have hKL : (K z : ℝ) ≤ (L : ℝ) := NNReal.coe_le_coe.mpr (Finset.le_sup hzs)
      have hγ_diff : dist (γ (t₀ + δ)) (γ t₀) = δ * dist y x := by
        dsimp only [γ]
        rw [dist_eq_norm, show (x + (t₀ + δ) • (y - x)) - (x + t₀ • (y - x)) = δ • (y - x) by
              rw [add_smul]; abel,
          norm_smul, Real.norm_of_nonneg hδ_pos.le, dist_eq_norm]
      rw [hγ_diff] at hKz
      exact hKz.trans (mul_le_mul_of_nonneg_right hKL (mul_nonneg hδ_pos.le dist_nonneg))
    have ht₁_mem : t₀ + δ ∈ S := by
      refine ⟨⟨by linarith [ht₀_mem.1.1], ht₁_le1⟩, ?_⟩
      calc dist (F (γ (t₀ + δ))) (F x)
          ≤ dist (F (γ (t₀ + δ))) (F (γ t₀)) + dist (F (γ t₀)) (F x) := dist_triangle _ _ _
        _ ≤ (L : ℝ) * (δ * dist y x) + (L : ℝ) * (t₀ * dist y x) :=
            add_le_add hstep_dist ht₀_mem.2
        _ = (L : ℝ) * ((t₀ + δ) * dist y x) := by ring
    linarith [le_csSup hS_bdd ht₁_mem]
  have h1_mem : (1 : ℝ) ∈ S := ht₀_eq ▸ ht₀_mem
  have hγ1 : γ 1 = y := by dsimp only [γ]; rw [one_smul, add_sub_cancel]
  simpa only [hγ1, one_mul, dist_comm] using h1_mem.2

private lemma alg1Orbit_lipschitz_along_iterates [FiniteDimensional ℝ V]
    {F : V → V} {g : V → EReal} (hg : TauCeti.InGamma0 g)
    (hF_mono : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    (hF_lip : LocallyLipschitz F) (hsol : ∃ xStar : V, IsMixedVISolution F g xStar)
    {phi lamBar lam0 : ℝ} (hphi : 1 < phi) (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar)
    (x0 x1 xBar0 : V) :
    let s := alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0)
    let xSeq : ℕ → V := fun k ↦ if k = 0 then x0 else (s (k - 1)).xCurr
    ∃ L : ℝ, 0 < L ∧
      ∀ k : ℕ, 1 ≤ k → ‖F (xSeq k) - F (xSeq (k - 1))‖ ≤ L * ‖xSeq k - xSeq (k - 1)‖ := by
  intro s xSeq
  have hbdd := alg1Orbit_isBounded hg hF_mono hsol hphi hlam0 hlamBar x0 x1 xBar0
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let R : ℝ := max (max R₀ ‖x0‖) 0
  have hxSeq_mem : ∀ k : ℕ, xSeq k ∈ Metric.closedBall (0 : V) R := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    cases k with
    | zero =>
      simp only [xSeq, ↓reduceIte]
      exact (le_max_right R₀ ‖x0‖).trans (le_max_left _ _)
    | succ m =>
      simp only [xSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      exact (hR₀ _ ⟨m, rfl⟩).trans ((le_max_left R₀ ‖x0‖).trans (le_max_left _ _))
  obtain ⟨L_nn, hL_on⟩ := locallyLipschitz_lipschitzOnWith_closedBall hF_lip 0 R
  refine ⟨(L_nn : ℝ) + 1, by positivity, fun k _ ↦ ?_⟩
  have hdist := hL_on.dist_le_mul (xSeq k) (hxSeq_mem k) (xSeq (k - 1)) (hxSeq_mem (k - 1))
  rw [dist_eq_norm, dist_eq_norm] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

private lemma alg1Orbit_asymptotic_regularity [FiniteDimensional ℝ V]
    {F : V → V} {g : V → EReal} (hg : TauCeti.InGamma0 g)
    (hF_mono : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    (hF_lip : LocallyLipschitz F) (hsol : ∃ xStar : V, IsMixedVISolution F g xStar)
    {phi lamBar lam0 : ℝ} (hphi1 : 1 < phi) (hphi2 : phi ≤ goldenRatio)
    (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V) :
    let s := alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0)
    Tendsto (fun k ↦ ‖(s k).xCurr - (s (k + 1)).xBarPrev‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖(s k).xCurr - (s k).xBarPrev‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖(s (k + 1)).xCurr - (s k).xCurr‖) atTop (𝓝 0) := by
  intro s
  have hs_succ (n : ℕ) : s (n + 1) = alg1Step F g phi lamBar (s n) :=
    alg1Orbit_succ F g phi lamBar _ n
  obtain ⟨xStar, hxStar⟩ := hsol
  obtain ⟨K₀, hK₀⟩ := alg1Orbit_eventually_useMomentum F g phi lamBar lam0 x0 x1 xBar0
  let K₁ : ℕ := max K₀ 1
  have hK₁_ge : 1 ≤ K₁ := le_max_right K₀ 1
  have hm : ∀ k : ℕ, K₁ ≤ k → alg1UseMomentum F g (s k) = true :=
    fun k hk ↦ hK₀ k ((le_max_left K₀ 1).trans hk)
  have hphi_pos : 0 < phi := zero_lt_one.trans hphi1
  obtain ⟨L, hL_pos, hlip⟩ :=
    alg1Orbit_lipschitz_along_iterates hg hF_mono hF_lip ⟨xStar, hxStar⟩ hphi1 hlam0 hlamBar
      x0 x1 xBar0
  obtain ⟨hlam_ge, _, _, htheta_ge, htheta_le⟩ :=
    alg1Orbit_lam_bounds (F := F) (g := g) hphi1 hphi2 hlam0 hlamBar x0 x1 xBar0 hL_pos hlip
  let thetaMin : ℝ := phi * lamLowerBound phi 1 lam0 lamBar L / max lam0 lamBar
  have hthetaMin_pos : 0 < thetaMin := div_pos
    (mul_pos hphi_pos (lamLowerBound_pos hphi_pos zero_lt_one hlam0 hlamBar hL_pos))
    (lt_max_of_lt_left hlam0)
  let Vseq : ℕ → ℝ := fun n ↦ alg1Lyapunov F g phi lamBar lam0 x0 x1 xBar0 xStar (K₁ + n)
  have hV_anti : Antitone Vseq := antitone_nat_of_succ_le (fun n ↦
    alg1Orbit_lyapunov_antitone_from hg hF_mono hphi1 hlam0 hlamBar hK₁_ge hm hxStar
      (by omega) (by omega))
  have hV_bdd : BddBelow (Set.range Vseq) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact alg1Lyapunov_nonneg F g hphi1 hlam0 hlamBar x0 x1 xBar0 xStar (K₁ + n)⟩
  have hV_lim : Tendsto Vseq atTop (𝓝 (⨅ n, Vseq n)) := tendsto_atTop_ciInf hV_anti hV_bdd
  have hV_diff : Tendsto (fun n ↦ Vseq n - Vseq (n + 1)) atTop (𝓝 0) := by
    simpa using hV_lim.sub (hV_lim.comp (tendsto_add_atTop_nat 1))
  have hdiff_tail : Tendsto
      (fun n ↦ ‖(s (K₁ + n)).xCurr - (s (K₁ + n + 1)).xBarPrev‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (by simpa using hV_diff.div_const thetaMin)
    rw [le_div_iff₀' hthetaMin_pos]
    have hstep := alg1Orbit_lyapunov_step_le hg hF_mono hphi1 hlam0 hlamBar (x0 := x0) (x1 := x1)
      (xBar0 := xBar0) (by omega : 1 ≤ K₁ + n) (hm (K₁ + n) (by omega))
      (hm (K₁ + n + 1) (by omega)) hxStar
    have hth := htheta_ge (K₁ + n + 1) (by omega)
    have hmul : thetaMin * ‖(s (K₁ + n)).xCurr - (s (K₁ + n + 1)).xBarPrev‖ ^ 2 ≤
        (s (K₁ + n + 1)).thetaPrev * ‖(s (K₁ + n)).xCurr - (s (K₁ + n + 1)).xBarPrev‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hth (sq_nonneg _)
    dsimp only [Vseq, s] at hstep ⊢
    rw [← Nat.add_assoc]
    linarith
  have hbar_next_lim : Tendsto (fun k ↦ ‖(s k).xCurr - (s (k + 1)).xBarPrev‖) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat K₁]
    have hcomm :
        (fun k ↦ ‖(s (k + K₁)).xCurr - (s (k + K₁ + 1)).xBarPrev‖) =
          (fun n ↦ Real.sqrt (‖(s (K₁ + n)).xCurr - (s (K₁ + n + 1)).xBarPrev‖ ^ 2)) :=
      funext fun k ↦ by simp only [Nat.add_comm k K₁, Real.sqrt_sq (norm_nonneg _)]
    rw [hcomm]
    simpa only [Real.sqrt_zero] using hdiff_tail.sqrt
  have hbar_curr_lim : Tendsto (fun k ↦ ‖(s k).xCurr - (s k).xBarPrev‖) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat K₁]
    have hmul : Tendsto (fun n ↦ phi * ‖(s (K₁ + n)).xCurr - (s (K₁ + n + 1)).xBarPrev‖)
        atTop (𝓝 0) := by
      have h1 := (hbar_next_lim.comp (tendsto_add_atTop_nat K₁)).const_mul phi
      simp only [Function.comp_def, Nat.add_comm _ K₁, mul_zero] at h1
      exact h1
    have hcomm :
        (fun k ↦ ‖(s (k + K₁)).xCurr - (s (k + K₁)).xBarPrev‖) =
          (fun n ↦ ‖(s (K₁ + n)).xCurr - (s (K₁ + n)).xBarPrev‖) :=
      funext fun k ↦ by simp only [Nat.add_comm k K₁]
    rw [hcomm]
    refine hmul.congr fun n ↦ ?_
    have hm_n := hm (K₁ + n) (by omega)
    have hxBar : (s (K₁ + n + 1)).xBarPrev =
        phi⁻¹ • ((phi - 1) • (s (K₁ + n)).xCurr + (s (K₁ + n)).xBarPrev) := by
      rw [hs_succ, alg1Step_def]; simp only [hm_n, ↓reduceIte]
    have hdiff : (s (K₁ + n)).xCurr - (s (K₁ + n)).xBarPrev =
        phi • ((s (K₁ + n)).xCurr - (s (K₁ + n + 1)).xBarPrev) := by
      rw [hxBar, smul_sub, smul_smul, mul_inv_cancel₀ hphi_pos.ne', one_smul, sub_smul, one_smul]
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg hphi_pos.le]
  let d : ℕ → ℝ := fun k ↦ ‖(s (k + 1)).xCurr - (s k).xCurr‖
  let ε : ℕ → ℝ := fun k ↦
    ‖(s (k + 1)).xCurr - (s (k + 2)).xBarPrev‖ +
      ((1 + 1 / phi) / phi) * ‖(s (k + 1)).xCurr - (s (k + 1)).xBarPrev‖
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 := hbar_next_lim.comp (tendsto_add_atTop_nat 1)
    have h2 := (hbar_curr_lim.comp (tendsto_add_atTop_nat 1)).const_mul ((1 + 1 / phi) / phi)
    simpa [ε] using h1.add h2
  let c : ℝ := (1 + 1 / phi) / 2
  have hc_nonneg : 0 ≤ c := by dsimp only [c]; positivity
  have hc_lt : c < 1 := by
    have hinv : 1 / phi < 1 := (div_lt_one hphi_pos).mpr hphi1
    dsimp only [c]; linarith
  have hbdd := alg1Orbit_isBounded hg hF_mono ⟨xStar, hxStar⟩ hphi1 hlam0 hlamBar x0 x1 xBar0
  obtain ⟨R_bdd, hR_bdd⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hd_bdd : ∃ D : ℝ, ∀ k : ℕ, d k ≤ D := ⟨2 * R_bdd, fun k ↦ by
    calc d k = ‖(s (k + 1)).xCurr - (s k).xCurr‖ := rfl
      _ ≤ ‖(s (k + 1)).xCurr‖ + ‖(s k).xCurr‖ := norm_sub_le _ _
      _ ≤ R_bdd + R_bdd := add_le_add (hR_bdd _ ⟨k + 1, rfl⟩) (hR_bdd _ ⟨k, rfl⟩)
      _ = 2 * R_bdd := by ring⟩
  have hrec : ∀ k : ℕ, K₁ ≤ k → d (k + 1) ≤ ε k + c * d k := by
    intro k hk
    have hlam1_pos : 0 < (s (k + 1)).lamPrev :=
      alg1Orbit_lamPrev_pos F g hphi_pos hlam0 hlamBar x0 x1 xBar0 (k + 1)
    have hlam2_pos : 0 < (s (k + 2)).lamPrev :=
      alg1Orbit_lamPrev_pos F g hphi_pos hlam0 hlamBar x0 x1 xBar0 (k + 2)
    have hth1_pos : 0 < (s (k + 1)).thetaPrev :=
      alg1Orbit_thetaPrev_pos F g hphi_pos hlam0 hlamBar x0 x1 xBar0 (k + 1)
    have hth2_pos : 0 < (s (k + 2)).thetaPrev :=
      alg1Orbit_thetaPrev_pos F g hphi_pos hlam0 hlamBar x0 x1 xBar0 (k + 2)
    have hcoe1 : ((Real.toNNReal (s (k + 1)).lamPrev : ℝ≥0) : ℝ) = (s (k + 1)).lamPrev :=
      Real.coe_toNNReal _ hlam1_pos.le
    have hcoe2 : ((Real.toNNReal (s (k + 2)).lamPrev : ℝ≥0) : ℝ) = (s (k + 2)).lamPrev :=
      Real.coe_toNNReal _ hlam2_pos.le
    have hx1_eq : (s (k + 1)).xCurr = proximalOp g (Real.toNNReal (s (k + 1)).lamPrev)
        ((s (k + 1)).xBarPrev - (s (k + 1)).lamPrev • F (s k).xCurr) := by
      rw [hs_succ, alg1Step_def]
    have hx2_eq : (s (k + 2)).xCurr = proximalOp g (Real.toNNReal (s (k + 2)).lamPrev)
        ((s (k + 2)).xBarPrev - (s (k + 2)).lamPrev • F (s (k + 1)).xCurr) := by
      rw [hs_succ, alg1Step_def]
    have h4 := inner_proximalOp_ge_sub hg (Real.toNNReal_pos.mpr hlam2_pos)
      ((s (k + 2)).xBarPrev - (s (k + 2)).lamPrev • F (s (k + 1)).xCurr)
      (hx1_eq ▸ proximalOp_mem_effectiveDom hg (Real.toNNReal_pos.mpr hlam1_pos) _)
    have h5 := inner_proximalOp_ge_sub hg (Real.toNNReal_pos.mpr hlam1_pos)
      ((s (k + 1)).xBarPrev - (s (k + 1)).lamPrev • F (s k).xCurr)
      (hx2_eq ▸ proximalOp_mem_effectiveDom hg (Real.toNNReal_pos.mpr hlam2_pos) _)
    rw [← hx2_eq, hcoe2] at h4
    rw [← hx1_eq, hcoe1] at h5
    have h4_div : (g (s (k + 2)).xCurr).toReal - (g (s (k + 1)).xCurr).toReal ≤
        (1 / (s (k + 2)).lamPrev) * ⟪(s (k + 2)).xCurr - (s (k + 2)).xBarPrev,
          (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ +
        ⟪F (s (k + 1)).xCurr, (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left h4 (inv_pos.mpr hlam2_pos).le
      rw [show (s (k + 2)).xCurr -
            ((s (k + 2)).xBarPrev - (s (k + 2)).lamPrev • F (s (k + 1)).xCurr) =
            ((s (k + 2)).xCurr - (s (k + 2)).xBarPrev) +
              (s (k + 2)).lamPrev • F (s (k + 1)).xCurr by abel,
        inner_add_left, real_inner_smul_left, mul_add] at hmul
      have h1 : (s (k + 2)).lamPrev⁻¹ * ((s (k + 2)).lamPrev *
          ((g (s (k + 2)).xCurr).toReal - (g (s (k + 1)).xCurr).toReal)) =
          (g (s (k + 2)).xCurr).toReal - (g (s (k + 1)).xCurr).toReal := by
        field_simp [hlam2_pos.ne']
      have h2 : (s (k + 2)).lamPrev⁻¹ * ((s (k + 2)).lamPrev *
          ⟪F (s (k + 1)).xCurr, (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ) =
          ⟪F (s (k + 1)).xCurr, (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ := by
        field_simp [hlam2_pos.ne']
      rw [h1, h2, ← one_div] at hmul
      exact hmul
    have h5_div : (g (s (k + 1)).xCurr).toReal - (g (s (k + 2)).xCurr).toReal ≤
        (1 / (s (k + 1)).lamPrev) * ⟪(s (k + 1)).xCurr - (s (k + 1)).xBarPrev,
          (s (k + 2)).xCurr - (s (k + 1)).xCurr⟫_ℝ +
        ⟪F (s k).xCurr, (s (k + 2)).xCurr - (s (k + 1)).xCurr⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left h5 (inv_pos.mpr hlam1_pos).le
      rw [show (s (k + 1)).xCurr - ((s (k + 1)).xBarPrev - (s (k + 1)).lamPrev • F (s k).xCurr) =
            ((s (k + 1)).xCurr - (s (k + 1)).xBarPrev) + (s (k + 1)).lamPrev • F (s k).xCurr by
            abel,
        inner_add_left, real_inner_smul_left, mul_add] at hmul
      have h1 : (s (k + 1)).lamPrev⁻¹ * ((s (k + 1)).lamPrev *
          ((g (s (k + 1)).xCurr).toReal - (g (s (k + 2)).xCurr).toReal)) =
          (g (s (k + 1)).xCurr).toReal - (g (s (k + 2)).xCurr).toReal := by
        field_simp [hlam1_pos.ne']
      have h2 : (s (k + 1)).lamPrev⁻¹ * ((s (k + 1)).lamPrev *
          ⟪F (s k).xCurr, (s (k + 2)).xCurr - (s (k + 1)).xCurr⟫_ℝ) =
          ⟪F (s k).xCurr, (s (k + 2)).xCurr - (s (k + 1)).xCurr⟫_ℝ := by
        field_simp [hlam1_pos.ne']
      rw [h1, h2, ← one_div] at hmul
      exact hmul
    have hsplit : ⟪(s (k + 2)).xCurr - (s (k + 2)).xBarPrev,
        (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ =
        ⟪(s (k + 1)).xCurr - (s (k + 2)).xBarPrev, (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ -
          ‖(s (k + 2)).xCurr - (s (k + 1)).xCurr‖ ^ 2 := by
      rw [show (s (k + 2)).xCurr - (s (k + 2)).xBarPrev =
            ((s (k + 1)).xCurr - (s (k + 2)).xBarPrev) -
              ((s (k + 1)).xCurr - (s (k + 2)).xCurr) by abel,
        inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_rev (s (k + 1)).xCurr]
    have hF_split : ⟪F (s (k + 1)).xCurr, (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ +
        ⟪F (s k).xCurr, (s (k + 2)).xCurr - (s (k + 1)).xCurr⟫_ℝ =
        ⟪F (s (k + 1)).xCurr - F (s k).xCurr, (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ := by
      rw [show (s (k + 2)).xCurr - (s (k + 1)).xCurr =
            -((s (k + 1)).xCurr - (s (k + 2)).xCurr) by abel,
        inner_neg_right, inner_sub_left]
      ring
    have hsq_bound : ‖(s (k + 2)).xCurr - (s (k + 1)).xCurr‖ ^ 2 ≤
        (‖(s (k + 1)).xCurr - (s (k + 2)).xBarPrev‖ +
          ((s (k + 2)).lamPrev / (s (k + 1)).lamPrev) * ‖(s (k + 1)).xCurr - (s (k + 1)).xBarPrev‖ +
          (s (k + 2)).lamPrev * ‖F (s (k + 1)).xCurr - F (s k).xCurr‖) *
        ‖(s (k + 2)).xCurr - (s (k + 1)).xCurr‖ := by
      have hcomb : (1 / (s (k + 2)).lamPrev) * ‖(s (k + 2)).xCurr - (s (k + 1)).xCurr‖ ^ 2 ≤
          (1 / (s (k + 2)).lamPrev) * ⟪(s (k + 1)).xCurr - (s (k + 2)).xBarPrev,
            (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ +
          (1 / (s (k + 1)).lamPrev) * ⟪(s (k + 1)).xCurr - (s (k + 1)).xBarPrev,
            (s (k + 2)).xCurr - (s (k + 1)).xCurr⟫_ℝ +
          ⟪F (s (k + 1)).xCurr - F (s k).xCurr, (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ := by
        rw [hsplit] at h4_div
        linarith
      have hmul2 := mul_le_mul_of_nonneg_left hcomb hlam2_pos.le
      have hcancel1 : (s (k + 2)).lamPrev * ((1 / (s (k + 2)).lamPrev) *
          ‖(s (k + 2)).xCurr - (s (k + 1)).xCurr‖ ^ 2) =
          ‖(s (k + 2)).xCurr - (s (k + 1)).xCurr‖ ^ 2 := by field_simp [hlam2_pos.ne']
      have hcancel2 : (s (k + 2)).lamPrev * ((1 / (s (k + 2)).lamPrev) *
          ⟪(s (k + 1)).xCurr - (s (k + 2)).xBarPrev, (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ) =
          ⟪(s (k + 1)).xCurr - (s (k + 2)).xBarPrev, (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ := by
        field_simp [hlam2_pos.ne']
      have hcancel3 : (s (k + 2)).lamPrev * ((1 / (s (k + 1)).lamPrev) *
          ⟪(s (k + 1)).xCurr - (s (k + 1)).xBarPrev, (s (k + 2)).xCurr - (s (k + 1)).xCurr⟫_ℝ) =
          ((s (k + 2)).lamPrev / (s (k + 1)).lamPrev) *
            ⟪(s (k + 1)).xCurr - (s (k + 1)).xBarPrev,
              (s (k + 2)).xCurr - (s (k + 1)).xCurr⟫_ℝ := by
        ring
      rw [mul_add, mul_add, hcancel1, hcancel2, hcancel3] at hmul2
      have hcs1 : ⟪(s (k + 1)).xCurr - (s (k + 2)).xBarPrev,
          (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ ≤
          ‖(s (k + 1)).xCurr - (s (k + 2)).xBarPrev‖ * ‖(s (k + 2)).xCurr - (s (k + 1)).xCurr‖ := by
        rw [norm_sub_rev (s (k + 2)).xCurr]
        exact real_inner_le_norm _ _
      have hcs2 : ((s (k + 2)).lamPrev / (s (k + 1)).lamPrev) *
          ⟪(s (k + 1)).xCurr - (s (k + 1)).xBarPrev, (s (k + 2)).xCurr - (s (k + 1)).xCurr⟫_ℝ ≤
          ((s (k + 2)).lamPrev / (s (k + 1)).lamPrev) *
            ‖(s (k + 1)).xCurr - (s (k + 1)).xBarPrev‖ *
            ‖(s (k + 2)).xCurr - (s (k + 1)).xCurr‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _)
          (div_nonneg hlam2_pos.le hlam1_pos.le)
      have hcs3 : (s (k + 2)).lamPrev *
          ⟪F (s (k + 1)).xCurr - F (s k).xCurr, (s (k + 1)).xCurr - (s (k + 2)).xCurr⟫_ℝ ≤
          (s (k + 2)).lamPrev * ‖F (s (k + 1)).xCurr - F (s k).xCurr‖ *
            ‖(s (k + 2)).xCurr - (s (k + 1)).xCurr‖ := by
        rw [mul_assoc, norm_sub_rev (s (k + 2)).xCurr]
        exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hlam2_pos.le
      linarith only [hmul2, hcs1, hcs2, hcs3]
    have hlin : d (k + 1) ≤
        ‖(s (k + 1)).xCurr - (s (k + 2)).xBarPrev‖ +
          ((s (k + 2)).lamPrev / (s (k + 1)).lamPrev) * ‖(s (k + 1)).xCurr - (s (k + 1)).xBarPrev‖ +
          (s (k + 2)).lamPrev * ‖F (s (k + 1)).xCurr - F (s k).xCurr‖ := by
      dsimp only [d]
      by_cases hzero : ‖(s (k + 2)).xCurr - (s (k + 1)).xCurr‖ = 0
      · rw [hzero]; positivity
      · exact le_of_mul_le_mul_right (by linarith only [hsq_bound])
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))
    have hratio_le : (s (k + 2)).lamPrev / (s (k + 1)).lamPrev ≤ (1 + 1 / phi) / phi := by
      have hth2_def : (s (k + 2)).thetaPrev = phi * (s (k + 2)).lamPrev / (s (k + 1)).lamPrev := by
        rw [hs_succ, alg1Step_def]
      have hth2_ub := htheta_le (k + 2) (by omega)
      rw [hth2_def] at hth2_ub
      have hmul_le : phi * (s (k + 2)).lamPrev ≤ (1 + 1 / phi) * (s (k + 1)).lamPrev :=
        (div_le_iff₀ hlam1_pos).mp hth2_ub
      rw [div_le_div_iff₀ hlam1_pos hphi_pos]
      linarith only [hmul_le]
    have hF_step : (s (k + 2)).lamPrev * ‖F (s (k + 1)).xCurr - F (s k).xCurr‖ ≤ c * d k := by
      have hstep2 := four_mul_sq_adaptiveStepSize_norm_sub_le F hphi_pos hth1_pos.le
        hlam1_pos hlamBar (s (k + 1)).xPrev (s (k + 1)).xCurr
      have hlam2_def : (s (k + 2)).lamPrev =
          adaptiveStepSize F phi (s (k + 1)).thetaPrev (s (k + 1)).lamPrev lamBar
            (s (k + 1)).xPrev (s (k + 1)).xCurr := by
        rw [hs_succ, alg1Step_def]
      have hth2_def : (s (k + 2)).thetaPrev = phi * (s (k + 2)).lamPrev / (s (k + 1)).lamPrev := by
        rw [hs_succ, alg1Step_def]
      have hxP1 : (s (k + 1)).xPrev = (s k).xCurr := by rw [hs_succ, alg1Step_def]
      dsimp only at hstep2
      rw [← hlam2_def, ← hth2_def, hxP1] at hstep2
      have hth1_ub : (s (k + 1)).thetaPrev ≤ 2 * c := by
        have h1 := htheta_le (k + 1) (by omega)
        dsimp only [c]; linarith only [h1]
      have hth2_ub : (s (k + 2)).thetaPrev ≤ 2 * c := by
        have h2 := htheta_le (k + 2) (by omega)
        dsimp only [c]; linarith only [h2]
      have hprod_le : (s (k + 2)).thetaPrev * (s (k + 1)).thetaPrev ≤ (2 * c) ^ 2 := by
        nlinarith only [hth1_pos, hth2_pos, hth1_ub, hth2_ub]
      have hsq2 : (2 * (s (k + 2)).lamPrev * ‖F (s (k + 1)).xCurr - F (s k).xCurr‖) ^ 2 ≤
          (2 * c * d k) ^ 2 := by
        dsimp only [d]
        calc (2 * (s (k + 2)).lamPrev * ‖F (s (k + 1)).xCurr - F (s k).xCurr‖) ^ 2
            = 4 * (s (k + 2)).lamPrev ^ 2 * ‖F (s (k + 1)).xCurr - F (s k).xCurr‖ ^ 2 := by ring
          _ ≤ ((s (k + 2)).thetaPrev * (s (k + 1)).thetaPrev) *
                ‖(s (k + 1)).xCurr - (s k).xCurr‖ ^ 2 := hstep2
          _ ≤ (2 * c) ^ 2 * ‖(s (k + 1)).xCurr - (s k).xCurr‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)
          _ = (2 * c * ‖(s (k + 1)).xCurr - (s k).xCurr‖) ^ 2 := by ring
      have hlin2 : 2 * (s (k + 2)).lamPrev * ‖F (s (k + 1)).xCurr - F (s k).xCurr‖ ≤
          2 * c * d k := by
        have hpos1 : 0 ≤ 2 * (s (k + 2)).lamPrev * ‖F (s (k + 1)).xCurr - F (s k).xCurr‖ := by
          positivity
        have hpos2 : 0 ≤ 2 * c * d k := by dsimp only [d]; positivity
        nlinarith only [hsq2, hpos1, hpos2]
      linarith only [hlin2]
    have hmid_le : ((s (k + 2)).lamPrev / (s (k + 1)).lamPrev) *
        ‖(s (k + 1)).xCurr - (s (k + 1)).xBarPrev‖ ≤
        ((1 + 1 / phi) / phi) * ‖(s (k + 1)).xCurr - (s (k + 1)).xBarPrev‖ :=
      mul_le_mul_of_nonneg_right hratio_le (norm_nonneg _)
    dsimp only [ε]
    linarith only [hlin, hmid_le, hF_step]
  exact ⟨hbar_next_lim, hbar_curr_lim,
    tendsto_zero_of_step_contraction (d := d) (ε := ε) (c := c)
      (fun _ ↦ norm_nonneg _) hd_bdd hc_nonneg hc_lt hε_lim hrec⟩

/-- **Vanishing proximal residual of Algorithm 1**: under the standing hypotheses, the unit-step
proximal residual norm $\|x^k - \mathrm{prox}_g(x^k - F(x^k))\|$ converges to $0$. -/
theorem alg1Orbit_tendsto_proxResidualNorm_zero [FiniteDimensional ℝ V]
    {F : V → V} {g : V → EReal} (hg : TauCeti.InGamma0 g)
    (hF_mono : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    (hF_lip : LocallyLipschitz F) (hsol : ∃ xStar : V, IsMixedVISolution F g xStar)
    {phi lamBar lam0 : ℝ} (hphi1 : 1 < phi) (hphi2 : phi ≤ goldenRatio)
    (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V) :
    Tendsto (fun k : ℕ ↦ proxResidualNorm F g 1
      (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) k).xCurr) atTop (𝓝 0) := by
  let s := alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0)
  have hs_succ (n : ℕ) : s (n + 1) = alg1Step F g phi lamBar (s n) :=
    alg1Orbit_succ F g phi lamBar _ n
  obtain ⟨xStar, hxStar⟩ := hsol
  have hphi_pos : 0 < phi := zero_lt_one.trans hphi1
  obtain ⟨L, hL_pos, hlip⟩ :=
    alg1Orbit_lipschitz_along_iterates hg hF_mono hF_lip ⟨xStar, hxStar⟩ hphi1 hlam0 hlamBar
      x0 x1 xBar0
  obtain ⟨hlam_ge, _, _, _, _⟩ :=
    alg1Orbit_lam_bounds (F := F) (g := g) hphi1 hphi2 hlam0 hlamBar x0 x1 xBar0 hL_pos hlip
  obtain ⟨hbar_lim, _, hdx_lim⟩ :=
    alg1Orbit_asymptotic_regularity hg hF_mono hF_lip ⟨xStar, hxStar⟩ hphi1 hphi2 hlam0 hlamBar
      x0 x1 xBar0
  let lamMin : ℝ := lamLowerBound phi 1 lam0 lamBar L
  have hlamMin_pos : 0 < lamMin := lamLowerBound_pos hphi_pos zero_lt_one hlam0 hlamBar hL_pos
  have htau_res : Tendsto (fun k : ℕ ↦
      proxResidualNorm F g (Real.toNNReal (s (k + 1)).lamPrev) (s k).xCurr) atTop (𝓝 0) := by
    have hsum_lim : Tendsto
        (fun k ↦ ‖(s (k + 1)).xCurr - (s k).xCurr‖ + ‖(s k).xCurr - (s (k + 1)).xBarPrev‖)
        atTop (𝓝 0) := by
      simpa only [add_zero] using hdx_lim.add hbar_lim
    refine squeeze_zero (fun k ↦ proxResidualNorm_nonneg F g _ _) (fun k ↦ ?_) hsum_lim
    have hlam1_pos : 0 < (s (k + 1)).lamPrev :=
      alg1Orbit_lamPrev_pos F g hphi_pos hlam0 hlamBar x0 x1 xBar0 (k + 1)
    have hcoe1 : ((Real.toNNReal (s (k + 1)).lamPrev : ℝ≥0) : ℝ) = (s (k + 1)).lamPrev :=
      Real.coe_toNNReal _ hlam1_pos.le
    have hx1_eq : (s (k + 1)).xCurr = proximalOp g (Real.toNNReal (s (k + 1)).lamPrev)
        ((s (k + 1)).xBarPrev - (s (k + 1)).lamPrev • F (s k).xCurr) := by
      rw [hs_succ, alg1Step_def]
    rw [proxResidualNorm_apply, hcoe1]
    set yk : V := proximalOp g (Real.toNNReal (s (k + 1)).lamPrev)
      ((s k).xCurr - (s (k + 1)).lamPrev • F (s k).xCurr)
    have hnonexp : ‖(s (k + 1)).xCurr - yk‖ ≤ ‖(s k).xCurr - (s (k + 1)).xBarPrev‖ := by
      have h0 := proximalOp_nonexpansive hg (Real.toNNReal_pos.mpr hlam1_pos)
        ((s (k + 1)).xBarPrev - (s (k + 1)).lamPrev • F (s k).xCurr)
        ((s k).xCurr - (s (k + 1)).lamPrev • F (s k).xCurr)
      rw [← hx1_eq, show ((s (k + 1)).xBarPrev - (s (k + 1)).lamPrev • F (s k).xCurr) -
        ((s k).xCurr - (s (k + 1)).lamPrev • F (s k).xCurr) =
        (s (k + 1)).xBarPrev - (s k).xCurr by abel] at h0
      simpa only [norm_sub_rev (s (k + 1)).xBarPrev (s k).xCurr] using h0
    calc ‖(s k).xCurr - yk‖
        = ‖((s k).xCurr - (s (k + 1)).xCurr) + ((s (k + 1)).xCurr - yk)‖ := by abel_nf
      _ ≤ ‖(s k).xCurr - (s (k + 1)).xCurr‖ + ‖(s (k + 1)).xCurr - yk‖ := norm_add_le _ _
      _ ≤ ‖(s (k + 1)).xCurr - (s k).xCurr‖ + ‖(s k).xCurr - (s (k + 1)).xBarPrev‖ := by
          rw [norm_sub_rev (s k).xCurr (s (k + 1)).xCurr]
          linarith only [hnonexp]
  have hunit_bound : ∀ k : ℕ, proxResidualNorm F g 1 (s k).xCurr ≤ max 1 (1 / lamMin) *
      proxResidualNorm F g (Real.toNNReal (s (k + 1)).lamPrev) (s k).xCurr := by
    intro k
    have hlam1_pos : 0 < (s (k + 1)).lamPrev :=
      alg1Orbit_lamPrev_pos F g hphi_pos hlam0 hlamBar x0 x1 xBar0 (k + 1)
    let τ : ℝ≥0 := Real.toNNReal (s (k + 1)).lamPrev
    have hτ_pos : 0 < τ := Real.toNNReal_pos.mpr hlam1_pos
    have hτ_coe : (τ : ℝ) = (s (k + 1)).lamPrev := Real.coe_toNNReal _ hlam1_pos.le
    rcases le_total τ 1 with hτ_le | hτ_ge
    · have hanti := proxResidualNorm_div_anti (F := F) hg hτ_pos hτ_le (s k).xCurr
      simp only [NNReal.coe_one, div_one, hτ_coe] at hanti
      have hdiv : proxResidualNorm F g τ (s k).xCurr / (s (k + 1)).lamPrev ≤
          (1 / lamMin) * proxResidualNorm F g τ (s k).xCurr := by
        rw [div_eq_inv_mul, one_div]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hlamMin_pos (hlam_ge (k + 1)))
          (proxResidualNorm_nonneg F g τ _)
      exact (hanti.trans hdiv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (proxResidualNorm_nonneg F g τ _))
    · have hmono := proxResidualNorm_mono (F := F) hg zero_lt_one hτ_ge (s k).xCurr
      exact hmono.trans (le_mul_of_one_le_left (proxResidualNorm_nonneg F g τ _) (le_max_left _ _))
  exact squeeze_zero (fun k ↦ proxResidualNorm_nonneg F g 1 _) hunit_bound
    (by simpa only [mul_zero] using htau_res.const_mul (max 1 (1 / lamMin)))

/-- **Full convergence of Algorithm 1**: in a finite-dimensional real inner product space, for
$g \in \Gamma_0(V)$, a locally Lipschitz operator $F : V \to V$ monotone on $\mathrm{dom}\, g$
with nonempty mixed VI solution set, $\phi \in (1, \frac{1+\sqrt{5}}{2}]$, $\lambda_0 > 0$, and
$\bar{\lambda} > 0$, the sequence $(x^k)_{k \in \mathbb{N}}$ generated by Algorithm 1 converges
to a solution $x^*$ of the mixed variational inequality. -/
theorem alg1Orbit_converges [FiniteDimensional ℝ V]
    {F : V → V} {g : V → EReal} (hg : TauCeti.InGamma0 g)
    (hF_mono : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    (hF_lip : LocallyLipschitz F) (hsol : ∃ xStar : V, IsMixedVISolution F g xStar)
    {phi lamBar lam0 : ℝ} (hphi1 : 1 < phi) (hphi2 : phi ≤ goldenRatio)
    (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V) :
    let s := alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0)
    ∃ xStar : V, IsMixedVISolution F g xStar ∧ Tendsto (fun k ↦ (s k).xCurr) atTop (𝓝 xStar) := by
  intro s
  have hs_succ (n : ℕ) : s (n + 1) = alg1Step F g phi lamBar (s n) :=
    alg1Orbit_succ F g phi lamBar _ n
  have hbdd := alg1Orbit_isBounded hg hF_mono hsol hphi1 hlam0 hlamBar x0 x1 xBar0
  obtain ⟨xHat, hcl⟩ := exists_isClusterPoint_of_isBounded hbdd
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hcl
  have hres_lim := alg1Orbit_tendsto_proxResidualNorm_zero hg hF_mono hF_lip hsol hphi1 hphi2
    hlam0 hlamBar x0 x1 xBar0
  have hprox_cont : Continuous (fun z : V ↦ proxResidualNorm F g 1 z) := by
    refine Continuous.norm ((@continuous_id V _).sub ?_)
    have hlip_prox : LipschitzWith 1 (proximalOp g 1) :=
      LipschitzWith.of_dist_le_mul fun u v ↦ by
        simpa [dist_eq_norm] using proximalOp_nonexpansive hg zero_lt_one u v
    have hFc : Continuous F := hF_lip.continuous
    exact hlip_prox.continuous.comp ((@continuous_id V _).sub (continuous_const.smul hFc))
  have hres_xHat : proxResidualNorm F g 1 xHat = 0 :=
    tendsto_nhds_unique (hprox_cont.continuousAt.tendsto.comp hφ_lim)
      (hres_lim.comp hφ_mono.tendsto_atTop)
  have hxHat_sol : IsMixedVISolution F g xHat :=
    (proxResidualNorm_eq_zero_iff hg zero_lt_one).mp hres_xHat
  refine ⟨xHat, hxHat_sol, ?_⟩
  obtain ⟨K₀, hK₀⟩ := alg1Orbit_eventually_useMomentum F g phi lamBar lam0 x0 x1 xBar0
  let K₁ : ℕ := max K₀ 1
  have hK₁_ge : 1 ≤ K₁ := le_max_right K₀ 1
  have hm : ∀ k : ℕ, K₁ ≤ k → alg1UseMomentum F g (s k) = true :=
    fun k hk ↦ hK₀ k ((le_max_left K₀ 1).trans hk)
  have hphi_pos : 0 < phi := zero_lt_one.trans hphi1
  have hphi1_pos : 0 < phi - 1 := sub_pos.mpr hphi1
  obtain ⟨L, hL_pos, hlip⟩ :=
    alg1Orbit_lipschitz_along_iterates hg hF_mono hF_lip hsol hphi1 hlam0 hlamBar x0 x1 xBar0
  obtain ⟨_, _, _, _, htheta_le⟩ :=
    alg1Orbit_lam_bounds (F := F) (g := g) hphi1 hphi2 hlam0 hlamBar x0 x1 xBar0 hL_pos hlip
  obtain ⟨hbar_lim, _, hdx_lim⟩ :=
    alg1Orbit_asymptotic_regularity hg hF_mono hF_lip hsol hphi1 hphi2 hlam0 hlamBar x0 x1 xBar0
  let Vseq : ℕ → ℝ := fun n ↦ alg1Lyapunov F g phi lamBar lam0 x0 x1 xBar0 xHat (K₁ + n)
  have hV_anti : Antitone Vseq := antitone_nat_of_succ_le (fun n ↦
    alg1Orbit_lyapunov_antitone_from hg hF_mono hphi1 hlam0 hlamBar hK₁_ge hm hxHat_sol
      (by omega) (by omega))
  have hV_bdd : BddBelow (Set.range Vseq) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact alg1Lyapunov_nonneg F g hphi1 hlam0 hlamBar x0 x1 xBar0 xHat (K₁ + n)⟩
  have hV_lim : Tendsto Vseq atTop (𝓝 (⨅ n, Vseq n)) := tendsto_atTop_ciInf hV_anti hV_bdd
  have hlyap_lim : Tendsto (alg1Lyapunov F g phi lamBar lam0 x0 x1 xBar0 xHat)
      atTop (𝓝 (⨅ n, Vseq n)) := by
    rw [← tendsto_add_atTop_iff_nat K₁]
    have hcomm :
        (fun k ↦ alg1Lyapunov F g phi lamBar lam0 x0 x1 xBar0 xHat (k + K₁)) = Vseq :=
      funext fun k ↦ by dsimp only [Vseq]; rw [Nat.add_comm]
    rw [hcomm]
    exact hV_lim
  have hxBar_sub : Tendsto (fun j ↦ (s (φ j + 1)).xBarPrev - xHat) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j ↦ (s (φ j + 1)).xBarPrev - (s (φ j)).xCurr) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h := hbar_lim.comp hφ_mono.tendsto_atTop
      simp only [Function.comp_def] at h
      simpa only [norm_sub_rev] using h
    have h2 : Tendsto (fun j ↦ (s (φ j)).xCurr - xHat) atTop (𝓝 0) :=
      sub_self xHat ▸ hφ_lim.sub tendsto_const_nhds
    have hsum := h1.add h2
    simp only [sub_add_sub_cancel, add_zero] at hsum
    exact hsum
  have hstep_sub : Tendsto (fun j ↦ ‖(s (φ j)).xCurr - (s (φ j)).xPrev‖ ^ 2) atTop (𝓝 0) := by
    have hzero : Tendsto (fun j ↦ ‖(s (φ j)).xCurr - (s (φ j)).xPrev‖) atTop (𝓝 0) := by
      have htail : Tendsto (fun m ↦ ‖(s (m + 1)).xCurr - (s (m + 1)).xPrev‖) atTop (𝓝 0) := by
        refine hdx_lim.congr fun m ↦ ?_
        have hxP : (s (m + 1)).xPrev = (s m).xCurr := by rw [hs_succ, alg1Step_def]
        rw [hxP]
      have h1 := (tendsto_add_atTop_iff_nat (f := fun n ↦ ‖(s n).xCurr - (s n).xPrev‖) 1).mp htail
      exact h1.comp hφ_mono.tendsto_atTop
    simpa only [sq, mul_zero] using hzero.pow 2
  have hlyap_sub : Tendsto (fun j ↦ alg1Lyapunov F g phi lamBar lam0 x0 x1 xBar0 xHat (φ j))
      atTop (𝓝 0) := by
    have hterm1 : Tendsto
        (fun j ↦ (phi / (phi - 1)) * ‖(s (φ j + 1)).xBarPrev - xHat‖ ^ 2) atTop (𝓝 0) := by
      simpa only [sq, norm_zero, mul_zero] using
        (hxBar_sub.norm.pow 2).const_mul (phi / (phi - 1))
    have hterm2 : Tendsto
        (fun j ↦ ((s (φ j)).thetaPrev / 2) * ‖(s (φ j)).xCurr - (s (φ j)).xPrev‖ ^ 2)
        atTop (𝓝 0) := by
      have hmul_lim : Tendsto
          (fun j ↦ max (1 : ℝ) ((1 + 1 / phi) / 2) * ‖(s (φ j)).xCurr - (s (φ j)).xPrev‖ ^ 2)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using hstep_sub.const_mul (max (1 : ℝ) ((1 + 1 / phi) / 2))
      refine squeeze_zero (fun j ↦ mul_nonneg (half_pos
        (alg1Orbit_thetaPrev_pos F g hphi_pos hlam0 hlamBar x0 x1 xBar0 (φ j))).le (sq_nonneg _))
        (fun j ↦ ?_) hmul_lim
      have hth_ub : (s (φ j)).thetaPrev / 2 ≤ max (1 : ℝ) ((1 + 1 / phi) / 2) := by
        generalize hfj : φ j = n
        cases n with
        | zero =>
          simp only [s, alg1Orbit_zero, alg1Init_def]
          linarith only [le_max_left (1 : ℝ) ((1 + 1 / phi) / 2)]
        | succ m =>
          have hle := htheta_le (m + 1) (by omega)
          dsimp only [s]
          linarith only [hle, le_max_right (1 : ℝ) ((1 + 1 / phi) / 2)]
      exact mul_le_mul_of_nonneg_right hth_ub (sq_nonneg _)
    have hsum := hterm1.add hterm2
    simp only [alg1Lyapunov_apply]
    simpa only [add_zero] using hsum
  have hinf_zero : (⨅ n, Vseq n) = 0 :=
    tendsto_nhds_unique (hlyap_lim.comp hφ_mono.tendsto_atTop) hlyap_sub
  rw [hinf_zero] at hlyap_lim
  have hcoef_pos : 0 < phi / (phi - 1) := div_pos hphi_pos hphi1_pos
  have hxBar_full : Tendsto (fun k ↦ ‖(s (k + 1)).xBarPrev - xHat‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa only [zero_div] using hlyap_lim.div_const (phi / (phi - 1)))
    rw [le_div_iff₀' hcoef_pos, alg1Lyapunov_apply]
    have hth_pos := alg1Orbit_thetaPrev_pos F g hphi_pos hlam0 hlamBar x0 x1 xBar0 k
    have hsq_nn : 0 ≤ ‖(s k).xCurr - (s k).xPrev‖ ^ 2 := sq_nonneg _
    dsimp only [s] at hth_pos hsq_nn ⊢
    nlinarith only [hth_pos, hsq_nn]
  have hxBar_norm : Tendsto (fun k ↦ ‖(s (k + 1)).xBarPrev - xHat‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hxBar_full.sqrt
  have hsum_final : Tendsto
      (fun k ↦ ‖(s k).xCurr - (s (k + 1)).xBarPrev‖ + ‖(s (k + 1)).xBarPrev - xHat‖)
      atTop (𝓝 0) := by
    simpa only [add_zero] using hbar_lim.add hxBar_norm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_final
  calc ‖(s k).xCurr - xHat‖
      = ‖((s k).xCurr - (s (k + 1)).xBarPrev) + ((s (k + 1)).xBarPrev - xHat)‖ := by abel_nf
    _ ≤ ‖(s k).xCurr - (s (k + 1)).xBarPrev‖ + ‖(s (k + 1)).xBarPrev - xHat‖ := norm_add_le _ _

/-- Corollary of `alg1Orbit_converges` for globally Lipschitz operators `LipschitzWith L F`. -/
theorem alg1Orbit_converges_of_lipschitzWith [FiniteDimensional ℝ V]
    {F : V → V} {g : V → EReal} {L : ℝ≥0} (hg : TauCeti.InGamma0 g)
    (hF_mono : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    (hF_lip : LipschitzWith L F) (hsol : ∃ xStar : V, IsMixedVISolution F g xStar)
    {phi lamBar lam0 : ℝ} (hphi1 : 1 < phi) (hphi2 : phi ≤ goldenRatio)
    (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V) :
    let s := alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0)
    ∃ xStar : V, IsMixedVISolution F g xStar ∧ Tendsto (fun k ↦ (s k).xCurr) atTop (𝓝 xStar) :=
  alg1Orbit_converges hg hF_mono hF_lip.locallyLipschitz hsol hphi1 hphi2 hlam0 hlamBar x0 x1 xBar0

end Algorithm1Convergence

end Papers.arxiv_2604_03658

end
