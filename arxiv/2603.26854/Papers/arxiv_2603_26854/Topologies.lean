module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. J. Font, S. Macario, M. Sanchis, "A
   general framework for level continuous fuzzy-valued functions", arXiv:2603.26854 (v1),
   https://arxiv.org/abs/2603.26854, DOI: https://doi.org/10.22111/ijfs.2026.52126.9197.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26854.FuzzyNumber
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.BoundedVariation.Helly.DiniPolya

/-!
# Topologies on the Space of Fuzzy Numbers: Supremum Metric and Level Convergence

This module formalizes the two standard topologies on the space $\mathbb{E}^1$ of one-dimensional
fuzzy numbers:

1. The supremum metric $d_\infty$ (Goetschel–Voxman), its characterization via the Hausdorff metric
   on $\lambda$-level sets
   $d_\infty(u, v) = \sup_{\lambda \in [0, 1]} d_H([u]^\lambda, [v]^\lambda)$, and completeness of
   $(\mathbb{E}^1, d_\infty)$ under standard Lean axioms.
2. The level-convergence topology $\tau_\ell$ (`FuzzyNumberLevel`, $\mathbb{E}^1_\ell$), its
   characterization via pointwise convergence of endpoints and levelwise Hausdorff convergence, and
   the Fang–Huang basic open neighborhoods $V(u, \{\lambda_1, \ldots, \lambda_n\}, \varepsilon)$.
3. The strict comparison $\tau_\ell \le \tau_{d_\infty}$, yielding
   $C(K, \mathbb{E}^1_\infty) \subseteq C(K, \mathbb{E}^1_\ell)$, and the coincidence of both
   topologies at every continuous fuzzy number $u \in \mathbb{E}^1_c$ via Dini–Pólya uniform
   convergence, yielding $C(K, \mathbb{E}^1_{c,\infty}) = C(K, \mathbb{E}^1_{c,\ell})$.

## Main declarations

- `Papers.arxiv_2603_26854.FuzzyNumber.distSup`, `FuzzyNumber.instMetricSpace`: the supremum
  metric $d_\infty$ on $\mathbb{E}^1$.
- `Papers.arxiv_2603_26854.hausdorffDist_Icc_Icc`,
  `FuzzyNumber.dist_eq_iSup_hausdorffDist`: exact Hausdorff distance formula for compact intervals
  and the levelwise Hausdorff supremum formula for $d_\infty$.
- `Papers.arxiv_2603_26854.FuzzyNumber.instCompleteSpace`: completeness of
  $(\mathbb{E}^1, d_\infty)$.
- `Papers.arxiv_2603_26854.FuzzyNumber.levelTopology`, `FuzzyNumberLevel`,
  `toFuzzyNumberLevel`, `ofFuzzyNumberLevel`, `tendsto_fuzzyNumberLevel_iff`,
  `tendsto_fuzzyNumberLevel_iff_hausdorffDist`, `FuzzyNumber.levelOpenBall`,
  `FuzzyNumber.isOpen_levelOpenBall`: the level-convergence topology $\tau_\ell$ and Fang–Huang
  basic open sets.
- `Papers.arxiv_2603_26854.continuous_toFuzzyNumberLevel`,
  `continuous_comp_toFuzzyNumberLevel`, `tendsto_of_isContinuousFuzzyNumber`,
  `continuousAt_iff_continuousAt_level_of_isContinuousFuzzyNumber`: comparison of $\tau_\ell$ and
  $\tau_{d_\infty}$ and their coincidence at continuous fuzzy numbers $\mathbb{E}^1_c$.

## Source correspondence

All references are to `IJFS_postprint.tex` (`arXiv:2603.26854v1`):

- Section 2 (`\label{GW2}`, lines 217–234): `FuzzyNumber.distSup`, `FuzzyNumber.instMetricSpace`,
  `FuzzyNumber.dist_eq_iSup_hausdorffDist`, `FuzzyNumber.instCompleteSpace`.
- Section 2 (lines 256–273): `FuzzyNumber.levelTopology`, `FuzzyNumberLevel`,
  `tendsto_fuzzyNumberLevel_iff`, `tendsto_fuzzyNumberLevel_iff_hausdorffDist`,
  `FuzzyNumber.levelOpenBall`, `FuzzyNumber.isOpen_levelOpenBall`.
- Section 3 (line 281, line 450) and Section 5 (line 791): `continuous_toFuzzyNumberLevel`,
  `continuous_comp_toFuzzyNumberLevel`, `tendsto_of_isContinuousFuzzyNumber`,
  `continuousAt_iff_continuousAt_level_of_isContinuousFuzzyNumber`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_26854

open scoped unitInterval Topology

/-! ### Supremum Metric $d_\infty$ on $\mathbb{E}^1$ -/

namespace FuzzyNumber

/-- The supremum distance `d_∞(u, v) = sup_{λ ∈ [0, 1]} max {|u^-(λ) - v^-(λ)|,
|u^+(λ) - v^+(λ)|}` between two fuzzy numbers `u, v ∈ 𝔼¹` (Definition 2.2). -/
@[expose]
noncomputable def distSup (u v : FuzzyNumber) : ℝ :=
  ⨆ lam : I, max |u.lower lam - v.lower lam| |u.upper lam - v.upper lam|

/-- Definitional unfolding of `FuzzyNumber.distSup`. -/
theorem distSup_def (u v : FuzzyNumber) :
    u.distSup v = ⨆ lam : I, max |u.lower lam - v.lower lam| |u.upper lam - v.upper lam| :=
  rfl

/-- The family of levelwise endpoint discrepancies `λ ↦ max |u^-(λ) - v^-(λ)| |u^+(λ) - v^+(λ)|`
is bounded above on `[0, 1]`. -/
theorem distSup_bddAbove (u v : FuzzyNumber) :
    BddAbove (Set.range fun lam : I ↦
      max |u.lower lam - v.lower lam| |u.upper lam - v.upper lam|) := by
  have habs_Icc : ∀ {x lo hi : ℝ}, x ∈ Set.Icc lo hi → |x| ≤ |lo| + |hi| := by
    intro x lo hi hx
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [hx.1, neg_abs_le lo, abs_nonneg hi]
    · linarith [hx.2, le_abs_self hi, abs_nonneg lo]
  refine ⟨(|u.lower 0| + |u.upper 0|) + (|v.lower 0| + |v.upper 0|), ?_⟩
  rintro _ ⟨lam, rfl⟩
  have hbound_u_lo := habs_Icc (u.lower_mem_Icc_zero lam)
  have hbound_u_hi := habs_Icc (u.upper_mem_Icc_zero lam)
  have hbound_v_lo := habs_Icc (v.lower_mem_Icc_zero lam)
  have hbound_v_hi := habs_Icc (v.upper_mem_Icc_zero lam)
  refine max_le ?_ ?_
  · calc |u.lower lam - v.lower lam|
        ≤ |u.lower lam| + |v.lower lam| := abs_sub _ _
      _ ≤ (|u.lower 0| + |u.upper 0|) + (|v.lower 0| + |v.upper 0|) :=
          add_le_add hbound_u_lo hbound_v_lo
  · calc |u.upper lam - v.upper lam|
        ≤ |u.upper lam| + |v.upper lam| := abs_sub _ _
      _ ≤ (|u.lower 0| + |u.upper 0|) + (|v.lower 0| + |v.upper 0|) :=
          add_le_add hbound_u_hi hbound_v_hi

/-- Pointwise bound on `max |u^-(λ) - v^-(λ)| |u^+(λ) - v^+(λ)|` by `u.distSup v`. -/
theorem max_abs_le_distSup (u v : FuzzyNumber) (lam : I) :
    max |u.lower lam - v.lower lam| |u.upper lam - v.upper lam| ≤ u.distSup v :=
  le_ciSup (distSup_bddAbove u v) lam

/-- Pointwise bound `|u^-(λ) - v^-(λ)| ≤ u.distSup v`. -/
theorem abs_lower_sub_le_distSup (u v : FuzzyNumber) (lam : I) :
    |u.lower lam - v.lower lam| ≤ u.distSup v :=
  le_trans (le_max_left _ _) (max_abs_le_distSup u v lam)

/-- Pointwise bound `|u^+(λ) - v^+(λ)| ≤ u.distSup v`. -/
theorem abs_upper_sub_le_distSup (u v : FuzzyNumber) (lam : I) :
    |u.upper lam - v.upper lam| ≤ u.distSup v :=
  le_trans (le_max_right _ _) (max_abs_le_distSup u v lam)

/-- Upper bound for `u.distSup v` from a uniform bound over all `λ ∈ [0, 1]`. -/
theorem distSup_le_of_forall {u v : FuzzyNumber} {c : ℝ}
    (h : ∀ lam : I, max |u.lower lam - v.lower lam| |u.upper lam - v.upper lam| ≤ c) :
    u.distSup v ≤ c :=
  ciSup_le h

/-- Nonnegativity of `distSup`. -/
theorem distSup_nonneg (u v : FuzzyNumber) : 0 ≤ u.distSup v :=
  le_trans (le_max_of_le_left (abs_nonneg _)) (max_abs_le_distSup u v 0)

/-- Self-distance under `distSup` is zero. -/
@[simp]
theorem distSup_self (u : FuzzyNumber) : u.distSup u = 0 :=
  le_antisymm (distSup_le_of_forall fun lam ↦ by simp) (distSup_nonneg u u)

/-- Symmetry of `distSup`. -/
theorem distSup_comm (u v : FuzzyNumber) : u.distSup v = v.distSup u := by
  simp only [distSup_def, abs_sub_comm]

/-- Triangle inequality for `distSup`. -/
theorem distSup_triangle (u v w : FuzzyNumber) :
    u.distSup w ≤ u.distSup v + v.distSup w := by
  refine distSup_le_of_forall fun lam ↦ max_le ?_ ?_
  · calc |u.lower lam - w.lower lam|
        ≤ |u.lower lam - v.lower lam| + |v.lower lam - w.lower lam| := abs_sub_le _ _ _
      _ ≤ u.distSup v + v.distSup w :=
          add_le_add (abs_lower_sub_le_distSup u v lam) (abs_lower_sub_le_distSup v w lam)
  · calc |u.upper lam - w.upper lam|
        ≤ |u.upper lam - v.upper lam| + |v.upper lam - w.upper lam| := abs_sub_le _ _ _
      _ ≤ u.distSup v + v.distSup w :=
          add_le_add (abs_upper_sub_le_distSup u v lam) (abs_upper_sub_le_distSup v w lam)

/-- Separation property for `distSup`: `u.distSup v = 0` implies `u = v`. -/
theorem eq_of_distSup_eq_zero {u v : FuzzyNumber} (h : u.distSup v = 0) : u = v := by
  apply ext_lower_upper
  · ext lam
    have hle := abs_lower_sub_le_distSup u v lam
    rw [h] at hle
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  · ext lam
    have hle := abs_upper_sub_le_distSup u v lam
    rw [h] at hle
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- Metric space structure `(𝔼¹, d_∞)` on fuzzy numbers induced by the supremum metric. -/
noncomputable instance instMetricSpace : MetricSpace FuzzyNumber where
  dist := distSup
  dist_self := distSup_self
  dist_comm := distSup_comm
  dist_triangle := distSup_triangle
  eq_of_dist_eq_zero := eq_of_distSup_eq_zero

/-- Rewriting `dist u v` on `FuzzyNumber` to `u.distSup v`. -/
@[simp]
theorem dist_eq_distSup (u v : FuzzyNumber) : dist u v = u.distSup v := rfl

/-- Pointwise bound `|u^-(λ) - v^-(λ)| ≤ dist u v`. -/
theorem abs_lower_sub_le_dist (u v : FuzzyNumber) (lam : I) :
    |u.lower lam - v.lower lam| ≤ dist u v :=
  abs_lower_sub_le_distSup u v lam

/-- Pointwise bound `|u^+(λ) - v^+(λ)| ≤ dist u v`. -/
theorem abs_upper_sub_le_dist (u v : FuzzyNumber) (lam : I) :
    |u.upper lam - v.upper lam| ≤ dist u v :=
  abs_upper_sub_le_distSup u v lam

/-- Upper bound for `dist u v` from a uniform bound over all `λ ∈ [0, 1]`. -/
theorem dist_le_of_forall {u v : FuzzyNumber} {c : ℝ}
    (h : ∀ lam : I, max |u.lower lam - v.lower lam| |u.upper lam - v.upper lam| ≤ c) :
    dist u v ≤ c :=
  distSup_le_of_forall h

end FuzzyNumber

/-! ### Hausdorff Distance Formula for Compact Intervals and $d_\infty$ -/

/-- Exact formula for the Hausdorff distance between two nonempty compact real intervals:
`d_H([a, b], [c, d]) = max {|a - c|, |b - d|}` whenever `a ≤ b` and `c ≤ d`. -/
theorem hausdorffDist_Icc_Icc {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    Metric.hausdorffDist (Set.Icc a b) (Set.Icc c d) = max |a - c| |b - d| := by
  let r : ℝ := max |a - c| |b - d|
  have hr_nonneg : 0 ≤ r := le_max_of_le_left (abs_nonneg _)
  have hle : Metric.hausdorffDist (Set.Icc a b) (Set.Icc c d) ≤ r := by
    refine Metric.hausdorffDist_le_of_mem_dist hr_nonneg ?_ ?_
    · intro x hx
      refine ⟨max c (min x d), ⟨le_max_left _ _, max_le hcd (min_le_right _ _)⟩, ?_⟩
      rw [Real.dist_eq]
      rcases lt_or_ge x c with hxc | hcx
      · have hmin : min x d = x := min_eq_left (le_trans (le_of_lt hxc) hcd)
        have hmax : max c (min x d) = c := by rw [hmin]; exact max_eq_left (le_of_lt hxc)
        rw [hmax, abs_of_neg (sub_neg.mpr hxc)]
        have hac : -(x - c) ≤ |a - c| := by
          have : c - a ≤ |a - c| := by rw [abs_sub_comm]; exact le_abs_self _
          linarith [hx.1]
        exact le_trans hac (le_max_left _ _)
      · rcases lt_or_ge d x with hdx | hxd
        · have hmin : min x d = d := min_eq_right (le_of_lt hdx)
          have hmax : max c (min x d) = d := by rw [hmin]; exact max_eq_right hcd
          rw [hmax, abs_of_pos (sub_pos.mpr hdx)]
          have hbd : x - d ≤ |b - d| := le_trans (sub_le_sub_right hx.2 d) (le_abs_self _)
          exact le_trans hbd (le_max_right _ _)
        · have hmin : min x d = x := min_eq_left hxd
          have hmax : max c (min x d) = x := by rw [hmin]; exact max_eq_right hcx
          rw [hmax, sub_self, abs_zero]
          exact hr_nonneg
    · intro x hx
      refine ⟨max a (min x b), ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩, ?_⟩
      rw [Real.dist_eq]
      rcases lt_or_ge x a with hxa | hax
      · have hmin : min x b = x := min_eq_left (le_trans (le_of_lt hxa) hab)
        have hmax : max a (min x b) = a := by rw [hmin]; exact max_eq_left (le_of_lt hxa)
        rw [hmax, abs_of_neg (sub_neg.mpr hxa)]
        have hac : -(x - a) ≤ |a - c| := by
          have : a - c ≤ |a - c| := le_abs_self _
          linarith [hx.1]
        exact le_trans hac (le_max_left _ _)
      · rcases lt_or_ge b x with hbx | hxb
        · have hmin : min x b = b := min_eq_right (le_of_lt hbx)
          have hmax : max a (min x b) = b := by rw [hmin]; exact max_eq_right hab
          rw [hmax, abs_of_pos (sub_pos.mpr hbx)]
          have hbd : x - b ≤ |b - d| := by
            have : d - b ≤ |b - d| := by rw [abs_sub_comm]; exact le_abs_self _
            linarith [hx.2]
          exact le_trans hbd (le_max_right _ _)
        · have hmin : min x b = x := min_eq_left hxb
          have hmax : max a (min x b) = x := by rw [hmin]; exact max_eq_right hax
          rw [hmax, sub_self, abs_zero]
          exact hr_nonneg
  have hfin : Metric.hausdorffEDist (Set.Icc a b) (Set.Icc c d) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (Set.nonempty_Icc.mpr hab) (Set.nonempty_Icc.mpr hcd)
      isCompact_Icc.isBounded isCompact_Icc.isBounded
  have hfin_comm : Metric.hausdorffEDist (Set.Icc c d) (Set.Icc a b) ≠ ⊤ := by
    rwa [Metric.hausdorffEDist_comm]
  have hge : r ≤ Metric.hausdorffDist (Set.Icc a b) (Set.Icc c d) := by
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩)
    · have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
      have hinf1 : c - a ≤ Metric.infDist a (Set.Icc c d) := by
        refine (Metric.le_infDist (Set.nonempty_Icc.mpr hcd)).2 fun y hy ↦ ?_
        rw [Real.dist_eq]
        linarith [hy.1, neg_le_abs (a - y)]
      linarith [Metric.infDist_le_hausdorffDist_of_mem ha_mem hfin]
    · have hc_mem : c ∈ Set.Icc c d := ⟨le_rfl, hcd⟩
      have hinf2 : a - c ≤ Metric.infDist c (Set.Icc a b) := by
        refine (Metric.le_infDist (Set.nonempty_Icc.mpr hab)).2 fun y hy ↦ ?_
        rw [Real.dist_eq]
        linarith [hy.1, neg_le_abs (c - y)]
      have hcomm : Metric.hausdorffDist (Set.Icc c d) (Set.Icc a b) =
          Metric.hausdorffDist (Set.Icc a b) (Set.Icc c d) := Metric.hausdorffDist_comm
      linarith [Metric.infDist_le_hausdorffDist_of_mem hc_mem hfin_comm]
    · have hd_mem : d ∈ Set.Icc c d := ⟨hcd, le_rfl⟩
      have hinf3 : d - b ≤ Metric.infDist d (Set.Icc a b) := by
        refine (Metric.le_infDist (Set.nonempty_Icc.mpr hab)).2 fun y hy ↦ ?_
        rw [Real.dist_eq]
        linarith [hy.2, le_abs_self (d - y)]
      have hcomm : Metric.hausdorffDist (Set.Icc c d) (Set.Icc a b) =
          Metric.hausdorffDist (Set.Icc a b) (Set.Icc c d) := Metric.hausdorffDist_comm
      linarith [Metric.infDist_le_hausdorffDist_of_mem hd_mem hfin_comm]
    · have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
      have hinf4 : b - d ≤ Metric.infDist b (Set.Icc c d) := by
        refine (Metric.le_infDist (Set.nonempty_Icc.mpr hcd)).2 fun y hy ↦ ?_
        rw [Real.dist_eq]
        linarith [hy.2, le_abs_self (b - y)]
      linarith [Metric.infDist_le_hausdorffDist_of_mem hb_mem hfin]
  exact le_antisymm hle hge

namespace FuzzyNumber

/-- Characterization of the supremum metric via levelwise Hausdorff distance:
`d_∞(u, v) = sup_{λ ∈ [0, 1]} d_H([u]^λ, [v]^λ)` (Section 2, line 230). -/
theorem dist_eq_iSup_hausdorffDist (u v : FuzzyNumber) :
    dist u v = ⨆ lam : I, Metric.hausdorffDist (u.levelSet lam) (v.levelSet lam) := by
  rw [dist_eq_distSup, distSup_def]
  congr 1
  ext lam
  rw [u.levelSet_eq_Icc lam, v.levelSet_eq_Icc lam,
    hausdorffDist_Icc_Icc (u.lower_le_upper lam) (v.lower_le_upper lam)]

/-! ### Completeness of $(\mathbb{E}^1, d_\infty)$ -/

private lemma tendstoUniformly_continuousWithinAt {α : Type*} [PseudoMetricSpace α]
    {F : ℕ → α → ℝ} {f : α → ℝ} {s : Set α} {x₀ : α}
    (hunif : TendstoUniformly F f Filter.atTop)
    (hcont : ∀ n : ℕ, ContinuousWithinAt (F n) s x₀) :
    ContinuousWithinAt f s x₀ := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformly_iff.mp hunif (ε / 3) (by positivity))
  obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousWithinAt_iff.mp (hcont N) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
  have h1 : |f x - F N x| < ε / 3 := by
    simpa only [Real.dist_eq] using hN N le_rfl x
  have h2 : |F N x - F N x₀| < ε / 3 := by
    simpa only [Real.dist_eq] using hδ_cont hx hdist
  have h3 : |f x₀ - F N x₀| < ε / 3 := by
    simpa only [Real.dist_eq] using hN N le_rfl x₀
  rw [Real.dist_eq]
  calc |f x - f x₀|
      = |(f x - F N x) + (F N x - F N x₀) - (f x₀ - F N x₀)| := by ring_nf
    _ ≤ |(f x - F N x) + (F N x - F N x₀)| + |f x₀ - F N x₀| := abs_sub _ _
    _ ≤ |f x - F N x| + |F N x - F N x₀| + |f x₀ - F N x₀| := by
        linarith [abs_add_le (f x - F N x) (F N x - F N x₀)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma tendstoUniformly_continuousAt {α : Type*} [PseudoMetricSpace α]
    {F : ℕ → α → ℝ} {f : α → ℝ} {x₀ : α}
    (hunif : TendstoUniformly F f Filter.atTop)
    (hcont : ∀ n : ℕ, ContinuousAt (F n) x₀) :
    ContinuousAt f x₀ := by
  rw [← continuousWithinAt_univ]
  exact tendstoUniformly_continuousWithinAt hunif fun n ↦ (hcont n).continuousWithinAt

/-- Completeness of `(𝔼¹, d_∞)` (Section 2, lines 233–234): every Cauchy sequence in `𝔼¹`
converges uniformly in both endpoint functions to a Goetschel–Voxman pair, hence converges in
`d_∞`. -/
noncomputable instance instCompleteSpace : CompleteSpace FuzzyNumber := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy_lo : ∀ lam : I, CauchySeq (fun n ↦ (u n).lower lam) := by
    intro lam
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦
      lt_of_le_of_lt (abs_lower_sub_le_dist (u m) (u n) lam) (hN m hm n hn)⟩
  have hcauchy_hi : ∀ lam : I, CauchySeq (fun n ↦ (u n).upper lam) := by
    intro lam
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦
      lt_of_le_of_lt (abs_upper_sub_le_dist (u m) (u n) lam) (hN m hm n hn)⟩
  let α : I → ℝ := fun lam ↦ Filter.limUnder Filter.atTop (fun n ↦ (u n).lower lam)
  let β : I → ℝ := fun lam ↦ Filter.limUnder Filter.atTop (fun n ↦ (u n).upper lam)
  have hα_lim : ∀ lam : I, Filter.Tendsto (fun n ↦ (u n).lower lam) Filter.atTop (𝓝 (α lam)) :=
    fun lam ↦ (hcauchy_lo lam).tendsto_limUnder
  have hβ_lim : ∀ lam : I, Filter.Tendsto (fun n ↦ (u n).upper lam) Filter.atTop (𝓝 (β lam)) :=
    fun lam ↦ (hcauchy_hi lam).tendsto_limUnder
  have hα_unif : TendstoUniformly (fun n ↦ (u n).lower) α Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn lam ↦ ?_⟩
    have hle_m : ∀ᶠ m in Filter.atTop,
        |(u m).lower lam - (u n).lower lam| ≤ ε / 2 := by
      rw [Filter.eventually_atTop]
      exact ⟨N, fun m hm ↦
        le_of_lt (lt_of_le_of_lt (abs_lower_sub_le_dist (u m) (u n) lam) (hN m hm n hn))⟩
    have htend : Filter.Tendsto (fun m ↦ |(u m).lower lam - (u n).lower lam|)
        Filter.atTop (𝓝 |α lam - (u n).lower lam|) :=
      continuous_abs.continuousAt.tendsto.comp
        ((hα_lim lam).sub (tendsto_const_nhds (x := (u n).lower lam)))
    have hlim_le := le_of_tendsto htend hle_m
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hlim_le (half_lt_self hε)
  have hβ_unif : TendstoUniformly (fun n ↦ (u n).upper) β Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn lam ↦ ?_⟩
    have hle_m : ∀ᶠ m in Filter.atTop,
        |(u m).upper lam - (u n).upper lam| ≤ ε / 2 := by
      rw [Filter.eventually_atTop]
      exact ⟨N, fun m hm ↦
        le_of_lt (lt_of_le_of_lt (abs_upper_sub_le_dist (u m) (u n) lam) (hN m hm n hn))⟩
    have htend : Filter.Tendsto (fun m ↦ |(u m).upper lam - (u n).upper lam|)
        Filter.atTop (𝓝 |β lam - (u n).upper lam|) :=
      continuous_abs.continuousAt.tendsto.comp
        ((hβ_lim lam).sub (tendsto_const_nhds (x := (u n).upper lam)))
    have hlim_le := le_of_tendsto htend hle_m
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hlim_le (half_lt_self hε)
  have hgv : IsGoetschelVoxmanPair α β :=
    { monotone_lower := fun lam₁ lam₂ hle ↦
        le_of_tendsto_of_tendsto (hα_lim lam₁) (hα_lim lam₂)
          (Filter.Eventually.of_forall fun n ↦ (u n).monotone_lower hle)
      antitone_upper := fun lam₁ lam₂ hle ↦
        le_of_tendsto_of_tendsto (hβ_lim lam₂) (hβ_lim lam₁)
          (Filter.Eventually.of_forall fun n ↦ (u n).antitone_upper hle)
      leftCont_lower := fun {lam} hlam ↦
        tendstoUniformly_continuousWithinAt hα_unif fun n ↦ (u n).continuousWithinAt_lower_Iic hlam
      leftCont_upper := fun {lam} hlam ↦
        tendstoUniformly_continuousWithinAt hβ_unif fun n ↦ (u n).continuousWithinAt_upper_Iic hlam
      rightCont_lower_zero :=
        tendstoUniformly_continuousAt hα_unif fun n ↦ (u n).continuousAt_lower_zero
      rightCont_upper_zero :=
        tendstoUniformly_continuousAt hβ_unif fun n ↦ (u n).continuousAt_upper_zero
      lower_one_le_upper_one :=
        le_of_tendsto_of_tendsto (hα_lim 1) (hβ_lim 1)
          (Filter.Eventually.of_forall fun n ↦ (u n).lower_le_upper 1) }
  refine ⟨ofGoetschelVoxmanPair hgv, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := Metric.tendstoUniformly_iff.mp hα_unif (ε / 2) (half_pos hε)
  have h2 := Metric.tendstoUniformly_iff.mp hβ_unif (ε / 2) (half_pos hε)
  filter_upwards [h1, h2] with n hn1 hn2
  have hdist_le : dist (u n) (ofGoetschelVoxmanPair hgv) ≤ ε / 2 := by
    refine dist_le_of_forall fun lam ↦ max_le ?_ ?_
    · rw [ofGoetschelVoxmanPair_lower]
      have hlam := hn1 lam
      rw [Real.dist_eq, abs_sub_comm] at hlam
      exact le_of_lt hlam
    · rw [ofGoetschelVoxmanPair_upper]
      have hlam := hn2 lam
      rw [Real.dist_eq, abs_sub_comm] at hlam
      exact le_of_lt hlam
  exact lt_of_le_of_lt hdist_le (half_lt_self hε)

end FuzzyNumber

/-! ### Level-Convergence Topology $\tau_\ell$ and $\mathbb{E}^1_\ell$ -/

namespace FuzzyNumber

/-- The level-convergence topology `τ_ℓ` on `𝔼¹`, defined as the initial topology induced by the
endpoint map `u ↦ (u^-, u^+) : 𝔼¹ → (I → ℝ) × (I → ℝ)` with the product topology (Definition 2.3
and lines 262–272). -/
@[expose, instance_reducible]
noncomputable def levelTopology : TopologicalSpace FuzzyNumber :=
  TopologicalSpace.induced (fun u : FuzzyNumber ↦ (u.lower, u.upper)) inferInstance

/-- Definitional unfolding of `FuzzyNumber.levelTopology`. -/
theorem levelTopology_def :
    levelTopology =
      TopologicalSpace.induced (fun u : FuzzyNumber ↦ (u.lower, u.upper)) inferInstance :=
  rfl

end FuzzyNumber

/-- The space `𝔼¹_ℓ` of fuzzy numbers endowed with the level-convergence topology `τ_ℓ`
(Section 2, line 272). -/
@[expose]
def FuzzyNumberLevel := FuzzyNumber

/-- Canonical map `𝔼¹ → 𝔼¹_ℓ` viewing a fuzzy number in the level-convergence topology. -/
@[expose]
def toFuzzyNumberLevel (u : FuzzyNumber) : FuzzyNumberLevel := u

/-- Canonical map `𝔼¹_ℓ → 𝔼¹` forgetting the level-convergence topology. -/
@[expose]
def ofFuzzyNumberLevel (u : FuzzyNumberLevel) : FuzzyNumber := u

/-- Round-trip identity `toFuzzyNumberLevel (ofFuzzyNumberLevel u) = u`. -/
@[simp]
theorem toFuzzyNumberLevel_ofFuzzyNumberLevel (u : FuzzyNumberLevel) :
    toFuzzyNumberLevel (ofFuzzyNumberLevel u) = u := rfl

/-- Round-trip identity `ofFuzzyNumberLevel (toFuzzyNumberLevel u) = u`. -/
@[simp]
theorem ofFuzzyNumberLevel_toFuzzyNumberLevel (u : FuzzyNumber) :
    ofFuzzyNumberLevel (toFuzzyNumberLevel u) = u := rfl

/-- Injectivity of `toFuzzyNumberLevel`. -/
theorem toFuzzyNumberLevel_injective : Function.Injective toFuzzyNumberLevel :=
  fun _ _ h ↦ h

/-- Injectivity of `ofFuzzyNumberLevel`. -/
theorem ofFuzzyNumberLevel_injective : Function.Injective ofFuzzyNumberLevel :=
  fun _ _ h ↦ h

/-- Equality characterization for `toFuzzyNumberLevel`. -/
@[simp]
theorem toFuzzyNumberLevel_inj {u v : FuzzyNumber} :
    toFuzzyNumberLevel u = toFuzzyNumberLevel v ↔ u = v :=
  Iff.rfl

/-- Equality characterization for `ofFuzzyNumberLevel`. -/
@[simp]
theorem ofFuzzyNumberLevel_inj {u v : FuzzyNumberLevel} :
    ofFuzzyNumberLevel u = ofFuzzyNumberLevel v ↔ u = v :=
  Iff.rfl

/-- Topological space instance on `FuzzyNumberLevel` given by the level-convergence topology
`τ_ℓ`. -/
noncomputable instance instTopologicalSpaceFuzzyNumberLevel : TopologicalSpace FuzzyNumberLevel :=
  FuzzyNumber.levelTopology

/-- Characterization of convergence in `𝔼¹_ℓ` (Section 2, lines 262–263): a filter/net converges in
`FuzzyNumberLevel` if and only if both endpoint functions `u^-(λ)` and `u^+(λ)` converge
pointwise for every `λ ∈ [0, 1]`. -/
theorem tendsto_fuzzyNumberLevel_iff {ι : Type*} {l : Filter ι}
    {f : ι → FuzzyNumberLevel} {u : FuzzyNumberLevel} :
    Filter.Tendsto f l (𝓝 u) ↔
      ∀ lam : I,
        Filter.Tendsto (fun i ↦ (ofFuzzyNumberLevel (f i)).lower lam) l
          (𝓝 ((ofFuzzyNumberLevel u).lower lam)) ∧
        Filter.Tendsto (fun i ↦ (ofFuzzyNumberLevel (f i)).upper lam) l
          (𝓝 ((ofFuzzyNumberLevel u).upper lam)) := by
  have hnhds : (𝓝 u : Filter FuzzyNumberLevel) =
      @nhds FuzzyNumberLevel
        (TopologicalSpace.induced
          (fun w : FuzzyNumberLevel ↦ ((ofFuzzyNumberLevel w).lower, (ofFuzzyNumberLevel w).upper))
          inferInstance) u := rfl
  rw [hnhds, nhds_induced, Filter.tendsto_comap_iff, Prod.tendsto_iff, tendsto_pi_nhds,
    tendsto_pi_nhds, ← forall_and]
  rfl

/-- Characterization of convergence in `𝔼¹_ℓ` via levelwise Hausdorff distance (Definition 2.3):
a filter/net converges in `FuzzyNumberLevel` if and only if
`d_H([f(i)]^λ, [u]^λ) → 0` for every `λ ∈ [0, 1]`. -/
theorem tendsto_fuzzyNumberLevel_iff_hausdorffDist {ι : Type*} {l : Filter ι}
    {f : ι → FuzzyNumberLevel} {u : FuzzyNumberLevel} :
    Filter.Tendsto f l (𝓝 u) ↔
      ∀ lam : I,
        Filter.Tendsto
          (fun i ↦ Metric.hausdorffDist
            ((ofFuzzyNumberLevel (f i)).levelSet lam)
            ((ofFuzzyNumberLevel u).levelSet lam))
          l (𝓝 0) := by
  rw [tendsto_fuzzyNumberLevel_iff]
  refine forall_congr' fun lam ↦ ?_
  have hhd : ∀ i : ι,
      Metric.hausdorffDist
        ((ofFuzzyNumberLevel (f i)).levelSet lam)
        ((ofFuzzyNumberLevel u).levelSet lam) =
      max |(ofFuzzyNumberLevel (f i)).lower lam - (ofFuzzyNumberLevel u).lower lam|
        |(ofFuzzyNumberLevel (f i)).upper lam - (ofFuzzyNumberLevel u).upper lam| := by
    intro i
    rw [(ofFuzzyNumberLevel (f i)).levelSet_eq_Icc lam,
      (ofFuzzyNumberLevel u).levelSet_eq_Icc lam,
      hausdorffDist_Icc_Icc ((ofFuzzyNumberLevel (f i)).lower_le_upper lam)
        ((ofFuzzyNumberLevel u).lower_le_upper lam)]
  have habs_max : ∀ i : ι,
      abs (max |(ofFuzzyNumberLevel (f i)).lower lam - (ofFuzzyNumberLevel u).lower lam|
        |(ofFuzzyNumberLevel (f i)).upper lam - (ofFuzzyNumberLevel u).upper lam|) =
      max |(ofFuzzyNumberLevel (f i)).lower lam - (ofFuzzyNumberLevel u).lower lam|
        |(ofFuzzyNumberLevel (f i)).upper lam - (ofFuzzyNumberLevel u).upper lam| :=
    fun i ↦ abs_of_nonneg (le_max_of_le_left (abs_nonneg _))
  simp_rw [hhd, Metric.tendsto_nhds, Real.dist_eq, sub_zero, habs_max]
  refine ⟨fun ⟨hlo, hhi⟩ ε hε ↦ ?_, fun h ↦ ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩⟩
  · filter_upwards [hlo ε hε, hhi ε hε] with i hi1 hi2
    exact max_lt hi1 hi2
  · filter_upwards [h ε hε] with i hi
    exact (max_lt_iff.mp hi).1
  · filter_upwards [h ε hε] with i hi
    exact (max_lt_iff.mp hi).2

namespace FuzzyNumber

/-- Fang–Huang basic open neighborhood `V(u, S, ε)` in `𝔼¹_ℓ` (Section 2, line 266), consisting of
all `v ∈ 𝔼¹_ℓ` whose lower and upper endpoints lie within `ε` of those of `u` at every level
`λ ∈ S`. -/
@[expose]
def levelOpenBall (u : FuzzyNumber) (S : Finset I) (ε : ℝ) : Set FuzzyNumberLevel :=
  {v | ∀ lam ∈ S,
    max |(ofFuzzyNumberLevel v).lower lam - u.lower lam|
      |(ofFuzzyNumberLevel v).upper lam - u.upper lam| < ε}

/-- Definitional unfolding of `FuzzyNumber.levelOpenBall`. -/
theorem levelOpenBall_def (u : FuzzyNumber) (S : Finset I) (ε : ℝ) :
    u.levelOpenBall S ε =
      {v | ∀ lam ∈ S,
        max |(ofFuzzyNumberLevel v).lower lam - u.lower lam|
          |(ofFuzzyNumberLevel v).upper lam - u.upper lam| < ε} :=
  rfl

/-- Membership characterization for `FuzzyNumber.levelOpenBall`. -/
@[simp, grind =]
theorem mem_levelOpenBall_iff (u : FuzzyNumber) (S : Finset I) (ε : ℝ) (v : FuzzyNumberLevel) :
    v ∈ u.levelOpenBall S ε ↔
      ∀ lam ∈ S,
        max |(ofFuzzyNumberLevel v).lower lam - u.lower lam|
          |(ofFuzzyNumberLevel v).upper lam - u.upper lam| < ε :=
  Iff.rfl

/-- For `0 < ε`, `toFuzzyNumberLevel u` belongs to `u.levelOpenBall S ε`. -/
theorem mem_levelOpenBall_self (u : FuzzyNumber) (S : Finset I) {ε : ℝ} (hε : 0 < ε) :
    toFuzzyNumberLevel u ∈ u.levelOpenBall S ε := by
  intro lam _
  simp [hε]

/-- Every Fang–Huang neighborhood `u.levelOpenBall S ε` is open in `𝔼¹_ℓ` (Section 2, line 266). -/
theorem isOpen_levelOpenBall (u : FuzzyNumber) (S : Finset I) (ε : ℝ) :
    IsOpen (u.levelOpenBall S ε) := by
  have heq : u.levelOpenBall S ε =
      ⋂ lam ∈ S, {v : FuzzyNumberLevel |
        max |(ofFuzzyNumberLevel v).lower lam - u.lower lam|
          |(ofFuzzyNumberLevel v).upper lam - u.upper lam| < ε} := by
    ext v
    simp
  rw [heq]
  refine isOpen_biInter_finset fun lam _ ↦ ?_
  have hcont_ind : Continuous
      (fun v : FuzzyNumberLevel ↦ ((ofFuzzyNumberLevel v).lower, (ofFuzzyNumberLevel v).upper)) :=
    continuous_induced_dom
  have hcont_lo : Continuous (fun v : FuzzyNumberLevel ↦ (ofFuzzyNumberLevel v).lower lam) :=
    (continuous_apply lam).comp (continuous_fst.comp hcont_ind)
  have hcont_hi : Continuous (fun v : FuzzyNumberLevel ↦ (ofFuzzyNumberLevel v).upper lam) :=
    (continuous_apply lam).comp (continuous_snd.comp hcont_ind)
  have hcont_max : Continuous (fun v : FuzzyNumberLevel ↦
      max |(ofFuzzyNumberLevel v).lower lam - u.lower lam|
        |(ofFuzzyNumberLevel v).upper lam - u.upper lam|) :=
    ((hcont_lo.sub continuous_const).abs).max ((hcont_hi.sub continuous_const).abs)
  exact isOpen_lt hcont_max continuous_const

end FuzzyNumber

/-! ### Comparison of $\tau_\ell$ and $\tau_{d_\infty}$ and Coincidence on $\mathbb{E}^1_c$ -/

/-- The level-convergence topology `τ_ℓ` is coarser than the supremum metric topology
`τ_{d_∞}`: the identity map `toFuzzyNumberLevel : (𝔼¹, d_∞) → 𝔼¹_ℓ` is continuous
(Section 3, line 281). -/
theorem continuous_toFuzzyNumberLevel : Continuous toFuzzyNumberLevel := by
  rw [continuous_iff_continuousAt]
  intro u
  rw [ContinuousAt, tendsto_fuzzyNumberLevel_iff]
  intro lam
  constructor
  · have hlip : LipschitzWith 1 (fun v : FuzzyNumber ↦ v.lower lam) := by
      refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      exact FuzzyNumber.abs_lower_sub_le_dist v w lam
    exact hlip.continuous.continuousAt
  · have hlip : LipschitzWith 1 (fun v : FuzzyNumber ↦ v.upper lam) := by
      refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      exact FuzzyNumber.abs_upper_sub_le_dist v w lam
    exact hlip.continuous.continuousAt

/-- Every `d_∞`-continuous fuzzy-valued function `f : K → 𝔼¹` is also level-continuous
`K → 𝔼¹_ℓ`, i.e., `C(K, 𝔼¹_∞) ⊆ C(K, 𝔼¹_ℓ)` (Section 3, line 281). -/
theorem continuous_comp_toFuzzyNumberLevel {K : Type*} [TopologicalSpace K]
    {f : K → FuzzyNumber} (hf : Continuous f) :
    Continuous (fun t ↦ toFuzzyNumberLevel (f t)) :=
  continuous_toFuzzyNumberLevel.comp hf

/-- At a continuous fuzzy number `u ∈ 𝔼¹_c`, level convergence implies convergence in the
supremum metric `d_∞` (Section 3, line 450 and Section 5, line 791). The proof applies the
Dini–Pólya uniform convergence theorem to the monotone lower endpoints `f(i)^-` and antitone upper
endpoints `f(i)^+` on `[0, 1]`. -/
theorem tendsto_of_isContinuousFuzzyNumber {ι : Type*} {l : Filter ι}
    {f : ι → FuzzyNumber} {u : FuzzyNumber}
    (hu : u.IsContinuousFuzzyNumber)
    (hl : Filter.Tendsto (fun i ↦ toFuzzyNumberLevel (f i)) l (𝓝 (toFuzzyNumberLevel u))) :
    Filter.Tendsto f l (𝓝 u) := by
  have hpt := tendsto_fuzzyNumberLevel_iff.mp hl
  let p : ℝ → I := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hp_mem : ∀ lam : I, p (lam : ℝ) = lam := fun lam ↦ by
    simp [p]
  have hp_mono : Monotone p := Set.monotone_projIcc zero_le_one
  have hp_cont : Continuous p := (LipschitzWith.projIcc zero_le_one).continuous
  have hlo_unif : TendstoUniformlyOn
      (fun i (x : ℝ) ↦ (f i).lower (p x))
      (fun x : ℝ ↦ u.lower (p x))
      l (Set.Icc (0 : ℝ) 1) := by
    refine Filter.tendstoUniformlyOn_Icc_of_monotoneOn ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun i ↦
        ((f i).monotone_lower.comp hp_mono).monotoneOn _
    · exact (hu.1.comp hp_cont).continuousOn
    · intro x hx
      have hpx : p x = ⟨x, hx⟩ := Set.projIcc_of_mem zero_le_one hx
      simpa only [hpx, ofFuzzyNumberLevel_toFuzzyNumberLevel] using (hpt ⟨x, hx⟩).1
  have hhi_unif : TendstoUniformlyOn
      (fun i (x : ℝ) ↦ (f i).upper (p x))
      (fun x : ℝ ↦ u.upper (p x))
      l (Set.Icc (0 : ℝ) 1) := by
    refine Filter.tendstoUniformlyOn_Icc_of_antitoneOn ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun i ↦
        ((f i).antitone_upper.comp_monotone hp_mono).antitoneOn _
    · exact (hu.2.comp hp_cont).continuousOn
    · intro x hx
      have hpx : p x = ⟨x, hx⟩ := Set.projIcc_of_mem zero_le_one hx
      simpa only [hpx, ofFuzzyNumberLevel_toFuzzyNumberLevel] using (hpt ⟨x, hx⟩).2
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := Metric.tendstoUniformlyOn_iff.mp hlo_unif (ε / 2) (half_pos hε)
  have h2 := Metric.tendstoUniformlyOn_iff.mp hhi_unif (ε / 2) (half_pos hε)
  filter_upwards [h1, h2] with i hi1 hi2
  have hdist_le : dist (f i) u ≤ ε / 2 := by
    refine FuzzyNumber.dist_le_of_forall fun lam ↦ max_le ?_ ?_
    · have hlam1 := hi1 (lam : ℝ) lam.2
      rw [hp_mem lam, Real.dist_eq, abs_sub_comm] at hlam1
      exact le_of_lt hlam1
    · have hlam2 := hi2 (lam : ℝ) lam.2
      rw [hp_mem lam, Real.dist_eq, abs_sub_comm] at hlam2
      exact le_of_lt hlam2
  exact lt_of_le_of_lt hdist_le (half_lt_self hε)

/-- Continuity of `f : K → 𝔼¹` at a point `t₀` where `f(t₀) ∈ 𝔼¹_c` is equivalent to continuity of
`t ↦ toFuzzyNumberLevel (f t)` at `t₀` (Section 3, line 450 and Section 5, line 791). -/
theorem continuousAt_iff_continuousAt_level_of_isContinuousFuzzyNumber
    {K : Type*} [TopologicalSpace K] {f : K → FuzzyNumber} {t₀ : K}
    (hu : (f t₀).IsContinuousFuzzyNumber) :
    ContinuousAt f t₀ ↔ ContinuousAt (fun t ↦ toFuzzyNumberLevel (f t)) t₀ :=
  ⟨fun hf ↦ continuous_toFuzzyNumberLevel.continuousAt.comp hf,
   fun hf ↦ tendsto_of_isContinuousFuzzyNumber hu hf⟩

/-- Global coincidence `C(K, 𝔼¹_{c,∞}) = C(K, 𝔼¹_{c,ℓ})` (Section 5, line 791): if every value
`f(t)` is a continuous fuzzy number, then `f` is `d_∞`-continuous if and only if it is
level-continuous. -/
theorem continuous_iff_continuous_level_of_forall_isContinuousFuzzyNumber
    {K : Type*} [TopologicalSpace K] {f : K → FuzzyNumber}
    (hu : ∀ t : K, (f t).IsContinuousFuzzyNumber) :
    Continuous f ↔ Continuous (fun t ↦ toFuzzyNumberLevel (f t)) := by
  simp_rw [continuous_iff_continuousAt,
    fun t ↦ continuousAt_iff_continuousAt_level_of_isContinuousFuzzyNumber (hu t)]

end Papers.arxiv_2603_26854
