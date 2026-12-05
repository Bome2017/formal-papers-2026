module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Levchenko, Olesia Zavarzina, "On the
   plasticity of the unit spheres of $\ell_1$, $\ell_{\infty}$, $c$, and Hilbert spaces",
   arXiv:2605.06622, https://arxiv.org/abs/2605.06622. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06622.LInftyAndCPrimitives

import Mathlib.Data.Finset.Sort

/-!
# Level-Set Partition Classes $M_n, M, M^+$ and Density in $S_{\ell_\infty}$ and $S_c$

This module defines the finite-level partition classes $M_n$ (`subLevelSet`, `lInftyLevelSet`,
`convergentSeqLevelSet`) and strictly positive finite-level partition classes $M_n^+$
(`subPosLevelSet`, `lInftyPosLevelSet`, `convergentSeqPosLevelSet`), along with their unions $M$
and $M^+$, from Section 4 of Maksym Levchenko and Olesia Zavarzina, *On the plasticity of the unit
spheres of $\ell_1$, $\ell_{\infty}$, $c$, and Hilbert spaces* (`arXiv:2605.06622`). It proves that
for $X = c$, all level blocks except at most one are finite, and establishes the density of
$M^+_{\ell_\infty}$ in $S_{\ell_\infty}$ and of $M^+_c$ in $S_c$ (hence also of $M_{\ell_\infty}$
and $M_c$).

## Main declarations

- `Papers.arxiv_2605_06622.subLevelSet`, `Papers.arxiv_2605_06622.subPosLevelSet`,
  `Papers.arxiv_2605_06622.subM`, `Papers.arxiv_2605_06622.subMPos`: generic level-set
  partition classes $M_n$, $M_n^+$, $M$, and $M^+$ in $S_X$.
- `Papers.arxiv_2605_06622.lInftyLevelSet`, `Papers.arxiv_2605_06622.lInftyPosLevelSet`,
  `Papers.arxiv_2605_06622.lInftyM`, `Papers.arxiv_2605_06622.lInftyMPos`: specializations to
  $S_{\ell_\infty}$.
- `Papers.arxiv_2605_06622.convergentSeqLevelSet`,
  `Papers.arxiv_2605_06622.convergentSeqPosLevelSet`,
  `Papers.arxiv_2605_06622.convergentSeqM`, `Papers.arxiv_2605_06622.convergentSeqMPos`:
  specializations to $S_c$.
- `Papers.arxiv_2605_06622.exists_compl_finite_of_mem_convergentSeqLevelSet`: for any
  $x \in M_n \cap S_c$, all level blocks $A_k$ except at most one are finite.
- `Papers.arxiv_2605_06622.dense_lInftyMPos`,
  `Papers.arxiv_2605_06622.dense_subMPos_top`,
  `Papers.arxiv_2605_06622.dense_convergentSeqMPos`,
  `Papers.arxiv_2605_06622.dense_lInftyM`,
  `Papers.arxiv_2605_06622.dense_convergentSeqM`: density of $M^+$ and $M$ in $S_{\ell_\infty}$
  and $S_c$.

## Source correspondence

- `SpheresPlasticity.tex`, Section 4:
  - Definitions of $M_n$ and $M$ (lines 349–363): `subLevelSet`, `subM`, `lInftyLevelSet`,
    `lInftyM`, `convergentSeqLevelSet`, `convergentSeqM`, and
    `exists_compl_finite_of_mem_convergentSeqLevelSet`.
  - Density of $M$ in $S_X$ (line 421): `dense_lInftyMPos`, `dense_subMPos_top`,
    `dense_convergentSeqMPos`, `dense_lInftyM`, `dense_convergentSeqM`.

## Formalization Notes

- Lines 349–363 of `SpheresPlasticity.tex` allow $r_n = 0$ in $M_n$ (leading to gaps in the proof
  of `\label{lem_main}`); we introduce both the paper's $M_n$ (`subLevelSet`) and the positive
  subclasses $M_n^+$ (`subPosLevelSet`, requiring $r_k > 0$), prove density of $M^+$, and later
  deduce `\label{lem_main}` on all of $M$.
-/

public section

namespace Papers.arxiv_2605_06622

open Filter Function Set Metric
open scoped ENNReal NNReal Topology

/-! ### Level-Set Partition Classes $M_n, M_n^+, M, M^+$ -/

section LevelSetDefinitions

/-- The $n$-level partition class $M_n \subseteq S_X$ ($n \ge 1$): unit sphere vectors whose
coordinates satisfy $|x^i| = 1$ at a unique index $i_0$ and take values in strictly decreasing
nonnegative levels $1 > r_0 > \dots > r_{n-1} \ge 0$ on a partition $A_0, \dots, A_{n-1}$ of
$\mathbb{N} \setminus \{i_0\}$. -/
def subLevelSet (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) (n : ℕ) :
    Set (Metric.sphere (0 : X) 1) :=
  {x | ∃ (i₀ : ℕ) (A : Fin n → Set ℕ) (r : Fin n → ℝ),
    0 < n ∧
    (∀ k : Fin n, 0 ≤ r k ∧ r k < 1) ∧
    StrictAnti r ∧
    (∀ k : Fin n, i₀ ∉ A k) ∧
    Pairwise (Function.onFun Disjoint A) ∧
    (∀ i : ℕ, i ≠ i₀ → ∃ k : Fin n, i ∈ A k) ∧
    {i : ℕ | |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = 1} = {i₀} ∧
    ∀ (k : Fin n) (i : ℕ), i ∈ A k → |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = r k}

/-- The strictly positive $n$-level partition class $M_n^+ \subseteq M_n$ requiring $r_k > 0$ for
all $k$. -/
def subPosLevelSet (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) (n : ℕ) :
    Set (Metric.sphere (0 : X) 1) :=
  {x | ∃ (i₀ : ℕ) (A : Fin n → Set ℕ) (r : Fin n → ℝ),
    0 < n ∧
    (∀ k : Fin n, 0 < r k ∧ r k < 1) ∧
    StrictAnti r ∧
    (∀ k : Fin n, i₀ ∉ A k) ∧
    Pairwise (Function.onFun Disjoint A) ∧
    (∀ i : ℕ, i ≠ i₀ → ∃ k : Fin n, i ∈ A k) ∧
    {i : ℕ | |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = 1} = {i₀} ∧
    ∀ (k : Fin n) (i : ℕ), i ∈ A k → |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = r k}

/-- The union $M = \bigcup_{n \ge 1} M_n$ inside $S_X$. -/
def subM (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) : Set (Metric.sphere (0 : X) 1) :=
  ⋃ n : ℕ, subLevelSet X n

/-- The union $M^+ = \bigcup_{n \ge 1} M_n^+$ inside $S_X$. -/
def subMPos (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) : Set (Metric.sphere (0 : X) 1) :=
  ⋃ n : ℕ, subPosLevelSet X n

lemma subLevelSet_zero (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) : subLevelSet X 0 = ∅ := by
  ext x; simp [subLevelSet]

lemma subPosLevelSet_zero (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) : subPosLevelSet X 0 = ∅ := by
  ext x; simp [subPosLevelSet]

lemma mem_subLevelSet_iff {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} {n : ℕ}
    {x : Metric.sphere (0 : X) 1} :
    x ∈ subLevelSet X n ↔
      ∃ (i₀ : ℕ) (A : Fin n → Set ℕ) (r : Fin n → ℝ),
        0 < n ∧
        (∀ k : Fin n, 0 ≤ r k ∧ r k < 1) ∧
        StrictAnti r ∧
        (∀ k : Fin n, i₀ ∉ A k) ∧
        Pairwise (Function.onFun Disjoint A) ∧
        (∀ i : ℕ, i ≠ i₀ → ∃ k : Fin n, i ∈ A k) ∧
        {i : ℕ | |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = 1} = {i₀} ∧
        ∀ (k : Fin n) (i : ℕ), i ∈ A k → |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = r k := Iff.rfl

lemma mem_subPosLevelSet_iff {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} {n : ℕ}
    {x : Metric.sphere (0 : X) 1} :
    x ∈ subPosLevelSet X n ↔
      ∃ (i₀ : ℕ) (A : Fin n → Set ℕ) (r : Fin n → ℝ),
        0 < n ∧
        (∀ k : Fin n, 0 < r k ∧ r k < 1) ∧
        StrictAnti r ∧
        (∀ k : Fin n, i₀ ∉ A k) ∧
        Pairwise (Function.onFun Disjoint A) ∧
        (∀ i : ℕ, i ≠ i₀ → ∃ k : Fin n, i ∈ A k) ∧
        {i : ℕ | |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = 1} = {i₀} ∧
        ∀ (k : Fin n) (i : ℕ), i ∈ A k → |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = r k := Iff.rfl

theorem subPosLevelSet_subset_subLevelSet (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) (n : ℕ) :
    subPosLevelSet X n ⊆ subLevelSet X n := by
  rintro x ⟨i₀, A, r, hn, hr, hanti, hi₀, hdisj, hcov, hones, hval⟩
  exact ⟨i₀, A, r, hn, fun k ↦ ⟨(hr k).1.le, (hr k).2⟩, hanti, hi₀, hdisj, hcov, hones, hval⟩

theorem subMPos_subset_subM (X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) :
    subMPos X ⊆ subM X :=
  Set.iUnion_mono (subPosLevelSet_subset_subLevelSet X)

/-- The finite-level partition class $M_n$ in $S_{\ell_\infty}$. -/
noncomputable def lInftyLevelSet (n : ℕ) : Set (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) :=
  {x | topSphereIsometryEquiv.symm x ∈ subLevelSet ⊤ n}

/-- The strictly positive finite-level partition class $M_n^+$ in $S_{\ell_\infty}$. -/
noncomputable def lInftyPosLevelSet (n : ℕ) :
    Set (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) :=
  {x | topSphereIsometryEquiv.symm x ∈ subPosLevelSet ⊤ n}

/-- The dense subset $M = \bigcup_n M_n \subseteq S_{\ell_\infty}$. -/
noncomputable def lInftyM : Set (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) :=
  ⋃ n : ℕ, lInftyLevelSet n

/-- The strictly positive dense subset $M^+ = \bigcup_n M_n^+ \subseteq S_{\ell_\infty}$. -/
noncomputable def lInftyMPos : Set (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) :=
  ⋃ n : ℕ, lInftyPosLevelSet n

/-- The finite-level partition class $M_n$ in $S_c$. -/
noncomputable def convergentSeqLevelSet (n : ℕ) :
    Set (Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1) :=
  subLevelSet (SequenceSpace.ConvergentSeq ℝ) n

/-- The strictly positive finite-level partition class $M_n^+$ in $S_c$. -/
noncomputable def convergentSeqPosLevelSet (n : ℕ) :
    Set (Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1) :=
  subPosLevelSet (SequenceSpace.ConvergentSeq ℝ) n

/-- The dense subset $M = \bigcup_n M_n \subseteq S_c$. -/
noncomputable def convergentSeqM : Set (Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1) :=
  subM (SequenceSpace.ConvergentSeq ℝ)

/-- The strictly positive dense subset $M^+ = \bigcup_n M_n^+ \subseteq S_c$. -/
noncomputable def convergentSeqMPos : Set (Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1) :=
  subMPos (SequenceSpace.ConvergentSeq ℝ)

lemma mem_subM_iff {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} {x : Metric.sphere (0 : X) 1} :
    x ∈ subM X ↔ ∃ n : ℕ, x ∈ subLevelSet X n := by
  simp [subM]

lemma mem_subMPos_iff {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} {x : Metric.sphere (0 : X) 1} :
    x ∈ subMPos X ↔ ∃ n : ℕ, x ∈ subPosLevelSet X n := by
  simp [subMPos]

lemma convergentSeqMPos_def :
    convergentSeqMPos = subMPos (SequenceSpace.ConvergentSeq ℝ) := (rfl)

lemma convergentSeqM_def :
    convergentSeqM = subM (SequenceSpace.ConvergentSeq ℝ) := (rfl)

lemma convergentSeqLevelSet_def (n : ℕ) :
    convergentSeqLevelSet n = subLevelSet (SequenceSpace.ConvergentSeq ℝ) n := (rfl)

lemma convergentSeqPosLevelSet_def (n : ℕ) :
    convergentSeqPosLevelSet n = subPosLevelSet (SequenceSpace.ConvergentSeq ℝ) n := (rfl)

lemma lInftyMPos_eq_preimage :
    lInftyMPos = topSphereIsometryEquiv.symm ⁻¹' subMPos ⊤ := by
  ext x; simp [lInftyMPos, lInftyPosLevelSet, subMPos]

lemma lInftyM_eq_preimage :
    lInftyM = topSphereIsometryEquiv.symm ⁻¹' subM ⊤ := by
  ext x; simp [lInftyM, lInftyLevelSet, subM]

theorem lInftyMPos_subset_lInftyM : lInftyMPos ⊆ lInftyM := by
  rw [lInftyMPos_eq_preimage, lInftyM_eq_preimage]
  exact Set.preimage_mono (subMPos_subset_subM ⊤)

theorem convergentSeqMPos_subset_convergentSeqM :
    convergentSeqMPos ⊆ convergentSeqM :=
  subMPos_subset_subM (SequenceSpace.ConvergentSeq ℝ)

/-- Every vector $x \in M_n \subseteq S_X$ has finite set of coordinate absolute values. -/
theorem finite_range_abs_of_mem_subLevelSet {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} {n : ℕ}
    {x : Metric.sphere (0 : X) 1} (hx : x ∈ subLevelSet X n) :
    (Set.range (fun k ↦ |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k|)).Finite := by
  rcases hx with ⟨i₀, A, r, _, _, _, _, _, hcov, hones, hval⟩
  have hsub : Set.range (fun k ↦ |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k|) ⊆
      insert (1 : ℝ) (Set.range r) := by
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = i₀
    · left
      have h1 : i ∈ ({i₀} : Set ℕ) := hi
      rw [← hones] at h1
      exact h1
    · right
      obtain ⟨k, hk⟩ := hcov i hi
      exact ⟨k, (hval k i hk).symm⟩
  exact ((Set.finite_range r).insert 1).subset hsub

/-- For any $x \in M_n \cap S_c$, there exists a level partition whose blocks $A_k$ are all
finite except at most one. -/
theorem exists_compl_finite_of_mem_convergentSeqLevelSet {n : ℕ}
    {x : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1}
    (hx : x ∈ convergentSeqLevelSet n) :
    ∃ (i₀ : ℕ) (A : Fin n → Set ℕ) (r : Fin n → ℝ),
      0 < n ∧
      (∀ k : Fin n, 0 ≤ r k ∧ r k < 1) ∧
      StrictAnti r ∧
      (∀ k : Fin n, i₀ ∉ A k) ∧
      Pairwise (Function.onFun Disjoint A) ∧
      (∀ i : ℕ, i ≠ i₀ → ∃ k : Fin n, i ∈ A k) ∧
      {i : ℕ | |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = 1} = {i₀} ∧
      (∀ (k : Fin n) (i : ℕ), i ∈ A k → |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = r k) ∧
      ∃ k₀ : Fin n, ∀ k : Fin n, k ≠ k₀ → (A k).Finite := by
  rcases hx with ⟨i₀, A, r, hn, hr, hanti, hi₀, hdisj, hcov, hones, hval⟩
  refine ⟨i₀, A, r, hn, hr, hanti, hi₀, hdisj, hcov, hones, hval, ?_⟩
  let L : ℝ := SequenceSpace.cLimCLM ℝ x.1
  have htend : Tendsto (fun k ↦ |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k|) atTop (𝓝 (abs L)) :=
    (SequenceSpace.tendsto_cLimCLM ℝ x.1).abs
  have hfinite_of_ne : ∀ k : Fin n, r k ≠ abs L → (A k).Finite := fun k hne ↦ by
    set δ : ℝ := abs (r k - abs L)
    have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend δ hδ
    refine (Set.finite_lt_nat N).subset fun i hi ↦ ?_
    by_contra hlt
    have hge : N ≤ i := not_lt.mp hlt
    have hdist : abs (|(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| - abs L) < δ := by
      simpa [Real.dist_eq] using hN i hge
    rw [hval k i hi] at hdist
    exact lt_irrefl δ hdist
  by_cases hL : ∃ k₀ : Fin n, r k₀ = abs L
  · obtain ⟨k₀, hk₀⟩ := hL
    refine ⟨k₀, fun k hkne ↦ hfinite_of_ne k ?_⟩
    rw [← hk₀]
    exact hanti.injective.ne hkne
  · push Not at hL
    exact ⟨⟨0, hn⟩, fun k _ ↦ hfinite_of_ne k (hL k)⟩

end LevelSetDefinitions

/-! ### Density of $M^+$ and $M$ in $S_{\ell_\infty}$ and $S_c$ -/

section DensityProofs

private lemma exists_coord_gt_one_sub {x : lp (fun _ : ℕ ↦ ℝ) ∞} (hx : ‖x‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) : ∃ i₀ : ℕ, 1 - δ < |x i₀| := by
  by_cases h1 : 1 - δ < 0
  · exact ⟨0, lt_of_lt_of_le h1 (abs_nonneg (x 0))⟩
  · push Not at h1
    by_contra! hle
    have hnorm : ‖x‖ ≤ 1 - δ :=
      lp.norm_le_of_forall_le h1 fun i ↦ by rw [Real.norm_eq_abs]; exact hle i
    linarith

private lemma bucket_abs_dist_le {m : ℕ} (hm : 0 < m) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let j := min (Nat.floor ((m : ℝ) * (1 - t))) (m - 1)
    |t - ((m : ℝ) - (j : ℝ)) / ((m : ℝ) + 1)| ≤ 1 / ((m : ℝ) + 1) := by
  intro j
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  by_cases hj : m ≤ Nat.floor ((m : ℝ) * (1 - t))
  · have hle : (m : ℝ) ≤ (m : ℝ) * (1 - t) :=
      (Nat.le_floor_iff (mul_nonneg hm_pos.le (sub_nonneg.mpr ht1))).mp hj
    have ht0' : t = 0 := by nlinarith
    have hj_eq : j = m - 1 := min_eq_right (Nat.le_trans (Nat.sub_le m 1) hj)
    have hj_cast : (j : ℝ) = (m : ℝ) - 1 := by
      rw [hj_eq, Nat.cast_sub hm, Nat.cast_one]
    rw [ht0', hj_cast, zero_sub, abs_neg]
    have hnum : ((m : ℝ) - ((m : ℝ) - 1)) / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by ring
    rw [hnum, abs_of_pos (one_div_pos.mpr hm1_pos)]
  · push Not at hj
    have hj_eq : j = Nat.floor ((m : ℝ) * (1 - t)) := min_eq_left (Nat.le_sub_one_of_lt hj)
    have hfl_le : (j : ℝ) ≤ (m : ℝ) * (1 - t) := by
      rw [hj_eq]
      exact Nat.floor_le (mul_nonneg hm_pos.le (sub_nonneg.mpr ht1))
    have hlt_fl : (m : ℝ) * (1 - t) < (j : ℝ) + 1 := by
      rw [hj_eq]
      exact Nat.lt_floor_add_one _
    have hj_le_m : (j : ℝ) ≤ (m : ℝ) - 1 := by
      have : j ≤ m - 1 := min_le_right _ _
      rw [← Nat.cast_one, ← Nat.cast_sub hm]
      exact Nat.cast_le.mpr this
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, neg_add_eq_sub, sub_le_iff_le_add]
      have hdiv : (((m : ℝ) - (j : ℝ)) - 1) / ((m : ℝ) + 1) ≤ t := by
        rw [div_le_iff₀ hm1_pos]
        nlinarith
      linarith [show ((m : ℝ) - (j : ℝ)) / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1) =
        (((m : ℝ) - (j : ℝ)) - 1) / ((m : ℝ) + 1) by ring]
    · rw [sub_le_iff_le_add]
      have hdiv : t ≤ ((m : ℝ) - (j : ℝ) + 1) / ((m : ℝ) + 1) := by
        rw [le_div_iff₀ hm1_pos]
        nlinarith
      linarith [show ((m : ℝ) - (j : ℝ)) / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) =
        ((m : ℝ) - (j : ℝ) + 1) / ((m : ℝ) + 1) by ring]

/-- The strictly positive finite-level subset $M^+_{\ell_\infty}$ is dense in $S_{\ell_\infty}$.
-/
theorem dense_lInftyMPos : Dense lInftyMPos := by
  refine Metric.dense_iff.mpr fun x ε hε ↦ ?_
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hδ_pos
  let m : ℕ := m₀ + 1
  have hm_pos : 0 < m := Nat.succ_pos m₀
  have hm_inv_lt : 1 / ((m : ℝ) + 1) < δ := by
    have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((m₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by simp [m])
    exact hle.trans_lt hm₀
  have hx_norm : ‖(x : lp (fun _ : ℕ ↦ ℝ) ∞)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  obtain ⟨i₀, hi₀⟩ := exists_coord_gt_one_sub hx_norm hδ_pos
  let q : Fin m → ℝ := fun k ↦ ((m : ℝ) - (k : ℝ)) / ((m : ℝ) + 1)
  let bucket : ℝ → Fin m := fun t ↦
    ⟨min (Nat.floor ((m : ℝ) * (1 - t))) (m - 1),
      Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm_pos zero_lt_one)⟩
  let sgn : ℕ → ℝ := fun i ↦ if 0 ≤ (x : lp (fun _ : ℕ ↦ ℝ) ∞) i then 1 else -1
  have hsgn_abs : ∀ i : ℕ, |sgn i| = 1 := fun i ↦ by
    dsimp only [sgn]; split_ifs <;> norm_num
  let yFun : ℕ → ℝ := fun i ↦
    if i = i₀ then sgn i else sgn i * q (bucket |(x : lp (fun _ : ℕ ↦ ℝ) ∞) i|)
  have hq_bounds : ∀ k : Fin m, 0 < q k ∧ q k < 1 := fun k ↦ by
    have hk_lt : (k : ℝ) < m := Nat.cast_lt.mpr k.2
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    refine ⟨div_pos (sub_pos.mpr hk_lt) hm1_pos, (div_lt_one hm1_pos).mpr ?_⟩
    linarith [Nat.cast_nonneg (α := ℝ) k.1]
  have hq_anti : StrictAnti q := fun k₁ k₂ hk ↦ by
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [div_lt_div_iff_of_pos_right hm1_pos]
    linarith [Nat.cast_lt (α := ℝ).mpr hk]
  have hy_abs_le : ∀ i : ℕ, |yFun i| ≤ 1 := fun i ↦ by
    dsimp only [yFun]
    split_ifs
    · exact (hsgn_abs i).le
    · rw [abs_mul, hsgn_abs i, one_mul, abs_of_pos (hq_bounds _).1]
      exact (hq_bounds _).2.le
  let y_lp : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨yFun, memℓp_infty ⟨1, by rintro _ ⟨i, rfl⟩; simpa [Real.norm_eq_abs] using hy_abs_le i⟩⟩
  have hy_norm : ‖y_lp‖ = 1 := by
    apply le_antisymm
    · exact lp.norm_le_of_forall_le zero_le_one fun i ↦ by rw [Real.norm_eq_abs]; exact hy_abs_le i
    · have hk := lp.norm_apply_le_norm ENNReal.top_ne_zero y_lp i₀
      have hyi₀ : |y_lp i₀| = 1 := by
        change |yFun i₀| = 1
        simp [yFun, hsgn_abs i₀]
      rwa [Real.norm_eq_abs, hyi₀] at hk
  let y : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 := ⟨y_lp, mem_sphere_zero_iff_norm.mpr hy_norm⟩
  have hdist_lt : dist x y < ε := by
    rw [Subtype.dist_eq, dist_eq_norm]
    refine (lp.norm_le_of_forall_le hδ_pos.le fun i ↦ ?_).trans_lt hδ_lt_ε
    rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
    have hx_le : |(x : lp (fun _ : ℕ ↦ ℝ) ∞) i| ≤ 1 := by
      have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (x : lp (fun _ : ℕ ↦ ℝ) ∞) i
      rwa [Real.norm_eq_abs, hx_norm] at h
    by_cases hii : i = i₀
    · subst hii
      have hyi : yFun i = sgn i := by simp [yFun]
      change |(x : lp (fun _ : ℕ ↦ ℝ) ∞) i - yFun i| ≤ δ
      rw [hyi]
      dsimp only [sgn]
      split_ifs with hxi
      · rw [abs_of_nonneg hxi] at hi₀ hx_le
        rw [abs_of_nonpos (by linarith)]
        linarith
      · push Not at hxi
        rw [abs_of_neg hxi] at hi₀ hx_le
        rw [abs_of_nonneg (by linarith)]
        linarith
    · change |(x : lp (fun _ : ℕ ↦ ℝ) ∞) i - yFun i| ≤ δ
      have hyi : yFun i = sgn i * q (bucket |(x : lp (fun _ : ℕ ↦ ℝ) ∞) i|) := by
        simp [yFun, hii]
      rw [hyi]
      have hbucket := bucket_abs_dist_le hm_pos (abs_nonneg _) hx_le
      have hsame :
          |(x : lp (fun _ : ℕ ↦ ℝ) ∞) i - sgn i * q (bucket |(x : lp (fun _ : ℕ ↦ ℝ) ∞) i|)| =
            abs (|(x : lp (fun _ : ℕ ↦ ℝ) ∞) i| -
              q (bucket |(x : lp (fun _ : ℕ ↦ ℝ) ∞) i|)) := by
        dsimp only [sgn]
        split_ifs with hxi
        · rw [one_mul, abs_of_nonneg hxi]
        · have hxi_neg : (x : lp (fun _ : ℕ ↦ ℝ) ∞) i < 0 := not_le.mp hxi
          rw [abs_of_neg hxi_neg, neg_one_mul]
          have hneg_eq :
              (x : lp (fun _ : ℕ ↦ ℝ) ∞) i - -q (bucket (-(x : lp (fun _ : ℕ ↦ ℝ) ∞) i)) =
                -(-(x : lp (fun _ : ℕ ↦ ℝ) ∞) i - q (bucket (-(x : lp (fun _ : ℕ ↦ ℝ) ∞) i))) := by
            ring
          rw [hneg_eq, abs_neg]
      rw [hsame]
      exact (by simpa [bucket, q] using hbucket :
        abs (|(x : lp (fun _ : ℕ ↦ ℝ) ∞) i| - q (bucket |(x : lp (fun _ : ℕ ↦ ℝ) ∞) i|)) ≤
          1 / ((m : ℝ) + 1)).trans hm_inv_lt.le
  refine ⟨y, ?_, ?_⟩
  · rwa [Metric.mem_ball, dist_comm]
  · rw [lInftyMPos_eq_preimage, Set.mem_preimage, mem_subMPos_iff]
    refine ⟨m, i₀, fun k ↦ {i : ℕ | i ≠ i₀ ∧ bucket |(x : lp (fun _ : ℕ ↦ ℝ) ∞) i| = k},
      q, hm_pos, hq_bounds, hq_anti, fun k hk ↦ hk.1 rfl,
      fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun i hi₁ hi₂ ↦ hne (hi₁.2.symm.trans hi₂.2),
      fun i hi ↦ ⟨bucket |(x : lp (fun _ : ℕ ↦ ℝ) ∞) i|, hi, rfl⟩, ?_, ?_⟩
    · ext i
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      rw [coe_topSphereIsometryEquiv_symm]
      change |yFun i| = 1 ↔ i = i₀
      by_cases hii : i = i₀
      · subst hii
        simp only [yFun, ite_eq_left rfl, hsgn_abs i]
      · simp only [yFun, ite_eq_right hii, abs_mul, hsgn_abs i, one_mul,
          abs_of_pos (hq_bounds _).1]
        exact iff_of_false (hq_bounds _).2.ne hii
    · intro k i hi
      rw [coe_topSphereIsometryEquiv_symm]
      change |yFun i| = q k
      simp only [yFun, ite_eq_right hi.1, abs_mul, hsgn_abs i, one_mul,
        abs_of_pos (hq_bounds _).1, hi.2]

/-- The strictly positive finite-level subset `subMPos ⊤` is dense in $S_\top$. -/
theorem dense_subMPos_top : Dense (subMPos (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) := by
  have himg : topSphereIsometryEquiv.symm '' lInftyMPos = subMPos ⊤ := by
    rw [lInftyMPos_eq_preimage, Set.image_preimage_eq _ topSphereIsometryEquiv.symm.surjective]
  rw [← himg]
  exact topSphereIsometryEquiv.symm.surjective.denseRange.dense_image
    topSphereIsometryEquiv.symm.continuous dense_lInftyMPos

/-- The finite-level subset $M_{\ell_\infty}$ is dense in $S_{\ell_\infty}$. -/
theorem dense_lInftyM : Dense lInftyM :=
  dense_lInftyMPos.mono lInftyMPos_subset_lInftyM

private noncomputable def clampPosUnit (δ t : ℝ) : ℝ :=
  if |t| ≤ δ / 4 then δ / 4
  else if 1 - δ / 4 ≤ |t| then (if 0 ≤ t then 1 - δ / 4 else -(1 - δ / 4))
  else t

private lemma clampPosUnit_bounds {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (ht : |t| ≤ 1) :
    (0 < |clampPosUnit δ t| ∧ |clampPosUnit δ t| < 1) ∧ |clampPosUnit δ t - t| ≤ δ / 2 := by
  dsimp only [clampPosUnit]
  split_ifs with h1 h2 h3
  · refine ⟨⟨by rw [abs_of_pos (by linarith)]; linarith,
      by rw [abs_of_pos (by linarith)]; linarith⟩, ?_⟩
    exact (abs_sub _ _).trans (by rw [abs_of_pos (by linarith)]; linarith)
  · refine ⟨⟨by rw [abs_of_pos (by linarith)]; linarith,
      by rw [abs_of_pos (by linarith)]; linarith⟩, ?_⟩
    rw [abs_of_nonneg h3] at h2 ht
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · refine ⟨⟨by rw [abs_neg, abs_of_pos (by linarith)]; linarith,
      by rw [abs_neg, abs_of_pos (by linarith)]; linarith⟩, ?_⟩
    push Not at h3
    rw [abs_of_neg h3] at h2 ht
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · push Not at h1 h2
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    simp only [sub_self, abs_zero]
    positivity

/-- The strictly positive finite-level subset $M^+_c$ is dense in $S_c$. -/
theorem dense_convergentSeqMPos : Dense convergentSeqMPos := by
  refine Metric.dense_iff.mpr fun x ε hε ↦ ?_
  set δ : ℝ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hx_norm : ‖(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hx_le : ∀ i : ℕ, |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| ≤ 1 := fun i ↦ by
    have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i
    rwa [Real.norm_eq_abs, hx_norm] at h
  obtain ⟨i₀, hi₀⟩ := exists_coord_gt_one_sub hx_norm hδ_pos
  set L : ℝ := SequenceSpace.cLimCLM ℝ x.1
  have hL_le : |L| ≤ 1 := by
    have h1 := (SequenceSpace.cLimCLM ℝ).le_opNorm x.1
    rw [SequenceSpace.norm_cLimCLM, one_mul, Real.norm_eq_abs] at h1
    change |L| ≤ ‖(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ at h1
    rwa [hx_norm] at h1
  have htend : Tendsto (fun i ↦ (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i) atTop (𝓝 L) :=
    SequenceSpace.tendsto_cLimCLM ℝ x.1
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htend (δ / 2) (half_pos hδ_pos)
  let N : ℕ := max N₁ (i₀ + 1)
  have hi₀_lt : i₀ < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self i₀) (le_max_right _ _)
  let sgn : ℕ → ℝ := fun i ↦ if 0 ≤ (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i then 1 else -1
  have hsgn_abs : ∀ i : ℕ, |sgn i| = 1 := fun i ↦ by
    dsimp only [sgn]; split_ifs <;> norm_num
  let c_tail : ℝ := clampPosUnit δ L
  have hc_tail := clampPosUnit_bounds hδ_pos hδ_le hL_le
  let yFun : ℕ → ℝ := fun i ↦
    if i = i₀ then sgn i
    else if i < N then clampPosUnit δ ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i)
    else c_tail
  have hy_abs_bounds : ∀ i : ℕ, i ≠ i₀ → 0 < |yFun i| ∧ |yFun i| < 1 := fun i hii ↦ by
    dsimp only [yFun]
    rw [ite_eq_right hii]
    split_ifs
    · exact (clampPosUnit_bounds hδ_pos hδ_le (hx_le i)).1
    · exact hc_tail.1
  have hy_abs_le : ∀ i : ℕ, |yFun i| ≤ 1 := fun i ↦ by
    by_cases hii : i = i₀
    · simp only [yFun, ite_eq_left hii]
      exact (hsgn_abs i).le
    · exact (hy_abs_bounds i hii).2.le
  let y_lp : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨yFun, memℓp_infty ⟨1, by rintro _ ⟨i, rfl⟩; simpa [Real.norm_eq_abs] using hy_abs_le i⟩⟩
  have hy_mem_c : y_lp ∈ SequenceSpace.ConvergentSeq ℝ := by
    rw [SequenceSpace.mem_convergentSeq_iff, SequenceSpace.memConvergentSeq_def]
    refine ⟨c_tail, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop N] with i hi
    have hii : i ≠ i₀ := (hi₀_lt.trans_le hi).ne'
    have hnot : ¬ i < N := not_lt.mpr hi
    simp [y_lp, yFun, hii, hnot]
  let y_c : SequenceSpace.ConvergentSeq ℝ := ⟨y_lp, hy_mem_c⟩
  have hy_norm : ‖y_c‖ = 1 := by
    change ‖y_lp‖ = 1
    apply le_antisymm
    · exact lp.norm_le_of_forall_le zero_le_one fun i ↦ by rw [Real.norm_eq_abs]; exact hy_abs_le i
    · have hk := lp.norm_apply_le_norm ENNReal.top_ne_zero y_lp i₀
      have hyi₀ : |y_lp i₀| = 1 := by simp [y_lp, yFun, hsgn_abs i₀]
      rwa [Real.norm_eq_abs, hyi₀] at hk
  let y : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 :=
    ⟨y_c, mem_sphere_zero_iff_norm.mpr hy_norm⟩
  have hdist_lt : dist x y < ε := by
    rw [Subtype.dist_eq, dist_eq_norm]
    change ‖(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - y_lp‖ < ε
    refine (lp.norm_le_of_forall_le hδ_pos.le fun i ↦ ?_).trans_lt hδ_lt_ε
    rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
    change |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i - yFun i| ≤ δ
    by_cases hii : i = i₀
    · subst hii
      have hyi : yFun i = sgn i := by simp [yFun]
      rw [hyi]
      have hxi_le := hx_le i
      dsimp only [sgn]
      split_ifs with hxi
      · rw [abs_of_nonneg hxi] at hi₀ hxi_le
        rw [abs_of_nonpos (by linarith)]
        linarith
      · push Not at hxi
        rw [abs_of_neg hxi] at hi₀ hxi_le
        rw [abs_of_nonneg (by linarith)]
        linarith
    · by_cases hiN : i < N
      · have hyi : yFun i = clampPosUnit δ ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i) := by
          simp [yFun, hii, hiN]
        rw [hyi, abs_sub_comm]
        exact (clampPosUnit_bounds hδ_pos hδ_le (hx_le i)).2.trans (by linarith)
      · have hge : N₁ ≤ i := (le_max_left _ _).trans (not_lt.mp hiN)
        have hyi : yFun i = c_tail := by simp [yFun, hii, hiN]
        rw [hyi]
        have hdistL : |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i - L| < δ / 2 := by
          simpa [Real.dist_eq] using hN₁ i hge
        have htri := abs_sub_le ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i) L c_tail
        rw [abs_sub_comm L c_tail] at htri
        linarith [hc_tail.2]
  let idxSet : Finset ℕ := (Finset.range (N + 1)).erase i₀
  let S : Finset ℝ := idxSet.image (fun i ↦ |yFun i|)
  have hN_mem : N ∈ idxSet :=
    Finset.mem_erase.mpr ⟨hi₀_lt.ne', Finset.mem_range.mpr (Nat.lt_succ_self N)⟩
  have hS_ne : S.Nonempty := ⟨|yFun N|, Finset.mem_image_of_mem _ hN_mem⟩
  have hcard_pos : 0 < S.card := Finset.Nonempty.card_pos hS_ne
  let L_sort : List ℝ := S.sort (· ≥ ·)
  have hL_len : L_sort.length = S.card := Finset.length_sort _
  let r : Fin S.card → ℝ := fun k ↦ L_sort[k.1]'(by rw [hL_len]; exact k.2)
  have hr_mem : ∀ k : Fin S.card, r k ∈ S := fun k ↦
    (Finset.mem_sort (r := (· ≥ ·))).mp (List.getElem_mem _)
  have hr_bounds : ∀ k : Fin S.card, 0 < r k ∧ r k < 1 := fun k ↦ by
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (hr_mem k)
    rw [← heq]
    exact hy_abs_bounds i (Finset.mem_erase.mp hi).1
  have hr_anti : StrictAnti r := by
    intro k₁ k₂ hk
    have hsorted : L_sort.SortedGT := Finset.sortedGT_sort S
    exact (List.pairwise_iff_getElem.mp hsorted.pairwise) k₁.1 k₂.1
      (by rw [hL_len]; exact k₁.2) (by rw [hL_len]; exact k₂.2) hk
  have hy_tail : ∀ i : ℕ, N ≤ i → |yFun i| = |yFun N| := fun i hi ↦ by
    have hii : i ≠ i₀ := (hi₀_lt.trans_le hi).ne'
    have hNi : N ≠ i₀ := hi₀_lt.ne'
    simp [yFun, hii, hNi, not_lt.mpr hi]
  refine ⟨y, ?_, ?_⟩
  · rwa [Metric.mem_ball, dist_comm]
  · rw [convergentSeqMPos_def, mem_subMPos_iff]
    refine ⟨S.card, i₀,
      fun k ↦ {i : ℕ | i ≠ i₀ ∧ |(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| = r k}, r,
      hcard_pos, hr_bounds, hr_anti, fun k hk ↦ hk.1 rfl,
      fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun i hi₁ hi₂ ↦
        hne (hr_anti.injective (hi₁.2.symm.trans hi₂.2)),
      ?_, ?_, fun k i hi ↦ hi.2⟩
    · intro i hii
      have hymem : |(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i| ∈ S := by
        change |yFun i| ∈ S
        by_cases hiN : i < N
        · exact Finset.mem_image_of_mem _
            (Finset.mem_erase.mpr ⟨hii, Finset.mem_range.mpr (hiN.trans (Nat.lt_succ_self N))⟩)
        · rw [hy_tail i (not_lt.mp hiN)]
          exact Finset.mem_image_of_mem _ hN_mem
      obtain ⟨j, hj_lt, hj_eq⟩ :=
        List.mem_iff_getElem.mp ((Finset.mem_sort (r := (· ≥ ·))).mpr hymem)
      exact ⟨⟨j, hL_len ▸ hj_lt⟩, hii, hj_eq.symm⟩
    · ext i
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      change |yFun i| = 1 ↔ i = i₀
      by_cases hii : i = i₀
      · subst hii
        simp only [yFun, ite_eq_left rfl, hsgn_abs i]
      · exact iff_of_false (hy_abs_bounds i hii).2.ne hii

/-- The finite-level subset $M_c$ is dense in $S_c$. -/
theorem dense_convergentSeqM : Dense convergentSeqM :=
  dense_convergentSeqMPos.mono convergentSeqMPos_subset_convergentSeqM

end DensityProofs

end Papers.arxiv_2605_06622
