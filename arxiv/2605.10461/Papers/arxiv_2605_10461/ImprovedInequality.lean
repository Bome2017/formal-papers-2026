module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyuan Qu, Chengliang Tian, Guangwu Xu,
   "A Note on Banaszczyk's Inequality", arXiv:2605.10461 (v1), https://arxiv.org/abs/2605.10461.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10461.BanaszczykInequality

/-!
# Section 3 (Part 2): Improved Banaszczyk Inequality and Improved Distinguishing Inequality

This module formalizes the second part of Section 3 (`\label{section3}`, lines 203–268) of
Hongyuan Qu, Chengliang Tian, and Guangwu Xu, *"A Note on Banaszczyk's Inequality"*
(`arXiv:2605.10461v1`):

1. **Lemma 3 (`\label{lemma3.1}`, Improved Banaszczyk inequality, lines 204–225)**:
   `gaussianSetSum_lattice_sub_one_div_le_banaszczykEpsilon`,
   `gaussianSetSum_lattice_mul_le_inv_one_sub_epsilon`,
   `improved_banaszczyk_inequality`.
2. **Corollary 2 (`\label{corollary_optimized_tight_bound}`, lines 227–233)**:
   `improved_distinguishing_inequality`.
3. **Corollary 3 (`\label{corollary_optimized_tight_bound_specific}`, Improved distinguishing
   inequality for $k \ge 1.04$ and $n \ge 500$, lines 242–254)**:
   `banaszczykEpsilon_lt_half_of_ge_500`, `inv_one_sub_banaszczykEpsilon_le_two_of_ge_500`,
   `improved_distinguishing_inequality_specific`.
4. **Remark 1 (unified form, lines 256–261), exponential improvement ratio (lines 263–267),
   and intended-domain $n \ge 500$ joint non-vacuity witness**:
   `improved_distinguishing_bound_eq_unified`, `improved_distinguishing_inequality_unified`,
   `banaszczyk_bound_ratio_eq`, `one_lt_banaszczyk_bound_ratio`,
   `exists_intended_domain_witness_ge_500`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_10461

open Complex MeasureTheory Metric Module Set Submodule
open scoped Matrix Pointwise Real RealInnerProductSpace Topology

/-! ### 1. Lemma 3: Improved Banaszczyk inequality -/

/-- First step of Lemma 3 (Section 3, line 219):
when $\lambda_1(L) \ge k c s \sqrt{n/(2\pi)}$ with $n > 0$, $s > 0$, $c \ge 1$, and $k > 1$,
$(\rho_{sc}(L) - 1) / \rho_{sc}(L) \le \epsilon = (k\sqrt{e}\,e^{-k^2/2})^n$. -/
theorem gaussianSetSum_lattice_sub_one_div_le_banaszczykEpsilon {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s c k : ℝ} (hs : 0 < s) (hc : 1 ≤ c) (hk : 1 < k)
    (hlam : k * c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)) ≤ successiveMinimum L ⟨0, hn⟩) :
    (gaussianSetSum (s * c) (L : Set (EuclideanSpace ℝ (Fin n))) - 1) /
      gaussianSetSum (s * c) (L : Set (EuclideanSpace ℝ (Fin n))) ≤
    banaszczykEpsilon n k := by
  have hsc : 0 < s * c := mul_pos hs (zero_lt_one.trans_le hc)
  set R := k * (s * c) * Real.sqrt ((n : ℝ) / (2 * Real.pi))
  have hR_eq : R = k * c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)) := by simp only [R]; ring
  have hR_pos : 0 < R := by
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hk0 : 0 < k := zero_lt_one.trans hk
    positivity
  have hdiff : (L : Set (EuclideanSpace ℝ (Fin n))) \ Metric.ball 0 R =
      (L : Set (EuclideanSpace ℝ (Fin n))) \ {0} :=
    diff_ball_eq_diff_singleton_zero_of_le_successiveMinimum_zero hn L hR_pos (hR_eq ▸ hlam)
  have hsplit : gaussianSetSum (s * c) ((L : Set (EuclideanSpace ℝ (Fin n))) \ {0}) =
      gaussianSetSum (s * c) (L : Set (EuclideanSpace ℝ (Fin n))) - 1 := by
    set S₀ : Set (EuclideanSpace ℝ (Fin n)) := (L : Set (EuclideanSpace ℝ (Fin n))) \ {0}
    have hunion : S₀ ∪ {(0 : EuclideanSpace ℝ (Fin n))} =
        (L : Set (EuclideanSpace ℝ (Fin n))) :=
      Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr L.zero_mem)
    have hdisj : Disjoint S₀ {(0 : EuclideanSpace ℝ (Fin n))} := Set.disjoint_sdiff_left
    have hsub : S₀ ⊆ latticeCoset L 0 := by
      rw [latticeCoset_zero]; exact Set.sdiff_subset
    have hsum_S₀ : Summable (fun u : S₀ ↦ gaussianVec (s * c) (u : EuclideanSpace ℝ (Fin n))) :=
      summable_gaussianVec_of_subset_latticeCoset L hsc hsub
    have hsum_0 : Summable (fun u :
        ({(0 : EuclideanSpace ℝ (Fin n))} : Set (EuclideanSpace ℝ (Fin n))) ↦
        gaussianVec (s * c) (u : EuclideanSpace ℝ (Fin n))) :=
      (Set.finite_singleton (0 : EuclideanSpace ℝ (Fin n))).summable (gaussianVec (s * c))
    have htsum := Summable.tsum_union_of_disjoint (f := gaussianVec (s * c)) hdisj hsum_S₀ hsum_0
    rw [hunion, tsum_singleton 0 (gaussianVec (s * c)), gaussianVec_zero] at htsum
    rw [gaussianSetSum_def, gaussianSetSum_def]
    linarith
  have hban := banaszczyk_inequality_lattice L hsc hk.le
  rw [← banaszczykFactor_def, ← banaszczykEpsilon_def] at hban
  rwa [hdiff, hsplit] at hban

/-- Second step of Lemma 3 (Section 3, line 221):
when $\lambda_1(L) \ge k c s \sqrt{n/(2\pi)}$ with $n > 0$, $s > 0$, $c \ge 1$, and $k > 1$,
$\rho_{sc}(L) \le \frac{1}{1 - \epsilon}$. -/
theorem gaussianSetSum_lattice_mul_le_inv_one_sub_epsilon {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s c k : ℝ} (hs : 0 < s) (hc : 1 ≤ c) (hk : 1 < k)
    (hlam : k * c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)) ≤ successiveMinimum L ⟨0, hn⟩) :
    gaussianSetSum (s * c) (L : Set (EuclideanSpace ℝ (Fin n))) ≤
      1 / (1 - banaszczykEpsilon n k) := by
  have hsc : 0 < s * c := mul_pos hs (zero_lt_one.trans_le hc)
  have hpos : 0 < gaussianSetSum (s * c) (L : Set (EuclideanSpace ℝ (Fin n))) :=
    gaussianSetSum_lattice_pos L hsc
  have heps : banaszczykEpsilon n k < 1 := banaszczykEpsilon_lt_one hn hk
  have hstep := gaussianSetSum_lattice_sub_one_div_le_banaszczykEpsilon hn L hs hc hk hlam
  rw [div_le_iff₀ hpos] at hstep
  rw [le_div_iff₀ (sub_pos.mpr heps)]
  linarith

/-- **Lemma 3 (`\label{lemma3.1}`, Improved Banaszczyk inequality, lines 204–225)**:
for any full discrete lattice $L \subset \mathbb{R}^n$ ($n > 0$), $s > 0$, $c \ge 1$, $k > 1$, and
$\bm{t} \in \mathbb{R}^n$, if $\lambda_1(L) \ge k c s \sqrt{n/(2\pi)}$, then
$$\rho_s\left((L + \bm{t}) \setminus \mathcal{B}(\bm{0}, c s \sqrt{n/(2\pi)})\right)
  \le \frac{(e^{1 - c^2})^{n/2}}{1 - \epsilon},$$
where $\epsilon = (k\sqrt{e}\,e^{-k^2/2})^n$. -/
theorem improved_banaszczyk_inequality {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s c k : ℝ} (hs : 0 < s) (hc : 1 ≤ c) (hk : 1 < k)
    (hlam : k * c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)) ≤ successiveMinimum L ⟨0, hn⟩)
    (t : EuclideanSpace ℝ (Fin n)) :
    gaussianSetSum s
      (latticeCoset L t \ Metric.ball 0 (c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)))) ≤
    (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2) / (1 - banaszczykEpsilon n k) := by
  have hsc : 0 < s * c := mul_pos hs (zero_lt_one.trans_le hc)
  have hexp_eq : Real.exp (-((c ^ 2 - 1) / 2) * (n : ℝ)) =
      (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2) := by
    rw [← Real.exp_mul]; congr 1; ring
  calc gaussianSetSum s
        (latticeCoset L t \ Metric.ball 0 (c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi))))
      ≤ Real.exp (-((c ^ 2 - 1) / 2) * (n : ℝ)) *
          gaussianSetSum (s * c) (latticeCoset L t) :=
        gaussianSetSum_latticeCoset_diff_ball_le_mul_gaussianSetSum L hs hc t
    _ ≤ (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2) *
          gaussianSetSum (s * c) (L : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [hexp_eq]
        exact mul_le_mul_of_nonneg_left (gaussianSetSum_latticeCoset_le L hsc t) (by positivity)
    _ ≤ (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2) * (1 / (1 - banaszczykEpsilon n k)) :=
        mul_le_mul_of_nonneg_left
          (gaussianSetSum_lattice_mul_le_inv_one_sub_epsilon hn L hs hc hk hlam) (by positivity)
    _ = (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2) / (1 - banaszczykEpsilon n k) :=
        mul_one_div _ _

/-! ### 2. Corollaries 2 & 3, Remark 1, and intended-domain non-vacuity -/

/-- **Corollary 2 (`\label{corollary_optimized_tight_bound}`, lines 227–233)**:
for any full discrete lattice $L \subset \mathbb{R}^n$ ($n > 0$), $s > 0$, $c \ge 1$, $k > 1$, and
$\bm{x} \in \mathbb{R}^n$ with $r_{\bm{x}} = \mathrm{dist}(\bm{x}, L) \ge c s \sqrt{n/(2\pi)}$ and
$\lambda_1(L) \ge k c s \sqrt{n/(2\pi)}$,
$$\rho_s(r_{\bm{x}}) \le \frac{\rho_s(L + \bm{x})}{\rho_s(L)}
  \le \frac{(e^{1 - c^2})^{n/2}}{1 - \epsilon},$$
where $\epsilon = (k\sqrt{e}\,e^{-k^2/2})^n$. -/
theorem improved_distinguishing_inequality {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s c k : ℝ} (hs : 0 < s) (hc : 1 ≤ c) (hk : 1 < k)
    (x : EuclideanSpace ℝ (Fin n))
    (hr : c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)) ≤ latticeDist L x)
    (hlam : k * c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)) ≤ successiveMinimum L ⟨0, hn⟩) :
    gaussianScalar s (latticeDist L x) ≤
      gaussianSetSum s (latticeCoset L x) /
        gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) ∧
    gaussianSetSum s (latticeCoset L x) /
      gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) ≤
    (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2) / (1 - banaszczykEpsilon n k) := by
  refine ⟨distinguishing_inequality_lower L hs x, ?_⟩
  have h1le : 1 ≤ gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) :=
    one_le_gaussianSetSum_lattice L hs
  have hdiv_le : gaussianSetSum s (latticeCoset L x) /
      gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) ≤
      gaussianSetSum s (latticeCoset L x) :=
    div_le_self (gaussianSetSum_nonneg s _) h1le
  refine hdiv_le.trans ?_
  have hlem3 := improved_banaszczyk_inequality hn L hs hc hk hlam x
  rwa [latticeCoset_diff_ball_eq_self L x hr] at hlem3

/-- Numerical decay bound in the proof of Corollary 3 (Section 3, lines 249–252):
when $k \ge 1.04$ and $n \ge 500$,
$\epsilon = \left(k\sqrt{e}\,e^{-k^2/2}\right)^n < 1/2$. -/
theorem banaszczykEpsilon_lt_half_of_ge_500 {n : ℕ} (hn : 500 ≤ n)
    {k : ℝ} (hk : (104 / 100 : ℝ) ≤ k) :
    banaszczykEpsilon n k < 1 / 2 := by
  have hk1 : 1 ≤ (104 / 100 : ℝ) := by norm_num
  have hbf_mono : banaszczykFactor k ≤ banaszczykFactor (104 / 100) :=
    antitoneOn_banaszczykFactor hk1 (hk1.trans hk) hk
  have h104_le_exp : (104 / 100 : ℝ) ≤ Real.exp (393 / 10000) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 393 / 10000) 3
    have hval : (104 / 100 : ℝ) ≤
        ∑ i ∈ Finset.range 3, (393 / 10000 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    exact hval.trans hsum
  have hbf_104 : banaszczykFactor (104 / 100) ≤ Real.exp (-3 / 2000) := by
    rw [banaszczykFactor_eq_mul_exp]
    have harg : ((1 : ℝ) - (104 / 100 : ℝ) ^ 2) / 2 = -(408 / 10000 : ℝ) := by norm_num
    rw [harg]
    calc (104 / 100 : ℝ) * Real.exp (-(408 / 10000 : ℝ))
        ≤ Real.exp (393 / 10000) * Real.exp (-(408 / 10000 : ℝ)) :=
          mul_le_mul_of_nonneg_right h104_le_exp (Real.exp_pos _).le
      _ = Real.exp (-3 / 2000) := by rw [← Real.exp_add]; congr 1; norm_num
  have hbf_k : banaszczykFactor k ≤ Real.exp (-3 / 2000) := hbf_mono.trans hbf_104
  have hbf_nn : 0 ≤ banaszczykFactor k := banaszczykFactor_nonneg (by linarith)
  have hexp_34 : (2 : ℝ) < Real.exp (3 / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
    have hval : (2 : ℝ) <
        ∑ i ∈ Finset.range 3, (3 / 4 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    exact hval.trans_le hsum
  have hexp_prod : Real.exp (-(3 / 4 : ℝ)) * Real.exp (3 / 4) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_neg_34 : Real.exp (-(3 / 4 : ℝ)) < 1 / 2 := by
    have hpos : 0 < Real.exp (-(3 / 4 : ℝ)) := Real.exp_pos _
    nlinarith
  have hn_real : (500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [banaszczykEpsilon_def]
  calc (banaszczykFactor k) ^ n
      ≤ (Real.exp (-3 / 2000)) ^ n := pow_le_pow_left₀ hbf_nn hbf_k n
    _ = Real.exp ((n : ℝ) * (-3 / 2000)) := (Real.exp_nat_mul (-3 / 2000) n).symm
    _ ≤ Real.exp (-(3 / 4 : ℝ)) := by
        rw [Real.exp_le_exp]
        linarith
    _ < 1 / 2 := hexp_neg_34

/-- For $n \ge 500$ and $k \ge 1.04$, $\frac{1}{1 - \epsilon} \le 2$. -/
theorem inv_one_sub_banaszczykEpsilon_le_two_of_ge_500 {n : ℕ} (hn : 500 ≤ n)
    {k : ℝ} (hk : (104 / 100 : ℝ) ≤ k) :
    1 / (1 - banaszczykEpsilon n k) ≤ 2 := by
  have hlt := banaszczykEpsilon_lt_half_of_ge_500 hn hk
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- **Corollary 3 (`\label{corollary_optimized_tight_bound_specific}`,
Improved distinguishing inequality, lines 242–254)**:
for any full discrete lattice $L \subset \mathbb{R}^n$ in dimension $n \ge 500$, $s > 0$,
$c \ge 1$, $k \ge 1.04$, and $\bm{x} \in \mathbb{R}^n$ with
$r_{\bm{x}} = \mathrm{dist}(\bm{x}, L) \ge c s \sqrt{n/(2\pi)}$ and
$\lambda_1(L) \ge k c s \sqrt{n/(2\pi)}$,
$$\rho_s(r_{\bm{x}}) \le \frac{\rho_s(L + \bm{x})}{\rho_s(L)}
  \le 2\left(e^{1 - c^2}\right)^{n/2}.$$ -/
theorem improved_distinguishing_inequality_specific {n : ℕ} (hn : 500 ≤ n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s c k : ℝ} (hs : 0 < s) (hc : 1 ≤ c) (hk : (104 / 100 : ℝ) ≤ k)
    (x : EuclideanSpace ℝ (Fin n))
    (hr : c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)) ≤ latticeDist L x)
    (hlam : k * c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)) ≤
      successiveMinimum L ⟨0, by omega⟩) :
    gaussianScalar s (latticeDist L x) ≤
      gaussianSetSum s (latticeCoset L x) /
        gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) ∧
    gaussianSetSum s (latticeCoset L x) /
      gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) ≤
    2 * (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2) := by
  have hn0 : 0 < n := by omega
  have hk1 : 1 < k := by linarith
  obtain ⟨hlow, hupp⟩ := improved_distinguishing_inequality hn0 L hs hc hk1 x hr hlam
  refine ⟨hlow, hupp.trans ?_⟩
  rw [div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_one_sub_banaszczykEpsilon_le_two_of_ge_500 hn hk)
    (by positivity)

/-- **Remark 1, algebraic identity (lines 256–258)**:
with $r = s\sqrt{n/(2\pi)}$, for any $s > 0$,
$2(e^{1 - c^2})^{n/2} = 2 e^{n/2} e^{\frac{\pi}{s^2}(r_{\bm{x}}^2 - r^2 c^2)}
  \rho_s(r_{\bm{x}})$. -/
theorem improved_distinguishing_bound_eq_unified {n : ℕ} {s : ℝ} (hs : 0 < s)
    (c r_x : ℝ) :
    2 * (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2) =
      2 * Real.exp ((n : ℝ) / 2) *
        Real.exp (Real.pi / s ^ 2 * (r_x ^ 2 - (banaszczykRadius n s) ^ 2 * c ^ 2)) *
        gaussianScalar s r_x := by
  rw [← Real.exp_mul, gaussianScalar_def, mul_assoc (2 : ℝ), mul_assoc (2 : ℝ),
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  rw [banaszczykRadius_sq]
  have hpi0 : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hs.ne', hpi0]
  ring

/-- **Remark 1, unified two-sided distinguishing inequality (lines 256–261)**:
under the hypotheses of Corollary 3 ($n \ge 500$, $s > 0$, $c \ge 1$, $k \ge 1.04$,
$r_{\bm{x}} \ge c r$, $\lambda_1(L) \ge k c r$ where $r = s\sqrt{n/(2\pi)}$),
$$\rho_s(r_{\bm{x}}) \le \frac{\rho_s(L + \bm{x})}{\rho_s(L)}
  \le 2 e^{n/2} e^{\frac{\pi}{s^2}(r_{\bm{x}}^2 - r^2 c^2)} \rho_s(r_{\bm{x}}).$$ -/
theorem improved_distinguishing_inequality_unified {n : ℕ} (hn : 500 ≤ n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s c k : ℝ} (hs : 0 < s) (hc : 1 ≤ c) (hk : (104 / 100 : ℝ) ≤ k)
    (x : EuclideanSpace ℝ (Fin n))
    (hr : c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)) ≤ latticeDist L x)
    (hlam : k * c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)) ≤
      successiveMinimum L ⟨0, by omega⟩) :
    gaussianScalar s (latticeDist L x) ≤
      gaussianSetSum s (latticeCoset L x) /
        gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) ∧
    gaussianSetSum s (latticeCoset L x) /
      gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) ≤
    2 * Real.exp ((n : ℝ) / 2) *
      Real.exp (Real.pi / s ^ 2 *
        ((latticeDist L x) ^ 2 - (banaszczykRadius n s) ^ 2 * c ^ 2)) *
      gaussianScalar s (latticeDist L x) := by
  obtain ⟨hlow, hupp⟩ := improved_distinguishing_inequality_specific hn L hs hc hk x hr hlam
  refine ⟨hlow, hupp.trans_eq (improved_distinguishing_bound_eq_unified hs c (latticeDist L x))⟩

/-- **Exponential improvement ratio (Section 3, lines 263–267)**:
$$\frac{\left(c\sqrt{e}\,e^{-c^2/2}\right)^n}{2\left(e^{1 - c^2}\right)^{n/2}} = \frac{c^n}{2}.$$ -/
theorem banaszczyk_bound_ratio_eq (n : ℕ) (c : ℝ) :
    (c * Real.sqrt (Real.exp 1) * Real.exp (-c ^ 2 / 2)) ^ n /
      (2 * (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2)) = c ^ n / 2 := by
  rw [← banaszczykFactor_def, banaszczykFactor_pow_eq_rpow]
  have hpos : (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2) ≠ 0 := by positivity
  field_simp [hpos]

/-- For $c > 1$, the ratio $c^n / 2$ grows exponentially and exceeds $1$ whenever $c^n > 2$. -/
theorem one_lt_banaszczyk_bound_ratio {n : ℕ} {c : ℝ} (hc : 2 < c ^ n) :
    1 < (c * Real.sqrt (Real.exp 1) * Real.exp (-c ^ 2 / 2)) ^ n /
      (2 * (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2)) := by
  rw [banaszczyk_bound_ratio_eq]
  linarith

/-- **Intended-domain $n \ge 500$ non-vacuity witness**:
for every dimension $n \ge 500$, the standard integer lattice
$L = \mathbb{Z}^n \subset \mathbb{R}^n$ with $s = \frac{1}{4}\sqrt{2\pi / n}$,
$c = 6/5 > 1$, $k = 1.04$, and $\bm{x} = \frac{1}{2}\bm{e}_0$ jointly satisfies all
hypotheses and conclusions of Lemma 3, Corollary 2, Corollary 3, and Remark 1. -/
theorem exists_intended_domain_witness_ge_500 {n : ℕ} (hn : 500 ≤ n) :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L) (s c k : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      0 < s ∧ 1 < c ∧ (104 / 100 : ℝ) ≤ k ∧
      c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)) ≤ latticeDist L x ∧
      k * c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)) ≤
        successiveMinimum L ⟨0, by omega⟩ ∧
      gaussianScalar s (latticeDist L x) ≤
        gaussianSetSum s (latticeCoset L x) /
          gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) ∧
      gaussianSetSum s (latticeCoset L x) /
        gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) ≤
      2 * (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2) := by
  have hn0 : 0 < n := by omega
  set L := (1 : Matrix (Fin n) (Fin n) ℝ).euclideanColLattice
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 := by simp
  have : DiscreteTopology L := Matrix.discreteTopology_euclideanColLattice h1
  have : IsZLattice ℝ L := Matrix.isZLattice_euclideanColLattice h1
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) / (2 * Real.pi)) := by
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    positivity
  set s : ℝ := (1 / 4 : ℝ) / Real.sqrt ((n : ℝ) / (2 * Real.pi))
  set c : ℝ := 6 / 5
  set k : ℝ := 104 / 100
  set x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn0⟩ (1 / 2 : ℝ)
  have hs : 0 < s := div_pos (by norm_num) hsqrt_pos
  have hs_mul : s * Real.sqrt ((n : ℝ) / (2 * Real.pi)) = 1 / 4 :=
    div_mul_cancel₀ (1 / 4 : ℝ) hsqrt_pos.ne'
  have hx_eq : x = EuclideanSpace.single ⟨0, hn0⟩ ((1 / 2 : ℝ) + ((0 : ℤ) : ℝ)) := by
    simp [x]
  have hdist : latticeDist L x = 1 / 2 := by
    rw [hx_eq]
    exact latticeDist_euclideanColLattice_one_single_half_add_int hn0 0
  have hlam1 : successiveMinimum L ⟨0, hn0⟩ = 1 := by
    rw [successiveMinimum_def]
    simpa using Matrix.successiveMin_zero_euclideanColLattice_one hn0
  have hr : c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)) ≤ latticeDist L x := by
    rw [mul_assoc, hs_mul, hdist]; norm_num [c]
  have hlam : k * c * s * Real.sqrt ((n : ℝ) / (2 * Real.pi)) ≤
      successiveMinimum L ⟨0, hn0⟩ := by
    rw [mul_assoc (k * c), hs_mul, hlam1]; norm_num [k, c]
  obtain ⟨hlow, hupp⟩ :=
    improved_distinguishing_inequality_specific hn L hs (by norm_num [c]) (by norm_num [k])
      x hr hlam
  exact ⟨L, inferInstance, inferInstance, s, c, k, x, hs, by norm_num [c], by norm_num [k],
    hr, hlam, hlow, hupp⟩

end Papers.arxiv_2605_10461
