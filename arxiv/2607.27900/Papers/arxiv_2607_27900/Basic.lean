module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. S. T. Long, N. M. Nam, T. H. Tai, C.
   Tammer, "The Existence and Stability of Generalized Multi-Source Weber Problems",
   arXiv:2607.27900, https://arxiv.org/abs/2607.27900. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.MinimalTime
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Preliminaries and Auxiliary Properties of Minimal Time Functions

Foundational definitions and auxiliary lemmas for the generalized multi-source Weber problem with
set-valued targets measured by minimal time functions in Euclidean space $\mathbb{R}^d$, formalized
from V. S. T. Long, N. M. Nam, T. H. Tai, and C. Tammer, *The Existence and Stability of
Generalized Multi-Source Weber Problems* (`arXiv:2607.27900`).

## Main declarations

- `Papers.arxiv_2607_27900.Euclid`, `Papers.arxiv_2607_27900.CenterSpace`,
  `Papers.arxiv_2607_27900.CompactTarget`: canonical Euclidean, multi-center product, and
  nonempty-compact hyperspace carriers.
- `Papers.arxiv_2607_27900.polarSet`, `Papers.arxiv_2607_27900.setNorm`: Euclidean polar set
  $F^\circ$ and supremum norm $\|S\|$.
- `Papers.arxiv_2607_27900.minTime`, `Papers.arxiv_2607_27900.minTimePt`,
  `Papers.arxiv_2607_27900.minkowskiGauge`: minimal time function $T_F(x, \Omega)$, point-target
  minimal time $T_F(x, \omega)$, and Minkowski gauge $\rho_F(x)$.
- `Papers.arxiv_2607_27900.weberObj`, `Papers.arxiv_2607_27900.optimalValue`,
  `Papers.arxiv_2607_27900.globalSolSet`: objective function $f_k$, optimal value, and global
  solution set $S_k$.
- `Papers.arxiv_2607_27900.minTime_eq_sInf_gauge`,
  `Papers.arxiv_2607_27900.minTime_eq_sInf_minTimePt`,
  `Papers.arxiv_2607_27900.minTimePt_div_setNorm_polarSet_le`,
  `Papers.arxiv_2607_27900.norm_sub_le_setNorm_mul_minTimePt`,
  `Papers.arxiv_2607_27900.minTimePt_le_mul_minTimePt`,
  `Papers.arxiv_2607_27900.minTime_eq_zero_iff`,
  `Papers.arxiv_2607_27900.convexOn_minTime`,
  `Papers.arxiv_2607_27900.lipschitzWith_minTime`,
  `Papers.arxiv_2607_27900.minTimePt_triangle`,
  `Papers.arxiv_2607_27900.enlargement`,
  `Papers.arxiv_2607_27900.isCompact_enlargement`: auxiliary properties of $T_F$ and
  compactness of sublevel enlargements $\Omega[r]$.

## Source correspondence

Anchored to `LNTT-Weber_problem-260423.tex` (`arXiv:2607.27900`):
- Section 2:
  - `\label{T_definition}` (`\eqref{minimaltime}`): `minTime`, `minTime_def`, `minTime_apply`.
  - `\label{T_remark}`: `minTime_nonneg`, `minTimePt`, `minTimePt_eq_minTime_singleton`,
    `minTime_closedBall_one_eq_infDist`.
  - `\label{rho_definition}` (`\eqref{gauge}`): `minkowskiGauge`, `minkowskiGauge_def`.
  - `\eqref{Generalized_Multi_Source_Weber_Problem}` &
    `\eqref{Generalized_ Multi_Source_Weber_Problem_Solutions}`: `weberObj`, `weberObj_def`,
    `optimalValue`, `optimalValue_def`, `globalSolSet`, `globalSolSet_def`, `mem_globalSolSet_iff`.
- Section 3:
  - `\label{T_rho_relationship}` (`\eqref{T_rho_relationship_1}`, `\eqref{T_rho_relationship_2}`):
    `minTime_eq_sInf_gauge`, `minTimePt_eq_gauge`, `minTime_eq_sInf_minTimePt`,
    `exists_mem_minTime_eq`.
  - `\label{T_lemma}` (`\eqref{a}`, `\eqref{b}`): `setNorm_pos`, `setNorm_polarSet_pos`,
    `minTimePt_div_setNorm_polarSet_le`, `norm_sub_le_setNorm_mul_minTimePt`,
    `minTimePt_le_mul_minTimePt`.
  - `\label{Preliminaries_2}` (a)–(d): `minTime_eq_zero_iff`, `convexOn_minTime`,
    `lipschitzWith_minTime`, `minTimePt_triangle`.
  - `\label{G.O.Solution_1}` (`\eqref{enlargement}`): `enlargement`, `enlargement_def`,
    `mem_enlargement_iff`, `isCompact_enlargement`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_27900

open Filter Set Topology
open scoped Pointwise NNReal

/-! ### 1. Canonical Carriers, Polar Sets, and Set Norms -/

/-- The ambient $d$-dimensional Euclidean space $\mathbb{R}^d$. -/
abbrev Euclid (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The product Euclidean space $(\mathbb{R}^d)^k$ of $k$-tuples of centers, equipped with the
$L^2$ product norm $\|(x^1, \dots, x^k)\| = \left(\sum_{j=1}^k \|x^j\|^2\right)^{1/2}$. -/
abbrev CenterSpace (d k : ℕ) := PiLp 2 (fun _ : Fin k ↦ Euclid d)

/-- The hyperspace $\mathcal{K}$ of nonempty compact subsets of $\mathbb{R}^d$, endowed with the
Hausdorff metric $d_{\mathcal{K}}$. -/
abbrev CompactTarget (d : ℕ) := TopologicalSpace.NonemptyCompacts (Euclid d)

/-- The Euclidean polar set $F^\circ = \{y \in \mathbb{R}^d \mid \forall x \in F,\,
\langle y, x \rangle \le 1\}$. -/
def polarSet {d : ℕ} (F : Set (Euclid d)) : Set (Euclid d) :=
  {y : Euclid d | ∀ x ∈ F, @inner ℝ _ _ y x ≤ 1}

/-- Definitional unfolding of `polarSet`. -/
theorem polarSet_def {d : ℕ} (F : Set (Euclid d)) :
    polarSet F = {y : Euclid d | ∀ x ∈ F, @inner ℝ _ _ y x ≤ 1} := rfl

/-- Membership characterization for `polarSet`. -/
@[simp, grind =]
theorem mem_polarSet_iff {d : ℕ} {F : Set (Euclid d)} {y : Euclid d} :
    y ∈ polarSet F ↔ ∀ x ∈ F, @inner ℝ _ _ y x ≤ 1 := Iff.rfl

/-- Correspondence between `polarSet F` and `VariationalAnalysis.oneSidedPolar F` via Riesz
duality. -/
theorem mem_polarSet_iff_toDual_mem_oneSidedPolar {d : ℕ} {F : Set (Euclid d)}
    {y : Euclid d} :
    y ∈ polarSet F ↔
      InnerProductSpace.toDual ℝ (Euclid d) y ∈ VariationalAnalysis.oneSidedPolar F := by
  simp only [mem_polarSet_iff, VariationalAnalysis.mem_oneSidedPolar_iff,
    InnerProductSpace.toDual_apply_apply]

/-- The supremum norm $\|S\| = \sup \{\|x\| \mid x \in S\}$ of a subset
$S \subseteq \mathbb{R}^d$. -/
noncomputable def setNorm {d : ℕ} (S : Set (Euclid d)) : ℝ :=
  sSup (norm '' S)

/-- Definitional unfolding of `setNorm`. -/
theorem setNorm_def {d : ℕ} (S : Set (Euclid d)) :
    setNorm S = sSup (norm '' S) := rfl

/-- For any nonempty set `S`, `0 ≤ setNorm S`. -/
theorem setNorm_nonneg {d : ℕ} {S : Set (Euclid d)} (hS : S.Nonempty) : 0 ≤ setNorm S := by
  obtain ⟨_, _⟩ := hS
  exact Real.sSup_nonneg (by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg y)

/-- For any bounded set `S` and `x ∈ S`, `‖x‖ ≤ setNorm S`. -/
theorem norm_le_setNorm {d : ℕ} {S : Set (Euclid d)} (hS : Bornology.IsBounded S)
    {x : Euclid d} (hx : x ∈ S) : ‖x‖ ≤ setNorm S := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : Euclid d)
  have hbdd : BddAbove (norm '' S) := by
    refine ⟨max R 0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (mem_closedBall_zero_iff.1 (hR hy)).trans (le_max_left R 0)
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- Upper bound for `setNorm S` from a pointwise bound on nonempty `S`. -/
theorem setNorm_le {d : ℕ} {S : Set (Euclid d)} (hS : S.Nonempty) {C : ℝ}
    (hC : ∀ x ∈ S, ‖x‖ ≤ C) : setNorm S ≤ C :=
  csSup_le (hS.image norm) (by rintro _ ⟨x, hx, rfl⟩; exact hC x hx)

/-- In nontrivial Euclidean space $\mathbb{R}^d$ (`[NeZero d]`), an admissible dynamics set
$F$ satisfies $\|F\| > 0$. -/
theorem setNorm_pos {d : ℕ} [NeZero d] {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) : 0 < setNorm F := by
  have hnhds : F ∈ 𝓝 (0 : Euclid d) := mem_interior_iff_mem_nhds.1 hF.2.2.2
  obtain ⟨r, hrpos, hr⟩ := Metric.mem_nhds_iff.1 hnhds
  let v : Euclid d := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  let w : Euclid d := (r / 2) • v
  have hw_norm : ‖w‖ = r / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hv, mul_one]
  have hw_mem : w ∈ F := hr (by rw [mem_ball_zero_iff, hw_norm]; linarith)
  have hle : ‖w‖ ≤ setNorm F := norm_le_setNorm hF.2.1 hw_mem
  linarith

/-- Under `IsAdmissibleDynamics F`, the polar set $F^\circ$ is compact in $\mathbb{R}^d$. -/
theorem isCompact_polarSet {d : ℕ} {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) : IsCompact (polarSet F) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨?_, ?_⟩
  · have heq : polarSet F = ⋂ x ∈ F, (fun y : Euclid d ↦ @inner ℝ _ _ y x) ⁻¹' Set.Iic 1 := by
      ext y; simp
    rw [heq]
    exact isClosed_biInter fun x _ ↦
      isClosed_Iic.preimage (continuous_id.inner continuous_const)
  · have hnhds : F ∈ 𝓝 (0 : Euclid d) := mem_interior_iff_mem_nhds.1 hF.2.2.2
    obtain ⟨r, hrpos, hr⟩ := Metric.mem_nhds_iff.1 hnhds
    refine (Metric.isBounded_iff_subset_closedBall (0 : Euclid d)).2 ⟨2 / r, fun y hy ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    by_cases hy0 : y = 0
    · subst hy0; simp only [norm_zero]; positivity
    · have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy0
      let x : Euclid d := (r / (2 * ‖y‖)) • y
      have hxnorm : ‖x‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hcalc : r / (2 * ‖y‖) * ‖y‖ = r / 2 := by field_simp
        linarith
      have hxmem : x ∈ F := hr (mem_ball_zero_iff.2 hxnorm)
      have hinner : @inner ℝ _ _ y x ≤ 1 := hy x hxmem
      rw [inner_smul_right, real_inner_self_eq_norm_sq] at hinner
      have hmul : (r / 2) * ‖y‖ ≤ 1 := by
        have hcalc : r / (2 * ‖y‖) * ‖y‖ ^ 2 = (r / 2) * ‖y‖ := by field_simp
        linarith
      rw [le_div_iff₀' hrpos]
      linarith

/-- In nontrivial Euclidean space $\mathbb{R}^d$ (`[NeZero d]`), an admissible dynamics set
$F$ satisfies $\|F^\circ\| > 0$. -/
theorem setNorm_polarSet_pos {d : ℕ} [NeZero d] {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) : 0 < setNorm (polarSet F) := by
  obtain ⟨R, hR⟩ := hF.2.1.subset_closedBall (0 : Euclid d)
  let R₁ : ℝ := max R 1
  have hR₁pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hFR₁ : F ⊆ Metric.closedBall (0 : Euclid d) R₁ :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  let v : Euclid d := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  let y : Euclid d := R₁⁻¹ • v
  have hymem : y ∈ polarSet F := by
    intro x hx
    have hxnorm : ‖x‖ ≤ R₁ := mem_closedBall_zero_iff.1 (hFR₁ hx)
    calc @inner ℝ _ _ y x
        ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
      _ = R₁⁻¹ * ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR₁pos.le), hv, mul_one]
      _ ≤ R₁⁻¹ * R₁ := mul_le_mul_of_nonneg_left hxnorm (inv_nonneg.2 hR₁pos.le)
      _ = 1 := inv_mul_cancel₀ hR₁pos.ne'
  have hynorm : ‖y‖ = R₁⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR₁pos.le), hv, mul_one]
  have hle : ‖y‖ ≤ setNorm (polarSet F) := norm_le_setNorm (isCompact_polarSet hF).isBounded hymem
  have hpos : 0 < R₁⁻¹ := inv_pos.2 hR₁pos
  linarith

/-! ### 2. Minimal Time Function, Minkowski Gauge, and Problem Formulation -/

/-- The minimal time function $T_F(x, \Omega) = \inf \{t \ge 0 \mid (x + tF) \cap \Omega \neq
\emptyset\}$ for a dynamics set $F \subseteq \mathbb{R}^d$ and nonempty compact target
$\Omega \in \mathcal{K}$. -/
noncomputable def minTime {d : ℕ} (F : Set (Euclid d)) (Ω : CompactTarget d)
    (x : Euclid d) : ℝ :=
  VariationalAnalysis.minimalTime F (Ω : Set (Euclid d)) x

/-- Definitional unfolding of `minTime`. -/
theorem minTime_def {d : ℕ} (F : Set (Euclid d)) (Ω : CompactTarget d) :
    minTime F Ω = fun x ↦ VariationalAnalysis.minimalTime F (Ω : Set (Euclid d)) x := rfl

/-- Pointwise evaluation of `minTime`. -/
theorem minTime_apply {d : ℕ} (F : Set (Euclid d)) (Ω : CompactTarget d) (x : Euclid d) :
    minTime F Ω x = VariationalAnalysis.minimalTime F (Ω : Set (Euclid d)) x := rfl

/-- The minimal time function is always nonnegative. -/
theorem minTime_nonneg {d : ℕ} (F : Set (Euclid d)) (Ω : CompactTarget d) (x : Euclid d) :
    0 ≤ minTime F Ω x :=
  VariationalAnalysis.minimalTime_nonneg F (Ω : Set (Euclid d)) x

/-- The point-target minimal time function $T_F(x, \omega) := T_F(x, \{\omega\})$. -/
noncomputable def minTimePt {d : ℕ} (F : Set (Euclid d)) (ω x : Euclid d) : ℝ :=
  VariationalAnalysis.minimalTime F {ω} x

/-- `minTimePt F ω x` coincides with `minTime F {ω} x`. -/
theorem minTimePt_eq_minTime_singleton {d : ℕ} (F : Set (Euclid d)) (ω x : Euclid d) :
    minTimePt F ω x = minTime F ({ω} : CompactTarget d) x := rfl

/-- When $F = \mathbb{B}[0; 1]$, $T_F(x, \Omega)$ recovers the Euclidean distance
$\mathrm{dist}(x, \Omega)$. -/
theorem minTime_closedBall_one_eq_infDist {d : ℕ} (Ω : CompactTarget d) (x : Euclid d) :
    minTime (Metric.closedBall (0 : Euclid d) 1) Ω x =
      Metric.infDist x (Ω : Set (Euclid d)) :=
  VariationalAnalysis.minimalTime_closedBall_one_eq_infDist (Ω : Set (Euclid d)) x

/-- The Minkowski gauge function $\rho_F(x) = \inf \{t \ge 0 \mid x \in tF\}$. -/
noncomputable def minkowskiGauge {d : ℕ} (F : Set (Euclid d)) (x : Euclid d) : ℝ :=
  gauge F x

/-- Definitional unfolding of `minkowskiGauge`. -/
theorem minkowskiGauge_def {d : ℕ} (F : Set (Euclid d)) :
    minkowskiGauge F = gauge F := rfl

/-- The generalized multi-source Weber objective function
$f_k(x, \Omega) = \sum_{i=1}^m \min_{j=1,\dots,k} T_F(x^j, \Omega^i)$. -/
noncomputable def weberObj {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (x : CenterSpace d k) : ℝ :=
  ∑ i : Fin m, Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
    (fun j : Fin k ↦ minTime F (Ω i) (x j))

/-- Definitional unfolding of `weberObj`. -/
theorem weberObj_def {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (x : CenterSpace d k) :
    weberObj hk F Ω x =
      ∑ i : Fin m, Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
        (fun j : Fin k ↦ minTime F (Ω i) (x j)) := rfl

/-- `weberObj hk F Ω x` is nonnegative. -/
theorem weberObj_nonneg {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (x : CenterSpace d k) : 0 ≤ weberObj hk F Ω x := by
  rw [weberObj_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Finset.le_inf'_iff]
  intro j _
  exact minTime_nonneg F (Ω i) (x j)

/-- The optimal value $v_k(\Omega) = \inf_{x \in \mathbb{R}^{dk}} f_k(x, \Omega)$ of the
generalized multi-source Weber problem. -/
noncomputable def optimalValue {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) : ℝ :=
  sInf (Set.range (weberObj hk F Ω))

/-- Definitional unfolding of `optimalValue`. -/
theorem optimalValue_def {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) :
    optimalValue hk F Ω = sInf (Set.range (weberObj hk F Ω)) := rfl

/-- `optimalValue hk F Ω` is nonnegative. -/
theorem optimalValue_nonneg {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) : 0 ≤ optimalValue hk F Ω :=
  Real.sInf_nonneg (by rintro _ ⟨x, rfl⟩; exact weberObj_nonneg hk F Ω x)

/-- Every point `x` gives an upper bound `optimalValue hk F Ω ≤ weberObj hk F Ω x`. -/
theorem optimalValue_le_weberObj {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (x : CenterSpace d k) :
    optimalValue hk F Ω ≤ weberObj hk F Ω x :=
  csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact weberObj_nonneg hk F Ω y⟩ ⟨x, rfl⟩

/-- The set $S_k(\Omega) = \{y \in \mathbb{R}^{dk} \mid f_k(y, \Omega) = v_k(\Omega)\}$ of global
optimal solutions. -/
def globalSolSet {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) : Set (CenterSpace d k) :=
  {y : CenterSpace d k | weberObj hk F Ω y = optimalValue hk F Ω}

/-- Definitional unfolding of `globalSolSet`. -/
theorem globalSolSet_def {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) :
    globalSolSet hk F Ω = {y : CenterSpace d k | weberObj hk F Ω y = optimalValue hk F Ω} := rfl

/-- Membership characterization for `globalSolSet`. -/
@[simp, grind =]
theorem mem_globalSolSet_iff {d m k : ℕ} {hk : 0 < k} {F : Set (Euclid d)}
    {Ω : Fin m → CompactTarget d} {y : CenterSpace d k} :
    y ∈ globalSolSet hk F Ω ↔ weberObj hk F Ω y = optimalValue hk F Ω := Iff.rfl

/-- Characterization of `globalSolSet` via `∀ x, weberObj hk F Ω y ≤ weberObj hk F Ω x`. -/
theorem mem_globalSolSet_iff_forall_le {d m k : ℕ} {hk : 0 < k} {F : Set (Euclid d)}
    {Ω : Fin m → CompactTarget d} {y : CenterSpace d k} :
    y ∈ globalSolSet hk F Ω ↔ ∀ x : CenterSpace d k, weberObj hk F Ω y ≤ weberObj hk F Ω x := by
  rw [mem_globalSolSet_iff, optimalValue_def]
  refine ⟨fun h x ↦ h ▸ optimalValue_le_weberObj hk F Ω x, fun h ↦ le_antisymm ?_ ?_⟩
  · exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)
  · exact optimalValue_le_weberObj hk F Ω y

/-! ### 3. Auxiliary Properties of Minimal Time Functions -/

/-- Gauge-infimum representation $T_F(x, \Omega) = \inf \{\rho_F(\omega - x) \mid \omega \in
\Omega\}$. -/
theorem minTime_eq_sInf_gauge {d : ℕ} {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (Ω : CompactTarget d) (x : Euclid d) :
    minTime F Ω x = sInf ((fun ω ↦ minkowskiGauge F (ω - x)) '' (Ω : Set (Euclid d))) :=
  VariationalAnalysis.minimalTime_eq_sInf_gauge hF Ω.nonempty x

/-- For a singleton target $\{\omega\}$, $T_F(x, \omega) = \rho_F(\omega - x)$. -/
theorem minTimePt_eq_gauge {d : ℕ} {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (ω x : Euclid d) :
    minTimePt F ω x = minkowskiGauge F (ω - x) := by
  rw [minTimePt, VariationalAnalysis.minimalTime_eq_sInf_gauge hF (Set.singleton_nonempty ω) x,
    Set.image_singleton, csInf_singleton]
  rfl

/-- Point-infimum representation $T_F(x, \Omega) = \inf \{T_F(x, \omega) \mid \omega \in
\Omega\}$. -/
theorem minTime_eq_sInf_minTimePt {d : ℕ} {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (Ω : CompactTarget d) (x : Euclid d) :
    minTime F Ω x = sInf ((fun ω ↦ minTimePt F ω x) '' (Ω : Set (Euclid d))) := by
  rw [minTime_eq_sInf_gauge hF Ω x]
  congr 1
  ext r
  simp [minTimePt_eq_gauge hF]

/-- Compactness of $\Omega$ ensures attainment of $T_F(x, \Omega) = T_F(x, \omega)$ at some
$\omega \in \Omega$. -/
theorem exists_mem_minTime_eq {d : ℕ} {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (Ω : CompactTarget d) (x : Euclid d) :
    ∃ ω ∈ (Ω : Set (Euclid d)), minTime F Ω x = minTimePt F ω x := by
  obtain ⟨ω, hproj⟩ :=
    VariationalAnalysis.nonempty_minimalTimeProj_of_isCompact hF Ω.nonempty Ω.isCompact x
  rw [VariationalAnalysis.mem_minimalTimeProj_iff_gauge_eq hF Ω.nonempty] at hproj
  exact ⟨ω, hproj.1, by rw [minTimePt_eq_gauge hF, minkowskiGauge_def, hproj.2]; rfl⟩

/-- Bound $\rho_F(u) \le \|F^\circ\| \|u\|$ via Hahn–Banach separation. -/
private theorem gauge_le_setNorm_polarSet_mul_norm {d : ℕ} {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (u : Euclid d) :
    gauge F u ≤ setNorm (polarSet F) * ‖u‖ := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hpos : 0 < gauge F u := (VariationalAnalysis.gauge_pos_iff hF u).2 hu
    let t₀ : ℝ := gauge F u
    let U : Set (Euclid d) := interior (t₀ • F)
    have hUopen : IsOpen U := isOpen_interior
    have hUconv : Convex ℝ U := (hF.2.2.1.smul t₀).interior
    have h0U : (0 : Euclid d) ∈ U := by
      let hsmul : Euclid d ≃ₜ Euclid d := Homeomorph.smulOfNeZero t₀ hpos.ne'
      have h0int : (0 : Euclid d) ∈ interior F := hF.2.2.2
      have hmem_im : hsmul 0 ∈ hsmul '' interior F := ⟨0, h0int, rfl⟩
      rw [hsmul.image_interior] at hmem_im
      have him_eq : hsmul '' F = t₀ • F := by
        ext z
        simp [hsmul, Homeomorph.smulOfNeZero, Set.mem_smul_set]
      rw [him_eq] at hmem_im
      simpa [U, hsmul] using hmem_im
    have hu_not_U : u ∉ U := by
      intro huU
      have hnhds : t₀ • F ∈ 𝓝 u := mem_interior_iff_mem_nhds.1 huU
      obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.1 hnhds
      have hunorm : 0 < ‖u‖ := norm_pos_iff.2 hu
      let ε : ℝ := min (1 / 2) (δ / (2 * ‖u‖))
      have hεpos : 0 < ε := lt_min (by positivity) (by positivity)
      have hmem : (1 + ε) • u ∈ t₀ • F := by
        refine hδ (mem_ball_iff_norm.2 ?_)
        rw [show (1 + ε) • u - u = ε • u by rw [add_smul, one_smul, add_sub_cancel_left],
          norm_smul, Real.norm_of_nonneg hεpos.le]
        calc ε * ‖u‖ ≤ (δ / (2 * ‖u‖)) * ‖u‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hunorm.le
          _ = δ / 2 := by field_simp
          _ < δ := half_lt_self hδpos
      have hle : gauge F ((1 + ε) • u) ≤ t₀ := gauge_le_of_mem hpos.le hmem
      rw [gauge_smul_of_nonneg (by positivity), smul_eq_mul] at hle
      change (1 + ε) * t₀ ≤ t₀ at hle
      nlinarith
    obtain ⟨f, hsep⟩ := geometric_hahn_banach_open_point hUconv hUopen hu_not_U
    have hfu_pos : 0 < f u := by simpa using hsep 0 h0U
    let z : Euclid d := (InnerProductSpace.toDual ℝ (Euclid d)).symm ((f u)⁻¹ • f)
    have hzu : @inner ℝ _ _ z u = 1 := by
      simp only [z, InnerProductSpace.toDual_symm_apply, smul_apply, smul_eq_mul]
      exact inv_mul_cancel₀ hfu_pos.ne'
    have htz_polar : (t₀ • z) ∈ polarSet F := by
      intro x hx
      have htx_cl : t₀ • x ∈ closure U := by
        have hFcomp : IsCompact F := Metric.isCompact_iff_isClosed_bounded.2 ⟨hF.1, hF.2.1⟩
        have hcl : closure (t₀ • F) = t₀ • F := (hFcomp.smul t₀).isClosed.closure_eq
        have hsub : t₀ • F ⊆ closure U := by
          have hint_cl : closure (interior (t₀ • F)) = closure (t₀ • F) :=
            (hF.2.2.1.smul t₀).closure_interior_eq_closure_of_nonempty_interior
              ⟨0, by simpa [U] using h0U⟩
          rw [hint_cl, hcl]
        exact hsub ⟨x, hx, rfl⟩
      have hle_fu : f (t₀ • x) ≤ f u := by
        by_contra hnot
        push Not at hnot
        have hopen : IsOpen (f ⁻¹' Set.Ioi (f u)) := isOpen_Ioi.preimage f.continuous
        obtain ⟨w, hw_oi, hw_U⟩ :=
          mem_closure_iff.1 htx_cl (f ⁻¹' Set.Ioi (f u)) hopen hnot
        linarith [hsep w hw_U, show f u < f w from hw_oi]
      calc @inner ℝ _ _ (t₀ • z) x
          = t₀ * @inner ℝ _ _ z x := real_inner_smul_left z x t₀
        _ = t₀ * ((f u)⁻¹ * f x) := by
            simp only [z, InnerProductSpace.toDual_symm_apply, smul_apply, smul_eq_mul]
        _ = (f u)⁻¹ * f (t₀ • x) := by
            rw [map_smul, smul_eq_mul]; ring
        _ ≤ (f u)⁻¹ * f u := mul_le_mul_of_nonneg_left hle_fu (inv_nonneg.2 hfu_pos.le)
        _ = 1 := inv_mul_cancel₀ hfu_pos.ne'
    have htz_norm : t₀ * ‖z‖ ≤ setNorm (polarSet F) := by
      have h1 := norm_le_setNorm (isCompact_polarSet hF).isBounded htz_polar
      rwa [norm_smul, Real.norm_of_nonneg hpos.le] at h1
    have h1_le : 1 ≤ ‖z‖ * ‖u‖ := by
      calc (1 : ℝ) = @inner ℝ _ _ z u := hzu.symm
        _ ≤ ‖z‖ * ‖u‖ := real_inner_le_norm z u
    calc gauge F u = t₀ := rfl
      _ ≤ t₀ * (‖z‖ * ‖u‖) := le_mul_of_one_le_right hpos.le h1_le
      _ = (t₀ * ‖z‖) * ‖u‖ := by ring
      _ ≤ setNorm (polarSet F) * ‖u‖ := mul_le_mul_of_nonneg_right htz_norm (norm_nonneg u)

/-- Lower bound $\frac{T_F(x, y)}{\|F^\circ\|} \le \|x - y\|$ for point-to-point minimal time. -/
theorem minTimePt_div_setNorm_polarSet_le {d : ℕ} [NeZero d] {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (x y : Euclid d) :
    minTimePt F y x / setNorm (polarSet F) ≤ ‖x - y‖ := by
  have hpol_pos : 0 < setNorm (polarSet F) := setNorm_polarSet_pos hF
  rw [div_le_iff₀ hpol_pos, minTimePt_eq_gauge hF, minkowskiGauge_def, mul_comm, norm_sub_rev]
  exact gauge_le_setNorm_polarSet_mul_norm hF (y - x)

/-- Upper bound $\|x - y\| \le \|F\| \, T_F(x, y)$ for point-to-point minimal time. -/
theorem norm_sub_le_setNorm_mul_minTimePt {d : ℕ} {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (x y : Euclid d) :
    ‖x - y‖ ≤ setNorm F * minTimePt F y x := by
  rw [minTimePt_eq_gauge hF, minkowskiGauge_def, norm_sub_rev]
  obtain ⟨v, hv, hvy⟩ := VariationalAnalysis.mem_gauge_smul_self hF (y - x)
  have hvy' : gauge F (y - x) • v = y - x := hvy
  calc ‖y - x‖ = ‖gauge F (y - x) • v‖ := by rw [hvy']
    _ = gauge F (y - x) * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (gauge_nonneg _)]
    _ ≤ gauge F (y - x) * setNorm F :=
        mul_le_mul_of_nonneg_left (norm_le_setNorm hF.2.1 hv) (gauge_nonneg _)
    _ = setNorm F * gauge F (y - x) := mul_comm _ _

/-- Quasi-symmetry $T_F(x, y) \le \|F\| \, \|F^\circ\| \, T_F(y, x)$ of the point-to-point
minimal time function. -/
theorem minTimePt_le_mul_minTimePt {d : ℕ} [NeZero d] {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (x y : Euclid d) :
    minTimePt F y x ≤ setNorm F * setNorm (polarSet F) * minTimePt F x y := by
  have hpol_pos : 0 < setNorm (polarSet F) := setNorm_polarSet_pos hF
  have h1 : minTimePt F y x ≤ setNorm (polarSet F) * ‖x - y‖ := by
    rw [mul_comm]
    exact (div_le_iff₀ hpol_pos).1 (minTimePt_div_setNorm_polarSet_le hF x y)
  have h2 : ‖x - y‖ ≤ setNorm F * minTimePt F x y := by
    rw [norm_sub_rev]
    exact norm_sub_le_setNorm_mul_minTimePt hF y x
  calc minTimePt F y x ≤ setNorm (polarSet F) * ‖x - y‖ := h1
    _ ≤ setNorm (polarSet F) * (setNorm F * minTimePt F x y) :=
        mul_le_mul_of_nonneg_left h2 hpol_pos.le
    _ = setNorm F * setNorm (polarSet F) * minTimePt F x y := by ring

/-- Zero characterization: $T_F(x, \Omega) = 0 \iff x \in \Omega$. -/
theorem minTime_eq_zero_iff {d : ℕ} {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (Ω : CompactTarget d) (x : Euclid d) :
    minTime F Ω x = 0 ↔ x ∈ (Ω : Set (Euclid d)) :=
  VariationalAnalysis.minimalTime_eq_zero_iff hF Ω.nonempty Ω.isCompact.isClosed x

/-- Convexity of $T_F(\cdot, \Omega)$ when $\Omega$ is convex. -/
theorem convexOn_minTime {d : ℕ} {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) {Ω : CompactTarget d}
    (hΩconv : Convex ℝ (Ω : Set (Euclid d))) :
    ConvexOn ℝ Set.univ (minTime F Ω) :=
  VariationalAnalysis.convexOn_minimalTime hF Ω.nonempty hΩconv

/-- Global $\|F^\circ\|$-Lipschitz continuity of $T_F(\cdot, \Omega)$ on $\mathbb{R}^d$. -/
theorem lipschitzWith_minTime {d : ℕ} [NeZero d] {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (Ω : CompactTarget d) :
    LipschitzWith ⟨setNorm (polarSet F), (setNorm_polarSet_pos hF).le⟩ (minTime F Ω) := by
  refine LipschitzWith.of_le_add_mul _ fun x y ↦ ?_
  rw [minTime_eq_sInf_gauge hF Ω x, minTime_eq_sInf_gauge hF Ω y]
  have hbdd_x : BddBelow ((fun ω ↦ minkowskiGauge F (ω - x)) '' (Ω : Set (Euclid d))) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact gauge_nonneg _⟩
  have hsub : sInf ((fun ω ↦ minkowskiGauge F (ω - x)) '' (Ω : Set (Euclid d))) -
      setNorm (polarSet F) * dist x y ≤
      sInf ((fun ω ↦ minkowskiGauge F (ω - y)) '' (Ω : Set (Euclid d))) := by
    refine le_csInf (Ω.nonempty.image _) ?_
    rintro _ ⟨ω, hω, rfl⟩
    have htri : gauge F (ω - x) ≤ gauge F (ω - y) + gauge F (y - x) := by
      have heq : ω - x = (ω - y) + (y - x) := by abel
      rw [heq]
      exact gauge_add_le hF.2.2.1 (absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hF.2.2.2)) _ _
    have hgyx : gauge F (y - x) ≤ setNorm (polarSet F) * dist x y := by
      rw [dist_eq_norm, norm_sub_rev]
      exact gauge_le_setNorm_polarSet_mul_norm hF (y - x)
    have hinf : sInf ((fun ω ↦ minkowskiGauge F (ω - x)) '' (Ω : Set (Euclid d))) ≤
        gauge F (ω - x) := csInf_le hbdd_x ⟨ω, hω, rfl⟩
    change _ ≤ gauge F (ω - y)
    linarith
  change _ ≤ _ + setNorm (polarSet F) * dist x y
  linarith

/-- Triangle inequality $T_F(x, y) \le T_F(x, z) + T_F(z, y)$ for point-to-point minimal time. -/
theorem minTimePt_triangle {d : ℕ} {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (x y z : Euclid d) :
    minTimePt F y x ≤ minTimePt F z x + minTimePt F y z := by
  rw [minTimePt_eq_gauge hF, minTimePt_eq_gauge hF, minTimePt_eq_gauge hF]
  have heq : y - x = (y - z) + (z - x) := by abel
  rw [heq, add_comm]
  exact gauge_add_le hF.2.2.1 (absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hF.2.2.2)) _ _

/-- The sublevel enlargement $\Omega[r] = \{x \in \mathbb{R}^d \mid T_F(x, \Omega) \le r\}$. -/
def enlargement {d : ℕ} (F : Set (Euclid d)) (Ω : CompactTarget d) (r : ℝ) : Set (Euclid d) :=
  {x : Euclid d | minTime F Ω x ≤ r}

/-- Definitional unfolding of `enlargement`. -/
theorem enlargement_def {d : ℕ} (F : Set (Euclid d)) (Ω : CompactTarget d) (r : ℝ) :
    enlargement F Ω r = {x : Euclid d | minTime F Ω x ≤ r} := rfl

/-- Membership characterization for `enlargement`. -/
@[simp, grind =]
theorem mem_enlargement_iff {d : ℕ} {F : Set (Euclid d)} {Ω : CompactTarget d} {r : ℝ}
    {x : Euclid d} : x ∈ enlargement F Ω r ↔ minTime F Ω x ≤ r := Iff.rfl

/-- For every target $\Omega \in \mathcal{K}$ and $r \in \mathbb{R}$, the enlargement $\Omega[r]$
is a compact subset of $\mathbb{R}^d$. -/
theorem isCompact_enlargement {d : ℕ} {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) (Ω : CompactTarget d) (r : ℝ) :
    IsCompact (enlargement F Ω r) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨?_, ?_⟩
  · exact isClosed_le (VariationalAnalysis.continuous_minimalTime hF Ω.nonempty) continuous_const
  · exact VariationalAnalysis.isBounded_sublevel_minimalTime hF Ω.nonempty Ω.isCompact.isBounded r

/-- More generally, for any nonempty bounded set $S \subseteq \mathbb{R}^d$ and $r \in \mathbb{R}$,
the sublevel set $\{x \in \mathbb{R}^d \mid \mathcal{T}^F_S(x) \le r\}$ is compact. -/
theorem isCompact_sublevel_minimalTime_of_isBounded {d : ℕ} {F : Set (Euclid d)}
    (hF : VariationalAnalysis.IsAdmissibleDynamics F) {S : Set (Euclid d)}
    (hSne : S.Nonempty) (hSbdd : Bornology.IsBounded S) (r : ℝ) :
    IsCompact {x : Euclid d | VariationalAnalysis.minimalTime F S x ≤ r} := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  exact ⟨isClosed_le (VariationalAnalysis.continuous_minimalTime hF hSne) continuous_const,
    VariationalAnalysis.isBounded_sublevel_minimalTime hF hSne hSbdd r⟩

/-- Specialization to singleton targets and unit Euclidean ball: when $\Omega^i = \{a^i\}$ and
$F = \mathbb{B}[0; 1]$, the objective reduces to the classical Euclidean multi-source Weber
objective $\sum_{i=1}^m \min_{j=1,\dots,k} \|x^j - a^i\|$. -/
theorem weberObj_singleton_closedBall_one {d m k : ℕ} (hk : 0 < k) (a : Fin m → Euclid d)
    (x : CenterSpace d k) :
    weberObj hk (Metric.closedBall (0 : Euclid d) 1)
        (fun i ↦ ⟨⟨{a i}, isCompact_singleton⟩, Set.singleton_nonempty (a i)⟩) x =
      ∑ i : Fin m, Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
        (fun j : Fin k ↦ ‖x j - a i‖) := by
  rw [weberObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  ext j
  rw [minTime_closedBall_one_eq_infDist]
  exact Metric.infDist_singleton

end Papers.arxiv_2607_27900
