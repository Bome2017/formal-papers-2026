module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Chubet, Niyathi Kukkapalli, Anvi
   Kudaraya, Donald R. Sheehy, "Product Range Search Problem", arXiv:2603.22500,
   https://arxiv.org/abs/2603.22500. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Product Metrics, Doubling Dimension, Spread, and Packing

Background definitions and theorems from Section 2 (`main.tex`,
lines 200–238, `arXiv:2603.22500`) of Chubet, Kukkapalli, Kudaraya, and Sheehy,
*Product Range Search Problem*.

## Main definitions

- `prodMetricTwo`, `prodMetric`: the $\ell_\infty$-product metric on a common point set $P$
  induced by two or $m \ge 1$ metrics (`main.tex:202-212`).
- `exactProductRange`, `approxProductRange`, `IsApproxProductRangeOutput`: exact and
  $(1 + \varepsilon)$-approximate product range search outputs (`main.tex:213-220`).
- `HasDoublingConst`, `doublingConst`, `doublingDim`: ball-doubling constant $\rho$ and
  doubling dimension $\mathrm{ddim}(P, d) = \log_2 \rho$ (`main.tex:222-227`).
- `HasDiamDoublingConst`, `diamDoublingConst`, `diamDoublingDim`: diameter-based doubling
  dimension.
- `IsRPacked`: $r$-packing predicate (`main.tex:233`).
- `metricDiam`, `minPairwiseDist`, `metricSpread`: diameter, minimum distinct pairwise distance,
  and spread $\Delta$ of a finite metric space (`main.tex:163, 248`).

## Main results

- `subadditivity_ball_doubling_counterexample` & `subadditivity_open_ball_doubling_counterexample`:
  concrete 10-point counterexample in $\mathbb{Z}^2$ refuting literal ball-doubling subadditivity
  (`main.tex:228-231`) for two metrics on the same finite set $P$.
- `doublingDim_prodMetricTwo_le`, `doublingDim_prodMetric_le`: sharp factor-of-$2$ bound
  $\mathrm{ddim}(P, d) \le 2 \sum_i \mathrm{ddim}(P, d_i)$ on the same set $P$.
- `doublingDim_prod_le`: exact subadditivity on the Cartesian product $(P_1 \times P_2, d_\infty)$.
- `diamDoublingDim_prodMetricTwo_le`, `diamDoublingDim_prodMetric_le`: exact subadditivity for
  diameter-doubling dimension on `P` (`2` and `m ≥ 1` metrics).
- `diamDoublingDim_subtype_le`, `doublingDim_subtype_le`: monotonicity of doubling dimension on
  subsets `S : Set P` (exact for `diamDoublingDim`; factor `2` for ball-covering `doublingDim`).
- `doublingDim_le_two_mul_diamDoublingDim`, `diamDoublingDim_le_two_mul_doublingDim`: factor-of-$2$
  equivalence between ball-covering `doublingDim` and diameter-based `diamDoublingDim`.
- `standard_packing_lemma`, `standard_packing_lemma_of_two_le`, `standard_packing_lemma_max_one`,
  and `standard_packing_lemma_singleton_counterexample`: Standard Packing Lemma (`lem:packing`,
  `main.tex:234-237`) and its $4R < r$ singleton edge case.
- `card_le_pow_spread`: cardinality bound $|P| \le (4\Delta)^\delta$ in terms of spread.
-/

public section

namespace Papers.arxiv_2603_22500

/-! ### Section 2.1: Product Metrics -/

/-- Type wrapper equipping `P` with an explicit `MetricSpace` structure `m`. -/
@[ext]
public structure MetricTag {P : Type*} (_m : MetricSpace P) where
  /-- Underlying point in `P`. -/
  val : P

/-- The canonical `MetricSpace` instance on `MetricTag m` is induced from `m` via `val`. -/
public noncomputable instance instMetricSpaceMetricTag {P : Type*} (m : MetricSpace P) :
    MetricSpace (MetricTag m) :=
  MetricSpace.induced MetricTag.val (fun _ _ h ↦ MetricTag.ext h) m

/-- Distance under `MetricTag m` coincides with distance under `m`. -/
public theorem dist_metricTag {P : Type*} (m : MetricSpace P) (x y : MetricTag m) :
    dist x y = @dist P m.toDist x.val y.val := rfl

/-- The $\ell_\infty$-product metric `d(x, y) = max (d₁ x y) (d₂ x y)` of two metrics on `P`
(`main.tex:204-208`). -/
@[instance_reducible]
public noncomputable def prodMetricTwo {P : Type*} (m₁ m₂ : MetricSpace P) : MetricSpace P :=
  MetricSpace.induced
    (fun x : P ↦ (@MetricTag.mk P m₁ x, @MetricTag.mk P m₂ x))
    (fun _ _ h ↦ congrArg MetricTag.val (Prod.mk.inj h).1)
    inferInstance

/-- Distance under `prodMetricTwo m₁ m₂` is the maximum of the two metric distances. -/
public theorem dist_prodMetricTwo {P : Type*} (m₁ m₂ : MetricSpace P) (x y : P) :
    @dist P (prodMetricTwo m₁ m₂).toDist x y =
      max (@dist P m₁.toDist x y) (@dist P m₂.toDist x y) := by
  rfl

/-- A closed ball in `prodMetricTwo m₁ m₂` is the intersection of the closed balls in `m₁`
and `m₂`. -/
public theorem closedBall_prodMetricTwo {P : Type*} (m₁ m₂ : MetricSpace P) (q : P) (r : ℝ) :
    @Metric.closedBall P (prodMetricTwo m₁ m₂).toPseudoMetricSpace q r =
      @Metric.closedBall P m₁.toPseudoMetricSpace q r ∩
      @Metric.closedBall P m₂.toPseudoMetricSpace q r := by
  ext x
  simp only [Metric.mem_closedBall, Set.mem_inter_iff, dist_prodMetricTwo, max_le_iff]

/-- The $\ell_\infty$-product metric `d(x, y) = max_{1 ≤ i ≤ m} d_i(x, y)` of `m ≥ 1` metrics
on a common point set `P` (`main.tex:204-208`). -/
@[instance_reducible]
public noncomputable def prodMetric {P : Type*} {m : ℕ} [NeZero m]
    (d : Fin m → MetricSpace P) : MetricSpace P :=
  MetricSpace.induced
    (fun x : P ↦ fun i : Fin m ↦ @MetricTag.mk P (d i) x)
    (fun _ _ h ↦ congrArg MetricTag.val (congrFun h 0))
    inferInstance

/-- Characterization of `dist x y ≤ r` in `prodMetric d`. -/
public theorem dist_prodMetric_le_iff {P : Type*} {m : ℕ} [NeZero m]
    (d : Fin m → MetricSpace P) (x y : P) (r : ℝ) :
    @dist P (prodMetric d).toDist x y ≤ r ↔ ∀ i : Fin m, @dist P (d i).toDist x y ≤ r := by
  have hdist : @dist P (prodMetric d).toDist x y =
      dist (fun i : Fin m ↦ @MetricTag.mk P (d i) x)
        (fun i : Fin m ↦ @MetricTag.mk P (d i) y) := rfl
  rw [hdist]
  simpa [dist_metricTag] using
    (dist_pi_le_iff' (f := fun i : Fin m ↦ @MetricTag.mk P (d i) x)
      (g := fun i : Fin m ↦ @MetricTag.mk P (d i) y) (r := r))

/-- Each coordinate metric is bounded above by the $\ell_\infty$-product metric. -/
public theorem dist_le_dist_prodMetric {P : Type*} {m : ℕ} [NeZero m]
    (d : Fin m → MetricSpace P) (i : Fin m) (x y : P) :
    @dist P (d i).toDist x y ≤ @dist P (prodMetric d).toDist x y :=
  (dist_prodMetric_le_iff d x y _).1 le_rfl i

/-- Explicit formula for `prodMetric` distance as a finite supremum over `Fin m`. -/
public theorem dist_prodMetric_eq_sup' {P : Type*} {m : ℕ} [NeZero m]
    (d : Fin m → MetricSpace P) (x y : P) :
    @dist P (prodMetric d).toDist x y =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ @dist P (d i).toDist x y) := by
  apply le_antisymm
  · rw [dist_prodMetric_le_iff]
    intro i
    exact Finset.le_sup' (fun j : Fin m ↦ @dist P (d j).toDist x y) (Finset.mem_univ i)
  · rw [Finset.sup'_le_iff]
    intro i _
    exact dist_le_dist_prodMetric d i x y

/-- A closed ball in `prodMetric d` is the intersection of the coordinate closed balls. -/
public theorem closedBall_prodMetric {P : Type*} {m : ℕ} [NeZero m]
    (d : Fin m → MetricSpace P) (q : P) (r : ℝ) :
    @Metric.closedBall P (prodMetric d).toPseudoMetricSpace q r =
      ⋂ i : Fin m, @Metric.closedBall P (d i).toPseudoMetricSpace q r := by
  ext x
  simp only [Metric.mem_closedBall, Set.mem_iInter, dist_prodMetric_le_iff]

/-! ### Section 2.2: Approximate Product Range Search -/

/-- Exact product range query region on a point set `S`: points in `S` within radius `r i`
of `q` under every metric `d i` (`main.tex:126-128, 213-220`). -/
public def exactProductRange {P : Type*} {m : ℕ} (d : Fin m → MetricSpace P)
    (S : Finset P) (q : P) (r : Fin m → ℝ) : Set P :=
  (S : Set P) ∩ ⋂ i : Fin m, @Metric.closedBall P (d i).toPseudoMetricSpace q (r i)

/-- `(1 + ε)`-approximate product range region on `S` (`main.tex:218-220`). -/
public def approxProductRange {P : Type*} {m : ℕ} (d : Fin m → MetricSpace P)
    (S : Finset P) (q : P) (r : Fin m → ℝ) (ε : ℝ) : Set P :=
  (S : Set P) ∩ ⋂ i : Fin m, @Metric.closedBall P (d i).toPseudoMetricSpace q ((1 + ε) * r i)

/-- Membership characterization for `exactProductRange`. -/
public theorem mem_exactProductRange {P : Type*} {m : ℕ} (d : Fin m → MetricSpace P)
    (S : Finset P) (q : P) (r : Fin m → ℝ) (x : P) :
    x ∈ exactProductRange d S q r ↔ x ∈ S ∧ ∀ i : Fin m, @dist P (d i).toDist x q ≤ r i := by
  simp only [exactProductRange, Set.mem_inter_iff, Finset.mem_coe, Set.mem_iInter,
    Metric.mem_closedBall]

/-- Membership characterization for `approxProductRange`. -/
public theorem mem_approxProductRange {P : Type*} {m : ℕ} (d : Fin m → MetricSpace P)
    (S : Finset P) (q : P) (r : Fin m → ℝ) (ε : ℝ) (x : P) :
    x ∈ approxProductRange d S q r ε ↔
      x ∈ S ∧ ∀ i : Fin m, @dist P (d i).toDist x q ≤ (1 + ε) * r i := by
  simp only [approxProductRange, Set.mem_inter_iff, Finset.mem_coe, Set.mem_iInter,
    Metric.mem_closedBall]

/-- Specification of a valid `(1 + ε)`-approximate product range query output (`main.tex:219`). -/
public def IsApproxProductRangeOutput {P : Type*} {m : ℕ} (d : Fin m → MetricSpace P)
    (S : Finset P) (q : P) (r : Fin m → ℝ) (ε : ℝ) (out : Set P) : Prop :=
  exactProductRange d S q r ⊆ out ∧ out ⊆ approxProductRange d S q r ε

/-- Characterization of `IsApproxProductRangeOutput`. -/
public theorem isApproxProductRangeOutput_iff {P : Type*} {m : ℕ} (d : Fin m → MetricSpace P)
    (S : Finset P) (q : P) (r : Fin m → ℝ) (ε : ℝ) (out : Set P) :
    IsApproxProductRangeOutput d S q r ε out ↔
      exactProductRange d S q r ⊆ out ∧ out ⊆ approxProductRange d S q r ε := by
  exact Iff.rfl

/-! ### Section 2.3: Doubling Constant, Doubling Dimension, Spread, and Packing -/

/-- A metric space `(P, d)` has ball-doubling constant at most `ρ` if every closed ball of radius
`r ≥ 0` can be covered by at most `ρ` closed balls of radius `r / 2` (`main.tex:225`). -/
public def HasDoublingConst (P : Type*) [MetricSpace P] (ρ : ℕ) : Prop :=
  ∀ (x : P) (r : ℝ), 0 ≤ r →
    ∃ C : Finset P, C.card ≤ ρ ∧
      Metric.closedBall x r ⊆ ⋃ y ∈ C, Metric.closedBall y (r / 2)

/-- Open-ball variant of the doubling constant predicate (used to verify that the counterexample
to literal subadditivity holds for both closed and open balls). -/
public def HasOpenDoublingConst (P : Type*) [MetricSpace P] (ρ : ℕ) : Prop :=
  ∀ (x : P) (r : ℝ), 0 < r →
    ∃ C : Finset P, C.card ≤ ρ ∧
      Metric.ball x r ⊆ ⋃ y ∈ C, Metric.ball y (r / 2)

/-- Monotonicity of `HasDoublingConst` in `ρ`. -/
public theorem HasDoublingConst.mono {P : Type*} [MetricSpace P] {ρ₁ ρ₂ : ℕ}
    (h : HasDoublingConst P ρ₁) (hle : ρ₁ ≤ ρ₂) : HasDoublingConst P ρ₂ := by
  intro x r hr
  obtain ⟨C, hC, hcov⟩ := h x r hr
  exact ⟨C, hC.trans hle, hcov⟩

/-- Every finite metric space has doubling constant at most its cardinality. -/
public theorem hasDoublingConst_card (P : Type*) [MetricSpace P] [Fintype P] :
    HasDoublingConst P (Fintype.card P) := by
  intro x r hr
  refine ⟨Finset.univ, le_rfl, ?_⟩
  intro y _
  exact Set.mem_biUnion (Finset.mem_univ y) (Metric.mem_closedBall.2 (by rw [dist_self]; linarith))

/-- Every finite metric space has open-ball doubling constant at most its cardinality. -/
public theorem hasOpenDoublingConst_card (P : Type*) [MetricSpace P] [Fintype P] :
    HasOpenDoublingConst P (Fintype.card P) := by
  intro x r hr
  refine ⟨Finset.univ, le_rfl, ?_⟩
  intro y _
  exact Set.mem_biUnion (Finset.mem_univ y) (Metric.mem_ball.2 (by rw [dist_self]; linarith))

/-- The minimum ball-doubling constant `ρ` of `(P, d)` (`main.tex:225`). -/
public noncomputable def doublingConst (P : Type*) [MetricSpace P] : ℕ :=
  sInf {ρ : ℕ | HasDoublingConst P ρ}

/-- The open-ball doubling constant of `(P, d)`. -/
public noncomputable def openDoublingConst (P : Type*) [MetricSpace P] : ℕ :=
  sInf {ρ : ℕ | HasOpenDoublingConst P ρ}

/-- The doubling dimension `ddim(P, d) := log₂(ρ)` (`main.tex:226`). -/
public noncomputable def doublingDim (P : Type*) [MetricSpace P] : ℝ :=
  Real.logb 2 (doublingConst P : ℝ)

/-- Open-ball doubling dimension. -/
public noncomputable def openDoublingDim (P : Type*) [MetricSpace P] : ℝ :=
  Real.logb 2 (openDoublingConst P : ℝ)

/-- `doublingConst P` satisfies `HasDoublingConst` on any finite metric space. -/
public theorem hasDoublingConst_doublingConst (P : Type*) [MetricSpace P] [Finite P] :
    HasDoublingConst P (doublingConst P) := by
  have := Fintype.ofFinite P
  exact Nat.sInf_mem (s := {ρ : ℕ | HasDoublingConst P ρ}) ⟨Fintype.card P, hasDoublingConst_card P⟩

/-- `doublingConst P ≤ ρ` whenever `HasDoublingConst P ρ`. -/
public theorem doublingConst_le {P : Type*} [MetricSpace P] {ρ : ℕ}
    (h : HasDoublingConst P ρ) : doublingConst P ≤ ρ :=
  Nat.sInf_le h

/-- `ρ ≤ doublingConst P` on a finite space whenever no smaller constant works. -/
public theorem le_doublingConst {P : Type*} [MetricSpace P] [Finite P] {ρ : ℕ}
    (h : ∀ k, HasDoublingConst P k → ρ ≤ k) : ρ ≤ doublingConst P := by
  have := Fintype.ofFinite P
  exact le_csInf ⟨Fintype.card P, hasDoublingConst_card P⟩ h

/-- Open-ball `openDoublingConst` satisfies `HasOpenDoublingConst` on finite spaces. -/
public theorem hasOpenDoublingConst_openDoublingConst (P : Type*) [MetricSpace P] [Finite P] :
    HasOpenDoublingConst P (openDoublingConst P) := by
  have := Fintype.ofFinite P
  exact Nat.sInf_mem (s := {ρ : ℕ | HasOpenDoublingConst P ρ})
    ⟨Fintype.card P, hasOpenDoublingConst_card P⟩

/-- Upper bound for `openDoublingConst`. -/
public theorem openDoublingConst_le {P : Type*} [MetricSpace P] {ρ : ℕ}
    (h : HasOpenDoublingConst P ρ) : openDoublingConst P ≤ ρ :=
  Nat.sInf_le h

/-- Lower bound for `openDoublingConst`. -/
public theorem le_openDoublingConst {P : Type*} [MetricSpace P] [Finite P] {ρ : ℕ}
    (h : ∀ k, HasOpenDoublingConst P k → ρ ≤ k) : ρ ≤ openDoublingConst P := by
  have := Fintype.ofFinite P
  exact le_csInf ⟨Fintype.card P, hasOpenDoublingConst_card P⟩ h

/-- On any nonempty finite metric space, `1 ≤ doublingConst P`. -/
public theorem one_le_doublingConst (P : Type*) [MetricSpace P] [Finite P] [Nonempty P] :
    1 ≤ doublingConst P := by
  apply le_doublingConst
  intro k hk
  obtain ⟨x⟩ := ‹Nonempty P›
  obtain ⟨C, hC, hcov⟩ := hk x 0 le_rfl
  have hx : x ∈ ⋃ y ∈ C, Metric.closedBall y (0 / 2) := hcov (by simp)
  rw [Set.mem_iUnion₂] at hx
  obtain ⟨y, hyC, _⟩ := hx
  exact (Finset.one_le_card.2 ⟨y, hyC⟩).trans hC

/-- On any nonempty finite metric space, `0 ≤ doublingDim P`. -/
public theorem doublingDim_nonneg (P : Type*) [MetricSpace P] [Finite P] [Nonempty P] :
    0 ≤ doublingDim P := by
  unfold doublingDim
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_doublingConst P)

/-- `2 ^ doublingDim P = doublingConst P` on any nonempty finite metric space. -/
public theorem two_rpow_doublingDim (P : Type*) [MetricSpace P] [Finite P] [Nonempty P] :
    (2 : ℝ) ^ doublingDim P = (doublingConst P : ℝ) := by
  unfold doublingDim
  exact Real.rpow_logb (by norm_num) (by norm_num)
    (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_doublingConst P)))

/-- A finite set `Z` is `r`-packed if distinct points in `Z` are at distance at least `r`
(`main.tex:233`). -/
public def IsRPacked {P : Type*} [MetricSpace P] (r : ℝ) (Z : Finset P) : Prop :=
  ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → r ≤ dist a b

/-- Diameter of a nonempty finite metric space: maximum pairwise distance. -/
public noncomputable def metricDiam (P : Type*) [MetricSpace P] [Fintype P] [Nonempty P] : ℝ :=
  (Finset.univ : Finset (P × P)).sup' Finset.univ_nonempty (fun p ↦ dist p.1 p.2)

/-- Every pairwise distance is at most `metricDiam P`. -/
public theorem dist_le_metricDiam {P : Type*} [MetricSpace P] [Fintype P] [Nonempty P]
    (x y : P) : dist x y ≤ metricDiam P :=
  Finset.le_sup' (f := fun p : P × P ↦ dist p.1 p.2) (Finset.mem_univ (x, y))

/-- `metricDiam P` is nonnegative. -/
public theorem metricDiam_nonneg (P : Type*) [MetricSpace P] [Fintype P] [Nonempty P] :
    0 ≤ metricDiam P := by
  obtain ⟨x⟩ := ‹Nonempty P›
  exact dist_nonneg.trans (dist_le_metricDiam x x)

/-- `metricDiam P` is achieved by some pair of points. -/
public theorem exists_dist_eq_metricDiam (P : Type*) [MetricSpace P] [Fintype P] [Nonempty P] :
    ∃ x y : P, dist x y = metricDiam P := by
  obtain ⟨⟨x, y⟩, _, hxy⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (P × P))) Finset.univ_nonempty
      (fun p ↦ dist p.1 p.2)
  exact ⟨x, y, hxy.symm⟩

private lemma offDiag_nonempty_of_nontrivial (P : Type*) [Fintype P] [Nontrivial P] :
    (Finset.univ : Finset P).offDiag.Nonempty := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne P
  exact ⟨(x, y), Finset.mem_offDiag.2 ⟨Finset.mem_univ x, Finset.mem_univ y, hxy⟩⟩

/-- Minimum distinct pairwise distance of a nontrivial finite metric space. -/
public noncomputable def minPairwiseDist (P : Type*) [MetricSpace P] [Fintype P]
    [Nontrivial P] : ℝ :=
  (Finset.univ : Finset P).offDiag.inf' (offDiag_nonempty_of_nontrivial P) (fun p ↦ dist p.1 p.2)

/-- Every pair of distinct points is at distance at least `minPairwiseDist P`. -/
public theorem minPairwiseDist_le_dist {P : Type*} [MetricSpace P] [Fintype P] [Nontrivial P]
    {x y : P} (hxy : x ≠ y) : minPairwiseDist P ≤ dist x y := by
  have hmem : (x, y) ∈ (Finset.univ : Finset P).offDiag :=
    Finset.mem_offDiag.2 ⟨Finset.mem_univ x, Finset.mem_univ y, hxy⟩
  exact Finset.inf'_le (f := fun p : P × P ↦ dist p.1 p.2) hmem

/-- `minPairwiseDist P` is achieved by some pair of distinct points. -/
public theorem exists_dist_eq_minPairwiseDist (P : Type*) [MetricSpace P] [Fintype P]
    [Nontrivial P] : ∃ x y : P, x ≠ y ∧ dist x y = minPairwiseDist P := by
  obtain ⟨⟨x, y⟩, hmem, hxy⟩ :=
    Finset.exists_mem_eq_inf' (offDiag_nonempty_of_nontrivial P) (fun p ↦ dist p.1 p.2)
  exact ⟨x, y, (Finset.mem_offDiag.1 hmem).2.2, hxy.symm⟩

/-- `minPairwiseDist P` is strictly positive on any nontrivial finite metric space. -/
public theorem minPairwiseDist_pos (P : Type*) [MetricSpace P] [Fintype P] [Nontrivial P] :
    0 < minPairwiseDist P := by
  obtain ⟨x, y, hxy, heq⟩ := exists_dist_eq_minPairwiseDist P
  rw [← heq]
  exact dist_pos.2 hxy

/-- `minPairwiseDist P ≤ metricDiam P`. -/
public theorem minPairwiseDist_le_metricDiam (P : Type*) [MetricSpace P] [Fintype P]
    [Nontrivial P] : minPairwiseDist P ≤ metricDiam P := by
  obtain ⟨x, y, _, heq⟩ := exists_dist_eq_minPairwiseDist P
  rw [← heq]
  exact dist_le_metricDiam x y

/-- The spread `Δ = diam(P) / min_{x ≠ y} d(x, y)` of a nontrivial finite metric space
(`main.tex:163, 248`). -/
public noncomputable def metricSpread (P : Type*) [MetricSpace P] [Fintype P] [Nontrivial P] : ℝ :=
  metricDiam P / minPairwiseDist P

/-- The spread of any nontrivial finite metric space is at least `1`. -/
public theorem one_le_metricSpread (P : Type*) [MetricSpace P] [Fintype P] [Nontrivial P] :
    1 ≤ metricSpread P := by
  unfold metricSpread
  rw [one_le_div (minPairwiseDist_pos P)]
  exact minPairwiseDist_le_metricDiam P

/-- On any nontrivial finite metric space (`|P| ≥ 2`), `2 ≤ doublingConst P`. -/
public theorem two_le_doublingConst (P : Type*) [MetricSpace P] [Finite P] [Nontrivial P] :
    2 ≤ doublingConst P := by
  have := Fintype.ofFinite P
  apply le_doublingConst
  intro k hk
  obtain ⟨a, b, hab, hdist⟩ := exists_dist_eq_minPairwiseDist P
  set r := minPairwiseDist P
  have hr : 0 < r := minPairwiseDist_pos P
  obtain ⟨C, hC, hcov⟩ := hk a r hr.le
  have ha : a ∈ ⋃ y ∈ C, Metric.closedBall y (r / 2) :=
    hcov (by simp [Metric.mem_closedBall, hr.le])
  have hb : b ∈ ⋃ y ∈ C, Metric.closedBall y (r / 2) :=
    hcov (by simp [Metric.mem_closedBall, dist_comm, hdist])
  rw [Set.mem_iUnion₂] at ha hb
  obtain ⟨ya, hyaC, hya⟩ := ha
  obtain ⟨yb, hybC, hyb⟩ := hb
  have hya_eq : a = ya := by
    by_contra hne
    have h1 : r ≤ dist a ya := minPairwiseDist_le_dist hne
    have h2 : dist a ya ≤ r / 2 := Metric.mem_closedBall.1 hya
    linarith
  have hyb_eq : b = yb := by
    by_contra hne
    have h1 : r ≤ dist b yb := minPairwiseDist_le_dist hne
    have h2 : dist b yb ≤ r / 2 := Metric.mem_closedBall.1 hyb
    linarith
  have hne_y : ya ≠ yb := by
    rw [← hya_eq, ← hyb_eq]
    exact hab
  have hcard : 2 ≤ C.card := Finset.one_lt_card.2 ⟨ya, hyaC, yb, hybC, hne_y⟩
  exact hcard.trans hC

/-- On any nontrivial finite metric space, `1 ≤ doublingDim P`. -/
public theorem one_le_doublingDim (P : Type*) [MetricSpace P] [Finite P] [Nontrivial P] :
    1 ≤ doublingDim P := by
  unfold doublingDim
  have h2 : (2 : ℝ) ≤ (doublingConst P : ℝ) := by exact_mod_cast two_le_doublingConst P
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 (doublingConst P : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2

/-! ### Lemma 2.1 (Subadditivity of Dimension): Counterexample and Three Repairs -/

/-- Any finite metric space admitting an isometric embedding into `ℝ` has closed-ball doubling
constant at most `3`. -/
public theorem doublingConst_le_three_of_isometry_real {P : Type*} [MetricSpace P] [Finite P]
    (f : P → ℝ) (hf : ∀ x y : P, dist x y = |f x - f y|) :
    doublingConst P ≤ 3 := by
  have := Fintype.ofFinite P
  apply doublingConst_le
  intro x r hr
  classical
  let L : Finset P := Finset.univ.filter fun z ↦ f x - r ≤ f z ∧ f z < f x - r / 2
  let R : Finset P := Finset.univ.filter fun z ↦ f x + r / 2 < f z ∧ f z ≤ f x + r
  let sL : Finset P := if hL : L.Nonempty then {hL.choose} else ∅
  let sR : Finset P := if hR : R.Nonempty then {hR.choose} else ∅
  let C : Finset P := insert x (sL ∪ sR)
  refine ⟨C, ?_, ?_⟩
  · have h1 : sL.card ≤ 1 := by dsimp [sL]; split_ifs <;> simp
    have h2 : sR.card ≤ 1 := by dsimp [sR]; split_ifs <;> simp
    calc C.card ≤ (sL ∪ sR).card + 1 := Finset.card_insert_le _ _
      _ ≤ sL.card + sR.card + 1 := by gcongr; exact Finset.card_union_le _ _
      _ ≤ 1 + 1 + 1 := by omega
  · intro z hz
    rw [Metric.mem_closedBall, hf] at hz
    have hbounds : f x - r ≤ f z ∧ f z ≤ f x + r := by
      have := abs_le.1 hz
      constructor <;> linarith
    by_cases hmid : |f z - f x| ≤ r / 2
    · exact Set.mem_biUnion (Finset.mem_insert_self x _)
        (by rw [Metric.mem_closedBall, hf]; exact hmid)
    · push Not at hmid
      rcases lt_or_ge (f z) (f x - r / 2) with hlt | hge
      · have hzL : z ∈ L := Finset.mem_filter.2 ⟨Finset.mem_univ z, hbounds.1, hlt⟩
        have hL : L.Nonempty := ⟨z, hzL⟩
        have hcL := Finset.mem_filter.1 hL.choose_spec
        have hmemC : hL.choose ∈ C := by
          simp [C, sL, hL]
        refine Set.mem_biUnion hmemC ?_
        rw [Metric.mem_closedBall, hf, abs_le]
        constructor <;> linarith [hcL.2.1, hcL.2.2, hbounds.1, hlt]
      · have hgt : f x + r / 2 < f z := by
          rcases le_or_gt (f z) (f x) with hle | hgt'
          · exfalso
            have : |f z - f x| = f x - f z := by
              rw [abs_of_nonpos (by linarith)]; ring
            linarith
          · have : |f z - f x| = f z - f x := abs_of_pos (by linarith)
            linarith
        have hzR : z ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ z, hgt, hbounds.2⟩
        have hR : R.Nonempty := ⟨z, hzR⟩
        have hcR := Finset.mem_filter.1 hR.choose_spec
        have hmemC : hR.choose ∈ C := by
          simp [C, sR, hR]
        refine Set.mem_biUnion hmemC ?_
        rw [Metric.mem_closedBall, hf, abs_le]
        constructor <;> linarith [hcR.2.1, hcR.2.2, hbounds.2, hgt]

/-- Any finite metric space admitting an isometric embedding into `ℝ` also has open-ball doubling
constant at most `3`. -/
public theorem openDoublingConst_le_three_of_isometry_real {P : Type*} [MetricSpace P] [Finite P]
    (f : P → ℝ) (hf : ∀ x y : P, dist x y = |f x - f y|) :
    openDoublingConst P ≤ 3 := by
  have := Fintype.ofFinite P
  apply openDoublingConst_le
  intro x r hr
  classical
  let L : Finset P := Finset.univ.filter fun z ↦ f x - r < f z ∧ f z ≤ f x - r / 2
  let R : Finset P := Finset.univ.filter fun z ↦ f x + r / 2 ≤ f z ∧ f z < f x + r
  let sL : Finset P := if hL : L.Nonempty then {hL.choose} else ∅
  let sR : Finset P := if hR : R.Nonempty then {hR.choose} else ∅
  let C : Finset P := insert x (sL ∪ sR)
  refine ⟨C, ?_, ?_⟩
  · have h1 : sL.card ≤ 1 := by dsimp [sL]; split_ifs <;> simp
    have h2 : sR.card ≤ 1 := by dsimp [sR]; split_ifs <;> simp
    calc C.card ≤ (sL ∪ sR).card + 1 := Finset.card_insert_le _ _
      _ ≤ sL.card + sR.card + 1 := by gcongr; exact Finset.card_union_le _ _
      _ ≤ 1 + 1 + 1 := by omega
  · intro z hz
    rw [Metric.mem_ball, hf] at hz
    have hbounds : f x - r < f z ∧ f z < f x + r := by
      have := abs_lt.1 hz
      constructor <;> linarith
    by_cases hmid : |f z - f x| < r / 2
    · exact Set.mem_biUnion (Finset.mem_insert_self x _)
        (by rw [Metric.mem_ball, hf]; exact hmid)
    · push Not at hmid
      rcases le_or_gt (f z) (f x - r / 2) with hle | hgt
      · have hzL : z ∈ L := Finset.mem_filter.2 ⟨Finset.mem_univ z, hbounds.1, hle⟩
        have hL : L.Nonempty := ⟨z, hzL⟩
        have hcL := Finset.mem_filter.1 hL.choose_spec
        have hmemC : hL.choose ∈ C := by simp [C, sL, hL]
        refine Set.mem_biUnion hmemC ?_
        rw [Metric.mem_ball, hf, abs_lt]
        constructor <;> linarith [hcL.2.1, hcL.2.2, hbounds.1, hle]
      · have hge : f x + r / 2 ≤ f z := by
          rcases le_or_gt (f z) (f x) with hle' | hgt'
          · exfalso
            have : |f z - f x| = f x - f z := by
              rw [abs_of_nonpos (by linarith)]; ring
            linarith
          · have : |f z - f x| = f z - f x := abs_of_pos (by linarith)
            linarith
        have hzR : z ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ z, hge, hbounds.2⟩
        have hR : R.Nonempty := ⟨z, hzR⟩
        have hcR := Finset.mem_filter.1 hR.choose_spec
        have hmemC : hR.choose ∈ C := by simp [C, sR, hR]
        refine Set.mem_biUnion hmemC ?_
        rw [Metric.mem_ball, hf, abs_lt]
        constructor <;> linarith [hcR.2.1, hcR.2.2, hbounds.2, hge]

private def counterexampleX : Fin 10 → ℤ
  | 0 => 0
  | 1 => -1999
  | 2 => -1998
  | 3 => -1997
  | 4 => -1996
  | 5 => -695
  | 6 => -694
  | 7 => 707
  | 8 => 708
  | 9 => 2009

private def counterexampleY : Fin 10 → ℤ
  | 0 => 0
  | 1 => -1991
  | 2 => -692
  | 3 => 707
  | 4 => 2006
  | 5 => -1995
  | 6 => 2004
  | 7 => -1997
  | 8 => 2002
  | 9 => -1999

private lemma counterexampleX_injective : Function.Injective counterexampleX := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [counterexampleX]

private lemma counterexampleY_injective : Function.Injective counterexampleY := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [counterexampleY]

private lemma counterexample_radius_bound (j : Fin 10) :
    max |(counterexampleX j : ℝ) - (counterexampleX 0 : ℝ)|
      |(counterexampleY j : ℝ) - (counterexampleY 0 : ℝ)| < 2010 := by
  fin_cases j <;> norm_num [counterexampleX, counterexampleY]

private lemma counterexample_pairwise_sep (i j : Fin 10) (hij : i ≠ j) :
    (1005 : ℝ) < max |(counterexampleX i : ℝ) - (counterexampleX j : ℝ)|
      |(counterexampleY i : ℝ) - (counterexampleY j : ℝ)| := by
  fin_cases i <;> fin_cases j <;> simp_all [counterexampleX, counterexampleY] <;> norm_num

/-- **Counterexample to Lemma 2.1 (Subadditivity of Dimension, `main.tex:228-231`)**:
Under the ball-doubling definition (`main.tex:225`) for two metrics `d₁, d₂` on the same
10-point finite set `Fin 10`, we have `ddim(P, d₁) + ddim(P, d₂) < ddim(P, max(d₁, d₂))`.
Concretely, `ρ(d₁) ≤ 3`, `ρ(d₂) ≤ 3`, while `ρ(max(d₁, d₂)) ≥ 10 > 9`. -/
public theorem subadditivity_ball_doubling_counterexample :
    ∃ (d₁ d₂ : MetricSpace (Fin 10)),
      @doublingDim (Fin 10) d₁ + @doublingDim (Fin 10) d₂ <
        @doublingDim (Fin 10) (prodMetricTwo d₁ d₂) := by
  let d₁ : MetricSpace (Fin 10) :=
    MetricSpace.induced (fun i : Fin 10 ↦ (counterexampleX i : ℝ))
      (fun _ _ h ↦ counterexampleX_injective (Int.cast_injective h)) inferInstance
  let d₂ : MetricSpace (Fin 10) :=
    MetricSpace.induced (fun i : Fin 10 ↦ (counterexampleY i : ℝ))
      (fun _ _ h ↦ counterexampleY_injective (Int.cast_injective h)) inferInstance
  refine ⟨d₁, d₂, ?_⟩
  have hρ₁ : @doublingConst (Fin 10) d₁ ≤ 3 :=
    @doublingConst_le_three_of_isometry_real (Fin 10) d₁ _
      (fun i ↦ (counterexampleX i : ℝ))
      (fun a b ↦ Real.dist_eq (counterexampleX a) (counterexampleX b))
  have hρ₂ : @doublingConst (Fin 10) d₂ ≤ 3 :=
    @doublingConst_le_three_of_isometry_real (Fin 10) d₂ _
      (fun i ↦ (counterexampleY i : ℝ))
      (fun a b ↦ Real.dist_eq (counterexampleY a) (counterexampleY b))
  have hρd : 10 ≤ @doublingConst (Fin 10) (prodMetricTwo d₁ d₂) := by
    apply @le_doublingConst (Fin 10) (prodMetricTwo d₁ d₂) _
    intro k hk
    obtain ⟨C, hC, hcov⟩ := hk 0 2010 (by norm_num)
    have hsub : (Finset.univ : Finset (Fin 10)) ⊆ C := by
      intro j _
      have hj :
          j ∈ @Metric.closedBall (Fin 10) (prodMetricTwo d₁ d₂).toPseudoMetricSpace 0 2010 := by
        rw [@Metric.mem_closedBall (Fin 10) (prodMetricTwo d₁ d₂).toPseudoMetricSpace,
          dist_prodMetricTwo]
        exact (counterexample_radius_bound j).le
      obtain ⟨y, hyC, hjy⟩ := Set.mem_iUnion₂.1 (hcov hj)
      have heq : j = y := by
        by_contra hne
        have h1 := counterexample_pairwise_sep j y hne
        have h2 : @dist (Fin 10) (prodMetricTwo d₁ d₂).toDist j y ≤ 2010 / 2 :=
          @Metric.mem_closedBall (Fin 10) (prodMetricTwo d₁ d₂).toPseudoMetricSpace _ _ _ |>.1 hjy
        have hdist : @dist (Fin 10) (prodMetricTwo d₁ d₂).toDist j y =
            max |(counterexampleX j : ℝ) - (counterexampleX y : ℝ)|
              |(counterexampleY j : ℝ) - (counterexampleY y : ℝ)| := by
          rw [dist_prodMetricTwo]
          exact congrArg₂ max (Real.dist_eq _ _) (Real.dist_eq _ _)
        linarith
      rwa [heq]
    have : 10 ≤ C.card := by
      simpa using Finset.card_le_card hsub
    exact this.trans hC
  have hpos₁ : (0 : ℝ) < (@doublingConst (Fin 10) d₁ : ℝ) := by
    have := @one_le_doublingConst (Fin 10) d₁ _ _
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one this)
  have hpos₂ : (0 : ℝ) < (@doublingConst (Fin 10) d₂ : ℝ) := by
    have := @one_le_doublingConst (Fin 10) d₂ _ _
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one this)
  have hprod_lt :
      ((@doublingConst (Fin 10) d₁ : ℝ) * (@doublingConst (Fin 10) d₂ : ℝ)) <
        (@doublingConst (Fin 10) (prodMetricTwo d₁ d₂) : ℝ) := by
    have h1 : (@doublingConst (Fin 10) d₁ : ℝ) ≤ 3 := by exact_mod_cast hρ₁
    have h2 : (@doublingConst (Fin 10) d₂ : ℝ) ≤ 3 := by exact_mod_cast hρ₂
    have h3 : (10 : ℝ) ≤ (@doublingConst (Fin 10) (prodMetricTwo d₁ d₂) : ℝ) := by
      exact_mod_cast hρd
    nlinarith
  unfold doublingDim
  rw [← Real.logb_mul hpos₁.ne' hpos₂.ne']
  exact Real.logb_lt_logb (by norm_num) (mul_pos hpos₁ hpos₂) hprod_lt

/-- Open-ball version of `subadditivity_ball_doubling_counterexample` on the same 10-point
metric space `Fin 10`. -/
public theorem subadditivity_open_ball_doubling_counterexample :
    ∃ (d₁ d₂ : MetricSpace (Fin 10)),
      @openDoublingDim (Fin 10) d₁ + @openDoublingDim (Fin 10) d₂ <
        @openDoublingDim (Fin 10) (prodMetricTwo d₁ d₂) := by
  let d₁ : MetricSpace (Fin 10) :=
    MetricSpace.induced (fun i : Fin 10 ↦ (counterexampleX i : ℝ))
      (fun _ _ h ↦ counterexampleX_injective (Int.cast_injective h)) inferInstance
  let d₂ : MetricSpace (Fin 10) :=
    MetricSpace.induced (fun i : Fin 10 ↦ (counterexampleY i : ℝ))
      (fun _ _ h ↦ counterexampleY_injective (Int.cast_injective h)) inferInstance
  refine ⟨d₁, d₂, ?_⟩
  have hρ₁ : @openDoublingConst (Fin 10) d₁ ≤ 3 :=
    @openDoublingConst_le_three_of_isometry_real (Fin 10) d₁ _
      (fun i ↦ (counterexampleX i : ℝ))
      (fun a b ↦ Real.dist_eq (counterexampleX a) (counterexampleX b))
  have hρ₂ : @openDoublingConst (Fin 10) d₂ ≤ 3 :=
    @openDoublingConst_le_three_of_isometry_real (Fin 10) d₂ _
      (fun i ↦ (counterexampleY i : ℝ))
      (fun a b ↦ Real.dist_eq (counterexampleY a) (counterexampleY b))
  have hpos₁ : 1 ≤ @openDoublingConst (Fin 10) d₁ := by
    apply @le_openDoublingConst (Fin 10) d₁ _
    intro k hk
    obtain ⟨C, hC, hcov⟩ := hk 0 1 zero_lt_one
    have h0 : (0 : Fin 10) ∈ @Metric.ball (Fin 10) d₁.toPseudoMetricSpace 0 1 := by
      rw [@Metric.mem_ball (Fin 10) d₁.toPseudoMetricSpace, @dist_self _ d₁.toPseudoMetricSpace]
      exact zero_lt_one
    obtain ⟨y, hyC, _⟩ := Set.mem_iUnion₂.1 (hcov h0)
    exact (Finset.one_le_card.2 ⟨y, hyC⟩).trans hC
  have hpos₂ : 1 ≤ @openDoublingConst (Fin 10) d₂ := by
    apply @le_openDoublingConst (Fin 10) d₂ _
    intro k hk
    obtain ⟨C, hC, hcov⟩ := hk 0 1 zero_lt_one
    have h0 : (0 : Fin 10) ∈ @Metric.ball (Fin 10) d₂.toPseudoMetricSpace 0 1 := by
      rw [@Metric.mem_ball (Fin 10) d₂.toPseudoMetricSpace, @dist_self _ d₂.toPseudoMetricSpace]
      exact zero_lt_one
    obtain ⟨y, hyC, _⟩ := Set.mem_iUnion₂.1 (hcov h0)
    exact (Finset.one_le_card.2 ⟨y, hyC⟩).trans hC
  have hρd : 10 ≤ @openDoublingConst (Fin 10) (prodMetricTwo d₁ d₂) := by
    apply @le_openDoublingConst (Fin 10) (prodMetricTwo d₁ d₂) _
    intro k hk
    obtain ⟨C, hC, hcov⟩ := hk 0 2010 (by norm_num)
    have hsub : (Finset.univ : Finset (Fin 10)) ⊆ C := by
      intro j _
      have hj : j ∈ @Metric.ball (Fin 10) (prodMetricTwo d₁ d₂).toPseudoMetricSpace 0 2010 := by
        rw [@Metric.mem_ball (Fin 10) (prodMetricTwo d₁ d₂).toPseudoMetricSpace, dist_prodMetricTwo]
        exact counterexample_radius_bound j
      obtain ⟨y, hyC, hjy⟩ := Set.mem_iUnion₂.1 (hcov hj)
      have heq : j = y := by
        by_contra hne
        have h1 := counterexample_pairwise_sep j y hne
        have h2 : @dist (Fin 10) (prodMetricTwo d₁ d₂).toDist j y < 2010 / 2 :=
          @Metric.mem_ball (Fin 10) (prodMetricTwo d₁ d₂).toPseudoMetricSpace _ _ _ |>.1 hjy
        have hdist : @dist (Fin 10) (prodMetricTwo d₁ d₂).toDist j y =
            max |(counterexampleX j : ℝ) - (counterexampleX y : ℝ)|
              |(counterexampleY j : ℝ) - (counterexampleY y : ℝ)| := by
          rw [dist_prodMetricTwo]
          exact congrArg₂ max (Real.dist_eq _ _) (Real.dist_eq _ _)
        linarith
      rwa [heq]
    have : 10 ≤ C.card := by
      simpa using Finset.card_le_card hsub
    exact this.trans hC
  have hp1 : (0 : ℝ) < (@openDoublingConst (Fin 10) d₁ : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos₁)
  have hp2 : (0 : ℝ) < (@openDoublingConst (Fin 10) d₂ : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos₂)
  have hprod_lt :
      ((@openDoublingConst (Fin 10) d₁ : ℝ) * (@openDoublingConst (Fin 10) d₂ : ℝ)) <
        (@openDoublingConst (Fin 10) (prodMetricTwo d₁ d₂) : ℝ) := by
    have h1 : (@openDoublingConst (Fin 10) d₁ : ℝ) ≤ 3 := by exact_mod_cast hρ₁
    have h2 : (@openDoublingConst (Fin 10) d₂ : ℝ) ≤ 3 := by exact_mod_cast hρ₂
    have h3 : (10 : ℝ) ≤ (@openDoublingConst (Fin 10) (prodMetricTwo d₁ d₂) : ℝ) := by
      exact_mod_cast hρd
    nlinarith
  unfold openDoublingDim
  rw [← Real.logb_mul hp1.ne' hp2.ne']
  exact Real.logb_lt_logb (by norm_num) (mul_pos hp1 hp2) hprod_lt

/-- Iterative halving lemma: in a metric space with doubling constant at most `ρ`, any closed
ball of radius `r ≥ 0` can be covered by at most `ρ ^ k` closed balls of radius `r / 2 ^ k`. -/
public theorem cover_closedBall_div_two_pow {P : Type*} [MetricSpace P] {ρ : ℕ}
    (hρ : HasDoublingConst P ρ) (x : P) (r : ℝ) (hr : 0 ≤ r) (k : ℕ) :
    ∃ C : Finset P, C.card ≤ ρ ^ k ∧
      Metric.closedBall x r ⊆ ⋃ y ∈ C, Metric.closedBall y (r / (2 : ℝ) ^ k) := by
  classical
  induction k with
  | zero =>
    refine ⟨{x}, by simp, ?_⟩
    intro z hz
    simpa using hz
  | succ k ih =>
    obtain ⟨C, hC, hcov⟩ := ih
    have hrk : 0 ≤ r / (2 : ℝ) ^ k := div_nonneg hr (by positivity)
    choose f hf_card hf_cov using fun y : P ↦ hρ y (r / (2 : ℝ) ^ k) hrk
    refine ⟨C.biUnion f, ?_, ?_⟩
    · calc (C.biUnion f).card ≤ ∑ y ∈ C, (f y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ C, ρ := Finset.sum_le_sum (fun y _ ↦ hf_card y)
        _ = C.card * ρ := by simp
        _ ≤ ρ ^ k * ρ := Nat.mul_le_mul_right ρ hC
        _ = ρ ^ (k + 1) := by rw [pow_succ]
    · intro z hz
      obtain ⟨y, hyC, hzy⟩ := Set.mem_iUnion₂.1 (hcov hz)
      obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.1 (hf_cov y hzy)
      refine Set.mem_biUnion (Finset.mem_biUnion.2 ⟨y, hyC, hw⟩) ?_
      have hrad : r / (2 : ℝ) ^ k / 2 = r / (2 : ℝ) ^ (k + 1) := by
        rw [div_div, pow_succ]
      rwa [hrad] at hzw

/-- **Repair (a) of Lemma 2.1 (Two metrics on the same set `P`)**:
Covering each coordinate ball by `ρᵢ²` balls of radius `r / 4` and choosing a representative in
each nonempty intersection yields `ρ(P, max(d₁, d₂)) ≤ ρ(P, d₁)² · ρ(P, d₂)²`. -/
public theorem doublingConst_prodMetricTwo_le {P : Type*} [Finite P]
    (d₁ d₂ : MetricSpace P) :
    @doublingConst P (prodMetricTwo d₁ d₂) ≤
      (@doublingConst P d₁) ^ 2 * (@doublingConst P d₂) ^ 2 := by
  have := Fintype.ofFinite P
  classical
  apply @doublingConst_le P (prodMetricTwo d₁ d₂)
  intro x r hr
  obtain ⟨C₁, hC₁, hcov₁⟩ :=
    @cover_closedBall_div_two_pow P d₁ (@doublingConst P d₁)
      (@hasDoublingConst_doublingConst P d₁ _) x r hr 2
  obtain ⟨C₂, hC₂, hcov₂⟩ :=
    @cover_closedBall_div_two_pow P d₂ (@doublingConst P d₂)
      (@hasDoublingConst_doublingConst P d₂ _) x r hr 2
  let cell (p : P × P) : Finset P :=
    Finset.univ.filter fun z ↦
      @dist P d₁.toDist z p.1 ≤ r / 4 ∧ @dist P d₂.toDist z p.2 ≤ r / 4
  let nonemptyCells := (C₁ ×ˢ C₂).filter (fun p ↦ (cell p).Nonempty)
  let rep (p : P × P) : Finset P :=
    if h : (cell p).Nonempty then {h.choose} else ∅
  refine ⟨nonemptyCells.biUnion rep, ?_, ?_⟩
  · calc (nonemptyCells.biUnion rep).card
        ≤ ∑ p ∈ nonemptyCells, (rep p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ nonemptyCells, 1 := Finset.sum_le_sum fun p _ ↦ by
            dsimp [rep]; split_ifs <;> simp
      _ = nonemptyCells.card := by simp
      _ ≤ (C₁ ×ˢ C₂).card := Finset.card_filter_le _ _
      _ = C₁.card * C₂.card := Finset.card_product C₁ C₂
      _ ≤ (@doublingConst P d₁) ^ 2 * (@doublingConst P d₂) ^ 2 :=
            Nat.mul_le_mul hC₁ hC₂
  · intro z hz
    rw [closedBall_prodMetricTwo] at hz
    obtain ⟨y₁, hy₁, hzy₁⟩ := Set.mem_iUnion₂.1 (hcov₁ hz.1)
    obtain ⟨y₂, hy₂, hzy₂⟩ := Set.mem_iUnion₂.1 (hcov₂ hz.2)
    have hzy₁' : @dist P d₁.toDist z y₁ ≤ r / 4 := by
      have := (@Metric.mem_closedBall P d₁.toPseudoMetricSpace _ _ _).1 hzy₁
      norm_num at this; exact this
    have hzy₂' : @dist P d₂.toDist z y₂ ≤ r / 4 := by
      have := (@Metric.mem_closedBall P d₂.toPseudoMetricSpace _ _ _).1 hzy₂
      norm_num at this; exact this
    have hzcell : z ∈ cell (y₁, y₂) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ z, hzy₁', hzy₂'⟩
    have hne : (cell (y₁, y₂)).Nonempty := ⟨z, hzcell⟩
    have hp_mem : (y₁, y₂) ∈ nonemptyCells :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hy₁, hy₂⟩, hne⟩
    have hrep_mem : hne.choose ∈ nonemptyCells.biUnion rep := by
      refine Finset.mem_biUnion.2 ⟨(y₁, y₂), hp_mem, ?_⟩
      simp [rep, hne]
    refine Set.mem_biUnion hrep_mem ?_
    have hch := (Finset.mem_filter.1 hne.choose_spec).2
    rw [@Metric.mem_closedBall P (prodMetricTwo d₁ d₂).toPseudoMetricSpace,
      dist_prodMetricTwo, max_le_iff]
    constructor
    · calc @dist P d₁.toDist z hne.choose
          ≤ @dist P d₁.toDist z y₁ + @dist P d₁.toDist y₁ hne.choose :=
            @dist_triangle P d₁.toPseudoMetricSpace z y₁ hne.choose
        _ = @dist P d₁.toDist z y₁ + @dist P d₁.toDist hne.choose y₁ := by
            rw [@dist_comm P d₁.toPseudoMetricSpace y₁ hne.choose]
        _ ≤ r / 4 + r / 4 := add_le_add hzy₁' hch.1
        _ = r / 2 := by ring
    · calc @dist P d₂.toDist z hne.choose
          ≤ @dist P d₂.toDist z y₂ + @dist P d₂.toDist y₂ hne.choose :=
            @dist_triangle P d₂.toPseudoMetricSpace z y₂ hne.choose
        _ = @dist P d₂.toDist z y₂ + @dist P d₂.toDist hne.choose y₂ := by
            rw [@dist_comm P d₂.toPseudoMetricSpace y₂ hne.choose]
        _ ≤ r / 4 + r / 4 := add_le_add hzy₂' hch.2
        _ = r / 2 := by ring

/-- **Repair (a) of Lemma 2.1 in logarithmic form**: for two metrics on a nonempty finite set `P`,
`ddim(P, max(d₁, d₂)) ≤ 2 * (ddim(P, d₁) + ddim(P, d₂))`. -/
public theorem doublingDim_prodMetricTwo_le {P : Type*} [Finite P] [Nonempty P]
    (d₁ d₂ : MetricSpace P) :
    @doublingDim P (prodMetricTwo d₁ d₂) ≤
      2 * (@doublingDim P d₁ + @doublingDim P d₂) := by
  have hpos₁ : (0 : ℝ) < (@doublingConst P d₁ : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (@one_le_doublingConst P d₁ _ _))
  have hpos₂ : (0 : ℝ) < (@doublingConst P d₂ : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (@one_le_doublingConst P d₂ _ _))
  have hposd : (0 : ℝ) < (@doublingConst P (prodMetricTwo d₁ d₂) : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one
      (@one_le_doublingConst P (prodMetricTwo d₁ d₂) _ _))
  have hle : (@doublingConst P (prodMetricTwo d₁ d₂) : ℝ) ≤
      (@doublingConst P d₁ : ℝ) ^ 2 * (@doublingConst P d₂ : ℝ) ^ 2 := by
    exact_mod_cast doublingConst_prodMetricTwo_le d₁ d₂
  unfold doublingDim
  calc Real.logb 2 (@doublingConst P (prodMetricTwo d₁ d₂) : ℝ)
      ≤ Real.logb 2 ((@doublingConst P d₁ : ℝ) ^ 2 * (@doublingConst P d₂ : ℝ) ^ 2) :=
        Real.logb_le_logb_of_le (by norm_num) hposd hle
    _ = Real.logb 2 ((@doublingConst P d₁ : ℝ) ^ 2) +
          Real.logb 2 ((@doublingConst P d₂ : ℝ) ^ 2) :=
        Real.logb_mul (pow_pos hpos₁ 2).ne' (pow_pos hpos₂ 2).ne'
    _ = 2 * Real.logb 2 (@doublingConst P d₁ : ℝ) +
          2 * Real.logb 2 (@doublingConst P d₂ : ℝ) := by
        rw [Real.logb_pow, Real.logb_pow]; push_cast; ring
    _ = 2 * (Real.logb 2 (@doublingConst P d₁ : ℝ) +
          Real.logb 2 (@doublingConst P d₂ : ℝ)) := by ring

/-- **Repair (a) of Lemma 2.1 for `m ≥ 1` metrics on `P`**:
`ρ(P, d) ≤ ∏ i, ρ(P, d_i)²`. -/
public theorem doublingConst_prodMetric_le {P : Type*} [Finite P] {m : ℕ} [NeZero m]
    (d : Fin m → MetricSpace P) :
    @doublingConst P (prodMetric d) ≤ ∏ i : Fin m, (@doublingConst P (d i)) ^ 2 := by
  have := Fintype.ofFinite P
  classical
  apply @doublingConst_le P (prodMetric d)
  intro x r hr
  choose C hC_card hC_cov using fun i : Fin m ↦
    @cover_closedBall_div_two_pow P (d i) (@doublingConst P (d i))
      (@hasDoublingConst_doublingConst P (d i) _) x r hr 2
  let boxes : Finset (Fin m → P) := Fintype.piFinset C
  let cell (f : Fin m → P) : Finset P :=
    Finset.univ.filter fun z ↦ ∀ i : Fin m, @dist P (d i).toDist z (f i) ≤ r / 4
  let nonemptyBoxes := boxes.filter (fun f ↦ (cell f).Nonempty)
  let rep (f : Fin m → P) : Finset P :=
    if h : (cell f).Nonempty then {h.choose} else ∅
  refine ⟨nonemptyBoxes.biUnion rep, ?_, ?_⟩
  · calc (nonemptyBoxes.biUnion rep).card
        ≤ ∑ f ∈ nonemptyBoxes, (rep f).card := Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ nonemptyBoxes, 1 := Finset.sum_le_sum fun f _ ↦ by
            dsimp [rep]; split_ifs <;> simp
      _ = nonemptyBoxes.card := by simp
      _ ≤ boxes.card := Finset.card_filter_le _ _
      _ = ∏ i : Fin m, (C i).card := Fintype.card_piFinset C
      _ ≤ ∏ i : Fin m, (@doublingConst P (d i)) ^ 2 :=
            Finset.prod_le_prod (fun i _ ↦ hC_card i)
  · intro z hz
    rw [closedBall_prodMetric, Set.mem_iInter] at hz
    have hcov_i : ∀ i : Fin m, ∃ y ∈ C i, @dist P (d i).toDist z y ≤ r / 4 := by
      intro i
      obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.1 (hC_cov i (hz i))
      have hzy' := (@Metric.mem_closedBall P (d i).toPseudoMetricSpace _ _ _).1 hzy
      norm_num at hzy'
      exact ⟨y, hy, hzy'⟩
    choose f hf_mem hf_dist using hcov_i
    have hzcell : z ∈ cell f := Finset.mem_filter.2 ⟨Finset.mem_univ z, hf_dist⟩
    have hne : (cell f).Nonempty := ⟨z, hzcell⟩
    have hf_box : f ∈ nonemptyBoxes :=
      Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 hf_mem, hne⟩
    have hrep_mem : hne.choose ∈ nonemptyBoxes.biUnion rep :=
      Finset.mem_biUnion.2 ⟨f, hf_box, by simp [rep, hne]⟩
    refine Set.mem_biUnion hrep_mem ?_
    have hch := (Finset.mem_filter.1 hne.choose_spec).2
    rw [@Metric.mem_closedBall P (prodMetric d).toPseudoMetricSpace, dist_prodMetric_le_iff]
    intro i
    calc @dist P (d i).toDist z hne.choose
        ≤ @dist P (d i).toDist z (f i) + @dist P (d i).toDist (f i) hne.choose :=
          @dist_triangle P (d i).toPseudoMetricSpace z (f i) hne.choose
      _ = @dist P (d i).toDist z (f i) + @dist P (d i).toDist hne.choose (f i) := by
          rw [@dist_comm P (d i).toPseudoMetricSpace (f i) hne.choose]
      _ ≤ r / 4 + r / 4 := add_le_add (hf_dist i) (hch i)
      _ = r / 2 := by ring

/-- **Repair (a) of Lemma 2.1 for `m ≥ 1` metrics in logarithmic form**:
`ddim(P, d) ≤ 2 * ∑ i, ddim(P, d_i)`. -/
public theorem doublingDim_prodMetric_le {P : Type*} [Finite P] [Nonempty P] {m : ℕ} [NeZero m]
    (d : Fin m → MetricSpace P) :
    @doublingDim P (prodMetric d) ≤ 2 * ∑ i : Fin m, @doublingDim P (d i) := by
  have hposd : (0 : ℝ) < (@doublingConst P (prodMetric d) : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one
      (@one_le_doublingConst P (prodMetric d) _ _))
  have hpos_i : ∀ i : Fin m, (0 : ℝ) < (@doublingConst P (d i) : ℝ) := fun i ↦ by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (@one_le_doublingConst P (d i) _ _))
  have hle : (@doublingConst P (prodMetric d) : ℝ) ≤
      ∏ i : Fin m, ((@doublingConst P (d i) : ℝ) ^ 2) := by
    exact_mod_cast doublingConst_prodMetric_le d
  have hlog_prod : ∀ s : Finset (Fin m),
      Real.logb 2 (∏ i ∈ s, ((@doublingConst P (d i) : ℝ) ^ 2)) =
        ∑ i ∈ s, 2 * Real.logb 2 (@doublingConst P (d i) : ℝ) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha_ne : ((@doublingConst P (d a) : ℝ) ^ 2) ≠ 0 := (pow_pos (hpos_i a) 2).ne'
      have hs_ne : (∏ i ∈ s, ((@doublingConst P (d i) : ℝ) ^ 2)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ ↦ (pow_pos (hpos_i i) 2).ne'
      rw [Real.logb_mul ha_ne hs_ne, ih, Real.logb_pow]
      push_cast
      ring
  unfold doublingDim
  calc Real.logb 2 (@doublingConst P (prodMetric d) : ℝ)
      ≤ Real.logb 2 (∏ i : Fin m, ((@doublingConst P (d i) : ℝ) ^ 2)) :=
        Real.logb_le_logb_of_le (by norm_num) hposd hle
    _ = ∑ i : Fin m, 2 * Real.logb 2 (@doublingConst P (d i) : ℝ) := hlog_prod Finset.univ
    _ = 2 * ∑ i : Fin m, Real.logb 2 (@doublingConst P (d i) : ℝ) := by
        rw [Finset.mul_sum]

/-- **Repair (b) of Lemma 2.1 (Cartesian product of two metric spaces)**:
On `P₁ × P₂` with the $\ell_\infty$-product metric (`Prod.metricSpaceMax`), exact subadditivity
`ρ(P₁ × P₂) ≤ ρ(P₁) · ρ(P₂)` holds because product centers `(y₁, y₂)` lie in `P₁ × P₂`. -/
public theorem doublingConst_prod_le (P₁ P₂ : Type*) [MetricSpace P₁] [MetricSpace P₂]
    [Finite P₁] [Finite P₂] :
    doublingConst (P₁ × P₂) ≤ doublingConst P₁ * doublingConst P₂ := by
  classical
  apply doublingConst_le
  intro x r hr
  obtain ⟨C₁, hC₁, hcov₁⟩ := hasDoublingConst_doublingConst P₁ x.1 r hr
  obtain ⟨C₂, hC₂, hcov₂⟩ := hasDoublingConst_doublingConst P₂ x.2 r hr
  refine ⟨C₁ ×ˢ C₂, ?_, ?_⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul hC₁ hC₂
  · intro z hz
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hz
    obtain ⟨y₁, hy₁, hzy₁⟩ := Set.mem_iUnion₂.1 (hcov₁ (Metric.mem_closedBall.2 hz.1))
    obtain ⟨y₂, hy₂, hzy₂⟩ := Set.mem_iUnion₂.1 (hcov₂ (Metric.mem_closedBall.2 hz.2))
    have hmem : (y₁, y₂) ∈ C₁ ×ˢ C₂ := Finset.mem_product.2 ⟨hy₁, hy₂⟩
    refine Set.mem_biUnion hmem ?_
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    exact ⟨Metric.mem_closedBall.1 hzy₁, Metric.mem_closedBall.1 hzy₂⟩

/-- **Repair (b) of Lemma 2.1 in logarithmic form**: exact subadditivity on `P₁ × P₂`. -/
public theorem doublingDim_prod_le (P₁ P₂ : Type*) [MetricSpace P₁] [MetricSpace P₂]
    [Finite P₁] [Finite P₂] [Nonempty P₁] [Nonempty P₂] :
    doublingDim (P₁ × P₂) ≤ doublingDim P₁ + doublingDim P₂ := by
  have hpos₁ : (0 : ℝ) < (doublingConst P₁ : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_doublingConst P₁))
  have hpos₂ : (0 : ℝ) < (doublingConst P₂ : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_doublingConst P₂))
  have hposp : (0 : ℝ) < (doublingConst (P₁ × P₂) : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_doublingConst (P₁ × P₂)))
  unfold doublingDim
  rw [← Real.logb_mul hpos₁.ne' hpos₂.ne']
  exact Real.logb_le_logb_of_le (by norm_num) hposp (by exact_mod_cast doublingConst_prod_le P₁ P₂)

/-- Diameter-based doubling constant predicate: every subset of diameter at most `D` can be
covered by at most `ρ` subsets of diameter at most `D / 2`. -/
public def HasDiamDoublingConst (P : Type*) [MetricSpace P] (ρ : ℕ) : Prop :=
  ∀ (S : Set P) (D : ℝ), 0 ≤ D → (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) →
    ∃ (k : ℕ) (A : Fin k → Set P), k ≤ ρ ∧ S ⊆ ⋃ i, A i ∧
      ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≤ D / 2

/-- Every finite metric space has diameter-doubling constant at most its cardinality. -/
public theorem hasDiamDoublingConst_card (P : Type*) [MetricSpace P] [Fintype P] :
    HasDiamDoublingConst P (Fintype.card P) := by
  intro S D hD _
  let e := Fintype.equivFin P
  refine ⟨Fintype.card P, fun i ↦ {e.symm i}, le_rfl, ?_, ?_⟩
  · intro x _
    exact Set.mem_iUnion.2 ⟨e x, by simp⟩
  · intro i x hx y hy
    rw [Set.mem_singleton_iff] at hx hy
    rw [hx, hy, dist_self]
    linarith

/-- Minimum diameter-doubling constant of `(P, d)`. -/
public noncomputable def diamDoublingConst (P : Type*) [MetricSpace P] : ℕ :=
  sInf {ρ : ℕ | HasDiamDoublingConst P ρ}

/-- Diameter-based doubling dimension `log₂(diamDoublingConst P)`. -/
public noncomputable def diamDoublingDim (P : Type*) [MetricSpace P] : ℝ :=
  Real.logb 2 (diamDoublingConst P : ℝ)

/-- On any nonempty finite metric space, `1 ≤ diamDoublingConst P`. -/
public theorem one_le_diamDoublingConst (P : Type*) [MetricSpace P] [Finite P] [Nonempty P] :
    1 ≤ diamDoublingConst P := by
  have := Fintype.ofFinite P
  apply le_csInf ⟨Fintype.card P, hasDiamDoublingConst_card P⟩
  intro ρ hρ
  obtain ⟨x⟩ := ‹Nonempty P›
  obtain ⟨k, A, hk, hcov, _⟩ := hρ {x} 0 le_rfl (by intro a ha b hb; simp_all)
  obtain ⟨i, _⟩ := Set.mem_iUnion.1 (hcov (Set.mem_singleton x))
  exact (Nat.succ_le_succ (Nat.zero_le i.val)).trans ((Nat.succ_le_of_lt i.isLt).trans hk)

/-- **Repair (c) of Lemma 2.1 (Diameter-doubling on the same set `P`)**:
Exact subadditivity
`diamDoublingConst(P, max(d₁, d₂)) ≤ diamDoublingConst(P, d₁) · diamDoublingConst(P, d₂)`. -/
public theorem diamDoublingConst_prodMetricTwo_le {P : Type*} [Finite P]
    (d₁ d₂ : MetricSpace P) :
    @diamDoublingConst P (prodMetricTwo d₁ d₂) ≤
      @diamDoublingConst P d₁ * @diamDoublingConst P d₂ := by
  have := Fintype.ofFinite P
  have h₁ : @HasDiamDoublingConst P d₁ (@diamDoublingConst P d₁) :=
    Nat.sInf_mem (s := {ρ : ℕ | @HasDiamDoublingConst P d₁ ρ})
      ⟨Fintype.card P, @hasDiamDoublingConst_card P d₁ _⟩
  have h₂ : @HasDiamDoublingConst P d₂ (@diamDoublingConst P d₂) :=
    Nat.sInf_mem (s := {ρ : ℕ | @HasDiamDoublingConst P d₂ ρ})
      ⟨Fintype.card P, @hasDiamDoublingConst_card P d₂ _⟩
  apply Nat.sInf_le (s := {ρ : ℕ | @HasDiamDoublingConst P (prodMetricTwo d₁ d₂) ρ})
  intro S D hD hdiam
  obtain ⟨k₁, A₁, hk₁, hcov₁, hd₁⟩ := h₁ S D hD (fun x hx y hy ↦ by
    have h := hdiam x hx y hy
    rw [dist_prodMetricTwo] at h
    exact (max_le_iff.1 h).1)
  obtain ⟨k₂, A₂, hk₂, hcov₂, hd₂⟩ := h₂ S D hD (fun x hx y hy ↦ by
    have h := hdiam x hx y hy
    rw [dist_prodMetricTwo] at h
    exact (max_le_iff.1 h).2)
  let e := finProdFinEquiv (m := k₁) (n := k₂)
  refine ⟨k₁ * k₂, fun idx ↦ A₁ (e.symm idx).1 ∩ A₂ (e.symm idx).2,
    Nat.mul_le_mul hk₁ hk₂, ?_, ?_⟩
  · intro x hx
    obtain ⟨i₁, hi₁⟩ := Set.mem_iUnion.1 (hcov₁ hx)
    obtain ⟨i₂, hi₂⟩ := Set.mem_iUnion.1 (hcov₂ hx)
    refine Set.mem_iUnion.2 ⟨e (i₁, i₂), ?_⟩
    simpa [e] using And.intro hi₁ hi₂
  · intro idx x hx y hy
    rw [dist_prodMetricTwo, max_le_iff]
    exact ⟨hd₁ _ x hx.1 y hy.1, hd₂ _ x hx.2 y hy.2⟩

/-- **Repair (c) of Lemma 2.1 in logarithmic form**: exact subadditivity of diameter-doubling
dimension on the same finite set `P`. -/
public theorem diamDoublingDim_prodMetricTwo_le {P : Type*} [Finite P] [Nonempty P]
    (d₁ d₂ : MetricSpace P) :
    @diamDoublingDim P (prodMetricTwo d₁ d₂) ≤
      @diamDoublingDim P d₁ + @diamDoublingDim P d₂ := by
  have hpos₁ : (0 : ℝ) < (@diamDoublingConst P d₁ : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (@one_le_diamDoublingConst P d₁ _ _))
  have hpos₂ : (0 : ℝ) < (@diamDoublingConst P d₂ : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (@one_le_diamDoublingConst P d₂ _ _))
  have hposd : (0 : ℝ) < (@diamDoublingConst P (prodMetricTwo d₁ d₂) : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one
      (@one_le_diamDoublingConst P (prodMetricTwo d₁ d₂) _ _))
  unfold diamDoublingDim
  rw [← Real.logb_mul hpos₁.ne' hpos₂.ne']
  exact Real.logb_le_logb_of_le (by norm_num) hposd
    (by exact_mod_cast diamDoublingConst_prodMetricTwo_le d₁ d₂)

/-- `diamDoublingConst P` satisfies `HasDiamDoublingConst` on any finite metric space. -/
public theorem hasDiamDoublingConst_diamDoublingConst (P : Type*) [MetricSpace P] [Finite P] :
    HasDiamDoublingConst P (diamDoublingConst P) :=
  have := Fintype.ofFinite P
  Nat.sInf_mem (s := {ρ : ℕ | HasDiamDoublingConst P ρ})
    ⟨Fintype.card P, hasDiamDoublingConst_card P⟩

/-- `diamDoublingConst P ≤ ρ` whenever `HasDiamDoublingConst P ρ`. -/
public theorem diamDoublingConst_le {P : Type*} [MetricSpace P] {ρ : ℕ}
    (h : HasDiamDoublingConst P ρ) : diamDoublingConst P ≤ ρ := Nat.sInf_le h

/-- On any nonempty finite metric space, `0 ≤ diamDoublingDim P`. -/
public theorem diamDoublingDim_nonneg (P : Type*) [MetricSpace P] [Finite P] [Nonempty P] :
    0 ≤ diamDoublingDim P :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_diamDoublingConst P)

/-- On any nontrivial finite metric space (`|P| ≥ 2`), `2 ≤ diamDoublingConst P`. -/
public theorem two_le_diamDoublingConst (P : Type*) [MetricSpace P] [Finite P] [Nontrivial P] :
    2 ≤ diamDoublingConst P := by
  have := Fintype.ofFinite P
  refine le_csInf ⟨Fintype.card P, hasDiamDoublingConst_card P⟩ fun ρ hρ ↦ ?_
  obtain ⟨x, y, hxy⟩ := ‹Nontrivial P›
  obtain ⟨k, A, hk, hcov, hdiam⟩ := hρ {x, y} (dist x y) dist_nonneg fun a ha b hb ↦ by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [dist_comm]
  obtain ⟨ix, hix⟩ := Set.mem_iUnion.1 (hcov (Set.mem_insert x {y}))
  obtain ⟨iy, hiy⟩ := Set.mem_iUnion.1 (hcov (Set.mem_insert_of_mem x rfl))
  have hne : ix ≠ iy := fun heq ↦ by have := hdiam ix x hix y (heq ▸ hiy); linarith [dist_pos.2 hxy]
  have h2le : 2 ≤ k := by
    simpa [Finset.card_pair hne] using
      Finset.card_le_card (Finset.subset_univ ({ix, iy} : Finset (Fin k)))
  exact h2le.trans hk

/-- On any nontrivial finite metric space, `1 ≤ diamDoublingDim P`. -/
public theorem one_le_diamDoublingDim (P : Type*) [MetricSpace P] [Finite P] [Nontrivial P] :
    1 ≤ diamDoublingDim P := by
  have h2 : (2 : ℝ) ≤ (diamDoublingConst P : ℝ) := by exact_mod_cast two_le_diamDoublingConst P
  rw [diamDoublingDim, ← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2

/-- **Diameter-doubling subadditivity for `m ≥ 1` metrics on `P`**:
`diamDoublingConst(P, d) ≤ ∏ i, diamDoublingConst(P, d_i)`. -/
public theorem diamDoublingConst_prodMetric_le {P : Type*} [Finite P] {m : ℕ} [NeZero m]
    (d : Fin m → MetricSpace P) :
    @diamDoublingConst P (prodMetric d) ≤ ∏ i : Fin m, @diamDoublingConst P (d i) := by
  classical
  apply @diamDoublingConst_le P (prodMetric d)
  intro S D hD hdiam
  have hi : ∀ i : Fin m, ∃ (k : ℕ) (A : Fin k → Set P),
      k ≤ @diamDoublingConst P (d i) ∧ S ⊆ ⋃ j, A j ∧
      ∀ j, ∀ x ∈ A j, ∀ y ∈ A j, @dist P (d i).toDist x y ≤ D / 2 := fun i ↦
    (@hasDiamDoublingConst_diamDoublingConst P (d i) _) S D hD fun x hx y hy ↦
      (dist_le_dist_prodMetric d i x y).trans (hdiam x hx y hy)
  choose k A hk hcov hAdiam using hi
  let e : ((i : Fin m) → Fin (k i)) ≃ Fin (Fintype.card ((i : Fin m) → Fin (k i))) :=
    Fintype.equivFin _
  refine ⟨_, fun idx ↦ ⋂ i : Fin m, A i (e.symm idx i), ?_, ?_, ?_⟩
  · rw [Fintype.card_pi]; simp only [Fintype.card_fin]
    exact Finset.prod_le_prod fun i _ ↦ hk i
  · intro x hx
    choose f hf using fun i ↦ Set.mem_iUnion.1 (hcov i hx)
    exact Set.mem_iUnion.2 ⟨e f, Set.mem_iInter.2 fun i ↦ by simpa [e] using hf i⟩
  · exact fun idx x hx y hy ↦ (dist_prodMetric_le_iff d x y _).2 fun i ↦
      hAdiam i _ x (Set.mem_iInter.1 hx i) y (Set.mem_iInter.1 hy i)

/-- **Diameter-doubling subadditivity for `m ≥ 1` metrics in logarithmic form**:
`diamDoublingDim(P, d) ≤ ∑ i, diamDoublingDim(P, d_i)`. -/
public theorem diamDoublingDim_prodMetric_le {P : Type*} [Finite P] [Nonempty P] {m : ℕ} [NeZero m]
    (d : Fin m → MetricSpace P) :
    @diamDoublingDim P (prodMetric d) ≤ ∑ i : Fin m, @diamDoublingDim P (d i) := by
  have hpos_i : ∀ i : Fin m, (0 : ℝ) < (@diamDoublingConst P (d i) : ℝ) := fun i ↦ by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (@one_le_diamDoublingConst P (d i) _ _))
  have hpos_prod : (0 : ℝ) < (@diamDoublingConst P (prodMetric d) : ℝ) := by
    exact_mod_cast
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (@one_le_diamDoublingConst P (prodMetric d) _ _))
  have hterm : ∀ i : Fin m,
      (2 : ℝ) ^ Real.logb 2 (@diamDoublingConst P (d i) : ℝ) = (@diamDoublingConst P (d i) : ℝ) :=
    fun i ↦ Real.rpow_logb (by norm_num) (by norm_num) (hpos_i i)
  have hle : (2 : ℝ) ^ (@diamDoublingDim P (prodMetric d)) ≤
      (2 : ℝ) ^ (∑ i : Fin m, @diamDoublingDim P (d i)) := by
    unfold diamDoublingDim
    rw [Real.rpow_logb (by norm_num) (by norm_num) hpos_prod, Real.rpow_sum_of_pos (by norm_num)]
    simp_rw [hterm]
    exact_mod_cast diamDoublingConst_prodMetric_le d
  by_contra hlt; push Not at hlt
  linarith [Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt]

/-! ### Monotonicity of Dimension and Ball/Diameter Equivalence -/

/-- **Monotonicity of diameter-doubling constant**: if `(P, d)` has diameter-doubling constant `ρ`,
then every subset `S : Set P` also has diameter-doubling constant at most `ρ`. -/
public theorem HasDiamDoublingConst.subtype {P : Type*} [MetricSpace P] {ρ : ℕ}
    (h : HasDiamDoublingConst P ρ) (S : Set P) : HasDiamDoublingConst S ρ := by
  intro A D hD hdiam
  obtain ⟨k, B, hk, hcov, hBdiam⟩ := h (Subtype.val '' A) D hD
    (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact hdiam x hx y hy)
  refine ⟨k, fun i ↦ Subtype.val ⁻¹' B i, hk, fun x hx ↦ ?_,
    fun i x hx y hy ↦ hBdiam i x.1 hx y.1 hy⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov (Set.mem_image_of_mem Subtype.val hx))
  exact Set.mem_iUnion.2 ⟨i, hi⟩

/-- **Monotonicity of diameter-doubling constant on finite spaces**:
`diamDoublingConst S ≤ diamDoublingConst P` for any subset `S : Set P`. -/
public theorem diamDoublingConst_subtype_le {P : Type*} [MetricSpace P] [Finite P] (S : Set P) :
    diamDoublingConst S ≤ diamDoublingConst P :=
  diamDoublingConst_le ((hasDiamDoublingConst_diamDoublingConst P).subtype S)

/-- **Monotonicity of diameter-doubling dimension (Lemma 2.1)**:
`diamDoublingDim S ≤ diamDoublingDim P` for any nonempty subset `S : Set P` of a finite metric
space `P`. -/
public theorem diamDoublingDim_subtype_le {P : Type*} [MetricSpace P] [Finite P] (S : Set P)
    [Nonempty S] : diamDoublingDim S ≤ diamDoublingDim P :=
  have hpos : (0 : ℝ) < (diamDoublingConst S : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_diamDoublingConst S))
  Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast diamDoublingConst_subtype_le S)

/-- Ball-covering doubling constant on `S : Set P` satisfies `HasDoublingConst S (ρ ^ 2)`
whenever `HasDoublingConst P ρ`. -/
public theorem HasDoublingConst.subtype_sq {P : Type*} [MetricSpace P] {ρ : ℕ}
    (h : HasDoublingConst P ρ) (S : Set P) : HasDoublingConst S (ρ ^ 2) := by
  classical
  intro x r hr
  obtain ⟨C, hC, hcov⟩ := cover_closedBall_div_two_pow h x.1 r hr 2
  let C_hit := C.filter fun y ↦ (Metric.closedBall y (r / (2 : ℝ) ^ 2) ∩ S).Nonempty
  have hrep : ∀ y ∈ C_hit, ∃ z : S, z.1 ∈ Metric.closedBall y (r / (2 : ℝ) ^ 2) := fun y hy ↦
    let ⟨z, hzB, hzS⟩ := (Finset.mem_filter.1 hy).2; ⟨⟨z, hzS⟩, hzB⟩
  choose rep hrep_mem using hrep
  have hhit_le : C_hit.card ≤ ρ ^ 2 := (Finset.card_filter_le C _).trans hC
  refine ⟨C_hit.attach.image (fun ⟨y, hy⟩ ↦ rep y hy),
    (Finset.card_image_le.trans (by simp)).trans hhit_le,
    fun z hz ↦ ?_⟩
  obtain ⟨y, hyC, hzy⟩ :=
    Set.mem_iUnion₂.1 (hcov (Metric.mem_closedBall.2 (Metric.mem_closedBall.1 hz)))
  have hy_hit : y ∈ C_hit := Finset.mem_filter.2 ⟨hyC, ⟨z.1, hzy, z.2⟩⟩
  refine Set.mem_biUnion (Finset.mem_image.2 ⟨⟨y, hy_hit⟩, Finset.mem_attach _ _, rfl⟩) ?_
  have d1 : dist z.1 y ≤ r / 4 := by simpa using (by norm_num at hzy; exact hzy)
  have d2 : dist y (rep y hy_hit).1 ≤ r / 4 := by
    have := Metric.mem_closedBall.1 (hrep_mem y hy_hit)
    rw [dist_comm]; norm_num at this; exact this
  exact Metric.mem_closedBall.2 (by
    change dist z.1 (rep y hy_hit).1 ≤ r / 2
    linarith [dist_triangle z.1 y (rep y hy_hit).1])

/-- Ball-covering doubling constant on `S : Set P` is at most `(doublingConst P) ^ 2`. -/
public theorem doublingConst_subtype_le {P : Type*} [MetricSpace P] [Finite P] (S : Set P) :
    doublingConst S ≤ (doublingConst P) ^ 2 :=
  doublingConst_le ((hasDoublingConst_doublingConst P).subtype_sq S)

/-- Ball-covering doubling dimension on a nonempty subset `S : Set P` is at most
`2 * doublingDim P`. -/
public theorem doublingDim_subtype_le {P : Type*} [MetricSpace P] [Finite P] (S : Set P)
    [Nonempty S] : doublingDim S ≤ 2 * doublingDim P := by
  have hposS : (0 : ℝ) < (doublingConst S : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_doublingConst S))
  unfold doublingDim
  rw [show 2 * Real.logb 2 (doublingConst P : ℝ) = Real.logb 2 ((doublingConst P : ℝ) ^ 2) by
    rw [Real.logb_pow]; norm_num]
  exact Real.logb_le_logb_of_le (by norm_num) hposS (by exact_mod_cast doublingConst_subtype_le S)

/-- Any space with diameter-doubling constant `ρ` has ball-covering constant `≤ ρ ^ 2`. -/
public theorem HasDiamDoublingConst.hasDoublingConst_sq {P : Type*} [MetricSpace P] {ρ : ℕ}
    (h : HasDiamDoublingConst P ρ) : HasDoublingConst P (ρ ^ 2) := by
  classical
  intro x r hr
  obtain ⟨k₁, A, hk₁, hcov₁, hAdiam⟩ :=
    h (Metric.closedBall x r) (2 * r) (by linarith) fun a ha b hb ↦ by
      have ha' := Metric.mem_closedBall.1 ha; have hb' := Metric.mem_closedBall.1 hb
      rw [dist_comm] at hb'; linarith [dist_triangle a x b]
  choose k₂ B hk₂ hcov₂ hBdiam using fun i : Fin k₁ ↦
    h (A i) r hr fun a ha b hb ↦ by simpa [show (2 * r) / 2 = r by ring] using hAdiam i a ha b hb
  let pairs : Finset ((i : Fin k₁) × Fin (k₂ i)) := Finset.univ.filter fun p ↦ (B p.1 p.2).Nonempty
  choose rep hrep_mem using fun p (hp : p ∈ pairs) ↦ (Finset.mem_filter.1 hp).2
  refine ⟨pairs.attach.image (fun ⟨p, hp⟩ ↦ rep p hp), ?_, fun z hz ↦ ?_⟩
  · calc (pairs.attach.image (fun ⟨p, hp⟩ ↦ rep p hp)).card ≤ pairs.card :=
          Finset.card_image_le.trans (by simp)
      _ ≤ ∑ i : Fin k₁, k₂ i := (Finset.card_filter_le _ _).trans (by simp [Fintype.card_sigma])
      _ ≤ ∑ _i : Fin k₁, ρ := Finset.sum_le_sum fun i _ ↦ hk₂ i
      _ = k₁ * ρ := by simp
      _ ≤ ρ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right ρ hk₁
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov₁ hz)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov₂ i hi)
    have hp : (⟨i, j⟩ : (i : Fin k₁) × Fin (k₂ i)) ∈ pairs :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨z, hj⟩⟩
    exact Set.mem_biUnion (Finset.mem_image.2 ⟨⟨⟨i, j⟩, hp⟩, Finset.mem_attach _ _, rfl⟩)
      (Metric.mem_closedBall.2 (hBdiam i j z hj (rep ⟨i, j⟩ hp) (hrep_mem ⟨i, j⟩ hp)))

/-- `doublingConst P ≤ (diamDoublingConst P) ^ 2` on any finite metric space. -/
public theorem doublingConst_le_diamDoublingConst_sq (P : Type*) [MetricSpace P] [Finite P] :
    doublingConst P ≤ (diamDoublingConst P) ^ 2 :=
  doublingConst_le (hasDiamDoublingConst_diamDoublingConst P).hasDoublingConst_sq

/-- **Ball-to-diameter equivalence (1/2)**: `doublingDim P ≤ 2 * diamDoublingDim P` on any
nonempty finite metric space. -/
public theorem doublingDim_le_two_mul_diamDoublingDim (P : Type*) [MetricSpace P] [Finite P]
    [Nonempty P] : doublingDim P ≤ 2 * diamDoublingDim P := by
  have hpos : (0 : ℝ) < (doublingConst P : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_doublingConst P))
  unfold doublingDim diamDoublingDim
  rw [show 2 * Real.logb 2 (diamDoublingConst P : ℝ) =
      Real.logb 2 ((diamDoublingConst P : ℝ) ^ 2) by rw [Real.logb_pow]; norm_num]
  exact Real.logb_le_logb_of_le (by norm_num) hpos
    (by exact_mod_cast doublingConst_le_diamDoublingConst_sq P)

/-- Any space with ball-covering doubling constant `ρ` has diameter-doubling constant `≤ ρ ^ 2`. -/
public theorem HasDoublingConst.hasDiamDoublingConst_sq {P : Type*} [MetricSpace P] {ρ : ℕ}
    (h : HasDoublingConst P ρ) : HasDiamDoublingConst P (ρ ^ 2) := by
  classical
  intro S D hD hdiam
  rcases Set.eq_empty_or_nonempty S with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, Fin.elim0, Nat.zero_le _, by simp, fun i ↦ i.elim0⟩
  · obtain ⟨C, hC, hcov⟩ := cover_closedBall_div_two_pow h x₀ D hD 2
    let e := C.equivFin
    refine ⟨C.card, fun i ↦ Metric.closedBall (e.symm i).1 (D / 4), hC, fun x hx ↦ ?_,
      fun i a ha b hb ↦ ?_⟩
    · obtain ⟨y, hyC, hxy⟩ := Set.mem_iUnion₂.1 (hcov (Metric.mem_closedBall.2 (hdiam x hx x₀ hx₀)))
      exact Set.mem_iUnion.2 ⟨e ⟨y, hyC⟩, Metric.mem_closedBall.2 (by
        simpa [e] using (by norm_num at hxy; exact hxy))⟩
    · have ha' := Metric.mem_closedBall.1 ha; have hb' := Metric.mem_closedBall.1 hb
      rw [dist_comm] at hb'; linarith [dist_triangle a (e.symm i).1 b]

/-- `diamDoublingConst P ≤ (doublingConst P) ^ 2` on any finite metric space. -/
public theorem diamDoublingConst_le_doublingConst_sq (P : Type*) [MetricSpace P] [Finite P] :
    diamDoublingConst P ≤ (doublingConst P) ^ 2 :=
  diamDoublingConst_le (hasDoublingConst_doublingConst P).hasDiamDoublingConst_sq

/-- **Ball-to-diameter equivalence (2/2)**: `diamDoublingDim P ≤ 2 * doublingDim P` on any
nonempty finite metric space. -/
public theorem diamDoublingDim_le_two_mul_doublingDim (P : Type*) [MetricSpace P] [Finite P]
    [Nonempty P] : diamDoublingDim P ≤ 2 * doublingDim P := by
  have hpos : (0 : ℝ) < (diamDoublingConst P : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_diamDoublingConst P))
  unfold diamDoublingDim doublingDim
  rw [show 2 * Real.logb 2 (doublingConst P : ℝ) = Real.logb 2 ((doublingConst P : ℝ) ^ 2) by
    rw [Real.logb_pow]; norm_num]
  exact Real.logb_le_logb_of_le (by norm_num) hpos
    (by exact_mod_cast diamDoublingConst_le_doublingConst_sq P)

/-! ### Lemma 2.2: Standard Packing Lemma (`lem:packing`, `main.tex:234-237`) -/

private lemma card_le_of_cover_small_balls {P : Type*} [MetricSpace P] {Z C : Finset P}
    {r s : ℝ} (hpack : IsRPacked r Z) (hs : 2 * s < r)
    (hcov : (Z : Set P) ⊆ ⋃ y ∈ C, Metric.closedBall y s) : Z.card ≤ C.card := by
  have hchoose : ∀ z ∈ Z, ∃ y ∈ C, dist z y ≤ s := fun z hz ↦
    let ⟨y, hyC, hzy⟩ := Set.mem_iUnion₂.1 (hcov hz); ⟨y, hyC, Metric.mem_closedBall.1 hzy⟩
  classical
  let f : P → P := fun z ↦ if h : z ∈ Z then (hchoose z h).choose else z
  have hf_mem : ∀ z ∈ Z, f z ∈ C := fun z hz ↦ by simpa [f, hz] using (hchoose z hz).choose_spec.1
  have hf_dist : ∀ z ∈ Z, dist z (f z) ≤ s := fun z hz ↦ by
    simpa [f, hz] using (hchoose z hz).choose_spec.2
  refine Finset.card_le_card_of_injOn f hf_mem fun a ha b hb hab ↦ ?_
  by_contra hne
  have h1 : r ≤ dist a b := hpack a ha b hb hne
  have h2 : dist a b ≤ dist a (f a) + dist (f a) b := dist_triangle a (f a) b
  have h3 : dist (f a) b = dist b (f b) := by rw [hab, dist_comm]
  linarith [hf_dist a ha, hf_dist b hb]

/-- **Lemma 2.2 (Standard Packing Lemma, `lem:packing`, `main.tex:234-237`)**:
If `Z` is `r`-packed (`r > 0`) and covered by a ball of radius `R` with `r ≤ 4 * R`, then
`|Z| ≤ (4 * R / r) ^ doublingDim P`. -/
public theorem standard_packing_lemma {P : Type*} [MetricSpace P] [Finite P] [Nonempty P]
    {Z : Finset P} {x : P} {r R : ℝ}
    (hr : 0 < r) (hR : r ≤ 4 * R)
    (hpack : IsRPacked r Z) (hball : (Z : Set P) ⊆ Metric.closedBall x R) :
    (Z.card : ℝ) ≤ (4 * R / r) ^ doublingDim P := by
  have hR_nonneg : 0 ≤ R := by linarith
  have hratio_ge : (1 : ℝ) ≤ 4 * R / r := (one_le_div hr).2 hR
  by_cases hlt : 2 * R < r
  · have hcov : (Z : Set P) ⊆ ⋃ y ∈ ({x} : Finset P), Metric.closedBall y R := by simpa using hball
    have hZ_le_one : Z.card ≤ 1 := by simpa using card_le_of_cover_small_balls hpack hlt hcov
    exact (by exact_mod_cast hZ_le_one : (Z.card : ℝ) ≤ 1).trans
      (Real.one_le_rpow hratio_ge (doublingDim_nonneg P))
  · push Not at hlt
    have hx_ge : (1 : ℝ) ≤ 2 * R / r := (one_le_div hr).2 hlt
    let k : ℕ := Nat.floor (Real.logb 2 (2 * R / r)) + 1
    have hlog_nonneg : 0 ≤ Real.logb 2 (2 * R / r) := Real.logb_nonneg (by norm_num) hx_ge
    have hk_gt : Real.logb 2 (2 * R / r) < (k : ℝ) := by
      dsimp [k]; push_cast; exact Nat.lt_floor_add_one _
    have hk_le : ((k - 1 : ℕ) : ℝ) ≤ Real.logb 2 (2 * R / r) := by
      rw [show k - 1 = Nat.floor (Real.logb 2 (2 * R / r)) from Nat.add_sub_cancel _ 1]
      exact Nat.floor_le hlog_nonneg
    have h2k_gt : 2 * R / r < (2 : ℝ) ^ k := by
      have h1 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hk_gt
      rwa [Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast] at h1
    have h2k_le : (2 : ℝ) ^ k ≤ 4 * R / r := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hk_le
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast] at h1
      have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        have hkpos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
        conv_lhs => rw [← Nat.sub_add_cancel hkpos, pow_succ']
      have hmul2 : 2 * (2 * R / r) = 4 * R / r := by ring
      linarith
    obtain ⟨C, hC_card, hC_cov⟩ :=
      cover_closedBall_div_two_pow (hasDoublingConst_doublingConst P) x R hR_nonneg k
    have hsmall : 2 * (R / (2 : ℝ) ^ k) < r := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      linarith [(div_lt_iff₀ hr).1 h2k_gt]
    have hZ_le_pow : (Z.card : ℝ) ≤ (doublingConst P : ℝ) ^ k := by
      exact_mod_cast (card_le_of_cover_small_balls hpack hsmall (hball.trans hC_cov)).trans hC_card
    calc (Z.card : ℝ) ≤ (doublingConst P : ℝ) ^ k := hZ_le_pow
      _ = ((2 : ℝ) ^ doublingDim P) ^ k := by rw [two_rpow_doublingDim]
      _ = ((2 : ℝ) ^ k) ^ doublingDim P := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ doublingDim P) k, ← Real.rpow_mul (by norm_num),
            mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ ≤ (4 * R / r) ^ doublingDim P :=
          Real.rpow_le_rpow (by positivity) h2k_le (doublingDim_nonneg P)

/-- **Standard Packing Lemma for `|Z| ≥ 2`**: when `Z` has at least two points, `r ≤ 2 * R`
holds automatically by the triangle inequality, so no hypothesis relating `r` and `R` is needed. -/
public theorem standard_packing_lemma_of_two_le {P : Type*} [MetricSpace P] [Finite P]
    [Nonempty P] {Z : Finset P} {x : P} {r R : ℝ}
    (hr : 0 < r) (hZ2 : 2 ≤ Z.card)
    (hpack : IsRPacked r Z) (hball : (Z : Set P) ⊆ Metric.closedBall x R) :
    (Z.card : ℝ) ≤ (4 * R / r) ^ doublingDim P := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (Nat.lt_of_lt_of_le (by norm_num) hZ2)
  have h1 : r ≤ dist a b := hpack a ha b hb hab
  have h2 : dist a x ≤ R := Metric.mem_closedBall.1 (hball ha)
  have h3 : dist b x ≤ R := Metric.mem_closedBall.1 (hball hb)
  have h4 : dist a b ≤ dist a x + dist x b := dist_triangle a x b
  rw [dist_comm x b] at h4
  exact standard_packing_lemma hr (by linarith) hpack hball

/-- **Unrestricted Standard Packing Lemma**: for all `r > 0` and any `R`,
`|Z| ≤ max 1 ((4 * R / r) ^ doublingDim P)`. -/
public theorem standard_packing_lemma_max_one {P : Type*} [MetricSpace P] [Finite P] [Nonempty P]
    {Z : Finset P} {x : P} {r R : ℝ}
    (hr : 0 < r)
    (hpack : IsRPacked r Z) (hball : (Z : Set P) ⊆ Metric.closedBall x R) :
    (Z.card : ℝ) ≤ max 1 ((4 * R / r) ^ doublingDim P) := by
  by_cases h : r ≤ 4 * R
  · exact (standard_packing_lemma hr h hpack hball).trans (le_max_right _ _)
  · push Not at h
    have hcov : (Z : Set P) ⊆ ⋃ y ∈ ({x} : Finset P), Metric.closedBall y R := by simpa using hball
    have hZ_le_one : Z.card ≤ 1 := by
      simpa using card_le_of_cover_small_balls hpack (by linarith) hcov
    exact (by exact_mod_cast hZ_le_one : (Z.card : ℝ) ≤ 1).trans (le_max_left _ _)

/-- **Edge-case counterexample for Lemma 2.2 when `4 * R < r` and `|Z| = 1`**:
On a 2-point metric space (`ddim = 1`), a singleton `Z = {0}` is vacuously `10`-packed and
covered by a ball of radius `R = 1`, yet `|Z| = 1 > (4 * 1 / 10) ^ 1 = 2 / 5`. -/
public theorem standard_packing_lemma_singleton_counterexample :
    ∃ (d : MetricSpace (Fin 2)) (Z : Finset (Fin 2)) (x : Fin 2) (r R : ℝ),
      0 < r ∧ 0 < R ∧
      @IsRPacked (Fin 2) d r Z ∧
      (Z : Set (Fin 2)) ⊆ @Metric.closedBall (Fin 2) d.toPseudoMetricSpace x R ∧
      (4 * R / r) ^ (@doublingDim (Fin 2) d) < (Z.card : ℝ) := by
  let d : MetricSpace (Fin 2) :=
    MetricSpace.induced (fun i : Fin 2 ↦ (i.val : ℝ) * 10)
      (fun a b h ↦ Fin.ext (by
        have h' : (a.val : ℝ) = (b.val : ℝ) := by linarith
        exact_mod_cast h'))
      inferInstance
  let _ : MetricSpace (Fin 2) := d
  refine ⟨d, {0}, 0, 10, 1, by norm_num, by norm_num, ?_, fun z hz ↦ ?_, ?_⟩
  · intro a ha b hb hab; simp_all
  · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz
    rw [hz, @Metric.mem_closedBall (Fin 2) d.toPseudoMetricSpace,
      @dist_self _ d.toPseudoMetricSpace]
    norm_num
  · have hdim : 1 ≤ @doublingDim (Fin 2) d := @one_le_doublingDim (Fin 2) d _ _
    have hpow : ((4 * (1 : ℝ) / 10) ^ @doublingDim (Fin 2) d) ≤ (4 * (1 : ℝ) / 10) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hdim
    simp only [Finset.card_singleton, Nat.cast_one, Real.rpow_one] at hpow ⊢; linarith

/-- Characterization of `HasDoublingConst`. -/
public theorem hasDoublingConst_iff {P : Type*} [MetricSpace P] {ρ : ℕ} :
    HasDoublingConst P ρ ↔
      ∀ (x : P) (r : ℝ), 0 ≤ r →
        ∃ C : Finset P, C.card ≤ ρ ∧
          Metric.closedBall x r ⊆ ⋃ y ∈ C, Metric.closedBall y (r / 2) := by
  exact Iff.rfl

/-- Equation lemma for `doublingDim`. -/
public theorem doublingDim_eq (P : Type*) [MetricSpace P] :
    doublingDim P = Real.logb 2 (doublingConst P : ℝ) := by
  rfl

/-- Characterization of `IsRPacked`. -/
public theorem isRPacked_iff {P : Type*} [MetricSpace P] {r : ℝ} {Z : Finset P} :
    IsRPacked r Z ↔ ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → r ≤ dist a b := by
  exact Iff.rfl

/-- Equation lemma for `metricSpread`. -/
public theorem metricSpread_eq (P : Type*) [MetricSpace P] [Fintype P] [Nontrivial P] :
    metricSpread P = metricDiam P / minPairwiseDist P := by
  rfl

/-- Cardinality of a nontrivial finite metric space is bounded by `(4 * Δ) ^ δ`. -/
public theorem card_le_pow_spread (P : Type*) [MetricSpace P] [Fintype P] [Nontrivial P] :
    (Fintype.card P : ℝ) ≤ (4 * metricSpread P) ^ doublingDim P := by
  obtain ⟨x⟩ := ‹Nontrivial P›.to_nonempty
  have hmin_pos : 0 < minPairwiseDist P := minPairwiseDist_pos P
  have hle : minPairwiseDist P ≤ 4 * metricDiam P := by
    have := minPairwiseDist_le_metricDiam P; linarith
  have h := standard_packing_lemma (Z := Finset.univ) hmin_pos hle
    (fun _ _ _ _ hne ↦ minPairwiseDist_le_dist hne)
    (fun y _ ↦ Metric.mem_closedBall.2 (dist_le_metricDiam y x))
  have hratio : 4 * metricDiam P / minPairwiseDist P = 4 * metricSpread P := by
    unfold metricSpread; ring
  simpa [hratio] using h

end Papers.arxiv_2603_22500
