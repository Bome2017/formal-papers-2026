module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mujahid Abbas, Alemayehu G. Negash, Meaza
   F. Bogale, "Perimetric Contractions and Their Iterates in Complete $b$-Metric Spaces",
   arXiv:2606.30954, https://arxiv.org/abs/2606.30954. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.BMetricSpace.Basic
public import PaperLib.Topology.BMetricSpace.InducedTopology
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Topology.Defs.Sequences

import Mathlib.Tactic

/-!
# Definitions, Induced Topology Bridges, and Graphic Contractions

Core definitions and preliminary results for Abbas–Negash–Bogale, *"Perimetric Contractions and
Their Iterates in Complete $b$-Metric Spaces"* (`arXiv:2606.30954`), built atop
`PaperLib.Topology.BMetricSpace`:

1. **Topological properties of `BMetric.inducedTopology`**: Hausdorff separation
   (`t2Space_inducedTopology`), sequential space property (`sequentialSpace_inducedTopology`),
   and equivalence between topological and sequential continuity (`continuous_iff_convergesTo`).
2. **Weakly Picard operators and graphic contractions**: `IsWeaklyPicard`,
   `IsGraphicContractionWith`, `IsGraphicContraction`, `HasClosedGraph`, the Cauchy estimate
   (`dist_iterate_add_le_of_graphic`, `dist_iterate_add_le_sq_of_graphic`), and the
   Petruşel–Petruşel fixed-point theorem (`graphicContraction_fixedPt_and_convergesTo`).
3. **Triangle perimeters and MCPTs**: `bTrianglePerimeter`, `IsMCPTWith`, `IsMCPT`, and perimeter
   comparison inequalities (`dist_lt_bTrianglePerimeter`, `bTrianglePerimeter_le_mul_add`,
   `mul_dist_le_bTrianglePerimeter`).

## Main declarations

- `Papers.arxiv_2606_30954.t2Space_inducedTopology`,
  `Papers.arxiv_2606_30954.sequentialSpace_inducedTopology`,
  `Papers.arxiv_2606_30954.continuous_iff_convergesTo`.
- `Papers.arxiv_2606_30954.IsWeaklyPicard`,
  `Papers.arxiv_2606_30954.IsGraphicContractionWith`,
  `Papers.arxiv_2606_30954.IsGraphicContraction`,
  `Papers.arxiv_2606_30954.HasClosedGraph`,
  `Papers.arxiv_2606_30954.hasClosedGraph_of_continuous`,
  `Papers.arxiv_2606_30954.dist_iterate_add_le_of_graphic`,
  `Papers.arxiv_2606_30954.dist_iterate_add_le_sq_of_graphic`,
  `Papers.arxiv_2606_30954.graphicContraction_fixedPt_and_convergesTo`,
  `Papers.arxiv_2606_30954.IsGraphicContractionWith.isWeaklyPicard`.
- `Papers.arxiv_2606_30954.bTrianglePerimeter`, `Papers.arxiv_2606_30954.IsMCPTWith`,
  `Papers.arxiv_2606_30954.IsMCPT`, `Papers.arxiv_2606_30954.dist_lt_bTrianglePerimeter`,
  `Papers.arxiv_2606_30954.bTrianglePerimeter_le_mul_add`,
  `Papers.arxiv_2606_30954.mul_dist_le_bTrianglePerimeter`.

## Source correspondence

- `\label{def:bmetric}`: `BMetric.IsBMetric`.
- `\label{lem:tracking}`: `BMetric.IsBMetric.dist_div_sq_le_liminf_le_limsup_le_mul_sq`,
  `BMetric.IsBMetric.dist_div_le_liminf_le_limsup_le_mul`.
- `\label{def:wpo}`: `IsWeaklyPicard`, `isWeaklyPicard_def`, `isWeaklyPicard_iff`.
- `\label{def:graphic}`: `IsGraphicContractionWith`, `IsGraphicContraction`,
  `isGraphicContractionWith_def`, `isGraphicContractionWith_iff`,
  `isGraphicContraction_def`, `isGraphicContraction_iff`.
- `\label{thm:graphic_basic}` and `\label{eq:cauchy_estimate}`: `HasClosedGraph`,
  `hasClosedGraph_def`, `hasClosedGraph_iff`, `hasClosedGraph_of_continuous`,
  `dist_iterate_add_le_of_graphic`, `dist_iterate_add_le_sq_of_graphic`,
  `graphicContraction_fixedPt_and_convergesTo`, `IsGraphicContractionWith.isWeaklyPicard`.
- `\label{def:mcpT}`: `bTrianglePerimeter`, `bTrianglePerimeter_def`, `bTrianglePerimeter_apply`,
  `IsMCPTWith`, `IsMCPT`, `isMCPTWith_def`, `isMCPTWith_iff`, `isMCPTWith_iff_encard`,
  `isMCPT_def`, `isMCPT_iff`.
- `\label{lem:perimeter_relations}`: `dist_lt_bTrianglePerimeter`,
  `bTrianglePerimeter_le_mul_add`, `mul_dist_le_bTrianglePerimeter`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_30954

open BMetric Filter Function Set
open scoped Topology

/-! ### Topological Properties of `BMetric.inducedTopology` -/

section InducedTopologyProps

variable {X : Type*}

/-- Every $b$-metric space $(X, d)$ equipped with its ball-generated topology
`BMetric.inducedTopology d` is Hausdorff (`T2Space`). -/
theorem t2Space_inducedTopology {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) :
    @T2Space X (inducedTopology d) := by
  let _ : TopologicalSpace X := inducedTopology d
  rw [t2Space_iff_disjoint_nhds]
  intro x y hxy
  have hpos : 0 < d x y := hd.pos_of_ne hxy
  have hr : 0 < d x y / (3 * s) := div_pos hpos (mul_pos (by norm_num) hd.pos)
  rw [Filter.disjoint_iff]
  refine ⟨bBall d x (d x y / (3 * s)), hd.bBall_mem_nhds_inducedTopology x hr,
    bBall d y (d x y / (3 * s)), hd.bBall_mem_nhds_inducedTopology y hr, ?_⟩
  rw [Set.disjoint_left]
  intro z hzx hzy
  rw [mem_bBall_iff] at hzx hzy
  rw [hd.symm y z] at hzy
  have htri : d x y ≤ s * (d x z + d z y) := hd.triangle x y z
  have hsne : s ≠ 0 := hd.pos.ne'
  have hbound : s * (d x y / (3 * s) + d x y / (3 * s)) = (2 / 3 : ℝ) * d x y := by
    field_simp [hsne]
    ring
  have hmul : s * (d x z + d z y) < s * (d x y / (3 * s) + d x y / (3 * s)) :=
    mul_lt_mul_of_pos_left (add_lt_add hzx hzy) hd.pos
  linarith

/-- Every $b$-metric space $(X, d)$ equipped with `BMetric.inducedTopology d` is a
`SequentialSpace`. -/
theorem sequentialSpace_inducedTopology {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) :
    @SequentialSpace X (inducedTopology d) := by
  let _ : TopologicalSpace X := inducedTopology d
  refine ⟨fun A hA ↦ hd.isClosed_inducedTopology_iff_seq.mpr fun x l hx hl ↦ ?_⟩
  exact hA hx (hd.tendsto_inducedTopology_iff_convergesTo.mpr hl)

/-- A self-map $f : X \to X$ on a $b$-metric space $(X, d)$ is continuous with respect to
`BMetric.inducedTopology d` if and only if it is sequentially continuous under
`BMetric.ConvergesTo d`. -/
theorem continuous_iff_convergesTo {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) {f : X → X} :
    @Continuous X X (inducedTopology d) (inducedTopology d) f ↔
      ∀ (x : X) (y : ℕ → X), ConvergesTo d y x → ConvergesTo d (fun n ↦ f (y n)) (f x) := by
  let _ : TopologicalSpace X := inducedTopology d
  have _ : SequentialSpace X := sequentialSpace_inducedTopology hd
  rw [continuous_iff_seqContinuous]
  constructor
  · intro hf x y hy
    exact hd.tendsto_inducedTopology_iff_convergesTo.mp
      (hf (hd.tendsto_inducedTopology_iff_convergesTo.mpr hy))
  · intro hf y x hx
    exact hd.tendsto_inducedTopology_iff_convergesTo.mpr
      (hf x y (hd.tendsto_inducedTopology_iff_convergesTo.mp hx))

end InducedTopologyProps

/-! ### Weakly Picard Operators and Graphic Contractions -/

section WeaklyPicardAndGraphic

variable {X : Type*}

/-- A mapping $f : X \to X$ on a $b$-metric space $(X, d)$ is a *weakly Picard operator* (WPO) if
for every $x \in X$, the sequence of iterates $(f^n(x))_{n \in \mathbb{N}}$ converges to a fixed
point of $f$. -/
def IsWeaklyPicard (d : X → X → ℝ) (f : X → X) : Prop :=
  ∀ x : X, ∃ l : X, ConvergesTo d (fun n ↦ f^[n] x) l ∧ IsFixedPt f l

/-- Definitional unfolding of `IsWeaklyPicard`. -/
lemma isWeaklyPicard_def (d : X → X → ℝ) (f : X → X) :
    IsWeaklyPicard d f =
      (∀ x : X, ∃ l : X, ConvergesTo d (fun n ↦ f^[n] x) l ∧ IsFixedPt f l) := rfl

/-- Unfolding characterization of `IsWeaklyPicard`. -/
@[grind =]
lemma isWeaklyPicard_iff {d : X → X → ℝ} {f : X → X} :
    IsWeaklyPicard d f ↔
      ∀ x : X, ∃ l : X, ConvergesTo d (fun n ↦ f^[n] x) l ∧ IsFixedPt f l := Iff.rfl

/-- A mapping $f : X \to X$ on a $b$-metric space $(X, d)$ is a *graphic contraction* with
constant $q \in [0, 1)$ if $d(f^2(x), f(x)) \le q\, d(f(x), x)$ for all $x \in X$. -/
def IsGraphicContractionWith (d : X → X → ℝ) (q : ℝ) (f : X → X) : Prop :=
  0 ≤ q ∧ q < 1 ∧ ∀ x : X, d (f (f x)) (f x) ≤ q * d (f x) x

/-- Definitional unfolding of `IsGraphicContractionWith`. -/
lemma isGraphicContractionWith_def (d : X → X → ℝ) (q : ℝ) (f : X → X) :
    IsGraphicContractionWith d q f =
      (0 ≤ q ∧ q < 1 ∧ ∀ x : X, d (f (f x)) (f x) ≤ q * d (f x) x) := rfl

/-- Unfolding characterization of `IsGraphicContractionWith`. -/
@[grind =]
lemma isGraphicContractionWith_iff {d : X → X → ℝ} {q : ℝ} {f : X → X} :
    IsGraphicContractionWith d q f ↔
      0 ≤ q ∧ q < 1 ∧ ∀ x : X, d (f (f x)) (f x) ≤ q * d (f x) x := Iff.rfl

/-- A mapping $f : X \to X$ is a *graphic contraction* (or orbital contraction) with respect to $d$
if there exists $q \in [0, 1)$ satisfying `IsGraphicContractionWith d q f`. -/
def IsGraphicContraction (d : X → X → ℝ) (f : X → X) : Prop :=
  ∃ q : ℝ, IsGraphicContractionWith d q f

/-- Definitional unfolding of `IsGraphicContraction`. -/
lemma isGraphicContraction_def (d : X → X → ℝ) (f : X → X) :
    IsGraphicContraction d f = ∃ q : ℝ, IsGraphicContractionWith d q f := rfl

/-- Unfolding characterization of `IsGraphicContraction`. -/
@[grind =]
lemma isGraphicContraction_iff {d : X → X → ℝ} {f : X → X} :
    IsGraphicContraction d f ↔ ∃ q : ℝ, IsGraphicContractionWith d q f := Iff.rfl

namespace IsGraphicContractionWith

/-- Nonnegativity of the contraction parameter $q$. -/
lemma q_nonneg {d : X → X → ℝ} {q : ℝ} {f : X → X} (hf : IsGraphicContractionWith d q f) :
    0 ≤ q := hf.1

/-- Strict upper bound $q < 1$ on the contraction parameter. -/
lemma q_lt_one {d : X → X → ℝ} {q : ℝ} {f : X → X} (hf : IsGraphicContractionWith d q f) :
    q < 1 := hf.2.1

/-- Orbital contraction estimate $d(f^2(x), f(x)) \le q\, d(f(x), x)$. -/
lemma bound {d : X → X → ℝ} {q : ℝ} {f : X → X} (hf : IsGraphicContractionWith d q f) (x : X) :
    d (f (f x)) (f x) ≤ q * d (f x) x := hf.2.2 x

/-- Symmetric orbital contraction estimate $d(f(x), f^2(x)) \le q\, d(x, f(x))$. -/
lemma dist_le {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) {q : ℝ} {f : X → X}
    (hf : IsGraphicContractionWith d q f) (x : X) : d (f x) (f (f x)) ≤ q * d x (f x) := by
  rw [hd.symm (f x) (f (f x)), hd.symm x (f x)]
  exact hf.bound x

/-- Forget the explicit constant $q$ to obtain `IsGraphicContraction d f`. -/
lemma isGraphicContraction {d : X → X → ℝ} {q : ℝ} {f : X → X}
    (hf : IsGraphicContractionWith d q f) : IsGraphicContraction d f :=
  ⟨q, hf⟩

end IsGraphicContractionWith

/-- A mapping $f : X \to X$ on $(X, d)$ has a *closed graph* if
$G_f = \{(x, f(x)) \mid x \in X\}$ is closed in $X \times X$ equipped with the product topology
induced by `BMetric.inducedTopology d`. -/
def HasClosedGraph (d : X → X → ℝ) (f : X → X) : Prop :=
  @IsClosed (X × X)
    (@instTopologicalSpaceProd X X (inducedTopology d) (inducedTopology d))
    {p : X × X | p.2 = f p.1}

/-- Definitional unfolding of `HasClosedGraph`. -/
lemma hasClosedGraph_def (d : X → X → ℝ) (f : X → X) :
    HasClosedGraph d f =
      @IsClosed (X × X)
        (@instTopologicalSpaceProd X X (inducedTopology d) (inducedTopology d))
        {p : X × X | p.2 = f p.1} := rfl

/-- Unfolding characterization of `HasClosedGraph`. -/
@[grind =]
lemma hasClosedGraph_iff {d : X → X → ℝ} {f : X → X} :
    HasClosedGraph d f ↔
      @IsClosed (X × X)
        (@instTopologicalSpaceProd X X (inducedTopology d) (inducedTopology d))
        {p : X × X | p.2 = f p.1} := Iff.rfl

/-- Graph characterization `{p : X × X | p.2 = f p.1} = Set.range (fun x ↦ (x, f x))`. -/
lemma graph_eq_range (f : X → X) :
    {p : X × X | p.2 = f p.1} = Set.range (fun x ↦ (x, f x)) := by
  ext ⟨a, b⟩
  simp [eq_comm]

/-- Every mapping $f : X \to X$ continuous with respect to `BMetric.inducedTopology d` on a
$b$-metric space $(X, d)$ has a closed graph. -/
theorem hasClosedGraph_of_continuous {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) {f : X → X}
    (hf : @Continuous X X (inducedTopology d) (inducedTopology d) f) : HasClosedGraph d f := by
  let _ : TopologicalSpace X := inducedTopology d
  have _ : T2Space X := t2Space_inducedTopology hd
  rw [hasClosedGraph_iff]
  exact isClosed_eq continuous_snd (hf.comp continuous_fst)

private lemma sum_pow_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    (∑ i ∈ Finset.range m, r ^ i) ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ h1r]
  have hid : ∀ k : ℕ, (∑ i ∈ Finset.range k, r ^ i) * (1 - r) = 1 - r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  rw [hid m]
  linarith [pow_nonneg hr0 m]

/-- Sharp geometric tail estimate for graphic contractions with $s q < 1$:
$d(f^n(x_0), f^{n+p}(x_0)) \le \frac{s q^n}{1 - s q} d(x_0, f(x_0))$. -/
theorem dist_iterate_add_le_of_graphic {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {q : ℝ} {f : X → X} (hf : IsGraphicContractionWith d q f) (hsq : s * q < 1)
    (x₀ : X) (n p : ℕ) :
    d (f^[n] x₀) (f^[n + p] x₀) ≤ (s * q ^ n / (1 - s * q)) * d x₀ (f x₀) := by
  have hstep : ∀ k : ℕ, d (f^[k] x₀) (f^[k + 1] x₀) ≤ q ^ k * d x₀ (f x₀) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        d (f^[k + 1] x₀) (f^[k + 2] x₀)
          = d (f (f (f^[k] x₀))) (f (f^[k] x₀)) := by
            rw [hd.symm, iterate_succ_apply', iterate_succ_apply']
        _ ≤ q * d (f (f^[k] x₀)) (f^[k] x₀) := hf.bound (f^[k] x₀)
        _ = q * d (f^[k] x₀) (f^[k + 1] x₀) := by rw [hd.symm, iterate_succ_apply']
        _ ≤ q * (q ^ k * d x₀ (f x₀)) := mul_le_mul_of_nonneg_left ih hf.q_nonneg
        _ = q ^ (k + 1) * d x₀ (f x₀) := by ring
  have hchain := hd.dist_le_sum_pow_succ_mul p (fun i ↦ f^[n + i] x₀)
  simp only [Nat.add_zero] at hchain
  have hsq0 : 0 ≤ s * q := mul_nonneg hd.s_nonneg hf.q_nonneg
  have hgeom : (∑ i ∈ Finset.range p, (s * q) ^ i) ≤ 1 / (1 - s * q) :=
    sum_pow_le_inv_one_sub hsq0 hsq p
  have hsum :
      (∑ i ∈ Finset.range p, s ^ (i + 1) * d (f^[n + i] x₀) (f^[n + i + 1] x₀)) ≤
        (s * q ^ n / (1 - s * q)) * d x₀ (f x₀) := by
    calc
      (∑ i ∈ Finset.range p, s ^ (i + 1) * d (f^[n + i] x₀) (f^[n + i + 1] x₀))
        ≤ ∑ i ∈ Finset.range p, s ^ (i + 1) * (q ^ (n + i) * d x₀ (f x₀)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hstep (n + i)) (pow_nonneg hd.s_nonneg (i + 1))
      _ = (s * q ^ n * d x₀ (f x₀)) * ∑ i ∈ Finset.range p, (s * q) ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_succ, pow_add, mul_pow]
          ring
      _ ≤ (s * q ^ n * d x₀ (f x₀)) * (1 / (1 - s * q)) := by
          refine mul_le_mul_of_nonneg_left hgeom ?_
          exact mul_nonneg (mul_nonneg hd.s_nonneg (pow_nonneg hf.q_nonneg n)) (hd.nonneg _ _)
      _ = (s * q ^ n / (1 - s * q)) * d x₀ (f x₀) := by ring
  have hchain' : d (f^[n] x₀) (f^[n + p] x₀) ≤
      ∑ i ∈ Finset.range p, s ^ (i + 1) * d (f^[n + i] x₀) (f^[n + i + 1] x₀) := by
    simpa [Nat.add_assoc] using hchain
  exact hchain'.trans hsum

/-- Cauchy tail bound for graphic contractions with $s q < 1$:
$d(f^n(x_0), f^{n+p}(x_0)) \le \frac{s (s q)^n}{1 - s q} d(x_0, f(x_0))$. -/
theorem dist_iterate_add_le_sq_of_graphic {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {q : ℝ} {f : X → X} (hf : IsGraphicContractionWith d q f) (hsq : s * q < 1)
    (x₀ : X) (n p : ℕ) :
    d (f^[n] x₀) (f^[n + p] x₀) ≤ (s * (s * q) ^ n / (1 - s * q)) * d x₀ (f x₀) := by
  have h1 : d (f^[n] x₀) (f^[n + p] x₀) ≤ (s * q ^ n / (1 - s * q)) * d x₀ (f x₀) :=
    dist_iterate_add_le_of_graphic hd hf hsq x₀ n p
  have hs1 : 1 ≤ s ^ n := one_le_pow₀ hd.one_le
  have hpow : q ^ n ≤ (s * q) ^ n := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (pow_nonneg hf.q_nonneg n) hs1
  have hden : 0 < 1 - s * q := sub_pos.mpr hsq
  have hcoeff : s * q ^ n / (1 - s * q) ≤ s * (s * q) ^ n / (1 - s * q) := by
    refine div_le_div_of_nonneg_right ?_ hden.le
    exact mul_le_mul_of_nonneg_left hpow hd.s_nonneg
  exact h1.trans (mul_le_mul_of_nonneg_right hcoeff (hd.nonneg x₀ (f x₀)))

/-- Petruşel–Petruşel fixed-point theorem for graphic contractions in complete $b$-metric spaces:
if $(X, d)$ is nonempty and complete with $b$-metric constant $s \ge 1$, $f$ is a graphic
contraction with constant $q \in [0, 1)$ satisfying $s q < 1$, and $f$ has a closed graph, then
$\mathrm{Fix}(f) \ne \emptyset$ and every Picard orbit $(f^n(x_0))_{n \in \mathbb{N}}$ converges
to a fixed point of $f$. -/
theorem graphicContraction_fixedPt_and_convergesTo [Nonempty X] {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) (hc : IsComplete d) {q : ℝ} {f : X → X}
    (hf : IsGraphicContractionWith d q f) (hsq : s * q < 1) (hgraph : HasClosedGraph d f) :
    (fixedPoints f).Nonempty ∧
      ∀ x₀ : X, ∃ l ∈ fixedPoints f, ConvergesTo d (fun n ↦ f^[n] x₀) l := by
  let _ : TopologicalSpace X := inducedTopology d
  have horbit : ∀ x₀ : X, ∃ l ∈ fixedPoints f, ConvergesTo d (fun n ↦ f^[n] x₀) l := by
    intro x₀
    have hcauchy : IsCauchySeq d (fun n ↦ f^[n] x₀) := by
      rw [isCauchySeq_iff]
      intro ε hε
      have h1sq : 0 < 1 - s * q := sub_pos.mpr hsq
      let C : ℝ := s * d x₀ (f x₀) / (1 - s * q) + 1
      have hC : 0 < C := by
        have hnn : 0 ≤ s * d x₀ (f x₀) / (1 - s * q) :=
          div_nonneg (mul_nonneg hd.s_nonneg (hd.nonneg _ _)) h1sq.le
        linarith
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) hf.q_lt_one
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hle : ∀ {a b : ℕ}, N ≤ a → a ≤ b → d (f^[a] x₀) (f^[b] x₀) < ε := by
        intro a b ha hab
        have hdest := dist_iterate_add_le_of_graphic hd hf hsq x₀ a (b - a)
        rw [Nat.add_sub_cancel' hab] at hdest
        have hpow : q ^ a ≤ q ^ N := pow_le_pow_of_le_one hf.q_nonneg hf.q_lt_one.le ha
        have hbound : (s * q ^ a / (1 - s * q)) * d x₀ (f x₀) ≤ C * q ^ N := by
          calc
            (s * q ^ a / (1 - s * q)) * d x₀ (f x₀)
              = (s * d x₀ (f x₀) / (1 - s * q)) * q ^ a := by ring
            _ ≤ C * q ^ a := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hf.q_nonneg a)
            _ ≤ C * q ^ N := mul_le_mul_of_nonneg_left hpow hC.le
        have hC_lt : C * q ^ N < ε := (lt_div_iff₀ hC).mp hN |> fun h ↦ by linarith
        linarith
      rcases le_total m n with hmn | hnm
      · exact hle hm hmn
      · rw [hd.symm]
        exact hle hn hnm
    obtain ⟨l, hl⟩ := (isComplete_iff.mp hc) (fun n ↦ f^[n] x₀) hcauchy
    have ht0 : Tendsto (fun n ↦ f^[n] x₀) atTop (𝓝 l) :=
      hd.tendsto_inducedTopology_iff_convergesTo.mpr hl
    have ht1 : Tendsto (fun n ↦ f^[n + 1] x₀) atTop (𝓝 l) :=
      hd.tendsto_inducedTopology_iff_convergesTo.mpr (hl.shift 1)
    have hpair : Tendsto (fun n ↦ (f^[n] x₀, f^[n + 1] x₀)) atTop (𝓝 (l, l)) :=
      ht0.prodMk_nhds ht1
    have hmem : ∀ n : ℕ, (f^[n] x₀, f^[n + 1] x₀) ∈ {p : X × X | p.2 = f p.1} := fun n ↦
      iterate_succ_apply' f n x₀
    have hll : (l, l) ∈ {p : X × X | p.2 = f p.1} :=
      (hasClosedGraph_iff.mp hgraph).mem_of_tendsto hpair (Eventually.of_forall hmem)
    have hfix : IsFixedPt f l := hll.symm
    exact ⟨l, hfix, hl⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨l, hl, _⟩ := horbit x₀
  exact ⟨⟨l, hl⟩, horbit⟩

/-- A graphic contraction with $s q < 1$ and closed graph on a complete $b$-metric space is a
weakly Picard operator. -/
theorem IsGraphicContractionWith.isWeaklyPicard {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    (hc : IsComplete d) {q : ℝ} {f : X → X} (hf : IsGraphicContractionWith d q f)
    (hsq : s * q < 1) (hgraph : HasClosedGraph d f) : IsWeaklyPicard d f := by
  intro x₀
  rcases isEmpty_or_nonempty X with hempty | hne
  · exact (hempty.false x₀).elim
  · obtain ⟨l, hlfix, hlconv⟩ :=
      (graphicContraction_fixedPt_and_convergesTo hd hc hf hsq hgraph).2 x₀
    exact ⟨l, hlconv, hlfix⟩

end WeaklyPicardAndGraphic

/-! ### Triangle Perimeters and Mappings Contracting Perimeters of Triangles (MCPT) -/

section TrianglePerimeterAndMCPT

variable {X : Type*}

/-- The perimeter of the triangle with vertices $x, y, z \in X$ with respect to $d$:
$P(x, y, z) = d(x, y) + d(y, z) + d(z, x)$. -/
def bTrianglePerimeter (d : X → X → ℝ) (x y z : X) : ℝ :=
  d x y + d y z + d z x

/-- Definitional unfolding of `bTrianglePerimeter`. -/
lemma bTrianglePerimeter_def (d : X → X → ℝ) (x y z : X) :
    bTrianglePerimeter d x y z = d x y + d y z + d z x := rfl

/-- Pointwise evaluation formula for `bTrianglePerimeter`. -/
@[simp, grind =]
lemma bTrianglePerimeter_apply (d : X → X → ℝ) (x y z : X) :
    bTrianglePerimeter d x y z = d x y + d y z + d z x := rfl

/-- Cyclic rotation leaves `bTrianglePerimeter` unchanged. -/
lemma bTrianglePerimeter_rotate (d : X → X → ℝ) (x y z : X) :
    bTrianglePerimeter d y z x = bTrianglePerimeter d x y z := by
  simp only [bTrianglePerimeter_apply]
  ring

/-- Swapping the first two vertices in a $b$-metric space preserves `bTrianglePerimeter`. -/
lemma bTrianglePerimeter_comm_left {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x y z : X) :
    bTrianglePerimeter d y x z = bTrianglePerimeter d x y z := by
  simp only [bTrianglePerimeter_apply, hd.symm y x, hd.symm z y, hd.symm x z]
  ring

/-- Swapping the last two vertices in a $b$-metric space preserves `bTrianglePerimeter`. -/
lemma bTrianglePerimeter_comm_right {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x y z : X) :
    bTrianglePerimeter d x z y = bTrianglePerimeter d x y z := by
  simp only [bTrianglePerimeter_apply, hd.symm x z, hd.symm z y, hd.symm y x]
  ring

/-- Nonnegativity of `bTrianglePerimeter` in a $b$-metric space. -/
lemma bTrianglePerimeter_nonneg {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x y z : X) :
    0 ≤ bTrianglePerimeter d x y z := by
  rw [bTrianglePerimeter_apply]
  linarith [hd.nonneg x y, hd.nonneg y z, hd.nonneg z x]

/-- Degenerate perimeter $P(x, y, y) = 2\, d(x, y)$ in a $b$-metric space. -/
lemma bTrianglePerimeter_self_right {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x y : X) :
    bTrianglePerimeter d x y y = 2 * d x y := by
  simp only [bTrianglePerimeter_apply, hd.self y, hd.symm y x]
  ring

/-- Degenerate perimeter $P(x, y, x) = 2\, d(x, y)$ in a $b$-metric space. -/
lemma bTrianglePerimeter_self_outer {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x y : X) :
    bTrianglePerimeter d x y x = 2 * d x y := by
  simp only [bTrianglePerimeter_apply, hd.self x, hd.symm y x]
  ring

/-- Positivity of `bTrianglePerimeter d x y z` when $x \ne y$ in a $b$-metric space. -/
lemma bTrianglePerimeter_pos_of_ne_left {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {x y z : X} (hxy : x ≠ y) : 0 < bTrianglePerimeter d x y z := by
  rw [bTrianglePerimeter_apply]
  linarith [hd.pos_of_ne hxy, hd.nonneg y z, hd.nonneg z x]

private lemma encard_pair_le_two {X : Type*} (a b : X) : ({a, b} : Set X).encard ≤ 2 := by
  by_cases h : a = b
  · subst h
    simp
  · rw [Set.encard_pair h]

/-- Exact equivalence between pairwise distinctness (`x ≠ y ∧ y ≠ z ∧ x ≠ z`) and set
cardinality `({x, y, z} : Set X).encard = 3`. -/
lemma encard_triple_eq_three_iff (x y z : X) :
    ({x, y, z} : Set X).encard = 3 ↔ x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      have hsub : ({x, x, z} : Set X) = {x, z} := by ext w; simp
      have hle := encard_pair_le_two x z
      rw [← hsub, h] at hle
      norm_num at hle
    · rintro rfl
      have hsub : ({x, y, y} : Set X) = {x, y} := by ext w; simp
      have hle := encard_pair_le_two x y
      rw [← hsub, h] at hle
      norm_num at hle
    · rintro rfl
      have hsub : ({x, y, x} : Set X) = {x, y} := by
        ext w
        simp [or_comm]
      have hle := encard_pair_le_two x y
      rw [← hsub, h] at hle
      norm_num at hle
  · rintro ⟨hxy, hyz, hxz⟩
    have hnot : x ∉ ({y, z} : Set X) := by
      rintro (rfl | rfl)
      · exact hxy rfl
      · exact hxz rfl
    rw [Set.encard_insert_of_notMem hnot, Set.encard_pair hyz]
    norm_num

/-- A self-mapping $f : X \to X$ on a $b$-metric space $(X, d)$ is a *mapping contracting
perimeters of triangles* (MCPT) with constant $q \in [0, 1)$ if
$P(f(x), f(y), f(z)) \le q\, P(x, y, z)$ for all pairwise distinct $x, y, z \in X$. -/
def IsMCPTWith (d : X → X → ℝ) (q : ℝ) (f : X → X) : Prop :=
  0 ≤ q ∧ q < 1 ∧
    ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
      bTrianglePerimeter d (f x) (f y) (f z) ≤ q * bTrianglePerimeter d x y z

/-- Definitional unfolding of `IsMCPTWith`. -/
lemma isMCPTWith_def (d : X → X → ℝ) (q : ℝ) (f : X → X) :
    IsMCPTWith d q f =
      (0 ≤ q ∧ q < 1 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          bTrianglePerimeter d (f x) (f y) (f z) ≤ q * bTrianglePerimeter d x y z) := rfl

/-- Unfolding characterization of `IsMCPTWith`. -/
@[grind =]
lemma isMCPTWith_iff {d : X → X → ℝ} {q : ℝ} {f : X → X} :
    IsMCPTWith d q f ↔
      0 ≤ q ∧ q < 1 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          bTrianglePerimeter d (f x) (f y) (f z) ≤ q * bTrianglePerimeter d x y z := Iff.rfl

/-- Cardinality form of `IsMCPTWith` matching $|\{x, y, z\}| = 3$. -/
lemma isMCPTWith_iff_encard {d : X → X → ℝ} {q : ℝ} {f : X → X} :
    IsMCPTWith d q f ↔
      0 ≤ q ∧ q < 1 ∧
        ∀ ⦃x y z : X⦄, ({x, y, z} : Set X).encard = 3 →
          bTrianglePerimeter d (f x) (f y) (f z) ≤ q * bTrianglePerimeter d x y z := by
  simp only [isMCPTWith_iff, encard_triple_eq_three_iff, and_imp]

/-- A mapping $f : X \to X$ is an *MCPT* with respect to $d$ if it satisfies `IsMCPTWith d q f`
for some $q \in [0, 1)$. -/
def IsMCPT (d : X → X → ℝ) (f : X → X) : Prop :=
  ∃ q : ℝ, IsMCPTWith d q f

/-- Definitional unfolding of `IsMCPT`. -/
lemma isMCPT_def (d : X → X → ℝ) (f : X → X) :
    IsMCPT d f = ∃ q : ℝ, IsMCPTWith d q f := rfl

/-- Unfolding characterization of `IsMCPT`. -/
@[grind =]
lemma isMCPT_iff {d : X → X → ℝ} {f : X → X} :
    IsMCPT d f ↔ ∃ q : ℝ, IsMCPTWith d q f := Iff.rfl

namespace IsMCPTWith

/-- Nonnegativity of the MCPT constant $q$. -/
lemma q_nonneg {d : X → X → ℝ} {q : ℝ} {f : X → X} (hf : IsMCPTWith d q f) : 0 ≤ q := hf.1

/-- Strict upper bound $q < 1$ on the MCPT constant. -/
lemma q_lt_one {d : X → X → ℝ} {q : ℝ} {f : X → X} (hf : IsMCPTWith d q f) : q < 1 := hf.2.1

/-- Triangle-perimeter contraction inequality on pairwise distinct vertices. -/
lemma bound {d : X → X → ℝ} {q : ℝ} {f : X → X} (hf : IsMCPTWith d q f) {x y z : X}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    bTrianglePerimeter d (f x) (f y) (f z) ≤ q * bTrianglePerimeter d x y z :=
  hf.2.2 hxy hyz hxz

/-- Forget the explicit constant $q$ to obtain `IsMCPT d f`. -/
lemma isMCPT {d : X → X → ℝ} {q : ℝ} {f : X → X} (hf : IsMCPTWith d q f) : IsMCPT d f :=
  ⟨q, hf⟩

end IsMCPTWith

/-- Strict lower bound $d(x, y) < P(x, y, z)$ whenever $y \ne z$ in a $b$-metric space. -/
theorem dist_lt_bTrianglePerimeter {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) {x y z : X}
    (hyz : y ≠ z) : d x y < bTrianglePerimeter d x y z := by
  rw [bTrianglePerimeter_apply]
  linarith [hd.pos_of_ne hyz, hd.nonneg z x]

/-- Upper perimeter bound $P(x, y, z) \le (s + 1)(d(x, y) + d(y, z))$ in a $b$-metric space. -/
theorem bTrianglePerimeter_le_mul_add {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    (x y z : X) : bTrianglePerimeter d x y z ≤ (s + 1) * (d x y + d y z) := by
  rw [bTrianglePerimeter_apply]
  have htri : d z x ≤ s * (d z y + d y x) := hd.triangle z x y
  rw [hd.symm z y, hd.symm y x] at htri
  linarith

/-- Scaled lower bound $\frac{s + 1}{s} d(x, y) \le P(x, y, z)$ in any $b$-metric space. -/
theorem mul_dist_le_bTrianglePerimeter {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    (x y z : X) : (s + 1) / s * d x y ≤ bTrianglePerimeter d x y z := by
  rw [bTrianglePerimeter_apply]
  have htri : d x y ≤ s * (d x z + d z y) := hd.triangle x y z
  rw [hd.symm x z, hd.symm z y] at htri
  have hsne : s ≠ 0 := hd.pos.ne'
  have hdiv : d x y / s ≤ d y z + d z x := by
    rw [div_le_iff₀ hd.pos]
    linarith
  have heq : (s + 1) / s * d x y = d x y + d x y / s := by
    field_simp [hsne]
  linarith

end TrianglePerimeterAndMCPT

end Papers.arxiv_2606_30954
