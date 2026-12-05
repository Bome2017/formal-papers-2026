module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alamgir Hossain, "Study of attractors and
   fractal functions on the product spaces and Dimensional aspects", arXiv:2603.12890,
   https://arxiv.org/abs/2603.12890v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Dynamics.IteratedFunctionSystem.WeightedSkewProd
public import Mathlib.Topology.ContinuousMap.Compact

import TauCeti.Data.Fin.Basic

/-!
# General Nonlinear Univariate Fractal Interpolation Functions

Formalization of Section 2.7 of Alamgir Hossain, *Study of attractors and fractal functions on the
product spaces and Dimensional aspects*, `arXiv:2603.12890v1`.

## Main declarations

- `mem_Icc_domain`, `subinterval_subset_domain`, `iUnion_subinterval_eq_Icc`,
  `continuousOn_prod_of_lipschitz`: partition subinterval inclusion, cover, and joint continuity
  lemmas on $I \times \mathbb{R}$.
- `univariateW`, `univariateWeightedW`: skew-product IFS maps on $I \times \mathbb{R}$ and
  `Dynamics.WeightedSkewProd I ℝ θ`.
- `isHyperbolicIFSWith_univariateWeightedW`, `univariate_skew_bound_of_lt_div`,
  `univariate_skew_bound_of_max_eq_zero`, `exists_univariate_skew_weight`: hyperbolicity of the
  weighted skew-product IFS on $I \times_\theta \mathbb{R}$ for $\theta > 0$ satisfying
  $\forall n,\, |c_n| + \theta |a_n| < 1$.
- `univariateInterpSet`, `univariateInterpSpace`, `completeSpace_univariateInterpSpace`,
  `nonempty_univariateInterpSpace`: closed interpolation subspace $C_{y_0, y_N}[I] \subseteq
  C(I, \mathbb{R})$ as a nonempty complete metric space.
- `univariateLinv`, `univariateRBOp`, `contractingWith_univariateRBOp`: inverse subinterval
  maps and Read–Bajraktarević contraction operator on $C_{y_0, y_N}[I]$.
- `univariateNonlinearFIF`, `univariateNonlinearFIF_node`, `univariateFIFGraphCompacts`,
  `existsUnique_attractor_univariateW`, `univariateFIFGraphCompacts_eq_attractor`: unique
  nonlinear FIF interpolating $(x_i, y_i)$ for all $0 \le i \le N$ and its graph attractor.

## Source correspondence

- Section 2.7 (`lmaps`, `fnmaps`, `contlm`, `ftoff`):
  - `univariateW`, `univariateWeightedW`
  - Lemma `contlm`: `isHyperbolicIFSWith_univariateWeightedW`,
    `univariate_skew_bound_of_lt_div`, `univariate_skew_bound_of_max_eq_zero`,
    `exists_univariate_skew_weight`
  - Theorem `ftoff`: `univariateInterpSpace`, `completeSpace_univariateInterpSpace`,
    `nonempty_univariateInterpSpace`, `univariateRBOp`, `contractingWith_univariateRBOp`,
    `univariateNonlinearFIF`, `univariateNonlinearFIF_node`,
    `existsUnique_attractor_univariateW`, `univariateFIFGraphCompacts_eq_attractor`

## Formalization Notes

- **Lemma `contlm` (Section 2.7)**: In `arXiv:2603.12890v1`, Lemma `contlm` states equality
  $\theta = \min_n (1 - |c_n|) / \max_n |a_n|$ in the hypothesis, whereas strict contractivity
  requires strict inequality $\theta < \min_n (1 - |c_n|) / \max_n |a_n|$; at equality, when
  the same index minimizes $1 - |c_n|$ and maximizes $|a_n| > 0$, one gets
  $|c_n| + \theta |a_n| = 1$. Moreover, when $\max_n |a_n| = 0$, the denominator vanishes and
  any $\theta > 0$ yields strict contraction. `isHyperbolicIFSWith_univariateWeightedW` is
  stated for arbitrary $\theta > 0$ satisfying $|c_n| + \theta |a_n| < 1$, together with helpers
  `univariate_skew_bound_of_lt_div` and `univariate_skew_bound_of_max_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2603_12890

open Set Filter TopologicalSpace Metric
open scoped NNReal Topology

section UnivariateNonlinearFIF

variable {N : ℕ}

lemma mem_Icc_domain {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (i : Fin (N + 1)) :
    x i ∈ Icc (x 0) (x (Fin.last N)) :=
  ⟨hx.monotone (Fin.zero_le i), hx.monotone (Fin.le_last i)⟩

lemma subinterval_subset_domain {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (n : Fin N) :
    Icc (x n.castSucc) (x n.succ) ⊆ Icc (x 0) (x (Fin.last N)) :=
  Icc_subset_Icc (hx.monotone (Fin.zero_le n.castSucc)) (hx.monotone (Fin.le_last n.succ))

/-- Joint continuity of $F_n(u, z)$ on $I \times \mathbb{R}$ deduced from coordinatewise
Lipschitz bounds. -/
lemma continuousOn_prod_of_lipschitz {I : Set ℝ} {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hF1 : ∀ u ∈ I, ∀ v ∈ I, ∀ z : ℝ, |F u z - F v z| ≤ |a| * |u - v|)
    (hF2 : ∀ u ∈ I, ∀ z w : ℝ, |F u z - F u w| ≤ |b| * |z - w|) :
    ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (I ×ˢ univ) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨u₀, z₀⟩ ⟨hu₀, _⟩ ε hε
  let K : ℝ := |a| + |b| + 1
  have hK : 0 < K := by positivity
  refine ⟨ε / K, div_pos hε hK, ?_⟩
  rintro ⟨u, z⟩ ⟨hu, _⟩ hdist
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hdist
  have h1 : |F u z - F u z₀| ≤ |b| * |z - z₀| := hF2 u hu z z₀
  have h2 : |F u z₀ - F u₀ z₀| ≤ |a| * |u - u₀| := hF1 u hu u₀ hu₀ z₀
  have htri : |F u z - F u₀ z₀| ≤ |a| * |u - u₀| + |b| * |z - z₀| := by
    calc |F u z - F u₀ z₀|
        = |(F u z - F u z₀) + (F u z₀ - F u₀ z₀)| := by ring_nf
      _ ≤ |F u z - F u z₀| + |F u z₀ - F u₀ z₀| := abs_add_le _ _
      _ ≤ |a| * |u - u₀| + |b| * |z - z₀| := by linarith
  have hmul : |a| * |u - u₀| + |b| * |z - z₀| ≤ (|a| + |b|) * (ε / K) := by
    nlinarith [abs_nonneg a, abs_nonneg b]
  have hKlt : (|a| + |b|) * (ε / K) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hK]
    nlinarith
  rw [Real.dist_eq]
  linarith

/-- Skew-product IFS map $W_n(u, z) = (L_n(u), F_n(u, z))$ on $I \times \mathbb{R}$. -/
def univariateW (x : Fin (N + 1) → ℝ) (hx : StrictMono x) (L : Fin N → ℝ → ℝ)
    (F : Fin N → ℝ → ℝ → ℝ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (n : Fin N) (p : Icc (x 0) (x (Fin.last N)) × ℝ) :
    Icc (x 0) (x (Fin.last N)) × ℝ :=
  (⟨L n p.1.1, subinterval_subset_domain hx n (hLmaps n p.1.2)⟩, F n p.1.1 p.2)

lemma univariateW_def (x : Fin (N + 1) → ℝ) (hx : StrictMono x) (L : Fin N → ℝ → ℝ)
    (F : Fin N → ℝ → ℝ → ℝ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ))) :
    univariateW x hx L F hLmaps = fun n p ↦
      (⟨L n p.1.1, subinterval_subset_domain hx n (hLmaps n p.1.2)⟩, F n p.1.1 p.2) :=
  rfl

@[simp, grind =]
lemma univariateW_apply (x : Fin (N + 1) → ℝ) (hx : StrictMono x) (L : Fin N → ℝ → ℝ)
    (F : Fin N → ℝ → ℝ → ℝ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (n : Fin N) (p : Icc (x 0) (x (Fin.last N)) × ℝ) :
    univariateW x hx L F hLmaps n p =
      (⟨L n p.1.1, subinterval_subset_domain hx n (hLmaps n p.1.2)⟩, F n p.1.1 p.2) :=
  rfl

/-- Lift of `univariateW` to the $\theta$-weighted skew-product space
`Dynamics.WeightedSkewProd I ℝ θ`. -/
def univariateWeightedW (x : Fin (N + 1) → ℝ) (hx : StrictMono x) (L : Fin N → ℝ → ℝ)
    (F : Fin N → ℝ → ℝ → ℝ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (θ : ℝ) (n : Fin N)
    (p : Dynamics.WeightedSkewProd (Icc (x 0) (x (Fin.last N))) ℝ θ) :
    Dynamics.WeightedSkewProd (Icc (x 0) (x (Fin.last N))) ℝ θ :=
  Dynamics.WeightedSkewProd.ofProd (univariateW x hx L F hLmaps n p.toProd)

lemma univariateWeightedW_def (x : Fin (N + 1) → ℝ) (hx : StrictMono x) (L : Fin N → ℝ → ℝ)
    (F : Fin N → ℝ → ℝ → ℝ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (θ : ℝ) :
    univariateWeightedW x hx L F hLmaps θ = fun n p ↦
      Dynamics.WeightedSkewProd.ofProd (univariateW x hx L F hLmaps n p.toProd) :=
  rfl

@[simp, grind =]
lemma univariateWeightedW_apply (x : Fin (N + 1) → ℝ) (hx : StrictMono x) (L : Fin N → ℝ → ℝ)
    (F : Fin N → ℝ → ℝ → ℝ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (θ : ℝ) (n : Fin N)
    (p : Dynamics.WeightedSkewProd (Icc (x 0) (x (Fin.last N))) ℝ θ) :
    univariateWeightedW x hx L F hLmaps θ n p =
      Dynamics.WeightedSkewProd.ofProd (univariateW x hx L F hLmaps n p.toProd) :=
  rfl

/-- Weight-selection helper when $\max_n |a_n| > 0$: any $0 < \theta < \min_n (1 - |c_n|) /
\max_n |a_n|$ satisfies $|c_n| + \theta |a_n| < 1$ for all $n$. -/
lemma univariate_skew_bound_of_lt_div [NeZero N] {c a : Fin N → ℝ} {θ : ℝ}
    (ha_pos : 0 < Finset.univ.sup' Finset.univ_nonempty (fun n ↦ |a n|))
    (hθ_pos : 0 < θ)
    (hθ_lt : θ < Finset.univ.inf' Finset.univ_nonempty (fun n ↦ 1 - |c n|) /
      Finset.univ.sup' Finset.univ_nonempty (fun n ↦ |a n|)) :
    ∀ n : Fin N, |c n| + θ * |a n| < 1 := by
  intro n
  set maxA := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin N ↦ |a k|)
  set minC := Finset.univ.inf' Finset.univ_nonempty (fun k : Fin N ↦ 1 - |c k|)
  have han : |a n| ≤ maxA := Finset.le_sup' (fun k : Fin N ↦ |a k|) (Finset.mem_univ n)
  have hcn : minC ≤ 1 - |c n| := Finset.inf'_le (fun k : Fin N ↦ 1 - |c k|) (Finset.mem_univ n)
  have hmul_le : θ * |a n| ≤ θ * maxA := mul_le_mul_of_nonneg_left han hθ_pos.le
  have hmul_lt : θ * maxA < minC := (lt_div_iff₀ ha_pos).mp hθ_lt
  linarith

/-- Weight-selection helper when $\max_n |a_n| = 0$: any $\theta > 0$ satisfies
$|c_n| + \theta |a_n| < 1$ for all $n$ whenever $|c_n| < 1$. -/
lemma univariate_skew_bound_of_max_eq_zero [NeZero N] {c a : Fin N → ℝ}
    (hc : ∀ n, |c n| < 1)
    (ha_zero : Finset.univ.sup' Finset.univ_nonempty (fun n ↦ |a n|) = 0)
    (θ : ℝ) :
    ∀ n : Fin N, |c n| + θ * |a n| < 1 := by
  intro n
  have han_le : |a n| ≤ 0 :=
    ha_zero ▸ Finset.le_sup' (fun k : Fin N ↦ |a k|) (Finset.mem_univ n)
  have han : |a n| = 0 := le_antisymm han_le (abs_nonneg _)
  rw [han, mul_zero, add_zero]
  exact hc n

/-- Existence of a positive weight $\theta > 0$ satisfying $|c_n| + \theta |a_n| < 1$ for all
$n \in \mathrm{Fin}\,N$. -/
lemma exists_univariate_skew_weight [NeZero N] {c a : Fin N → ℝ} (hc : ∀ n, |c n| < 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ n : Fin N, |c n| + θ * |a n| < 1 := by
  set minC := Finset.univ.inf' Finset.univ_nonempty (fun n : Fin N ↦ 1 - |c n|)
  set maxA := Finset.univ.sup' Finset.univ_nonempty (fun n : Fin N ↦ |a n|)
  have hminC : 0 < minC :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun n _ ↦ sub_pos.mpr (hc n)
  have hmaxA : 0 ≤ maxA :=
    (abs_nonneg (a 0)).trans (Finset.le_sup' (fun n : Fin N ↦ |a n|) (Finset.mem_univ 0))
  refine ⟨minC / (2 * (maxA + 1)), by positivity, fun n ↦ ?_⟩
  have han : |a n| ≤ maxA := Finset.le_sup' (fun k : Fin N ↦ |a k|) (Finset.mem_univ n)
  have hcn : minC ≤ 1 - |c n| := Finset.inf'_le (fun k : Fin N ↦ 1 - |c k|) (Finset.mem_univ n)
  have hstep1 : minC / (2 * (maxA + 1)) * |a n| ≤ minC / (2 * (maxA + 1)) * maxA :=
    mul_le_mul_of_nonneg_left han (by positivity)
  have hstep2 : minC / (2 * (maxA + 1)) * maxA < minC := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Hyperbolicity of the univariate nonlinear skew-product IFS on
`Dynamics.WeightedSkewProd I ℝ θ` for any $\theta > 0$ with $\forall n,\, |c_n| + \theta |a_n| < 1$,
with contractivity factor
$\lambda = \max(\max_n (|c_n| + \theta |a_n|), \max_n |b_n|) < 1$. -/
theorem isHyperbolicIFSWith_univariateWeightedW [NeZero N]
    {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {L : Fin N → ℝ → ℝ} {c : Fin N → ℝ}
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLlip : ∀ n, ∀ u ∈ Icc (x 0) (x (Fin.last N)), ∀ v ∈ Icc (x 0) (x (Fin.last N)),
      |L n u - L n v| ≤ c n * |u - v|)
    (hc0 : ∀ n, 0 ≤ c n)
    {F : Fin N → ℝ → ℝ → ℝ} {a b : Fin N → ℝ}
    (hFlip1 : ∀ n, ∀ u ∈ Icc (x 0) (x (Fin.last N)), ∀ v ∈ Icc (x 0) (x (Fin.last N)), ∀ z : ℝ,
      |F n u z - F n v z| ≤ |a n| * |u - v|)
    (hFlip2 : ∀ n, ∀ u ∈ Icc (x 0) (x (Fin.last N)), ∀ z w : ℝ,
      |F n u z - F n u w| ≤ |b n| * |z - w|)
    (hb1 : ∀ n, |b n| < 1)
    {θ : ℝ} [Fact (0 < θ)] (hθ : ∀ n, |c n| + θ * |a n| < 1) :
    Dynamics.IsHyperbolicIFSWith
      ⟨max (Finset.univ.sup' Finset.univ_nonempty (fun n ↦ |c n| + θ * |a n|))
           (Finset.univ.sup' Finset.univ_nonempty (fun n ↦ |b n|)),
        le_trans (abs_nonneg (b 0))
          (le_trans (Finset.le_sup' (fun n : Fin N ↦ |b n|) (Finset.mem_univ 0))
            (le_max_right _ _))⟩
      (univariateWeightedW x hx L F hLmaps θ) := by
  set aMax := Finset.univ.sup' Finset.univ_nonempty (fun n : Fin N ↦ |c n| + θ * |a n|)
  set bMax := Finset.univ.sup' Finset.univ_nonempty (fun n : Fin N ↦ |b n|)
  have haMax_lt : aMax < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun n _ ↦ hθ n
  have hbMax_lt : bMax < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun n _ ↦ hb1 n
  refine ⟨Subtype.mk_lt_mk.mpr (max_lt haMax_lt hbMax_lt), fun n ↦ ?_⟩
  have hcw := Dynamics.WeightedSkewProd.contractingWith_skewCoupling
    (X := Icc (x 0) (x (Fin.last N))) (Y := ℝ)
    (L := fun u ↦ ⟨L n u.1, subinterval_subset_domain hx n (hLmaps n u.2)⟩)
    (F := fun u z ↦ F n u.1 z)
    (c := |c n|) (α := b n) (θ := θ) (K := |a n|)
    (hθ n) (hb1 n)
    (fun u v ↦ by
      change |L n u.1 - L n v.1| ≤ |c n| * |u.1 - v.1|
      rw [abs_of_nonneg (hc0 n)]
      exact hLlip n u.1 u.2 v.1 v.2)
    (fun u₁ u₂ z₁ z₂ ↦ by
      change |F n u₁.1 z₁ - F n u₂.1 z₂| ≤ |b n| * |z₁ - z₂| + |a n| * |u₁.1 - u₂.1|
      calc |F n u₁.1 z₁ - F n u₂.1 z₂|
          = |(F n u₁.1 z₁ - F n u₁.1 z₂) + (F n u₁.1 z₂ - F n u₂.1 z₂)| := by ring_nf
        _ ≤ |F n u₁.1 z₁ - F n u₁.1 z₂| + |F n u₁.1 z₂ - F n u₂.1 z₂| := abs_add_le _ _
        _ ≤ |b n| * |z₁ - z₂| + |a n| * |u₁.1 - u₂.1| :=
            add_le_add (hFlip2 n u₁.1 u₁.2 z₁ z₂) (hFlip1 n u₁.1 u₁.2 u₂.1 u₂.2 z₂))
  have hb_nonneg : 0 ≤ max aMax bMax :=
    le_trans (abs_nonneg (b 0))
      (le_trans (Finset.le_sup' (fun k : Fin N ↦ |b k|) (Finset.mem_univ 0)) (le_max_right _ _))
  have hle : (⟨Dynamics.skewContractionFactor |c n| (b n) θ |a n|,
      Dynamics.skewContractionFactor_nonneg |c n| (b n) θ |a n|⟩ : ℝ≥0) ≤
      ⟨max aMax bMax, hb_nonneg⟩ := by
    rw [Subtype.mk_le_mk, Dynamics.skewContractionFactor_apply]
    exact max_le
      ((Finset.le_sup' (fun k : Fin N ↦ |c k| + θ * |a k|) (Finset.mem_univ n)).trans
        (le_max_left _ _))
      ((Finset.le_sup' (fun k : Fin N ↦ |b k|) (Finset.mem_univ n)).trans (le_max_right _ _))
  exact (hcw.2.weaken hle :
    LipschitzWith ⟨max aMax bMax, hb_nonneg⟩ (univariateWeightedW x hx L F hLmaps θ n))

/-- Subset $C_{y_0, y_N}[I] \subseteq C(I, \mathbb{R})$ of continuous functions matching the
endpoint values $y_0$ and $y_N$. -/
def univariateInterpSet (x y : Fin (N + 1) → ℝ) (hx : StrictMono x) :
    Set C(Icc (x 0) (x (Fin.last N)), ℝ) :=
  {f | f ⟨x 0, mem_Icc_domain hx 0⟩ = y 0 ∧
       f ⟨x (Fin.last N), mem_Icc_domain hx (Fin.last N)⟩ = y (Fin.last N)}

lemma univariateInterpSet_def (x y : Fin (N + 1) → ℝ) (hx : StrictMono x) :
    univariateInterpSet x y hx =
      {f | f ⟨x 0, mem_Icc_domain hx 0⟩ = y 0 ∧
           f ⟨x (Fin.last N), mem_Icc_domain hx (Fin.last N)⟩ = y (Fin.last N)} :=
  rfl

@[simp, grind =]
lemma mem_univariateInterpSet_iff (x y : Fin (N + 1) → ℝ) (hx : StrictMono x)
    (f : C(Icc (x 0) (x (Fin.last N)), ℝ)) :
    f ∈ univariateInterpSet x y hx ↔
      f ⟨x 0, mem_Icc_domain hx 0⟩ = y 0 ∧
      f ⟨x (Fin.last N), mem_Icc_domain hx (Fin.last N)⟩ = y (Fin.last N) :=
  Iff.rfl

/-- The interpolation subspace $C_{y_0, y_N}[I]$ as a subtype of $C(I, \mathbb{R})$. -/
abbrev univariateInterpSpace (x y : Fin (N + 1) → ℝ) (hx : StrictMono x) : Type :=
  {f : C(Icc (x 0) (x (Fin.last N)), ℝ) // f ∈ univariateInterpSet x y hx}

/-- $C_{y_0, y_N}[I]$ is closed in $C(I, \mathbb{R})$. -/
theorem isClosed_univariateInterpSet (x y : Fin (N + 1) → ℝ) (hx : StrictMono x) :
    IsClosed (univariateInterpSet x y hx) := by
  have h1 : IsClosed {f : C(Icc (x 0) (x (Fin.last N)), ℝ) |
      f ⟨x 0, mem_Icc_domain hx 0⟩ = y 0} :=
    isClosed_eq (continuous_eval_const _) continuous_const
  have h2 : IsClosed {f : C(Icc (x 0) (x (Fin.last N)), ℝ) |
      f ⟨x (Fin.last N), mem_Icc_domain hx (Fin.last N)⟩ = y (Fin.last N)} :=
    isClosed_eq (continuous_eval_const _) continuous_const
  exact h1.inter h2

/-- $C_{y_0, y_N}[I]$ is a complete metric space. -/
instance completeSpace_univariateInterpSpace (x y : Fin (N + 1) → ℝ) (hx : StrictMono x) :
    CompleteSpace (univariateInterpSpace x y hx) := by
  have hcomp : CompleteSpace C(Icc (x 0) (x (Fin.last N)), ℝ) :=
    (ContinuousMap.isometryEquivBoundedOfCompact
      (Icc (x 0) (x (Fin.last N))) ℝ).completeSpace_iff.mpr inferInstance
  exact (isClosed_univariateInterpSet x y hx).completeSpace_coe

/-- $C_{y_0, y_N}[I]$ is nonempty for $N \ge 1$, witnessed by the affine interpolant between
$(x_0, y_0)$ and $(x_N, y_N)$. -/
theorem nonempty_univariateInterpSpace [NeZero N] (x y : Fin (N + 1) → ℝ) (hx : StrictMono x) :
    Nonempty (univariateInterpSpace x y hx) := by
  have h0N : x 0 < x (Fin.last N) := hx (Fin.lt_def.mpr (NeZero.pos N))
  have hne : x (Fin.last N) - x 0 ≠ 0 := (sub_pos.mpr h0N).ne'
  refine ⟨⟨⟨fun u ↦ y 0 + (y (Fin.last N) - y 0) / (x (Fin.last N) - x 0) * (u.1 - x 0),
    by fun_prop⟩, ?_, ?_⟩⟩
  · simp
  · simp [div_mul_cancel₀ _ hne]

lemma image_L_eq_Icc (x : Fin (N + 1) → ℝ) (hx : StrictMono x) (L : Fin N → ℝ → ℝ)
    (hL0 : ∀ n, L n (x 0) = x n.castSucc) (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N)))) (n : Fin N) :
    L n '' Icc (x 0) (x (Fin.last N)) = Icc (x n.castSucc) (x n.succ) := by
  refine Subset.antisymm (hLmaps n).image_subset ?_
  have hivt := intermediate_value_Icc (hx.monotone (Fin.zero_le (Fin.last N))) (hLcont n)
  rwa [hL0 n, hLN n] at hivt

/-- Homeomorphism between $I = [x_0, x_N]$ and the $n$-th subinterval $I_n = [x_{n-1}, x_n]$
induced by the monotone continuous injection $L_n$. -/
noncomputable def univariateSubHomeo (x : Fin (N + 1) → ℝ) (hx : StrictMono x)
    (L : Fin N → ℝ → ℝ) (hL0 : ∀ n, L n (x 0) = x n.castSucc)
    (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N)))) (n : Fin N) :
    Icc (x 0) (x (Fin.last N)) ≃ₜ Icc (x n.castSucc) (x n.succ) := by
  have hinj : Function.Injective ((hLmaps n).restrict (L n) _ _) :=
    fun u v huv ↦ Subtype.ext (hLinj n u.2 v.2 (Subtype.ext_iff.mp huv))
  have hsurj : Function.Surjective ((hLmaps n).restrict (L n) _ _) := fun z ↦ by
    have hz : z.1 ∈ L n '' Icc (x 0) (x (Fin.last N)) :=
      (image_L_eq_Icc x hx L hL0 hLN hLmaps hLcont n).symm ▸ z.2
    obtain ⟨u, hu, huz⟩ := hz
    exact ⟨⟨u, hu⟩, Subtype.ext huz⟩
  exact ((hLcont n).mapsToRestrict (hLmaps n)).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective ((hLmaps n).restrict (L n) _ _) ⟨hinj, hsurj⟩)

/-- Inverse subinterval map $L_n^{-1} : \mathbb{R} \to \mathbb{R}$ mapping $I_n$ continuously onto
$I$ and defaulting to $x_0$ outside $I_n$. -/
noncomputable def univariateLinv (x : Fin (N + 1) → ℝ) (hx : StrictMono x) (L : Fin N → ℝ → ℝ)
    (hL0 : ∀ n, L n (x 0) = x n.castSucc) (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N)))) (n : Fin N) (z : ℝ) : ℝ := by
  classical
  exact if hz : z ∈ Icc (x n.castSucc) (x n.succ) then
    ((univariateSubHomeo x hx L hL0 hLN hLmaps hLcont hLinj n).symm ⟨z, hz⟩).1
  else x 0

lemma univariateLinv_mem_Icc (x : Fin (N + 1) → ℝ) (hx : StrictMono x) (L : Fin N → ℝ → ℝ)
    (hL0 : ∀ n, L n (x 0) = x n.castSucc) (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N)))) (n : Fin N) (z : ℝ) :
    univariateLinv x hx L hL0 hLN hLmaps hLcont hLinj n z ∈ Icc (x 0) (x (Fin.last N)) := by
  classical
  dsimp only [univariateLinv]
  split_ifs with hz
  · exact ((univariateSubHomeo x hx L hL0 hLN hLmaps hLcont hLinj n).symm ⟨z, hz⟩).2
  · exact mem_Icc_domain hx 0

lemma univariateLinv_L (x : Fin (N + 1) → ℝ) (hx : StrictMono x) (L : Fin N → ℝ → ℝ)
    (hL0 : ∀ n, L n (x 0) = x n.castSucc) (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N))))
    (n : Fin N) {u : ℝ} (hu : u ∈ Icc (x 0) (x (Fin.last N))) :
    univariateLinv x hx L hL0 hLN hLmaps hLcont hLinj n (L n u) = u := by
  classical
  have hmem : L n u ∈ Icc (x n.castSucc) (x n.succ) := hLmaps n hu
  dsimp only [univariateLinv]
  split_ifs
  have hsub : (⟨L n u, hmem⟩ : Icc (x n.castSucc) (x n.succ)) =
      univariateSubHomeo x hx L hL0 hLN hLmaps hLcont hLinj n ⟨u, hu⟩ :=
    Subtype.ext rfl
  rw [hsub, Homeomorph.symm_apply_apply]

lemma L_univariateLinv (x : Fin (N + 1) → ℝ) (hx : StrictMono x) (L : Fin N → ℝ → ℝ)
    (hL0 : ∀ n, L n (x 0) = x n.castSucc) (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N))))
    (n : Fin N) {z : ℝ} (hz : z ∈ Icc (x n.castSucc) (x n.succ)) :
    L n (univariateLinv x hx L hL0 hLN hLmaps hLcont hLinj n z) = z := by
  classical
  dsimp only [univariateLinv]
  split_ifs
  exact congrArg Subtype.val
    ((univariateSubHomeo x hx L hL0 hLN hLmaps hLcont hLinj n).apply_symm_apply ⟨z, hz⟩)

lemma univariateLinv_left (x : Fin (N + 1) → ℝ) (hx : StrictMono x) (L : Fin N → ℝ → ℝ)
    (hL0 : ∀ n, L n (x 0) = x n.castSucc) (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N)))) (n : Fin N) :
    univariateLinv x hx L hL0 hLN hLmaps hLcont hLinj n (x n.castSucc) = x 0 := by
  rw [← hL0 n]
  exact univariateLinv_L x hx L hL0 hLN hLmaps hLcont hLinj n (mem_Icc_domain hx 0)

lemma univariateLinv_right (x : Fin (N + 1) → ℝ) (hx : StrictMono x) (L : Fin N → ℝ → ℝ)
    (hL0 : ∀ n, L n (x 0) = x n.castSucc) (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N)))) (n : Fin N) :
    univariateLinv x hx L hL0 hLN hLmaps hLcont hLinj n (x n.succ) = x (Fin.last N) := by
  rw [← hLN n]
  exact univariateLinv_L x hx L hL0 hLN hLmaps hLcont hLinj n (mem_Icc_domain hx (Fin.last N))

lemma continuousOn_univariateLinv (x : Fin (N + 1) → ℝ) (hx : StrictMono x) (L : Fin N → ℝ → ℝ)
    (hL0 : ∀ n, L n (x 0) = x n.castSucc) (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N)))) (n : Fin N) :
    ContinuousOn (univariateLinv x hx L hL0 hLN hLmaps hLcont hLinj n)
      (Icc (x n.castSucc) (x n.succ)) := by
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  have h_eq : (Icc (x n.castSucc) (x n.succ)).domRestrict
      (univariateLinv x hx L hL0 hLN hLmaps hLcont hLinj n) =
      fun z ↦ ((univariateSubHomeo x hx L hL0 hLN hLmaps hLcont hLinj n).symm z).1 := by
    ext z
    dsimp only [Set.domRestrict, univariateLinv]
    split_ifs with h
    · rfl
    · exact False.elim (h z.2)
  rw [h_eq]
  exact continuous_subtype_val.comp
    (univariateSubHomeo x hx L hL0 hLN hLmaps hLcont hLinj n).symm.continuous

/-- Subtype-valued inverse map $L_n^{-1} : \mathbb{R} \to I$ landing in $[x_0, x_N]$. -/
noncomputable def univariateLinvDom (x : Fin (N + 1) → ℝ) (hx : StrictMono x)
    (L : Fin N → ℝ → ℝ) (hL0 : ∀ n, L n (x 0) = x n.castSucc)
    (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N))))
    (n : Fin N) (z : ℝ) : Icc (x 0) (x (Fin.last N)) :=
  ⟨univariateLinv x hx L hL0 hLN hLmaps hLcont hLinj n z,
   univariateLinv_mem_Icc x hx L hL0 hLN hLmaps hLcont hLinj n z⟩

lemma continuousOn_univariateLinvDom (x : Fin (N + 1) → ℝ) (hx : StrictMono x)
    (L : Fin N → ℝ → ℝ) (hL0 : ∀ n, L n (x 0) = x n.castSucc)
    (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N)))) (n : Fin N) :
    ContinuousOn (univariateLinvDom x hx L hL0 hLN hLmaps hLcont hLinj n)
      (Icc (x n.castSucc) (x n.succ)) :=
  continuousOn_iff_continuous_domRestrict.mpr
    ((continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_univariateLinv x hx L hL0 hLN hLmaps hLcont hLinj n)).subtype_mk _)

/-- Local $n$-th branch $z \mapsto F_n(L_n^{-1}(z), f(L_n^{-1}(z)))$ of the univariate
Read–Bajraktarević operator. -/
noncomputable def univariateRBBranch (x : Fin (N + 1) → ℝ) (hx : StrictMono x)
    (L : Fin N → ℝ → ℝ) (hL0 : ∀ n, L n (x 0) = x n.castSucc)
    (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N))))
    (F : Fin N → ℝ → ℝ → ℝ) (f : C(Icc (x 0) (x (Fin.last N)), ℝ)) (n : Fin N) (z : ℝ) : ℝ :=
  let u := univariateLinvDom x hx L hL0 hLN hLmaps hLcont hLinj n z
  F n u.1 (f u)

lemma univariateRBBranch_left (x y : Fin (N + 1) → ℝ) (hx : StrictMono x) (L : Fin N → ℝ → ℝ)
    (hL0 : ∀ n, L n (x 0) = x n.castSucc) (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N)))) (F : Fin N → ℝ → ℝ → ℝ)
    (hF0 : ∀ n, F n (x 0) (y 0) = y n.castSucc)
    (f : univariateInterpSpace x y hx) (n : Fin N) :
    univariateRBBranch x hx L hL0 hLN hLmaps hLcont hLinj F f.1 n (x n.castSucc) =
      y n.castSucc := by
  have hu : univariateLinvDom x hx L hL0 hLN hLmaps hLcont hLinj n (x n.castSucc) =
      ⟨x 0, mem_Icc_domain hx 0⟩ :=
    Subtype.ext (univariateLinv_left x hx L hL0 hLN hLmaps hLcont hLinj n)
  dsimp only [univariateRBBranch]
  rw [hu, f.2.1, hF0 n]

lemma univariateRBBranch_right (x y : Fin (N + 1) → ℝ) (hx : StrictMono x) (L : Fin N → ℝ → ℝ)
    (hL0 : ∀ n, L n (x 0) = x n.castSucc) (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N)))) (F : Fin N → ℝ → ℝ → ℝ)
    (hFN : ∀ n, F n (x (Fin.last N)) (y (Fin.last N)) = y n.succ)
    (f : univariateInterpSpace x y hx) (n : Fin N) :
    univariateRBBranch x hx L hL0 hLN hLmaps hLcont hLinj F f.1 n (x n.succ) = y n.succ := by
  have hu : univariateLinvDom x hx L hL0 hLN hLmaps hLcont hLinj n (x n.succ) =
      ⟨x (Fin.last N), mem_Icc_domain hx (Fin.last N)⟩ :=
    Subtype.ext (univariateLinv_right x hx L hL0 hLN hLmaps hLcont hLinj n)
  dsimp only [univariateRBBranch]
  rw [hu, f.2.2, hFN n]

/-- Overlap agreement of univariate Read–Bajraktarević branches at shared interior partition
nodes $x_n$. -/
lemma univariateRBBranch_overlap (x y : Fin (N + 1) → ℝ) (hx : StrictMono x) (L : Fin N → ℝ → ℝ)
    (hL0 : ∀ n, L n (x 0) = x n.castSucc) (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N)))) (F : Fin N → ℝ → ℝ → ℝ)
    (hF0 : ∀ n, F n (x 0) (y 0) = y n.castSucc)
    (hFN : ∀ n, F n (x (Fin.last N)) (y (Fin.last N)) = y n.succ)
    (f : univariateInterpSpace x y hx) {n m : Fin N} {z : ℝ}
    (hn : z ∈ Icc (x n.castSucc) (x n.succ)) (hm : z ∈ Icc (x m.castSucc) (x m.succ)) :
    univariateRBBranch x hx L hL0 hLN hLmaps hLcont hLinj F f.1 n z =
      univariateRBBranch x hx L hL0 hLN hLmaps hLcont hLinj F f.1 m z := by
  have hlt : ∀ {a b : Fin N}, a < b → z ∈ Icc (x a.castSucc) (x a.succ) →
      z ∈ Icc (x b.castSucc) (x b.succ) →
      univariateRBBranch x hx L hL0 hLN hLmaps hLcont hLinj F f.1 a z =
        univariateRBBranch x hx L hL0 hLN hLmaps hLcont hLinj F f.1 b z := by
    intro a b hab ha hb
    have hxa_le : x a.succ ≤ x b.castSucc := hx.monotone <| by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      exact hab
    have hza : z = x a.succ := le_antisymm ha.2 (hxa_le.trans hb.1)
    have hzb : z = x b.castSucc := le_antisymm (ha.2.trans hxa_le) hb.1
    rw [hza, univariateRBBranch_right x y hx L hL0 hLN hLmaps hLcont hLinj F hFN f a,
      hx.injective (hza.symm.trans hzb), ← hzb, hzb,
      univariateRBBranch_left x y hx L hL0 hLN hLmaps hLcont hLinj F hF0 f b]
  rcases lt_trichotomy n m with hnm | rfl | hmn
  · exact hlt hnm hn hm
  · rfl
  · exact (hlt hmn hm hn).symm

/-- Pointwise piecewise-glued univariate Read–Bajraktarević map on $\mathbb{R}$ before
restricting to $C(I, \mathbb{R})$. -/
noncomputable def univariateRBRaw (x y : Fin (N + 1) → ℝ) (hx : StrictMono x) (L : Fin N → ℝ → ℝ)
    (hL0 : ∀ n, L n (x 0) = x n.castSucc) (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N)))) (F : Fin N → ℝ → ℝ → ℝ)
    (f : C(Icc (x 0) (x (Fin.last N)), ℝ)) (z : ℝ) : ℝ :=
  piecewiseCover (fun n : Fin N ↦ Icc (x n.castSucc) (x n.succ))
    (univariateRBBranch x hx L hL0 hLN hLmaps hLcont hLinj F f) (fun _ ↦ y 0) z

lemma iUnion_subinterval_eq_Icc [NeZero N] (x : Fin (N + 1) → ℝ) (hx : StrictMono x) :
    (⋃ n : Fin N, Icc (x n.castSucc) (x n.succ)) = Icc (x 0) (x (Fin.last N)) :=
  Subset.antisymm (iUnion_subset fun n ↦ subinterval_subset_domain hx n)
    fun _ hz ↦ mem_iUnion.mpr (TauCeti.exists_mem_Icc_castSucc_succ x (NeZero.ne N) hz)

lemma continuousOn_univariateRBRaw [NeZero N] (x y : Fin (N + 1) → ℝ) (hx : StrictMono x)
    (L : Fin N → ℝ → ℝ) (hL0 : ∀ n, L n (x 0) = x n.castSucc)
    (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N)))) (F : Fin N → ℝ → ℝ → ℝ)
    (hFcont : ∀ n, ContinuousOn (fun p : ℝ × ℝ ↦ F n p.1 p.2)
      (Icc (x 0) (x (Fin.last N)) ×ˢ univ))
    (hF0 : ∀ n, F n (x 0) (y 0) = y n.castSucc)
    (hFN : ∀ n, F n (x (Fin.last N)) (y (Fin.last N)) = y n.succ)
    (f : univariateInterpSpace x y hx) :
    ContinuousOn (univariateRBRaw x y hx L hL0 hLN hLmaps hLcont hLinj F f.1)
      (Icc (x 0) (x (Fin.last N))) := by
  refine ContinuousOn.mono ?_ (iUnion_subinterval_eq_Icc x hx).symm.subset
  refine continuousOn_piecewiseCover_iUnion (fun _ ↦ isClosed_Icc)
    (fun _ _ _ hn hm ↦
      univariateRBBranch_overlap x y hx L hL0 hLN hLmaps hLcont hLinj F hF0 hFN f hn hm)
    fun n ↦ ?_
  have hu := continuousOn_univariateLinvDom x hx L hL0 hLN hLmaps hLcont hLinj n
  have hpair : ContinuousOn
      (fun z ↦ (univariateLinv x hx L hL0 hLN hLmaps hLcont hLinj n z,
        f.1 (univariateLinvDom x hx L hL0 hLN hLmaps hLcont hLinj n z)))
      (Icc (x n.castSucc) (x n.succ)) :=
    (continuousOn_univariateLinv x hx L hL0 hLN hLmaps hLcont hLinj n).prodMk
      (f.1.continuous.comp_continuousOn hu)
  refine (hFcont n).comp hpair fun z _ ↦
    ⟨univariateLinv_mem_Icc x hx L hL0 hLN hLmaps hLcont hLinj n z, mem_univ _⟩

lemma univariateRBRaw_of_mem (x y : Fin (N + 1) → ℝ) (hx : StrictMono x) (L : Fin N → ℝ → ℝ)
    (hL0 : ∀ n, L n (x 0) = x n.castSucc) (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N)))) (F : Fin N → ℝ → ℝ → ℝ)
    (hF0 : ∀ n, F n (x 0) (y 0) = y n.castSucc)
    (hFN : ∀ n, F n (x (Fin.last N)) (y (Fin.last N)) = y n.succ)
    (f : univariateInterpSpace x y hx) {n : Fin N} {z : ℝ}
    (hz : z ∈ Icc (x n.castSucc) (x n.succ)) :
    univariateRBRaw x y hx L hL0 hLN hLmaps hLcont hLinj F f.1 z =
      univariateRBBranch x hx L hL0 hLN hLmaps hLcont hLinj F f.1 n z :=
  piecewiseCover_of_mem (fun _ _ _ hn hm ↦
    univariateRBBranch_overlap x y hx L hL0 hLN hLmaps hLcont hLinj F hF0 hFN f hn hm) hz

lemma univariateRBRaw_node [NeZero N] (x y : Fin (N + 1) → ℝ) (hx : StrictMono x)
    (L : Fin N → ℝ → ℝ) (hL0 : ∀ n, L n (x 0) = x n.castSucc)
    (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N)))) (F : Fin N → ℝ → ℝ → ℝ)
    (hF0 : ∀ n, F n (x 0) (y 0) = y n.castSucc)
    (hFN : ∀ n, F n (x (Fin.last N)) (y (Fin.last N)) = y n.succ)
    (f : univariateInterpSpace x y hx) (i : Fin (N + 1)) :
    univariateRBRaw x y hx L hL0 hLN hLmaps hLcont hLinj F f.1 (x i) = y i := by
  refine i.cases ?_ fun n ↦ ?_
  · let n0 : Fin N := ⟨0, NeZero.pos N⟩
    have hmem : x n0.castSucc ∈ Icc (x n0.castSucc) (x n0.succ) :=
      ⟨le_rfl, (hx n0.castSucc_lt_succ).le⟩
    exact (univariateRBRaw_of_mem x y hx L hL0 hLN hLmaps hLcont hLinj F hF0 hFN f hmem).trans
      (univariateRBBranch_left x y hx L hL0 hLN hLmaps hLcont hLinj F hF0 f n0)
  · have hmem : x n.succ ∈ Icc (x n.castSucc) (x n.succ) :=
      ⟨(hx n.castSucc_lt_succ).le, le_rfl⟩
    exact (univariateRBRaw_of_mem x y hx L hL0 hLN hLmaps hLcont hLinj F hF0 hFN f hmem).trans
      (univariateRBBranch_right x y hx L hL0 hLN hLmaps hLcont hLinj F hFN f n)

/-- Univariate nonlinear Read–Bajraktarević operator $T : C_{y_0, y_N}[I] \to C_{y_0, y_N}[I]$
gluing $(Tf)(z) = F_n(L_n^{-1}(z), f(L_n^{-1}(z)))$ across subintervals $I_n$ via
`Set.piecewiseCover`. -/
noncomputable def univariateRBOp [NeZero N] (x y : Fin (N + 1) → ℝ) (hx : StrictMono x)
    (L : Fin N → ℝ → ℝ) (hL0 : ∀ n, L n (x 0) = x n.castSucc)
    (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N)))) (F : Fin N → ℝ → ℝ → ℝ)
    (hFcont : ∀ n, ContinuousOn (fun p : ℝ × ℝ ↦ F n p.1 p.2)
      (Icc (x 0) (x (Fin.last N)) ×ˢ univ))
    (hF0 : ∀ n, F n (x 0) (y 0) = y n.castSucc)
    (hFN : ∀ n, F n (x (Fin.last N)) (y (Fin.last N)) = y n.succ)
    (f : univariateInterpSpace x y hx) : univariateInterpSpace x y hx :=
  ⟨⟨fun u : Icc (x 0) (x (Fin.last N)) ↦
      univariateRBRaw x y hx L hL0 hLN hLmaps hLcont hLinj F f.1 u.1,
    continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_univariateRBRaw x y hx L hL0 hLN hLmaps hLcont hLinj F hFcont hF0 hFN f)⟩,
   univariateRBRaw_node x y hx L hL0 hLN hLmaps hLcont hLinj F hF0 hFN f 0,
   univariateRBRaw_node x y hx L hL0 hLN hLmaps hLcont hLinj F hF0 hFN f (Fin.last N)⟩

@[simp, grind =]
lemma univariateRBOp_apply [NeZero N] (x y : Fin (N + 1) → ℝ) (hx : StrictMono x)
    (L : Fin N → ℝ → ℝ) (hL0 : ∀ n, L n (x 0) = x n.castSucc)
    (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N)))) (F : Fin N → ℝ → ℝ → ℝ)
    (hFcont : ∀ n, ContinuousOn (fun p : ℝ × ℝ ↦ F n p.1 p.2)
      (Icc (x 0) (x (Fin.last N)) ×ˢ univ))
    (hF0 : ∀ n, F n (x 0) (y 0) = y n.castSucc)
    (hFN : ∀ n, F n (x (Fin.last N)) (y (Fin.last N)) = y n.succ)
    (f : univariateInterpSpace x y hx) (u : Icc (x 0) (x (Fin.last N))) :
    (univariateRBOp x y hx L hL0 hLN hLmaps hLcont hLinj F hFcont hF0 hFN f).1 u =
      univariateRBRaw x y hx L hL0 hLN hLmaps hLcont hLinj F f.1 u.1 :=
  rfl

/-- Node evaluation of `univariateRBOp` at all partition nodes $0 \le i \le N$. -/
theorem univariateRBOp_node [NeZero N] (x y : Fin (N + 1) → ℝ) (hx : StrictMono x)
    (L : Fin N → ℝ → ℝ) (hL0 : ∀ n, L n (x 0) = x n.castSucc)
    (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N)))) (F : Fin N → ℝ → ℝ → ℝ)
    (hFcont : ∀ n, ContinuousOn (fun p : ℝ × ℝ ↦ F n p.1 p.2)
      (Icc (x 0) (x (Fin.last N)) ×ˢ univ))
    (hF0 : ∀ n, F n (x 0) (y 0) = y n.castSucc)
    (hFN : ∀ n, F n (x (Fin.last N)) (y (Fin.last N)) = y n.succ)
    (f : univariateInterpSpace x y hx) (i : Fin (N + 1)) :
    (univariateRBOp x y hx L hL0 hLN hLmaps hLcont hLinj F hFcont hF0 hFN f).1
      ⟨x i, mem_Icc_domain hx i⟩ = y i :=
  univariateRBRaw_node x y hx L hL0 hLN hLmaps hLcont hLinj F hF0 hFN f i

/-- Strict contractivity of `univariateRBOp` on $C_{y_0, y_N}[I]$ with factor
$b = \max_n |b_n| < 1$. -/
theorem contractingWith_univariateRBOp [NeZero N] (x y : Fin (N + 1) → ℝ) (hx : StrictMono x)
    (L : Fin N → ℝ → ℝ) (hL0 : ∀ n, L n (x 0) = x n.castSucc)
    (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N))))
    (F : Fin N → ℝ → ℝ → ℝ) (b : Fin N → ℝ)
    (hFcont : ∀ n, ContinuousOn (fun p : ℝ × ℝ ↦ F n p.1 p.2)
      (Icc (x 0) (x (Fin.last N)) ×ˢ univ))
    (hF0 : ∀ n, F n (x 0) (y 0) = y n.castSucc)
    (hFN : ∀ n, F n (x (Fin.last N)) (y (Fin.last N)) = y n.succ)
    (hFlip2 : ∀ n, ∀ u ∈ Icc (x 0) (x (Fin.last N)), ∀ z w : ℝ,
      |F n u z - F n u w| ≤ |b n| * |z - w|) (hb1 : ∀ n, |b n| < 1) :
    ContractingWith
      ⟨Finset.univ.sup' Finset.univ_nonempty (fun n : Fin N ↦ |b n|),
        (abs_nonneg (b 0)).trans (Finset.le_sup' (fun n : Fin N ↦ |b n|) (Finset.mem_univ 0))⟩
      (univariateRBOp x y hx L hL0 hLN hLmaps hLcont hLinj F hFcont hF0 hFN) := by
  set bMax := Finset.univ.sup' Finset.univ_nonempty (fun n : Fin N ↦ |b n|)
  have hbMax_nonneg : 0 ≤ bMax :=
    (abs_nonneg (b 0)).trans (Finset.le_sup' (fun n : Fin N ↦ |b n|) (Finset.mem_univ 0))
  have hbMax_lt : bMax < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun n _ ↦ hb1 n
  refine ⟨Subtype.mk_lt_mk.mpr hbMax_lt, LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq]
  refine (ContinuousMap.dist_le (mul_nonneg hbMax_nonneg dist_nonneg)).mpr fun z ↦ ?_
  have hz_cov : z.1 ∈ ⋃ n : Fin N, Icc (x n.castSucc) (x n.succ) :=
    (iUnion_subinterval_eq_Icc x hx).symm ▸ z.2
  obtain ⟨n, hn⟩ := mem_iUnion.mp hz_cov
  rw [univariateRBOp_apply, univariateRBOp_apply,
    univariateRBRaw_of_mem x y hx L hL0 hLN hLmaps hLcont hLinj F hF0 hFN f₁ hn,
    univariateRBRaw_of_mem x y hx L hL0 hLN hLmaps hLcont hLinj F hF0 hFN f₂ hn]
  simp only [univariateRBBranch, Real.dist_eq]
  set u := univariateLinvDom x hx L hL0 hLN hLmaps hLcont hLinj n z.1
  have hstep1 : |F n u.1 (f₁.1 u) - F n u.1 (f₂.1 u)| ≤ |b n| * |f₁.1 u - f₂.1 u| :=
    hFlip2 n u.1 u.2 (f₁.1 u) (f₂.1 u)
  have hstep2 : |b n| * |f₁.1 u - f₂.1 u| ≤ bMax * dist f₁.1 f₂.1 := by
    refine mul_le_mul (Finset.le_sup' (fun k : Fin N ↦ |b k|) (Finset.mem_univ n)) ?_
      (abs_nonneg _) hbMax_nonneg
    simpa only [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := f₁.1) (g := f₂.1) u
  exact hstep1.trans hstep2

/-- Unique fixed point of `univariateRBOp` in $C_{y_0, y_N}[I]$. -/
noncomputable def univariateNonlinearFIFSub [NeZero N] (x y : Fin (N + 1) → ℝ) (hx : StrictMono x)
    (L : Fin N → ℝ → ℝ) (hL0 : ∀ n, L n (x 0) = x n.castSucc)
    (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N))))
    (F : Fin N → ℝ → ℝ → ℝ) (b : Fin N → ℝ)
    (hFcont : ∀ n, ContinuousOn (fun p : ℝ × ℝ ↦ F n p.1 p.2)
      (Icc (x 0) (x (Fin.last N)) ×ˢ univ))
    (hF0 : ∀ n, F n (x 0) (y 0) = y n.castSucc)
    (hFN : ∀ n, F n (x (Fin.last N)) (y (Fin.last N)) = y n.succ)
    (hFlip2 : ∀ n, ∀ u ∈ Icc (x 0) (x (Fin.last N)), ∀ z w : ℝ,
      |F n u z - F n u w| ≤ |b n| * |z - w|) (hb1 : ∀ n, |b n| < 1) :
    univariateInterpSpace x y hx :=
  let _ : Nonempty (univariateInterpSpace x y hx) := nonempty_univariateInterpSpace x y hx
  ContractingWith.fixedPoint
    (univariateRBOp x y hx L hL0 hLN hLmaps hLcont hLinj F hFcont hF0 hFN)
    (contractingWith_univariateRBOp x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN
      hFlip2 hb1)

/-- The univariate nonlinear fractal interpolation function $g \in C(I, \mathbb{R})$ as the
unique fixed point of the Read–Bajraktarević operator. -/
noncomputable def univariateNonlinearFIF [NeZero N] (x y : Fin (N + 1) → ℝ) (hx : StrictMono x)
    (L : Fin N → ℝ → ℝ) (hL0 : ∀ n, L n (x 0) = x n.castSucc)
    (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N))))
    (F : Fin N → ℝ → ℝ → ℝ) (b : Fin N → ℝ)
    (hFcont : ∀ n, ContinuousOn (fun p : ℝ × ℝ ↦ F n p.1 p.2)
      (Icc (x 0) (x (Fin.last N)) ×ˢ univ))
    (hF0 : ∀ n, F n (x 0) (y 0) = y n.castSucc)
    (hFN : ∀ n, F n (x (Fin.last N)) (y (Fin.last N)) = y n.succ)
    (hFlip2 : ∀ n, ∀ u ∈ Icc (x 0) (x (Fin.last N)), ∀ z w : ℝ,
      |F n u z - F n u w| ≤ |b n| * |z - w|) (hb1 : ∀ n, |b n| < 1) :
    C(Icc (x 0) (x (Fin.last N)), ℝ) :=
  (univariateNonlinearFIFSub x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN
    hFlip2 hb1).1

lemma univariateNonlinearFIFSub_fixedPt [NeZero N] (x y : Fin (N + 1) → ℝ) (hx : StrictMono x)
    (L : Fin N → ℝ → ℝ) (hL0 : ∀ n, L n (x 0) = x n.castSucc)
    (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N))))
    (F : Fin N → ℝ → ℝ → ℝ) (b : Fin N → ℝ)
    (hFcont : ∀ n, ContinuousOn (fun p : ℝ × ℝ ↦ F n p.1 p.2)
      (Icc (x 0) (x (Fin.last N)) ×ˢ univ))
    (hF0 : ∀ n, F n (x 0) (y 0) = y n.castSucc)
    (hFN : ∀ n, F n (x (Fin.last N)) (y (Fin.last N)) = y n.succ)
    (hFlip2 : ∀ n, ∀ u ∈ Icc (x 0) (x (Fin.last N)), ∀ z w : ℝ,
      |F n u z - F n u w| ≤ |b n| * |z - w|) (hb1 : ∀ n, |b n| < 1) :
    univariateRBOp x y hx L hL0 hLN hLmaps hLcont hLinj F hFcont hF0 hFN
      (univariateNonlinearFIFSub x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN
        hFlip2 hb1) =
      univariateNonlinearFIFSub x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN
        hFlip2 hb1 := by
  let _ : Nonempty (univariateInterpSpace x y hx) := nonempty_univariateInterpSpace x y hx
  exact ContractingWith.fixedPoint_isFixedPt
    (contractingWith_univariateRBOp x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN
      hFlip2 hb1)

/-- Interpolation at all partition nodes $0 \le i \le N$ (including interior nodes):
`univariateNonlinearFIF ⟨x i, _⟩ = y i`. -/
@[simp]
theorem univariateNonlinearFIF_node [NeZero N] (x y : Fin (N + 1) → ℝ) (hx : StrictMono x)
    (L : Fin N → ℝ → ℝ) (hL0 : ∀ n, L n (x 0) = x n.castSucc)
    (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N))))
    (F : Fin N → ℝ → ℝ → ℝ) (b : Fin N → ℝ)
    (hFcont : ∀ n, ContinuousOn (fun p : ℝ × ℝ ↦ F n p.1 p.2)
      (Icc (x 0) (x (Fin.last N)) ×ˢ univ))
    (hF0 : ∀ n, F n (x 0) (y 0) = y n.castSucc)
    (hFN : ∀ n, F n (x (Fin.last N)) (y (Fin.last N)) = y n.succ)
    (hFlip2 : ∀ n, ∀ u ∈ Icc (x 0) (x (Fin.last N)), ∀ z w : ℝ,
      |F n u z - F n u w| ≤ |b n| * |z - w|) (hb1 : ∀ n, |b n| < 1) (i : Fin (N + 1)) :
    univariateNonlinearFIF x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN hFlip2 hb1
      ⟨x i, mem_Icc_domain hx i⟩ = y i := by
  have hfix := congrArg (fun g : univariateInterpSpace x y hx ↦
      g.1 ⟨x i, mem_Icc_domain hx i⟩)
    (univariateNonlinearFIFSub_fixedPt x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN
      hFlip2 hb1)
  rw [univariateRBOp_node] at hfix
  exact hfix.symm

lemma univariateNonlinearFIF_L_eq [NeZero N] (x y : Fin (N + 1) → ℝ) (hx : StrictMono x)
    (L : Fin N → ℝ → ℝ) (hL0 : ∀ n, L n (x 0) = x n.castSucc)
    (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N))))
    (F : Fin N → ℝ → ℝ → ℝ) (b : Fin N → ℝ)
    (hFcont : ∀ n, ContinuousOn (fun p : ℝ × ℝ ↦ F n p.1 p.2)
      (Icc (x 0) (x (Fin.last N)) ×ˢ univ))
    (hF0 : ∀ n, F n (x 0) (y 0) = y n.castSucc)
    (hFN : ∀ n, F n (x (Fin.last N)) (y (Fin.last N)) = y n.succ)
    (hFlip2 : ∀ n, ∀ u ∈ Icc (x 0) (x (Fin.last N)), ∀ z w : ℝ,
      |F n u z - F n u w| ≤ |b n| * |z - w|) (hb1 : ∀ n, |b n| < 1)
    (n : Fin N) (u : Icc (x 0) (x (Fin.last N))) :
    univariateNonlinearFIF x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN hFlip2 hb1
      ⟨L n u.1, subinterval_subset_domain hx n (hLmaps n u.2)⟩ =
      F n u.1 (univariateNonlinearFIF x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN
        hFlip2 hb1 u) := by
  have hfix := congrArg (fun g : univariateInterpSpace x y hx ↦
      g.1 ⟨L n u.1, subinterval_subset_domain hx n (hLmaps n u.2)⟩)
    (univariateNonlinearFIFSub_fixedPt x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN
      hFlip2 hb1)
  rw [univariateRBOp_apply,
    univariateRBRaw_of_mem x y hx L hL0 hLN hLmaps hLcont hLinj F hF0 hFN _ (hLmaps n u.2)]
    at hfix
  have hdom : univariateLinvDom x hx L hL0 hLN hLmaps hLcont hLinj n (L n u.1) = u :=
    Subtype.ext (univariateLinv_L x hx L hL0 hLN hLmaps hLcont hLinj n u.2)
  change F n (univariateLinvDom x hx L hL0 hLN hLmaps hLcont hLinj n (L n u.1)).1
      (univariateNonlinearFIF x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN hFlip2 hb1
        (univariateLinvDom x hx L hL0 hLN hLmaps hLcont hLinj n (L n u.1))) =
      univariateNonlinearFIF x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN hFlip2 hb1
        ⟨L n u.1, subinterval_subset_domain hx n (hLmaps n u.2)⟩ at hfix
  rw [hdom] at hfix
  exact hfix.symm

/-- Graph $G(g) = \{(u, g(u)) \mid u \in I\} \subseteq I \times \mathbb{R}$ of
`univariateNonlinearFIF`. -/
noncomputable def univariateFIFGraph [NeZero N] (x y : Fin (N + 1) → ℝ) (hx : StrictMono x)
    (L : Fin N → ℝ → ℝ) (hL0 : ∀ n, L n (x 0) = x n.castSucc)
    (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N))))
    (F : Fin N → ℝ → ℝ → ℝ) (b : Fin N → ℝ)
    (hFcont : ∀ n, ContinuousOn (fun p : ℝ × ℝ ↦ F n p.1 p.2)
      (Icc (x 0) (x (Fin.last N)) ×ˢ univ))
    (hF0 : ∀ n, F n (x 0) (y 0) = y n.castSucc)
    (hFN : ∀ n, F n (x (Fin.last N)) (y (Fin.last N)) = y n.succ)
    (hFlip2 : ∀ n, ∀ u ∈ Icc (x 0) (x (Fin.last N)), ∀ z w : ℝ,
      |F n u z - F n u w| ≤ |b n| * |z - w|) (hb1 : ∀ n, |b n| < 1) :
    Set (Icc (x 0) (x (Fin.last N)) × ℝ) :=
  range fun u ↦ (u, univariateNonlinearFIF x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont
    hF0 hFN hFlip2 hb1 u)

/-- Compact graph of `univariateNonlinearFIF` in `NonemptyCompacts (I × ℝ)`. -/
noncomputable def univariateFIFGraphCompacts [NeZero N] (x y : Fin (N + 1) → ℝ) (hx : StrictMono x)
    (L : Fin N → ℝ → ℝ) (hL0 : ∀ n, L n (x 0) = x n.castSucc)
    (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N))))
    (F : Fin N → ℝ → ℝ → ℝ) (b : Fin N → ℝ)
    (hFcont : ∀ n, ContinuousOn (fun p : ℝ × ℝ ↦ F n p.1 p.2)
      (Icc (x 0) (x (Fin.last N)) ×ˢ univ))
    (hF0 : ∀ n, F n (x 0) (y 0) = y n.castSucc)
    (hFN : ∀ n, F n (x (Fin.last N)) (y (Fin.last N)) = y n.succ)
    (hFlip2 : ∀ n, ∀ u ∈ Icc (x 0) (x (Fin.last N)), ∀ z w : ℝ,
      |F n u z - F n u w| ≤ |b n| * |z - w|) (hb1 : ∀ n, |b n| < 1) :
    NonemptyCompacts (Icc (x 0) (x (Fin.last N)) × ℝ) :=
  let : Nonempty (Icc (x 0) (x (Fin.last N))) := ⟨⟨x 0, mem_Icc_domain hx 0⟩⟩
  ⟨⟨univariateFIFGraph x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN hFlip2 hb1,
    isCompact_range (continuous_id.prodMk
      (univariateNonlinearFIF x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN
        hFlip2 hb1).continuous)⟩,
   range_nonempty _⟩

lemma iUnion_univariateW_fifGraph_eq [NeZero N] (x y : Fin (N + 1) → ℝ) (hx : StrictMono x)
    (L : Fin N → ℝ → ℝ) (hL0 : ∀ n, L n (x 0) = x n.castSucc)
    (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N))))
    (F : Fin N → ℝ → ℝ → ℝ) (b : Fin N → ℝ)
    (hFcont : ∀ n, ContinuousOn (fun p : ℝ × ℝ ↦ F n p.1 p.2)
      (Icc (x 0) (x (Fin.last N)) ×ˢ univ))
    (hF0 : ∀ n, F n (x 0) (y 0) = y n.castSucc)
    (hFN : ∀ n, F n (x (Fin.last N)) (y (Fin.last N)) = y n.succ)
    (hFlip2 : ∀ n, ∀ u ∈ Icc (x 0) (x (Fin.last N)), ∀ z w : ℝ,
      |F n u z - F n u w| ≤ |b n| * |z - w|) (hb1 : ∀ n, |b n| < 1) :
    (⋃ n : Fin N, univariateW x hx L F hLmaps n ''
      univariateFIFGraph x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN hFlip2 hb1) =
      univariateFIFGraph x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN hFlip2 hb1 := by
  ext ⟨z, w⟩
  simp only [univariateFIFGraph, mem_iUnion, mem_image, mem_range, Prod.exists,
    univariateW_apply, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, _, _, ⟨u, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨⟨L n u.1, subinterval_subset_domain hx n (hLmaps n u.2)⟩, rfl,
      univariateNonlinearFIF_L_eq x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN
        hFlip2 hb1 n u⟩
  · rintro ⟨z, rfl, rfl⟩
    have hz_cov : z.1 ∈ ⋃ n : Fin N, Icc (x n.castSucc) (x n.succ) :=
      (iUnion_subinterval_eq_Icc x hx).symm ▸ z.2
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz_cov
    set u := univariateLinvDom x hx L hL0 hLN hLmaps hLcont hLinj n z.1
    have huL : (⟨L n u.1, subinterval_subset_domain hx n (hLmaps n u.2)⟩ :
        Icc (x 0) (x (Fin.last N))) = z :=
      Subtype.ext (L_univariateLinv x hx L hL0 hLN hLmaps hLcont hLinj n hn)
    refine ⟨n, u, _, ⟨u, rfl, rfl⟩, huL, ?_⟩
    have heq := univariateNonlinearFIF_L_eq x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN
      hFlip2 hb1 n u
    rw [huL] at heq
    exact heq.symm

/-- Existence and uniqueness of the graph attractor $G \in \mathcal{K}(I \times \mathbb{R})$ of
`univariateW`, coinciding with `{(u, univariateNonlinearFIF u) | u ∈ I}`. -/
theorem existsUnique_attractor_univariateW [NeZero N] (x y : Fin (N + 1) → ℝ) (hx : StrictMono x)
    (L : Fin N → ℝ → ℝ) (c : Fin N → ℝ) (hL0 : ∀ n, L n (x 0) = x n.castSucc)
    (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLlip : ∀ n, ∀ u ∈ Icc (x 0) (x (Fin.last N)), ∀ v ∈ Icc (x 0) (x (Fin.last N)),
      |L n u - L n v| ≤ c n * |u - v|) (hc0 : ∀ n, 0 ≤ c n) (hc1 : ∀ n, c n < 1)
    (F : Fin N → ℝ → ℝ → ℝ) (a b : Fin N → ℝ)
    (hFcont : ∀ n, ContinuousOn (fun p : ℝ × ℝ ↦ F n p.1 p.2)
      (Icc (x 0) (x (Fin.last N)) ×ˢ univ))
    (hF0 : ∀ n, F n (x 0) (y 0) = y n.castSucc)
    (hFN : ∀ n, F n (x (Fin.last N)) (y (Fin.last N)) = y n.succ)
    (hFlip1 : ∀ n, ∀ u ∈ Icc (x 0) (x (Fin.last N)), ∀ v ∈ Icc (x 0) (x (Fin.last N)), ∀ z : ℝ,
      |F n u z - F n v z| ≤ |a n| * |u - v|)
    (hFlip2 : ∀ n, ∀ u ∈ Icc (x 0) (x (Fin.last N)), ∀ z w : ℝ,
      |F n u z - F n u w| ≤ |b n| * |z - w|) (hb1 : ∀ n, |b n| < 1) :
    ∃! G : NonemptyCompacts (Icc (x 0) (x (Fin.last N)) × ℝ),
      (⋃ n : Fin N, univariateW x hx L F hLmaps n '' (G : Set _)) = (G : Set _) ∧
      (G : Set _) =
        univariateFIFGraph x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN hFlip2 hb1 := by
  have hc_abs : ∀ n, |c n| < 1 := fun n ↦ (abs_of_nonneg (hc0 n)).symm ▸ hc1 n
  obtain ⟨θ, hθ_pos, hθ_bound⟩ := exists_univariate_skew_weight hc_abs
  let : Fact (0 < θ) := ⟨hθ_pos⟩
  let : Nonempty (Icc (x 0) (x (Fin.last N))) := ⟨⟨x 0, mem_Icc_domain hx 0⟩⟩
  have hw := (isHyperbolicIFSWith_univariateWeightedW hx hLmaps hLlip hc0 hFlip1 hFlip2 hb1
    hθ_bound).isHyperbolicIFS
  set G₀ := univariateFIFGraphCompacts x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN
    hFlip2 hb1
  have hG₀_fix : (⋃ n : Fin N, univariateW x hx L F hLmaps n '' (G₀ : Set _)) = (G₀ : Set _) :=
    iUnion_univariateW_fifGraph_eq x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN
      hFlip2 hb1
  refine ⟨G₀, ⟨hG₀_fix, rfl⟩, fun B ⟨hB_fix, _⟩ ↦ ?_⟩
  let e := Dynamics.WeightedSkewProd.homeomorphProd (Icc (x 0) (x (Fin.last N))) ℝ θ
  have hconj : ∀ n p, e (univariateWeightedW x hx L F hLmaps θ n p) =
      univariateW x hx L F hLmaps n (e p) := fun _ _ ↦ rfl
  have hG₀_eq : G₀.map e.symm e.symm.continuous = hw.attractor :=
    Dynamics.map_homeomorph_attractor_eq e.symm hG₀_fix
      (fun n p ↦ e.injective ((e.apply_symm_apply _).symm ▸ hconj n p)) hw
  have hB_eq : B.map e.symm e.symm.continuous = hw.attractor :=
    Dynamics.map_homeomorph_attractor_eq e.symm hB_fix
      (fun n p ↦ e.injective ((e.apply_symm_apply _).symm ▸ hconj n p)) hw
  ext p
  have hp : e.symm p ∈ (B.map e.symm e.symm.continuous : Set _) ↔
      e.symm p ∈ (G₀.map e.symm e.symm.continuous : Set _) := by
    rw [hB_eq, hG₀_eq]
  simpa only [NonemptyCompacts.coe_map, e.symm.injective.mem_set_image] using hp

/-- Weighted skew-product attractor identification for `univariateWeightedW`. -/
theorem univariateFIFGraphCompacts_eq_attractor [NeZero N] (x y : Fin (N + 1) → ℝ)
    (hx : StrictMono x) (L : Fin N → ℝ → ℝ) (hL0 : ∀ n, L n (x 0) = x n.castSucc)
    (hLN : ∀ n, L n (x (Fin.last N)) = x n.succ)
    (hLmaps : ∀ n, MapsTo (L n) (Icc (x 0) (x (Fin.last N))) (Icc (x n.castSucc) (x n.succ)))
    (hLcont : ∀ n, ContinuousOn (L n) (Icc (x 0) (x (Fin.last N))))
    (hLinj : ∀ n, InjOn (L n) (Icc (x 0) (x (Fin.last N))))
    (F : Fin N → ℝ → ℝ → ℝ) (b : Fin N → ℝ)
    (hFcont : ∀ n, ContinuousOn (fun p : ℝ × ℝ ↦ F n p.1 p.2)
      (Icc (x 0) (x (Fin.last N)) ×ˢ univ))
    (hF0 : ∀ n, F n (x 0) (y 0) = y n.castSucc)
    (hFN : ∀ n, F n (x (Fin.last N)) (y (Fin.last N)) = y n.succ)
    (hFlip2 : ∀ n, ∀ u ∈ Icc (x 0) (x (Fin.last N)), ∀ z w : ℝ,
      |F n u z - F n u w| ≤ |b n| * |z - w|) (hb1 : ∀ n, |b n| < 1)
    {θ : ℝ} [Fact (0 < θ)]
    (hw : Dynamics.IsHyperbolicIFS (univariateWeightedW x hx L F hLmaps θ)) :
    let _ : Nonempty (Icc (x 0) (x (Fin.last N))) := ⟨⟨x 0, mem_Icc_domain hx 0⟩⟩
    let e := Dynamics.WeightedSkewProd.homeomorphProd (Icc (x 0) (x (Fin.last N))) ℝ θ
    (univariateFIFGraphCompacts x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN
      hFlip2 hb1).map e.symm e.symm.continuous = hw.attractor := by
  let _ : Nonempty (Icc (x 0) (x (Fin.last N))) := ⟨⟨x 0, mem_Icc_domain hx 0⟩⟩
  let e := Dynamics.WeightedSkewProd.homeomorphProd (Icc (x 0) (x (Fin.last N))) ℝ θ
  exact Dynamics.map_homeomorph_attractor_eq e.symm
    (iUnion_univariateW_fifGraph_eq x y hx L hL0 hLN hLmaps hLcont hLinj F b hFcont hF0 hFN
      hFlip2 hb1)
    (fun _ _ ↦ rfl) hw

end UnivariateNonlinearFIF

end Papers.arxiv_2603_12890
