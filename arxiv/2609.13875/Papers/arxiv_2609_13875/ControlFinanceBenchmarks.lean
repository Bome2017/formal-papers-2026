module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhu, Joschka Boedecker, "Generation of
   Custom Solvers in Rust for Convex Optimization", arXiv:2609.13875v1,
   https://arxiv.org/abs/2609.13875v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13875.MpcBenchmark

/-!
# Control and Finance Benchmark Problem Families and Exact Conic Canonicalizers

This module (together with its public import `Papers.arxiv_2609_13875.MpcBenchmark`)
formalizes the three Control and Finance benchmark problem families from Appendix §5.4
(`\label{sec:bench_prob}`) of Hao Zhu and Joschka Boedecker, *Generation of Custom Solvers in Rust
for Convex Optimization*, `article.tex` (`arXiv:2609.13875v1`),
establishing their algebraic/structural identities, convexity, compactness, global attainment, exact
affine-solve-affine canonicalizations (`Optimization.AffineCanonicalizer`) into Clarabel canonical
quadratic cone programs (`Optimization.QuadraticConeProgram`, `\label{prob:cone_qp}`), and concrete
non-vacuous benchmark witnesses under standard Lean axioms:

1. **Model predictive control (`MpcBenchmark`, Benchmark 10)**: finite-horizon linear-quadratic
   tracking over `(x, u)`, causal rollout compactness, error-variable affine canonicalizer, and
   `H = 2` witness (exported via `Papers.arxiv_2609_13875.MpcBenchmark`).
2. **Multi-commodity network flow optimization (`netFlow*`, Benchmark 11)**: capacitated
   multi-commodity flow over $p$ commodities, $n$ vertices, and $m$ directed edges, parameterized by
   edge costs $c$, demands $d$, and capacities $u$, with vertex-edge incidence conservation law
   `Optimization.netFlow_conservation`, capacity compactness
   `Optimization.isCompact_netFlowFeasibleSet`, attainment `Optimization.exists_isMinOn_netFlow`,
   exact LP canonicalizer `Optimization.netFlowCanonicalizer` ($P = 0$, $q = c$, jointly affine in
   $(c, d, u)$), and a concrete 3-vertex 3-edge 2-commodity witness.
3. **Portfolio optimization (`portfolio*`, Benchmark 12)**: long-only factor-model Markowitz
   portfolio optimization with turnover penalty, box bounds, simplex budget, turnover cap, sector
   exposure limits, and target return constraint, parameterized by
   $(\gamma, \mu, w^{\mathrm{prev}}, r^{\mathrm{tar}})$, with factor-plus-idiosyncratic PSD
   identity `Optimization.portfolioRisk_eq_dotProduct`, objective convexity
   `Optimization.convexOn_portfolioObj`, compactness
   `Optimization.isCompact_portfolioFeasibleSet`, attainment
   `Optimization.exists_isMinOn_portfolio`, exact $\ell_1$-epigraph affine canonicalizer
   `Optimization.portfolioCanonicalizer` (jointly affine in
   $(\gamma, \mu, w^{\mathrm{prev}}, r^{\mathrm{tar}})$ and exact for all $\gamma \in \mathbb{R}$),
   and a concrete 3-asset 2-factor 2-sector witness.

## Main declarations

- **Network flow optimization (Benchmark 11)**: `Optimization.netFlowObj`,
  `Optimization.netFlowObj_def`, `Optimization.netFlowObj_eq_inner`,
  `Optimization.netFlowFeasibleSet`, `Optimization.netFlowFeasibleSet_def`,
  `Optimization.mem_netFlowFeasibleSet_iff`, `Optimization.netFlow_conservation`,
  `Optimization.netFlow_incidence_source_sink`, `Optimization.continuous_netFlowObj`,
  `Optimization.isClosed_netFlowFeasibleSet`, `Optimization.isCompact_netFlowFeasibleSet`,
  `Optimization.exists_isMinOn_netFlow`, `Optimization.NetFlowParamSpace`,
  `Optimization.NetFlowConeSlackSpace`, `Optimization.netFlowCone`,
  `Optimization.netFlowCanonicalizer`, `Optimization.posSemidef_netFlowCanonicalizer_P`,
  `Optimization.isExactFamily_netFlowCanonicalizer`,
  `Optimization.netFlowWitness_feasible_and_optimal`.
- **Portfolio optimization (Benchmark 12)**: `Optimization.portfolioRiskMatrix`,
  `Optimization.portfolioRiskMatrix_def`, `Optimization.posSemidef_portfolioRiskMatrix`,
  `Optimization.portfolioRisk_eq_dotProduct`, `Optimization.portfolioObj`,
  `Optimization.portfolioObj_def`, `Optimization.portfolioObj_eq_dotProduct`,
  `Optimization.portfolioFeasibleSet`, `Optimization.portfolioFeasibleSet_def`,
  `Optimization.mem_portfolioFeasibleSet_iff`, `Optimization.continuous_portfolioObj`,
  `Optimization.convexOn_portfolioObj`, `Optimization.isClosed_portfolioFeasibleSet`,
  `Optimization.isCompact_portfolioFeasibleSet`, `Optimization.exists_isMinOn_portfolio`,
  `Optimization.PortfolioZeroIdx`, `Optimization.PortfolioPosIdx`,
  `Optimization.PortfolioConeSlackSpace`, `Optimization.portfolioCone`,
  `Optimization.portfolioCanonicalizer`, `Optimization.posSemidef_portfolioCanonicalizer_P`,
  `Optimization.isExactAt_portfolioCanonicalizer`,
  `Optimization.isExactFamily_portfolioCanonicalizer`,
  `Optimization.portfolioWitness_feasible_and_optimal`.

## Source correspondence

Formalizes Benchmarks 11 and 12 (and publicly re-exports Benchmark 10) in Appendix §5.4
(`\label{sec:bench_prob}`, `article.tex`, `arXiv:2609.13875v1`)
and their affine-solve-affine canonicalizations into `\label{prob:cone_qp}` (§2.1).
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2609_13875

namespace Optimization

/-! ### Private Euclidean and convexity helpers -/

section Helpers

private lemma withLp_prod_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 _).injective (Prod.ext h₁ h₂)

private lemma inner_euclidean_eq_dotProduct {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℝ ι) : inner ℝ u v = dotProduct u.ofLp v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma norm_toLp_mulVec_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2 = dotProduct v ((Mᵀ * M) *ᵥ v) := by
  rw [← real_inner_self_eq_norm_sq, inner_euclidean_eq_dotProduct, WithLp.ofLp_toLp,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]

private lemma isSymm_of_posSemidef {n : Type*} {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    P.IsSymm := by
  have h := hP.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

private lemma continuous_toLp_fun {ι : Type*} {X : Type*} [TopologicalSpace X]
    {f : X → ι → ℝ} (hf : ∀ i, Continuous fun x ↦ f x i) :
    Continuous fun x ↦ WithLp.toLp 2 (f x) :=
  (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi hf)

private lemma continuous_mulVec_coord {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (i : m) :
    Continuous fun v : EuclideanSpace ℝ n ↦ (M *ᵥ v.ofLp) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) j)

private lemma continuous_mulVec_toLp {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    Continuous fun v : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (M *ᵥ v.ofLp) :=
  continuous_toLp_fun fun i ↦ continuous_mulVec_coord M i

private lemma convexOn_univ_sum_abs_sub {ι : Type*} [Fintype ι] (v₀ : EuclideanSpace ℝ ι) :
    ConvexOn ℝ Set.univ fun x : EuclideanSpace ℝ ι ↦ ∑ j : ι, |x j - v₀ j| := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcomb : (a • x + b • y) j - v₀ j = a * (x j - v₀ j) + b * (y j - v₀ j) := by
    have hv : v₀ j = (a + b) * v₀ j := by rw [hab, one_mul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
  rw [hcomb]
  calc
    |a * (x j - v₀ j) + b * (y j - v₀ j)|
      ≤ |a * (x j - v₀ j)| + |b * (y j - v₀ j)| := abs_add_le _ _
    _ = a * |x j - v₀ j| + b * |y j - v₀ j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

end Helpers

/-! ### 1. Benchmark 11 — Multi-Commodity Network Flow Optimization -/

section NetworkFlowOptimization

/-- Multi-commodity network flow objective (`article.tex` §5.4, line 382):
`∑ i : Fin p, ∑ j : Fin m, c (i, j) * f (i, j)`. -/
def netFlowObj (p m : ℕ) (c f : EuclideanSpace ℝ (Fin p × Fin m)) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin m, c (i, j) * f (i, j)

/-- Definitional formula for `Optimization.netFlowObj`. -/
lemma netFlowObj_def (p m : ℕ) (c f : EuclideanSpace ℝ (Fin p × Fin m)) :
    netFlowObj p m c f = ∑ i : Fin p, ∑ j : Fin m, c (i, j) * f (i, j) := rfl

/-- Evaluates `netFlowObj p m c f` as the Euclidean inner product `inner ℝ c f`. -/
theorem netFlowObj_eq_inner (p m : ℕ) (c f : EuclideanSpace ℝ (Fin p × Fin m)) :
    netFlowObj p m c f = inner ℝ c f := by
  rw [netFlowObj_def, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Multi-commodity network flow feasible set (`article.tex` §5.4, lines 383–385):
`f ≥ 0`, flow conservation `B *ᵥ f_i = d_i • b_i`, and edge capacities `∑ i, f_{i,j} ≤ u_j`. -/
def netFlowFeasibleSet {p n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (bSrc : Fin p → EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin p × Fin m)) :=
  {f |
    (∀ i : Fin p, ∀ j : Fin m, 0 ≤ f (i, j)) ∧
    (∀ i : Fin p, B *ᵥ (fun j ↦ f (i, j)) = d i • (bSrc i).ofLp) ∧
    (∀ j : Fin m, ∑ i : Fin p, f (i, j) ≤ u j)}

/-- Definitional set equality for `Optimization.netFlowFeasibleSet`. -/
lemma netFlowFeasibleSet_def {p n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (bSrc : Fin p → EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin m)) :
    netFlowFeasibleSet B bSrc d u =
      {f |
        (∀ i : Fin p, ∀ j : Fin m, 0 ≤ f (i, j)) ∧
        (∀ i : Fin p, B *ᵥ (fun j ↦ f (i, j)) = d i • (bSrc i).ofLp) ∧
        (∀ j : Fin m, ∑ i : Fin p, f (i, j) ≤ u j)} := rfl

@[simp, grind =] lemma mem_netFlowFeasibleSet_iff {p n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {bSrc : Fin p → EuclideanSpace ℝ (Fin n)} {d : EuclideanSpace ℝ (Fin p)}
    {u : EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin p × Fin m)} :
    f ∈ netFlowFeasibleSet B bSrc d u ↔
      (∀ i : Fin p, ∀ j : Fin m, 0 ≤ f (i, j)) ∧
      (∀ i : Fin p, B *ᵥ (fun j ↦ f (i, j)) = d i • (bSrc i).ofLp) ∧
      (∀ j : Fin m, ∑ i : Fin p, f (i, j) ≤ u j) := .rfl

/-- Vertex-edge incidence conservation law (`article.tex` lines 387–389): when every column of
the incidence matrix `B` has zero sum (`∑ v, B v j = 0`), every commodity flow vector `g`
satisfies `∑ v, (B *ᵥ g) v = 0`. -/
theorem netFlow_conservation {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (hcol : ∀ j : Fin m, ∑ v : Fin n, B v j = 0) (g : Fin m → ℝ) :
    ∑ v : Fin n, (B *ᵥ g) v = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  calc
    ∑ v : Fin n, B v j * g j = (∑ v : Fin n, B v j) * g j := by rw [Finset.sum_mul]
    _ = 0 * g j := by rw [hcol j]
    _ = 0 := zero_mul _

/-- Source-sink incidence balance (`article.tex` lines 388–389): when `B *ᵥ f_i = d_i • b_i`
and `b_i` is `+1` at `s`, `-1` at `t` (`s ≠ t`), and `0` elsewhere, the net balance `(B *ᵥ f_i) v`
is `+d_i` at `s`, `-d_i` at `t`, and `0` at all other vertices. -/
theorem netFlow_incidence_source_sink {p n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {bSrc : Fin p → EuclideanSpace ℝ (Fin n)} {d : EuclideanSpace ℝ (Fin p)}
    {u : EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin p × Fin m)}
    (hf : f ∈ netFlowFeasibleSet B bSrc d u) (i : Fin p) {s t : Fin n} (hst : s ≠ t)
    (hb : ∀ v : Fin n, bSrc i v = if v = s then 1 else if v = t then -1 else 0) :
    (B *ᵥ (fun j ↦ f (i, j))) s = d i ∧
    (B *ᵥ (fun j ↦ f (i, j))) t = -d i ∧
    (∀ v : Fin n, v ≠ s → v ≠ t → (B *ᵥ (fun j ↦ f (i, j))) v = 0) := by
  have hcons := hf.2.1 i
  refine ⟨?_, ?_, fun v hvs hvt ↦ ?_⟩
  · have hs := congrFun hcons s
    simp only [Pi.smul_apply, smul_eq_mul, hb s, ↓reduceIte, mul_one] at hs
    exact hs
  · have ht := congrFun hcons t
    simp only [Pi.smul_apply, smul_eq_mul, hb t, hst.symm, ↓reduceIte, mul_neg, mul_one] at ht
    exact ht
  · have hv := congrFun hcons v
    simp only [Pi.smul_apply, smul_eq_mul, hb v, hvs, hvt, ↓reduceIte, mul_zero] at hv
    exact hv

/-- Continuity of the multi-commodity network flow objective `f ↦ netFlowObj p m c f`. -/
theorem continuous_netFlowObj (p m : ℕ) (c : EuclideanSpace ℝ (Fin p × Fin m)) :
    Continuous (netFlowObj p m c) := by
  have heq : netFlowObj p m c = fun f ↦ inner ℝ c f := by
    ext f; exact netFlowObj_eq_inner p m c f
  rw [heq]
  exact continuous_const.inner continuous_id

/-- The multi-commodity network flow feasible set is closed. -/
theorem isClosed_netFlowFeasibleSet {p n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (bSrc : Fin p → EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin m)) :
    IsClosed (netFlowFeasibleSet B bSrc d u) := by
  have h1 : IsClosed {f : EuclideanSpace ℝ (Fin p × Fin m) |
      ∀ i : Fin p, ∀ j : Fin m, 0 ≤ f (i, j)} := by
    rw [show {f : EuclideanSpace ℝ (Fin p × Fin m) | ∀ i : Fin p, ∀ j : Fin m, 0 ≤ f (i, j)} =
      ⋂ q : Fin p × Fin m, {f : EuclideanSpace ℝ (Fin p × Fin m) | 0 ≤ f q} by ext; simp]
    exact isClosed_iInter fun q ↦ isClosed_le continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin p × Fin m ↦ ℝ) q)
  have h2 : IsClosed {f : EuclideanSpace ℝ (Fin p × Fin m) |
      ∀ i : Fin p, B *ᵥ (fun j ↦ f (i, j)) = d i • (bSrc i).ofLp} := by
    rw [show {f : EuclideanSpace ℝ (Fin p × Fin m) |
        ∀ i : Fin p, B *ᵥ (fun j ↦ f (i, j)) = d i • (bSrc i).ofLp} =
      ⋂ q : Fin p × Fin n, {f : EuclideanSpace ℝ (Fin p × Fin m) |
        (B *ᵥ (fun j ↦ f (q.1, j))) q.2 = (d q.1 • (bSrc q.1).ofLp) q.2} by
      ext f; simp [funext_iff]]
    refine isClosed_iInter fun ⟨i, v⟩ ↦ isClosed_eq ?_ continuous_const
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin p × Fin m ↦ ℝ) (i, j))
  have h3 : IsClosed {f : EuclideanSpace ℝ (Fin p × Fin m) |
      ∀ j : Fin m, ∑ i : Fin p, f (i, j) ≤ u j} := by
    rw [show {f : EuclideanSpace ℝ (Fin p × Fin m) | ∀ j : Fin m, ∑ i : Fin p, f (i, j) ≤ u j} =
      ⋂ j : Fin m, {f : EuclideanSpace ℝ (Fin p × Fin m) | ∑ i : Fin p, f (i, j) ≤ u j} by
      ext; simp]
    refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
    exact continuous_finsetSum _ fun i _ ↦
      PiLp.continuous_apply 2 (fun _ : Fin p × Fin m ↦ ℝ) (i, j)
  have heq : netFlowFeasibleSet B bSrc d u =
      {f | ∀ i : Fin p, ∀ j : Fin m, 0 ≤ f (i, j)} ∩
      {f | ∀ i : Fin p, B *ᵥ (fun j ↦ f (i, j)) = d i • (bSrc i).ofLp} ∩
      {f | ∀ j : Fin m, ∑ i : Fin p, f (i, j) ≤ u j} := by
    ext f; simp [mem_netFlowFeasibleSet_iff, and_assoc]
  rw [heq]
  exact (h1.inter h2).inter h3

/-- Compactness of the multi-commodity network flow feasible set (`article.tex` §5.4): since
`0 ≤ f_{i,j} ≤ ∑ k, f_{k,j} ≤ u_j`, every feasible flow lies in the compact box
`∏ (i, j), [0, u_j]`. -/
theorem isCompact_netFlowFeasibleSet {p n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (bSrc : Fin p → EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin m)) :
    IsCompact (netFlowFeasibleSet B bSrc d u) := by
  let e : EuclideanSpace ℝ (Fin p × Fin m) ≃ₜ ((Fin p × Fin m) → ℝ) :=
    PiLp.homeomorph 2 (fun _ : Fin p × Fin m ↦ ℝ)
  let box : Set (EuclideanSpace ℝ (Fin p × Fin m)) :=
    e.symm '' (Set.pi Set.univ fun q : Fin p × Fin m ↦ Set.Icc (0 : ℝ) (u q.2))
  have hbox : IsCompact box := (isCompact_univ_pi fun q ↦ isCompact_Icc).image e.symm.continuous
  have hsub : netFlowFeasibleSet B bSrc d u ⊆ box := by
    intro f hf
    rw [mem_netFlowFeasibleSet_iff] at hf
    refine ⟨e f, fun q _ ↦ ⟨hf.1 q.1 q.2, ?_⟩, e.symm_apply_apply f⟩
    have hle : f (q.1, q.2) ≤ ∑ i : Fin p, f (i, q.2) :=
      Finset.single_le_sum (fun i _ ↦ hf.1 i q.2) (Finset.mem_univ q.1)
    exact hle.trans (hf.2.2 q.2)
  exact hbox.of_isClosed_subset (isClosed_netFlowFeasibleSet B bSrc d u) hsub

/-- Every nonempty multi-commodity network flow feasible set attains a global minimizer of
`netFlowObj p m c`. -/
theorem exists_isMinOn_netFlow {p n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (bSrc : Fin p → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin p × Fin m)) (d : EuclideanSpace ℝ (Fin p))
    (u : EuclideanSpace ℝ (Fin m)) (hne : (netFlowFeasibleSet B bSrc d u).Nonempty) :
    ∃ f ∈ netFlowFeasibleSet B bSrc d u,
      IsMinOn (netFlowObj p m c) (netFlowFeasibleSet B bSrc d u) f :=
  (isCompact_netFlowFeasibleSet B bSrc d u).exists_isMinOn hne
    (continuous_netFlowObj p m c).continuousOn

/-- Parameter space `(c, d, u)` for multi-commodity network flow optimization. -/
abbrev NetFlowParamSpace (p m : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin p × Fin m) ×
    WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)))

/-- Slack space for the canonicalized network flow LP. -/
abbrev NetFlowConeSlackSpace (p n m : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin p × Fin n) ×
    EuclideanSpace ℝ ((Fin p × Fin m) ⊕ Fin m))

/-- Product proper cone `{0}^{p × n} × ℝ₊^{(p × m) ⊕ m}` for network flow optimization. -/
noncomputable def netFlowCone (p n m : ℕ) : ProperCone ℝ (NetFlowConeSlackSpace p n m) :=
  (⊥ : ProperCone ℝ (EuclideanSpace ℝ (Fin p × Fin n))).prodLp
    (ProperCone.nonnegOrthant ((Fin p × Fin m) ⊕ Fin m))

/-- Constraint linear operator `A` of the canonicalized network flow LP. -/
noncomputable def netFlowCanonicalA (p n m : ℕ) (B : Matrix (Fin n) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin p × Fin m) →L[ℝ] NetFlowConeSlackSpace p n m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f ↦
        WithLp.toLp 2
          (WithLp.toLp 2 fun (i, v) ↦ ∑ j : Fin m, B v j * f (i, j),
           WithLp.toLp 2 fun idx : (Fin p × Fin m) ⊕ Fin m ↦ match idx with
            | Sum.inl (i, j) => -f (i, j)
            | Sum.inr j => ∑ i : Fin p, f (i, j))
      map_add' := fun f₁ f₂ ↦ by
        refine withLp_prod_ext (WithLp.ofLp_injective 2 (funext fun ⟨i, v⟩ ↦ ?_))
          (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_))
        · simp [mul_add, Finset.sum_add_distrib]
        · rcases idx with ⟨i, j⟩ | j
          · simp; ring
          · simp [Finset.sum_add_distrib]
      map_smul' := fun r f ↦ by
        refine withLp_prod_ext (WithLp.ofLp_injective 2 (funext fun ⟨i, v⟩ ↦ ?_))
          (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_))
        · simp [mul_left_comm, ← Finset.mul_sum]
        · rcases idx with ⟨i, j⟩ | j
          · simp
          · simp [Finset.mul_sum] }

/-- Parameter-affine right-hand side map `b(d, u)` of the canonicalized network flow LP. -/
noncomputable def netFlowCanonicalB (p n m : ℕ)
    (bSrc : Fin p → EuclideanSpace ℝ (Fin n)) :
    NetFlowParamSpace p m →ᵃ[ℝ] NetFlowConeSlackSpace p n m :=
  LinearMap.toAffineMap
    { toFun := fun ω ↦
        WithLp.toLp 2
          (WithLp.toLp 2 fun (i, v) ↦ ω.snd.fst i * (bSrc i).ofLp v,
           WithLp.toLp 2 fun idx : (Fin p × Fin m) ⊕ Fin m ↦ match idx with
            | Sum.inl _ => 0
            | Sum.inr j => ω.snd.snd j)
      map_add' := fun ω₁ ω₂ ↦ by
        refine withLp_prod_ext (WithLp.ofLp_injective 2 (funext fun ⟨i, v⟩ ↦ ?_))
          (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_))
        · simp [add_mul]
        · rcases idx with ⟨i, j⟩ | j <;> simp
      map_smul' := fun r ω ↦ by
        refine withLp_prod_ext (WithLp.ofLp_injective 2 (funext fun ⟨i, v⟩ ↦ ?_))
          (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_))
        · simp [mul_assoc]
        · rcases idx with ⟨i, j⟩ | j <;> simp }

/-- Exact affine canonicalizer for Benchmark 11 (Multi-Commodity Network Flow Optimization,
`article.tex` §5.4): `P = 0`, `q(c, d, u) = c`, constant `A`, and `b(c, d, u)` linear in
`(d, u)`. -/
noncomputable def netFlowCanonicalizer (p n m : ℕ) (B : Matrix (Fin n) (Fin m) ℝ)
    (bSrc : Fin p → EuclideanSpace ℝ (Fin n)) :
    AffineCanonicalizer (NetFlowParamSpace p m) (EuclideanSpace ℝ (Fin p × Fin m))
      (Fin p × Fin m) (NetFlowConeSlackSpace p n m) where
  paramMap := QuadraticConeProgram.mkAffineMap
    (AffineMap.const ℝ _ 0)
    (LinearMap.toAffineMap
      { toFun := fun ω ↦ ω.fst
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl })
    (AffineMap.const ℝ _ (netFlowCanonicalA p n m B))
    (netFlowCanonicalB p n m bSrc)
  extract := AffineMap.id ℝ _
  lift _ f := f

/-- The canonical quadratic matrix `P` of `Optimization.netFlowCanonicalizer` is `0`, hence
positive semidefinite at every parameter `ω`. -/
theorem posSemidef_netFlowCanonicalizer_P (p n m : ℕ) (B : Matrix (Fin n) (Fin m) ℝ)
    (bSrc : Fin p → EuclideanSpace ℝ (Fin n)) (ω : NetFlowParamSpace p m) :
    ((netFlowCanonicalizer p n m B bSrc).paramMap ω).P.PosSemidef :=
  Matrix.PosSemidef.zero

/-- `Optimization.netFlowCanonicalizer` is an exact affine canonicalizer across the entire
parameter space `(c, d, u) : NetFlowParamSpace p m`. -/
theorem isExactFamily_netFlowCanonicalizer {p n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (bSrc : Fin p → EuclideanSpace ℝ (Fin n)) :
    (netFlowCanonicalizer p n m B bSrc).IsExactFamily (netFlowCone p n m)
      (fun ω ↦ netFlowFeasibleSet B bSrc ω.snd.fst ω.snd.snd)
      (fun ω f ↦ netFlowObj p m ω.fst f) := by
  intro ω
  rw [AffineCanonicalizer.isExactAt_iff, ConeQPReduction.isExact_iff]
  have heval : ∀ f : EuclideanSpace ℝ (Fin p × Fin m),
      ((netFlowCanonicalizer p n m B bSrc).paramMap ω).evalObj f = netFlowObj p m ω.fst f := by
    intro f
    rw [QuadraticConeProgram.evalObj_eq_dotProduct, netFlowObj_eq_inner,
      inner_euclidean_eq_dotProduct]
    dsimp [netFlowCanonicalizer]
    simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, zero_add]
    rfl
  have hfeas_iff : ∀ f : EuclideanSpace ℝ (Fin p × Fin m),
      f ∈ ((netFlowCanonicalizer p n m B bSrc).paramMap ω).feasibleSet (netFlowCone p n m) ↔
        f ∈ netFlowFeasibleSet B bSrc ω.snd.fst ω.snd.snd := by
    intro f
    rw [QuadraticConeProgram.mem_feasibleSet_iff, netFlowCone, ProperCone.mem_prodLp_iff,
      ClosedSubmodule.mem_bot, ProperCone.mem_nonnegOrthant_iff, mem_netFlowFeasibleSet_iff]
    dsimp [netFlowCanonicalizer, netFlowCanonicalB, netFlowCanonicalA]
    constructor
    · rintro ⟨heq0, hineq⟩
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · have hij := hineq (Sum.inl (i, j))
        simpa [WithLp.sub_snd] using hij
      · ext v
        have hiv := congrArg (fun x : EuclideanSpace ℝ (Fin p × Fin n) ↦ x.ofLp (i, v)) heq0
        simp only [WithLp.ofLp_sub, Pi.sub_apply, PiLp.zero_apply, sub_eq_zero] at hiv
        simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hiv.symm
      · have hj := hineq (Sum.inr j)
        simpa [WithLp.sub_snd, sub_nonneg] using hj
    · rintro ⟨hf_nn, hf_cons, hf_cap⟩
      refine ⟨?_, fun idx ↦ ?_⟩
      · ext ⟨i, v⟩
        have hiv := congrFun (hf_cons i) v
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hiv
        simp [hiv]
      · rcases idx with ⟨i, j⟩ | j
        · simp [hf_nn i j]
        · simp [hf_cap j]
  refine ⟨fun xt hxt ↦ ⟨(hfeas_iff xt).mp hxt, (heval xt).symm.le⟩,
    fun f hf ↦ ⟨(hfeas_iff f).mpr hf, rfl, heval f⟩⟩

/-- Concrete 3-vertex 3-edge 2-commodity network flow witness: directed edges `0 → 1`, `1 → 2`,
`0 → 2` with capacity `2` each, commodity `0` (`0 → 2`, demand `1`, costs `(1, 1, 5)`) and
commodity `1` (`0 → 1`, demand `1`, costs `(1, 5, 5)`). Routing `f₀` via `0 → 1 → 2` (total cost
`2`) and `f₁` via `0 → 1` (cost `1`) is feasible and uniquely achieves the minimum cost `3`. -/
theorem netFlowWitness_feasible_and_optimal :
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun v e ↦
      match v.val, e.val with
      | 0, 0 => -1 | 0, 2 => -1
      | 1, 0 => 1 | 1, 1 => -1
      | 2, 1 => 1 | 2, 2 => 1
      | _, _ => 0
    let bSrc : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦
      match i.val with
      | 0 => WithLp.toLp 2 ![-1, 0, 1]
      | _ => WithLp.toLp 2 ![-1, 1, 0]
    let c : EuclideanSpace ℝ (Fin 2 × Fin 3) := WithLp.toLp 2 fun (i, j) ↦
      match i.val, j.val with
      | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 5
      | 1, 0 => 1 | 1, 1 => 5 | _, _ => 5
    let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 2, 2]
    let ω : NetFlowParamSpace 2 3 := WithLp.toLp 2 (c, WithLp.toLp 2 (d, u))
    let fStar : EuclideanSpace ℝ (Fin 2 × Fin 3) := WithLp.toLp 2 fun (i, j) ↦
      match i.val, j.val with
      | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0
      | 1, 0 => 1 | _, _ => 0
    (∀ j : Fin 3, ∑ v : Fin 3, B v j = 0) ∧
    fStar ∈ netFlowFeasibleSet B bSrc d u ∧
    IsMinOn (netFlowObj 2 3 c) (netFlowFeasibleSet B bSrc d u) fStar ∧
    ((netFlowCanonicalizer 2 3 3 B bSrc).paramMap ω).IsOptimal (netFlowCone 2 3 3)
      ((netFlowCanonicalizer 2 3 3 B bSrc).lift ω fStar) := by
  intro B bSrc c d u ω fStar
  have hcol : ∀ j : Fin 3, ∑ v : Fin 3, B v j = 0 := by
    intro j; fin_cases j <;> simp [Fin.sum_univ_three, B]
  have hfeas : fStar ∈ netFlowFeasibleSet B bSrc d u := by
    rw [mem_netFlowFeasibleSet_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [fStar]
    · fin_cases i <;> ext v <;> fin_cases v <;>
        simp [B, bSrc, d, fStar, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · fin_cases j <;> simp [u, fStar, Fin.sum_univ_two]; norm_num
  have hmin : IsMinOn (netFlowObj 2 3 c) (netFlowFeasibleSet B bSrc d u) fStar := by
    intro f hf
    rw [mem_netFlowFeasibleSet_iff] at hf
    have hf0 := hf.2.1 0
    have hf1 := hf.2.1 1
    have h0_v2 := congrFun hf0 2
    have h1_v0 := congrFun hf1 0
    have h0_v0 := congrFun hf0 0
    simp only [B, bSrc, d, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp] at h0_v2 h1_v0 h0_v0
    norm_num at h0_v2 h1_v0 h0_v0
    have hnn := hf.1
    change netFlowObj 2 3 c fStar ≤ netFlowObj 2 3 c f
    simp only [netFlowObj_def, Fin.sum_univ_two, Fin.sum_univ_three, c, fStar,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    have h00_nn := hnn 0 0; have h01_nn := hnn 0 1; have h02_nn := hnn 0 2
    have h10_nn := hnn 1 0; have h11_nn := hnn 1 1; have h12_nn := hnn 1 2
    linarith
  exact ⟨hcol, hfeas, hmin,
    (isExactFamily_netFlowCanonicalizer B bSrc).isOptimal_lift_of_isMinOn hfeas hmin⟩

end NetworkFlowOptimization

/-! ### 2. Benchmark 12 — Portfolio Optimization -/

section PortfolioOptimization

/-- Portfolio risk matrix `F * Fᵀ + D` for factor loading matrix `F : Matrix (Fin n) (Fin p) ℝ`
and idiosyncratic risk matrix `D : Matrix (Fin n) (Fin n) ℝ`. -/
def portfolioRiskMatrix {n p : ℕ} (F : Matrix (Fin n) (Fin p) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  F * Fᵀ + D

/-- Definitional formula for `Optimization.portfolioRiskMatrix`. -/
lemma portfolioRiskMatrix_def {n p : ℕ} (F : Matrix (Fin n) (Fin p) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    portfolioRiskMatrix F D = F * Fᵀ + D := rfl

/-- When `D` is positive semidefinite, `portfolioRiskMatrix F D` is positive semidefinite. -/
theorem posSemidef_portfolioRiskMatrix {n p : ℕ} (F : Matrix (Fin n) (Fin p) ℝ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosSemidef) :
    (portfolioRiskMatrix F D).PosSemidef := by
  rw [portfolioRiskMatrix_def]
  have hF : (F * Fᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose F
  exact hF.add hD

/-- Factor-plus-idiosyncratic quadratic risk identity (`article.tex` §5.4, line 398):
`‖Fᵀ w‖₂² + ‖D^{1/2} w‖₂² = w ⬝ᵥ (F * Fᵀ + D) *ᵥ w`. -/
theorem portfolioRisk_eq_dotProduct {n p : ℕ} (F : Matrix (Fin n) (Fin p) ℝ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosSemidef) (w : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (Fᵀ *ᵥ w.ofLp)‖ ^ 2 + ‖WithLp.toLp 2 (CFC.sqrt D *ᵥ w.ofLp)‖ ^ 2 =
      dotProduct w.ofLp ((portfolioRiskMatrix F D) *ᵥ w.ofLp) := by
  rw [norm_toLp_mulVec_sq, Matrix.transpose_transpose, norm_cfcSqrt_mulVec_sq hD,
    portfolioRiskMatrix_def, Matrix.add_mulVec, dotProduct_add]

/-- Portfolio optimization objective (`article.tex` §5.4, line 398):
`γ * (‖Fᵀ w‖₂² + ‖D^{1/2} w‖₂²) - ⟨μ, w⟩ + 0.02 * ∑ j, |w_j - wPrev_j|`. -/
noncomputable def portfolioObj {n p : ℕ} (F : Matrix (Fin n) (Fin p) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ω.1 * (‖WithLp.toLp 2 (Fᵀ *ᵥ w.ofLp)‖ ^ 2 + ‖WithLp.toLp 2 (CFC.sqrt D *ᵥ w.ofLp)‖ ^ 2) -
    inner ℝ ω.2.1 w + (1 / 50 : ℝ) * ∑ j : Fin n, |w j - ω.2.2.1 j|

/-- Definitional formula for `Optimization.portfolioObj`. -/
lemma portfolioObj_def {n p : ℕ} (F : Matrix (Fin n) (Fin p) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    portfolioObj F D ω w =
      ω.1 * (‖WithLp.toLp 2 (Fᵀ *ᵥ w.ofLp)‖ ^ 2 +
          ‖WithLp.toLp 2 (CFC.sqrt D *ᵥ w.ofLp)‖ ^ 2) -
        inner ℝ ω.2.1 w + (1 / 50 : ℝ) * ∑ j : Fin n, |w j - ω.2.2.1 j| := rfl

/-- When `D` is positive semidefinite, `portfolioObj F D ω w` equals
`γ * (w ⬝ᵥ (F * Fᵀ + D) *ᵥ w) - μ ⬝ᵥ w + 0.02 * ∑ j, |w_j - wPrev_j|`. -/
theorem portfolioObj_eq_dotProduct {n p : ℕ} (F : Matrix (Fin n) (Fin p) ℝ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosSemidef)
    (ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    portfolioObj F D ω w =
      ω.1 * dotProduct w.ofLp (portfolioRiskMatrix F D *ᵥ w.ofLp) -
        dotProduct ω.2.1.ofLp w.ofLp + (1 / 50 : ℝ) * ∑ j : Fin n, |w j - ω.2.2.1 j| := by
  rw [portfolioObj_def, portfolioRisk_eq_dotProduct F hD w, inner_euclidean_eq_dotProduct]

/-- Portfolio optimization feasible set (`article.tex` §5.4, lines 399–400):
`0 ≤ w ≤ wMax`, `∑ w = 1`, `∑ |w - wPrev| ≤ 0.75`, `S w ≤ 0.65`, and `rTar ≤ ⟨μ, w⟩`. -/
def portfolioFeasibleSet {n q : ℕ} (S : Matrix (Fin q) (Fin n) ℝ)
    (wMax : EuclideanSpace ℝ (Fin n))
    (ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {w |
    (∀ j : Fin n, 0 ≤ w j ∧ w j ≤ wMax j) ∧
    (∑ j : Fin n, w j = 1) ∧
    (∑ j : Fin n, |w j - ω.2.2.1 j| ≤ 3 / 4) ∧
    (∀ s : Fin q, (S *ᵥ w.ofLp) s ≤ 13 / 20) ∧
    (ω.2.2.2 ≤ inner ℝ ω.2.1 w)}

/-- Definitional set equality for `Optimization.portfolioFeasibleSet`. -/
lemma portfolioFeasibleSet_def {n q : ℕ} (S : Matrix (Fin q) (Fin n) ℝ)
    (wMax : EuclideanSpace ℝ (Fin n))
    (ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    portfolioFeasibleSet S wMax ω =
      {w |
        (∀ j : Fin n, 0 ≤ w j ∧ w j ≤ wMax j) ∧
        (∑ j : Fin n, w j = 1) ∧
        (∑ j : Fin n, |w j - ω.2.2.1 j| ≤ 3 / 4) ∧
        (∀ s : Fin q, (S *ᵥ w.ofLp) s ≤ 13 / 20) ∧
        (ω.2.2.2 ≤ inner ℝ ω.2.1 w)} := rfl

@[simp, grind =] lemma mem_portfolioFeasibleSet_iff {n q : ℕ} {S : Matrix (Fin q) (Fin n) ℝ}
    {wMax : EuclideanSpace ℝ (Fin n)}
    {ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ}
    {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ portfolioFeasibleSet S wMax ω ↔
      (∀ j : Fin n, 0 ≤ w j ∧ w j ≤ wMax j) ∧
      (∑ j : Fin n, w j = 1) ∧
      (∑ j : Fin n, |w j - ω.2.2.1 j| ≤ 3 / 4) ∧
      (∀ s : Fin q, (S *ᵥ w.ofLp) s ≤ 13 / 20) ∧
      (ω.2.2.2 ≤ inner ℝ ω.2.1 w) := .rfl

/-- Continuity of the portfolio optimization objective `w ↦ portfolioObj F D ω w`. -/
theorem continuous_portfolioObj {n p : ℕ} (F : Matrix (Fin n) (Fin p) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    Continuous (portfolioObj F D ω) := by
  unfold portfolioObj
  have hf : Continuous fun w : EuclideanSpace ℝ (Fin n) ↦
      ‖WithLp.toLp 2 (Fᵀ *ᵥ w.ofLp)‖ ^ 2 :=
    (continuous_mulVec_toLp Fᵀ).norm.pow 2
  have hd : Continuous fun w : EuclideanSpace ℝ (Fin n) ↦
      ‖WithLp.toLp 2 (CFC.sqrt D *ᵥ w.ofLp)‖ ^ 2 :=
    (continuous_mulVec_toLp (CFC.sqrt D)).norm.pow 2
  have hlin : Continuous fun w : EuclideanSpace ℝ (Fin n) ↦ inner ℝ ω.2.1 w :=
    continuous_const.inner continuous_id
  have hl1 : Continuous fun w : EuclideanSpace ℝ (Fin n) ↦
      ∑ j : Fin n, |w j - ω.2.2.1 j| :=
    continuous_finsetSum _ fun j _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).sub continuous_const).abs
  exact ((continuous_const.mul (hf.add hd)).sub hlin).add (continuous_const.mul hl1)

/-- Convexity of the portfolio optimization objective `portfolioObj F D ω` on `Set.univ`
whenever `D` is positive semidefinite and risk aversion `0 ≤ ω.1` (`γ ≥ 0`). -/
theorem convexOn_portfolioObj {n p : ℕ} (F : Matrix (Fin n) (Fin p) ℝ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosSemidef)
    {ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ} (hγ : 0 ≤ ω.1) :
    ConvexOn ℝ Set.univ (portfolioObj F D ω) := by
  have hconv_quad : ConvexOn ℝ Set.univ fun w : EuclideanSpace ℝ (Fin n) ↦
      ω.1 * dotProduct w.ofLp (portfolioRiskMatrix F D *ᵥ w.ofLp) -
        dotProduct ω.2.1.ofLp w.ofLp := by
    let Q : QuadraticConeProgram (Fin n) (EuclideanSpace ℝ (Fin 1)) :=
      ⟨(2 * ω.1) • portfolioRiskMatrix F D, -ω.2.1, 0, 0⟩
    have hP : Q.P.PosSemidef := (posSemidef_portfolioRiskMatrix F hD).smul (by linarith)
    have hq := Q.convexOn_evalObj_of_posSemidef hP
    have heq : Q.evalObj = fun w : EuclideanSpace ℝ (Fin n) ↦
        ω.1 * dotProduct w.ofLp (portfolioRiskMatrix F D *ᵥ w.ofLp) -
          dotProduct ω.2.1.ofLp w.ofLp := by
      ext w
      rw [Q.evalObj_eq_dotProduct]
      dsimp [Q]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, neg_dotProduct]
      ring
    rwa [heq] at hq
  have hconv_l1 : ConvexOn ℝ Set.univ fun w : EuclideanSpace ℝ (Fin n) ↦
      (1 / 50 : ℝ) * ∑ j : Fin n, |w j - ω.2.2.1 j| :=
    (convexOn_univ_sum_abs_sub ω.2.2.1).smul (by norm_num)
  have hsum : (fun w : EuclideanSpace ℝ (Fin n) ↦
      (ω.1 * dotProduct w.ofLp (portfolioRiskMatrix F D *ᵥ w.ofLp) -
        dotProduct ω.2.1.ofLp w.ofLp) +
      (1 / 50 : ℝ) * ∑ j : Fin n, |w j - ω.2.2.1 j|) = portfolioObj F D ω := by
    ext w; exact (portfolioObj_eq_dotProduct F hD ω w).symm
  rw [← hsum]
  exact hconv_quad.add hconv_l1

/-- The portfolio feasible set is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_portfolioFeasibleSet {n q : ℕ} (S : Matrix (Fin q) (Fin n) ℝ)
    (wMax : EuclideanSpace ℝ (Fin n))
    (ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    IsClosed (portfolioFeasibleSet S wMax ω) := by
  have h1 : IsClosed {w : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, 0 ≤ w j ∧ w j ≤ wMax j} := by
    rw [show {w : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, 0 ≤ w j ∧ w j ≤ wMax j} =
      ⋂ j : Fin n, ({w : EuclideanSpace ℝ (Fin n) | 0 ≤ w j} ∩
        {w : EuclideanSpace ℝ (Fin n) | w j ≤ wMax j}) by ext; simp]
    exact isClosed_iInter fun j ↦
      (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j)).inter
        (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j) continuous_const)
  have h2 : IsClosed {w : EuclideanSpace ℝ (Fin n) | ∑ j : Fin n, w j = 1} :=
    isClosed_eq
      (continuous_finsetSum _ fun j _ ↦ PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j)
      continuous_const
  have h3 : IsClosed {w : EuclideanSpace ℝ (Fin n) | ∑ j : Fin n, |w j - ω.2.2.1 j| ≤ 3 / 4} :=
    isClosed_le
      (continuous_finsetSum _ fun j _ ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).sub continuous_const).abs)
      continuous_const
  have h4 : IsClosed {w : EuclideanSpace ℝ (Fin n) | ∀ s : Fin q, (S *ᵥ w.ofLp) s ≤ 13 / 20} := by
    rw [show {w : EuclideanSpace ℝ (Fin n) | ∀ s : Fin q, (S *ᵥ w.ofLp) s ≤ 13 / 20} =
      ⋂ s : Fin q, {w : EuclideanSpace ℝ (Fin n) | (S *ᵥ w.ofLp) s ≤ 13 / 20} by ext; simp]
    exact isClosed_iInter fun s ↦ isClosed_le (continuous_mulVec_coord S s) continuous_const
  have h5 : IsClosed {w : EuclideanSpace ℝ (Fin n) | ω.2.2.2 ≤ inner ℝ ω.2.1 w} :=
    isClosed_le continuous_const (continuous_const.inner continuous_id)
  have heq : portfolioFeasibleSet S wMax ω =
      {w | ∀ j : Fin n, 0 ≤ w j ∧ w j ≤ wMax j} ∩
      {w | ∑ j : Fin n, w j = 1} ∩
      {w | ∑ j : Fin n, |w j - ω.2.2.1 j| ≤ 3 / 4} ∩
      {w | ∀ s : Fin q, (S *ᵥ w.ofLp) s ≤ 13 / 20} ∩
      {w | ω.2.2.2 ≤ inner ℝ ω.2.1 w} := by
    ext w; simp [mem_portfolioFeasibleSet_iff, and_assoc]
  rw [heq]
  exact (((h1.inter h2).inter h3).inter h4).inter h5

/-- The portfolio feasible set is compact (closed subset of the box `[0, wMax]`). -/
theorem isCompact_portfolioFeasibleSet {n q : ℕ} (S : Matrix (Fin q) (Fin n) ℝ)
    (wMax : EuclideanSpace ℝ (Fin n))
    (ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    IsCompact (portfolioFeasibleSet S wMax ω) := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) := PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)
  let box : Set (EuclideanSpace ℝ (Fin n)) :=
    e.symm '' (Set.pi Set.univ fun j : Fin n ↦ Set.Icc (0 : ℝ) (wMax j))
  have hbox : IsCompact box := (isCompact_univ_pi fun j ↦ isCompact_Icc).image e.symm.continuous
  have hsub : portfolioFeasibleSet S wMax ω ⊆ box := by
    intro w hw
    rw [mem_portfolioFeasibleSet_iff] at hw
    exact ⟨e w, fun j _ ↦ hw.1 j, e.symm_apply_apply w⟩
  exact hbox.of_isClosed_subset (isClosed_portfolioFeasibleSet S wMax ω) hsub

/-- Every nonempty portfolio feasible set attains a global minimizer of `portfolioObj F D ω`. -/
theorem exists_isMinOn_portfolio {n p q : ℕ} (F : Matrix (Fin n) (Fin p) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin q) (Fin n) ℝ)
    (wMax : EuclideanSpace ℝ (Fin n))
    (ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
    (hne : (portfolioFeasibleSet S wMax ω).Nonempty) :
    ∃ w ∈ portfolioFeasibleSet S wMax ω,
      IsMinOn (portfolioObj F D ω) (portfolioFeasibleSet S wMax ω) w :=
  (isCompact_portfolioFeasibleSet S wMax ω).exists_isMinOn hne
    (continuous_portfolioObj F D ω).continuousOn

/-- Zero-cone index type for portfolio optimization: simplex budget `∑ w_j = 1`. -/
abbrev PortfolioZeroIdx : Type := Fin 1

/-- Nonnegative-cone index type for portfolio optimization. -/
abbrev PortfolioPosIdx (n q : ℕ) : Type :=
  (Fin n × Bool) ⊕ ((Fin n × Bool) ⊕ (Fin 1 ⊕ (Fin q ⊕ Fin 1)))

/-- Slack space for the canonicalized portfolio optimization cone QP. -/
abbrev PortfolioConeSlackSpace (n q : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ PortfolioZeroIdx × EuclideanSpace ℝ (PortfolioPosIdx n q))

/-- Product proper cone `{0}¹ × ℝ₊` for portfolio optimization. -/
noncomputable def portfolioCone (n q : ℕ) : ProperCone ℝ (PortfolioConeSlackSpace n q) :=
  (⊥ : ProperCone ℝ (EuclideanSpace ℝ PortfolioZeroIdx)).prodLp
    (ProperCone.nonnegOrthant (PortfolioPosIdx n q))

/-- Quadratic block matrix `P(γ) = diag(2 γ (F Fᵀ + D), 0)` of the canonicalized portfolio QP. -/
def portfolioCanonicalP (n p : ℕ) (F : Matrix (Fin n) (Fin p) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) →ᵃ[ℝ]
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  LinearMap.toAffineMap
    { toFun := fun ω ↦ Matrix.fromBlocks ((2 * ω.1) • portfolioRiskMatrix F D) 0 0 0
      map_add' := fun ω₁ ω₂ ↦ by
        ext (i | i) (j | j)
        · simp [mul_add, add_smul]
        · simp
        · simp
        · simp
      map_smul' := fun r ω ↦ by
        ext (i | i) (j | j)
        · simp; ring
        · simp
        · simp
        · simp }

/-- Linear objective vector `q(μ) = [-μ; (1/50) 1]` of the canonicalized portfolio QP. -/
noncomputable def portfolioCanonicalQ (n : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin n ⊕ Fin n) where
  toFun ω := WithLp.toLp 2 (Sum.elim (-ω.2.1.ofLp) (fun _ ↦ (1 / 50 : ℝ)))
  linear :=
    { toFun := fun ω ↦ WithLp.toLp 2 (Sum.elim (-ω.2.1.ofLp) 0)
      map_add' := fun ω₁ ω₂ ↦ by ext (j | j) <;> simp; ring
      map_smul' := fun r ω ↦ by ext (j | j) <;> simp }
  map_vadd' p v := by ext (j | j) <;> simp [WithLp.ofLp_add]; ring

/-- Constraint linear operator `A(μ)` of the canonicalized portfolio QP. -/
noncomputable def portfolioCanonicalA (n q : ℕ) (S : Matrix (Fin q) (Fin n) ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) →ᵃ[ℝ]
      (EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] PortfolioConeSlackSpace n q) where
  toFun ω := LinearMap.toContinuousLinearMap
    { toFun := fun wz ↦
        WithLp.toLp 2
          (WithLp.toLp 2 (fun _ : PortfolioZeroIdx ↦ ∑ j : Fin n, wz.ofLp (Sum.inl j)),
           WithLp.toLp 2 fun idx : PortfolioPosIdx n q ↦ match idx with
            | Sum.inl (j, b) => if b then -wz.ofLp (Sum.inl j) else wz.ofLp (Sum.inl j)
            | Sum.inr (Sum.inl (j, b)) =>
                if b then wz.ofLp (Sum.inl j) - wz.ofLp (Sum.inr j)
                else -wz.ofLp (Sum.inl j) - wz.ofLp (Sum.inr j)
            | Sum.inr (Sum.inr (Sum.inl _)) => ∑ j : Fin n, wz.ofLp (Sum.inr j)
            | Sum.inr (Sum.inr (Sum.inr (Sum.inl s))) =>
                ∑ j : Fin n, S s j * wz.ofLp (Sum.inl j)
            | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) =>
                -∑ j : Fin n, ω.2.1 j * wz.ofLp (Sum.inl j))
      map_add' := fun x y ↦ by
        refine withLp_prod_ext (WithLp.ofLp_injective 2 (funext fun _ ↦ ?_))
          (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_))
        · simp [Finset.sum_add_distrib]
        · rcases idx with ⟨j, b⟩ | ⟨j, b⟩ | _ | s | _
          · cases b <;> simp; ring
          · cases b <;> simp <;> ring
          · simp [Finset.sum_add_distrib]
          · simp [mul_add, Finset.sum_add_distrib]
          · simp [mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun r x ↦ by
        refine withLp_prod_ext (WithLp.ofLp_injective 2 (funext fun _ ↦ ?_))
          (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_))
        · simp [Finset.mul_sum]
        · rcases idx with ⟨j, b⟩ | ⟨j, b⟩ | _ | s | _
          · cases b <;> simp
          · cases b <;> simp <;> ring
          · simp [Finset.mul_sum]
          · simp [mul_left_comm, ← Finset.mul_sum]
          · simp [mul_left_comm, ← Finset.mul_sum] }
  linear :=
    { toFun := fun ω ↦ LinearMap.toContinuousLinearMap
        { toFun := fun wz ↦
            WithLp.toLp 2
              (0,
               WithLp.toLp 2 fun idx : PortfolioPosIdx n q ↦ match idx with
                | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) =>
                    -∑ j : Fin n, ω.2.1 j * wz.ofLp (Sum.inl j)
                | _ => 0)
          map_add' := fun x y ↦ by
            refine withLp_prod_ext (by simp) (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_))
            rcases idx with ⟨j, b⟩ | ⟨j, b⟩ | _ | s | _ <;>
              simp [mul_add, Finset.sum_add_distrib]
            ring
          map_smul' := fun r x ↦ by
            refine withLp_prod_ext (by simp) (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_))
            rcases idx with ⟨j, b⟩ | ⟨j, b⟩ | _ | s | _ <;>
              simp [mul_left_comm, ← Finset.mul_sum] }
      map_add' := fun ω₁ ω₂ ↦ by
        ext wz
        refine withLp_prod_ext (by simp) (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_))
        rcases idx with ⟨j, b⟩ | ⟨j, b⟩ | _ | s | _ <;>
          simp [add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun r ω ↦ by
        ext wz
        refine withLp_prod_ext (by simp) (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_))
        rcases idx with ⟨j, b⟩ | ⟨j, b⟩ | _ | s | _ <;>
          simp [mul_assoc, ← Finset.mul_sum] }
  map_vadd' p v := by
    ext wz
    refine withLp_prod_ext (by simp) (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_))
    rcases idx with ⟨j, b⟩ | ⟨j, b⟩ | _ | s | _ <;>
      simp [add_mul, Finset.sum_add_distrib]
    ring

/-- Right-hand side vector `b(wPrev, rTar)` of the canonicalized portfolio QP. -/
noncomputable def portfolioCanonicalB (n q : ℕ) (wMax : EuclideanSpace ℝ (Fin n)) :
    (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) →ᵃ[ℝ]
      PortfolioConeSlackSpace n q where
  toFun ω :=
    WithLp.toLp 2
      (WithLp.toLp 2 (fun _ : PortfolioZeroIdx ↦ (1 : ℝ)),
       WithLp.toLp 2 fun idx : PortfolioPosIdx n q ↦ match idx with
        | Sum.inl (j, b) => if b then 0 else wMax j
        | Sum.inr (Sum.inl (j, b)) => if b then ω.2.2.1 j else -ω.2.2.1 j
        | Sum.inr (Sum.inr (Sum.inl _)) => (3 / 4 : ℝ)
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => (13 / 20 : ℝ)
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => -ω.2.2.2)
  linear :=
    { toFun := fun ω ↦
        WithLp.toLp 2
          (0,
           WithLp.toLp 2 fun idx : PortfolioPosIdx n q ↦ match idx with
            | Sum.inr (Sum.inl (j, b)) => if b then ω.2.2.1 j else -ω.2.2.1 j
            | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => -ω.2.2.2
            | _ => 0)
      map_add' := fun ω₁ ω₂ ↦ by
        refine withLp_prod_ext (by simp) (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_))
        rcases idx with ⟨j, b⟩ | ⟨j, b⟩ | _ | s | _
        · cases b <;> simp
        · cases b <;> simp; ring
        · simp
        · simp
        · simp; ring
      map_smul' := fun r ω ↦ by
        refine withLp_prod_ext (by simp) (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_))
        rcases idx with ⟨j, b⟩ | ⟨j, b⟩ | _ | s | _
        · cases b <;> simp
        · cases b <;> simp
        · simp
        · simp
        · simp }
  map_vadd' p v := by
    refine withLp_prod_ext (by simp) (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_))
    rcases idx with ⟨j, b⟩ | ⟨j, b⟩ | _ | s | _
    · cases b <;> simp
    · cases b <;> simp; ring
    · simp
    · simp
    · simp; ring

/-- Linear extraction map `(w, z) ↦ w` of the canonicalized portfolio QP. -/
def portfolioExtract (n : ℕ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toAffineMap
    { toFun := fun wz ↦ WithLp.toLp 2 (fun j : Fin n ↦ wz.ofLp (Sum.inl j))
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }

/-- Exact affine canonicalizer for Benchmark 12 (Portfolio Optimization, `article.tex` §5.4) via
turnover epigraph variables `z ∈ ℝⁿ` (`|w_j - wPrev_j| ≤ z_j`): `P(γ)` is linear in `γ`,
`q(μ)` is affine in `μ`, `A(μ)` is affine in `μ`, and `b(wPrev, rTar)` is affine in
`(wPrev, rTar)`. -/
noncomputable def portfolioCanonicalizer {n p q : ℕ} (F : Matrix (Fin n) (Fin p) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin q) (Fin n) ℝ)
    (wMax : EuclideanSpace ℝ (Fin n)) :
    AffineCanonicalizer
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      (EuclideanSpace ℝ (Fin n)) (Fin n ⊕ Fin n) (PortfolioConeSlackSpace n q) where
  paramMap := QuadraticConeProgram.mkAffineMap
    (portfolioCanonicalP n p F D)
    (portfolioCanonicalQ n)
    (portfolioCanonicalA n q S)
    (portfolioCanonicalB n q wMax)
  extract := portfolioExtract n
  lift ω w := WithLp.toLp 2 (Sum.elim w.ofLp (fun j ↦ |w j - ω.2.2.1 j|))

/-- Positive semidefiniteness of the canonical quadratic matrix `P(γ)` in
`Optimization.portfolioCanonicalizer` when `D` is positive semidefinite and `0 ≤ γ`. -/
theorem posSemidef_portfolioCanonicalizer_P {n p q : ℕ} (F : Matrix (Fin n) (Fin p) ℝ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosSemidef) (S : Matrix (Fin q) (Fin n) ℝ)
    (wMax : EuclideanSpace ℝ (Fin n))
    {ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ} (hγ : 0 ≤ ω.1) :
    ((portfolioCanonicalizer F D S wMax).paramMap ω).P.PosSemidef := by
  have hblk : ((2 * ω.1) • portfolioRiskMatrix F D).PosSemidef :=
    (posSemidef_portfolioRiskMatrix F hD).smul (by linarith)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · dsimp [portfolioCanonicalizer, portfolioCanonicalP]
    rw [Matrix.isHermitian_iff_isSymm, Matrix.isSymm_fromBlocks_iff]
    exact ⟨isSymm_of_posSemidef hblk, rfl, rfl, Matrix.isSymm_zero⟩
  · dsimp [portfolioCanonicalizer, portfolioCanonicalP]
    rw [Matrix.fromBlocks_mulVec]
    simp only [star_trivial, Matrix.zero_mulVec, add_zero, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact hblk.dotProduct_mulVec_nonneg (x ∘ Sum.inl)

private lemma evalObj_portfolioCanonicalizer {n p q : ℕ} (F : Matrix (Fin n) (Fin p) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin q) (Fin n) ℝ)
    (wMax : EuclideanSpace ℝ (Fin n))
    (ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
    (wz : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ((portfolioCanonicalizer F D S wMax).paramMap ω).evalObj wz =
      ω.1 * dotProduct (fun j ↦ wz.ofLp (Sum.inl j))
        (portfolioRiskMatrix F D *ᵥ fun j ↦ wz.ofLp (Sum.inl j)) -
      dotProduct ω.2.1.ofLp (fun j ↦ wz.ofLp (Sum.inl j)) +
      (1 / 50 : ℝ) * ∑ j : Fin n, wz.ofLp (Sum.inr j) := by
  rw [QuadraticConeProgram.evalObj_eq_dotProduct]
  dsimp [portfolioCanonicalizer, portfolioCanonicalP, portfolioCanonicalQ]
  rw [Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero]
  have h1 : dotProduct wz.ofLp
      (Sum.elim (((2 * ω.1) • portfolioRiskMatrix F D) *ᵥ (wz.ofLp ∘ Sum.inl)) 0) =
      (2 * ω.1) * dotProduct (fun j ↦ wz.ofLp (Sum.inl j))
        (portfolioRiskMatrix F D *ᵥ fun j ↦ wz.ofLp (Sum.inl j)) := by
    rw [dotProduct, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change wz.ofLp (Sum.inl j) * ((2 * ω.1) *
        (portfolioRiskMatrix F D *ᵥ (wz.ofLp ∘ Sum.inl)) j) =
      (2 * ω.1) * (wz.ofLp (Sum.inl j) *
        (portfolioRiskMatrix F D *ᵥ (wz.ofLp ∘ Sum.inl)) j)
    ring
  have h2 : dotProduct (Sum.elim (-ω.2.1.ofLp) fun _ ↦ (1 / 50 : ℝ)) wz.ofLp =
      -dotProduct ω.2.1.ofLp (fun j ↦ wz.ofLp (Sum.inl j)) +
        (1 / 50 : ℝ) * ∑ j : Fin n, wz.ofLp (Sum.inr j) := by
    rw [dotProduct, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
    rfl
  rw [h1, h2]
  ring

/-- `Optimization.portfolioCanonicalizer` is exact at every parameter `(γ, μ, wPrev, rTar)`
unconditionally for all `γ : ℝ` (including `γ < 0`), because the turnover slack
`z_j ≥ |w_j - wPrev_j|` enters the objective with `+1/50 > 0` and enters the turnover
constraint `∑ z_j ≤ 0.75` with positive sign. -/
theorem isExactAt_portfolioCanonicalizer {n p q : ℕ} (F : Matrix (Fin n) (Fin p) ℝ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosSemidef) (S : Matrix (Fin q) (Fin n) ℝ)
    (wMax : EuclideanSpace ℝ (Fin n))
    (ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    (portfolioCanonicalizer F D S wMax).IsExactAt (portfolioCone n q)
      (portfolioFeasibleSet S wMax ω) (portfolioObj F D ω) ω := by
  rw [AffineCanonicalizer.isExactAt_iff, ConeQPReduction.isExact_iff]
  refine ⟨fun wz hwz ↦ ?_, fun w hw ↦ ?_⟩
  · rw [AffineCanonicalizer.toReduction_program, QuadraticConeProgram.mem_feasibleSet_iff,
      portfolioCone, ProperCone.mem_prodLp_iff, ClosedSubmodule.mem_bot,
      ProperCone.mem_nonnegOrthant_iff] at hwz
    obtain ⟨heq0, hineq⟩ := hwz
    have hsum1 : ∑ j : Fin n, wz.ofLp (Sum.inl j) = 1 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ PortfolioZeroIdx ↦ v.ofLp 0) heq0
      simp only [WithLp.sub_fst, WithLp.ofLp_sub, Pi.sub_apply, PiLp.zero_apply] at h0
      dsimp [portfolioCanonicalizer, portfolioCanonicalB, portfolioCanonicalA] at h0
      linarith
    have hbox : ∀ j : Fin n, 0 ≤ wz.ofLp (Sum.inl j) ∧ wz.ofLp (Sum.inl j) ≤ wMax j := by
      intro j
      have hp := hineq (Sum.inl (j, true))
      have hm := hineq (Sum.inl (j, false))
      simp only [WithLp.sub_snd, WithLp.ofLp_sub, Pi.sub_apply] at hp hm
      dsimp [portfolioCanonicalizer, portfolioCanonicalB, portfolioCanonicalA] at hp hm
      exact ⟨by linarith, by linarith⟩
    have hz_ge : ∀ j : Fin n, |wz.ofLp (Sum.inl j) - ω.2.2.1 j| ≤ wz.ofLp (Sum.inr j) := by
      intro j
      have hp := hineq (Sum.inr (Sum.inl (j, true)))
      have hm := hineq (Sum.inr (Sum.inl (j, false)))
      simp only [WithLp.sub_snd, WithLp.ofLp_sub, Pi.sub_apply] at hp hm
      dsimp [portfolioCanonicalizer, portfolioCanonicalB, portfolioCanonicalA] at hp hm
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hturn : ∑ j : Fin n, |wz.ofLp (Sum.inl j) - ω.2.2.1 j| ≤ 3 / 4 := by
      have hz_cap := hineq (Sum.inr (Sum.inr (Sum.inl 0)))
      simp only [WithLp.sub_snd, WithLp.ofLp_sub, Pi.sub_apply] at hz_cap
      dsimp [portfolioCanonicalizer, portfolioCanonicalB, portfolioCanonicalA] at hz_cap
      exact (Finset.sum_le_sum fun j _ ↦ hz_ge j).trans (by linarith)
    have hsec : ∀ s : Fin q, (S *ᵥ (portfolioExtract n wz).ofLp) s ≤ 13 / 20 := by
      intro s
      have hs := hineq (Sum.inr (Sum.inr (Sum.inr (Sum.inl s))))
      simp only [WithLp.sub_snd, WithLp.ofLp_sub, Pi.sub_apply] at hs
      dsimp [portfolioCanonicalizer, portfolioCanonicalB, portfolioCanonicalA] at hs
      change (∑ j : Fin n, S s j * wz.ofLp (Sum.inl j)) ≤ 13 / 20
      linarith
    have hret : ω.2.2.2 ≤ inner ℝ ω.2.1 (portfolioExtract n wz) := by
      have hr := hineq (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0))))
      simp only [WithLp.sub_snd, WithLp.ofLp_sub, Pi.sub_apply] at hr
      dsimp [portfolioCanonicalizer, portfolioCanonicalB, portfolioCanonicalA] at hr
      rw [inner_euclidean_eq_dotProduct]
      change ω.2.2.2 ≤ ∑ j : Fin n, ω.2.1.ofLp j * wz.ofLp (Sum.inl j)
      linarith
    refine ⟨?_, ?_⟩
    · rw [AffineCanonicalizer.toReduction_extract, mem_portfolioFeasibleSet_iff]
      dsimp [portfolioCanonicalizer, portfolioExtract]
      exact ⟨hbox, hsum1, hturn, hsec, hret⟩
    · rw [AffineCanonicalizer.toReduction_extract, AffineCanonicalizer.toReduction_program,
        portfolioObj_eq_dotProduct F hD, evalObj_portfolioCanonicalizer F D]
      have hsum_le : ∑ j : Fin n, |wz.ofLp (Sum.inl j) - ω.2.2.1 j| ≤
          ∑ j : Fin n, wz.ofLp (Sum.inr j) :=
        Finset.sum_le_sum fun j _ ↦ hz_ge j
      dsimp [portfolioCanonicalizer, portfolioExtract]
      linarith
  · rw [mem_portfolioFeasibleSet_iff] at hw
    obtain ⟨hbox, hsum1, hturn, hsec, hret⟩ := hw
    refine ⟨?_, ?_, ?_⟩
    · rw [AffineCanonicalizer.toReduction_program, AffineCanonicalizer.toReduction_lift,
        QuadraticConeProgram.mem_feasibleSet_iff, portfolioCone, ProperCone.mem_prodLp_iff,
        ClosedSubmodule.mem_bot, ProperCone.mem_nonnegOrthant_iff]
      refine ⟨?_, fun idx ↦ ?_⟩
      · ext i
        dsimp [portfolioCanonicalizer, portfolioCanonicalB, portfolioCanonicalA]
        simp [hsum1]
      · simp only [WithLp.sub_snd, WithLp.ofLp_sub, Pi.sub_apply]
        dsimp [portfolioCanonicalizer, portfolioCanonicalB, portfolioCanonicalA]
        rcases idx with ⟨j, b⟩ | ⟨j, b⟩ | _ | s | _
        · cases b <;> dsimp <;> linarith [(hbox j).1, (hbox j).2]
        · have habs := abs_le.mp (le_refl |w j - ω.2.2.1 j|)
          cases b <;> dsimp <;> linarith [habs.1, habs.2]
        · linarith
        · have hs := hsec s
          simp only [Matrix.mulVec, dotProduct] at hs
          linarith
        · rw [inner_euclidean_eq_dotProduct] at hret
          simp only [dotProduct] at hret
          linarith
    · rfl
    · rw [AffineCanonicalizer.toReduction_program, AffineCanonicalizer.toReduction_lift,
        evalObj_portfolioCanonicalizer F D, portfolioObj_eq_dotProduct F hD]
      rfl

/-- Family-wide exactness of `Optimization.portfolioCanonicalizer` across the entire parameter
space `(γ, μ, wPrev, rTar)`. -/
theorem isExactFamily_portfolioCanonicalizer {n p q : ℕ} (F : Matrix (Fin n) (Fin p) ℝ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosSemidef) (S : Matrix (Fin q) (Fin n) ℝ)
    (wMax : EuclideanSpace ℝ (Fin n)) :
    (portfolioCanonicalizer F D S wMax).IsExactFamily (portfolioCone n q)
      (portfolioFeasibleSet S wMax) (portfolioObj F D) :=
  fun ω ↦ isExactAt_portfolioCanonicalizer F hD S wMax ω

/-- Concrete 3-asset 2-factor 2-sector portfolio optimization witness (`n = 3, p = 2, q = 2`):
`F = [[1, 0], [0, 1], [0, 0]]`, `D = I₃`, `S = [[1, 1, 0], [0, 0, 1]]`, `wMax ≡ 1`, `γ = 1`,
`μ = [1, 1, 1]`, `wPrev = [1/4, 1/4, 1/2]`, `rTar = 1`, where `wStar = [1/4, 1/4, 1/2]` satisfies
sector exposures `(0.5, 0.5) ≤ 0.65`, zero turnover, and strict global optimality in both
`portfolioFeasibleSet` and the canonicalized Clarabel cone QP. -/
theorem portfolioWitness_feasible_and_optimal :
    let F : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i k ↦
      if i.val = k.val then 1 else 0
    let D : Matrix (Fin 3) (Fin 3) ℝ := 1
    let S : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun s j ↦
      match s.val, j.val with
      | 0, 0 => 1 | 0, 1 => 1 | 1, 2 => 1
      | _, _ => 0
    let wMax : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    let μ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    let wPrev : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 1 / 4, 1 / 2]
    let ω : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ := (1, μ, wPrev, 1)
    let wStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 1 / 4, 1 / 2]
    wStar ∈ portfolioFeasibleSet S wMax ω ∧
      IsMinOn (portfolioObj F D ω) (portfolioFeasibleSet S wMax ω) wStar ∧
      ((portfolioCanonicalizer F D S wMax).paramMap ω).IsOptimal (portfolioCone 3 2)
        ((portfolioCanonicalizer F D S wMax).lift ω wStar) := by
  intro F D S wMax μ wPrev ω wStar
  have hD : D.PosSemidef := Matrix.PosSemidef.one
  have hfeas : wStar ∈ portfolioFeasibleSet S wMax ω := by
    rw [mem_portfolioFeasibleSet_iff]
    refine ⟨fun j ↦ ?_, ?_, ?_, fun s ↦ ?_, ?_⟩
    · fin_cases j <;> simp [wStar, wMax] <;> norm_num
    · simp [wStar, Fin.sum_univ_three]; norm_num
    · simp [ω, wStar, wPrev]; norm_num
    · fin_cases s <;> simp [S, wStar, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    · rw [inner_euclidean_eq_dotProduct]
      simp [ω, μ, wStar, dotProduct, Fin.sum_univ_three]; norm_num
  have hmin : IsMinOn (portfolioObj F D ω) (portfolioFeasibleSet S wMax ω) wStar := by
    intro w hw
    rw [mem_portfolioFeasibleSet_iff] at hw
    have hsum1 := hw.2.1
    simp only [Fin.sum_univ_three] at hsum1
    change portfolioObj F D ω wStar ≤ portfolioObj F D ω w
    rw [portfolioObj_eq_dotProduct F hD, portfolioObj_eq_dotProduct F hD]
    have hstar_val : ω.1 * dotProduct wStar.ofLp (portfolioRiskMatrix F D *ᵥ wStar.ofLp) -
        dotProduct ω.2.1.ofLp wStar.ofLp +
        (1 / 50 : ℝ) * ∑ j : Fin 3, |wStar j - ω.2.2.1 j| = (-1 / 2 : ℝ) := by
      simp [ω, F, D, μ, wPrev, wStar, portfolioRiskMatrix, dotProduct, Matrix.mulVec,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
      norm_num
    have hrisk_eq : dotProduct w.ofLp (portfolioRiskMatrix F D *ᵥ w.ofLp) =
        2 * w 0 ^ 2 + 2 * w 1 ^ 2 + w 2 ^ 2 := by
      simp [portfolioRiskMatrix, F, D, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_three]
      ring
    have hret_eq : dotProduct ω.2.1.ofLp w.ofLp = w 0 + w 1 + w 2 := by
      simp [ω, μ, dotProduct, Fin.sum_univ_three]
    have hl1_nn : 0 ≤ (1 / 50 : ℝ) * ∑ j : Fin 3, |w j - ω.2.2.1 j| :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
    rw [hstar_val, hrisk_eq, hret_eq]
    dsimp only [ω]
    nlinarith [sq_nonneg (w 0 - 1 / 4), sq_nonneg (w 1 - 1 / 4), sq_nonneg (w 2 - 1 / 2),
      hsum1, hl1_nn]
  exact ⟨hfeas, hmin,
    (isExactFamily_portfolioCanonicalizer F hD S wMax).isOptimal_lift_of_isMinOn hfeas hmin⟩

end PortfolioOptimization

end Optimization

end Papers.arxiv_2609_13875
