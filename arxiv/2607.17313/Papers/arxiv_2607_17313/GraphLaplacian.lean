module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Aleotti, Davide Bianchi, Florian
   Bossmann, Marco Donatelli, Pietro Maurino, "Iterated graph Laplacian for image restoration
   problems", arXiv:2607.17313, https://arxiv.org/abs/2607.17313. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17313.DiscreteNorms
public import PaperLib.Combinatorics.WeightedGraph.FormalOperator
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Gaussian Graph Laplacian and Regularizer (`arXiv:2607.17313v1`, Section 2)

General graph Laplacians bridged to `WeightedGraph.formalLaplacian`, discrete Green identities,
contrast-capped Gaussian edge weights, the induced graph Laplacian $\Delta_z$, the regularizer
$\mathcal{R}_z^q$, continuity, convexity, and segment strict convexity.

## Main declarations

- **General graph Laplacian**: `Papers.arxiv_2607_17313.graphLaplacian`,
  `Papers.arxiv_2607_17313.graphLaplacian_eq_formalLaplacian`,
  `Papers.arxiv_2607_17313.sum_mul_graphLaplacian_eq_half_sum`,
  `Papers.arxiv_2607_17313.normInner_graphLaplacian_self`.
- **Gaussian weights & regularizer**: `Papers.arxiv_2607_17313.contrastCap`,
  `Papers.arxiv_2607_17313.gaussianWeight`,
  `Papers.arxiv_2607_17313.isGraphWeight_gaussianWeight`,
  `Papers.arxiv_2607_17313.exp_neg_sq_div_le_gaussianWeight`,
  `Papers.arxiv_2607_17313.gaussianLaplacian`, `Papers.arxiv_2607_17313.graphReg`,
  `Papers.arxiv_2607_17313.continuous_graphReg`, `Papers.arxiv_2607_17313.convexOn_graphReg`,
  `Papers.arxiv_2607_17313.strictConvexOn_graphReg_segment`.

## Source correspondence

Corresponds to `iterated_graph_Laplacian.tex` Section 2: Definition 2.1, contrast cap
`\label{eq:contrast-cap}`, Gaussian
weights `\label{eq:gaussian-weights}`, induced graph Laplacian $\Delta_z$, and regularizer
`\label{def:graph-regularizer}`.

## Formalization Notes

None. `exp_neg_sq_div_le_gaussianWeight` holds for all $B_{\mathrm{c}}, \sigma \in \mathbb{R}$,
and `strictConvexOn_graphReg_segment` needs only $\Delta_z(u_1 - u_2) \ne 0$ (which entails
$u_1 \ne u_2$).
-/

@[expose] public section

namespace Papers.arxiv_2607_17313

/-! ### 1. General Graph Laplacian, Gaussian Weights, and Graph Regularizer -/

section GraphOperators

variable {P : Type*}

/-- Weighted graph Laplacian $(\Delta_\omega u)(i) = \sum_{j \in P} \omega(i, j)(u(i) - u(j))$. -/
def graphLaplacian [Fintype P] (ω : P → P → ℝ) : (P → ℝ) →ₗ[ℝ] (P → ℝ) where
  toFun u i := ∑ j : P, ω i j * (u i - u j)
  map_add' u v := by
    ext i; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' c u := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Definitional expansion of `graphLaplacian`. -/
lemma graphLaplacian_def [Fintype P] (ω : P → P → ℝ) (u : P → ℝ) :
    graphLaplacian ω u = fun i ↦ ∑ j : P, ω i j * (u i - u j) := rfl

@[simp, grind =]
lemma graphLaplacian_apply [Fintype P] (ω : P → P → ℝ) (u : P → ℝ) (i : P) :
    graphLaplacian ω u i = ∑ j : P, ω i j * (u i - u j) := rfl

/-- Bridge connecting `graphLaplacian` to `WeightedGraph.formalLaplacian`. -/
theorem graphLaplacian_eq_formalLaplacian [Fintype P] (ω : P → P → ℝ) (u : P → ℝ) (i : P) :
    graphLaplacian ω u i = WeightedGraph.formalLaplacian ω u i := by
  rw [graphLaplacian_apply, WeightedGraph.formalLaplacian_def, tsum_fintype]

/-- Discrete Green identity for symmetric $\omega$. -/
theorem sum_mul_graphLaplacian_eq_half_sum [Fintype P] {ω : P → P → ℝ}
    (hω : ∀ i j : P, ω i j = ω j i) (u v : P → ℝ) :
    ∑ i : P, u i * graphLaplacian ω v i =
      (1 / 2) * ∑ i : P, ∑ j : P, ω i j * (u i - u j) * (v i - v j) := by
  have hsplit : ∑ i : P, ∑ j : P, ω i j * (u i - u j) * (v i - v j) =
      (∑ i : P, ∑ j : P, ω i j * u i * (v i - v j)) -
        ∑ i : P, ∑ j : P, ω i j * u j * (v i - v j) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hswap : ∑ i : P, ∑ j : P, ω i j * u j * (v i - v j) =
      -(∑ i : P, ∑ j : P, ω i j * u i * (v i - v j)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hω j i]; ring
  have hdouble : ∑ i : P, ∑ j : P, ω i j * (u i - u j) * (v i - v j) =
      2 * ∑ i : P, u i * graphLaplacian ω v i := by
    rw [hsplit, hswap, sub_neg_eq_add, ← two_mul]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [graphLaplacian_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Normalized Dirichlet form identity for symmetric $\omega$. -/
theorem normInner_graphLaplacian_self [Fintype P] {ω : P → P → ℝ}
    (hω : ∀ i j : P, ω i j = ω j i) (u : P → ℝ) :
    normInner (graphLaplacian ω u) u =
      (∑ i : P, ∑ j : P, ω i j * (u i - u j) ^ 2) / (2 * Fintype.card P) := by
  rw [normInner_comm, normInner_apply, sum_mul_graphLaplacian_eq_half_sum hω u u]
  have heq : ∑ i : P, ∑ j : P, ω i j * (u i - u j) * (u i - u j) =
      ∑ i : P, ∑ j : P, ω i j * (u i - u j) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]; ring

/-- Contrast-capped difference $d_{B_{\mathrm{c}}}(a, b) = \min\{|a - b|, B_{\mathrm{c}}\}$. -/
def contrastCap (Bc a b : ℝ) : ℝ := min |a - b| Bc

/-- Definitional expansion of `contrastCap`. -/
lemma contrastCap_def (Bc a b : ℝ) : contrastCap Bc a b = min |a - b| Bc := rfl

@[simp, grind =]
lemma contrastCap_apply (Bc a b : ℝ) : contrastCap Bc a b = min |a - b| Bc := rfl

/-- Nonnegativity of `contrastCap` when $0 \le B_{\mathrm{c}}$. -/
lemma contrastCap_nonneg {Bc : ℝ} (hBc : 0 ≤ Bc) (a b : ℝ) : 0 ≤ contrastCap Bc a b :=
  le_min (abs_nonneg _) hBc

/-- Upper bound `contrastCap Bc a b ≤ |a - b|`. -/
lemma contrastCap_le_abs (Bc a b : ℝ) : contrastCap Bc a b ≤ |a - b| := min_le_left _ _

/-- Upper bound `contrastCap Bc a b ≤ Bc`. -/
lemma contrastCap_le_Bc (Bc a b : ℝ) : contrastCap Bc a b ≤ Bc := min_le_right _ _

/-- On values in $[0, B_{\mathrm{c}}]$, the contrast cap equals $|a - b|$. -/
lemma contrastCap_eq_abs_of_mem_Icc {Bc a b : ℝ}
    (ha : a ∈ Set.Icc 0 Bc) (hb : b ∈ Set.Icc 0 Bc) : contrastCap Bc a b = |a - b| := by
  rw [contrastCap_apply, min_eq_left]
  exact abs_sub_le_iff.mpr ⟨by linarith [ha.1, ha.2, hb.1, hb.2],
    by linarith [ha.1, ha.2, hb.1, hb.2]⟩

/-- Local contrast-capped Gaussian edge weight $\omega_z(i, j)$ induced by reference image $z$. -/
noncomputable def gaussianWeight (G : SimpleGraph P) (Bc σ : ℝ) (z : P → ℝ) (i j : P) : ℝ := by
  classical
  exact if G.Adj i j then Real.exp (-(contrastCap Bc (z i) (z j)) ^ 2 / σ ^ 2) else 0

/-- Definitional expansion of `gaussianWeight`. -/
lemma gaussianWeight_def (G : SimpleGraph P) (Bc σ : ℝ) (z : P → ℝ) (i j : P) :
    gaussianWeight G Bc σ z i j =
      by classical exact if G.Adj i j then Real.exp (-(contrastCap Bc (z i) (z j)) ^ 2 / σ ^ 2)
        else 0 := rfl

@[simp, grind =]
lemma gaussianWeight_of_adj {G : SimpleGraph P} (Bc σ : ℝ) (z : P → ℝ) {i j : P}
    (h : G.Adj i j) :
    gaussianWeight G Bc σ z i j = Real.exp (-(contrastCap Bc (z i) (z j)) ^ 2 / σ ^ 2) := by
  classical
  rw [gaussianWeight_def]; simp [h]

@[simp, grind =]
lemma gaussianWeight_of_not_adj {G : SimpleGraph P} (Bc σ : ℝ) (z : P → ℝ) {i j : P}
    (h : ¬ G.Adj i j) : gaussianWeight G Bc σ z i j = 0 := by
  classical
  rw [gaussianWeight_def]; simp [h]

/-- Nonnegativity of `gaussianWeight`. -/
lemma gaussianWeight_nonneg (G : SimpleGraph P) (Bc σ : ℝ) (z : P → ℝ) (i j : P) :
    0 ≤ gaussianWeight G Bc σ z i j := by
  by_cases h : G.Adj i j
  · rw [gaussianWeight_of_adj Bc σ z h]; exact (Real.exp_pos _).le
  · rw [gaussianWeight_of_not_adj Bc σ z h]

/-- Unit upper bound $\omega_z(i, j) \le 1$ on `gaussianWeight`. -/
lemma gaussianWeight_le_one (G : SimpleGraph P) (Bc σ : ℝ) (z : P → ℝ) (i j : P) :
    gaussianWeight G Bc σ z i j ≤ 1 := by
  by_cases h : G.Adj i j
  · rw [gaussianWeight_of_adj Bc σ z h, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)
  · rw [gaussianWeight_of_not_adj Bc σ z h]; norm_num

/-- Symmetry of `gaussianWeight`. -/
lemma gaussianWeight_symm (G : SimpleGraph P) (Bc σ : ℝ) (z : P → ℝ) (i j : P) :
    gaussianWeight G Bc σ z i j = gaussianWeight G Bc σ z j i := by
  by_cases h : G.Adj i j
  · rw [gaussianWeight_of_adj Bc σ z h, gaussianWeight_of_adj Bc σ z h.symm]
    simp only [contrastCap_apply, abs_sub_comm]
  · rw [gaussianWeight_of_not_adj Bc σ z h,
      gaussianWeight_of_not_adj Bc σ z (mt (fun hji ↦ hji.symm) h)]

/-- Diagonal vanishing of `gaussianWeight`. -/
lemma gaussianWeight_diag (G : SimpleGraph P) (Bc σ : ℝ) (z : P → ℝ) (i : P) :
    gaussianWeight G Bc σ z i i = 0 :=
  gaussianWeight_of_not_adj Bc σ z (G.loopless.irrefl i)

/-- Every locally finite graph with Gaussian weights satisfies `WeightedGraph.IsGraphWeight`. -/
theorem isGraphWeight_gaussianWeight (G : SimpleGraph P) [G.LocallyFinite] (Bc σ : ℝ)
    (z : P → ℝ) : WeightedGraph.IsGraphWeight (gaussianWeight G Bc σ z) := by
  refine ⟨gaussianWeight_nonneg G Bc σ z, gaussianWeight_symm G Bc σ z,
    gaussianWeight_diag G Bc σ z, fun i ↦ ?_⟩
  refine summable_of_ne_finset_zero (s := G.neighborFinset i) fun j hj ↦ ?_
  exact gaussianWeight_of_not_adj Bc σ z (fun h ↦ hj ((G.mem_neighborFinset i j).mpr h))

/-- Uniform lower bound $\exp(-B_{\mathrm{c}}^2 / \sigma^2) \le \omega_z(i, j)$ along edges. -/
theorem exp_neg_sq_div_le_gaussianWeight {G : SimpleGraph P} (Bc σ : ℝ) (z : P → ℝ) {i j : P}
    (hadj : G.Adj i j) :
    Real.exp (-(Bc ^ 2 / σ ^ 2)) ≤ gaussianWeight G Bc σ z i j := by
  rw [gaussianWeight_of_adj Bc σ z hadj, Real.exp_le_exp, ← neg_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg σ)
  rw [neg_le_neg_iff]
  rcases le_total Bc 0 with hBc | hBc
  · rw [contrastCap_apply, min_eq_right (hBc.trans (abs_nonneg _))]
  · exact pow_le_pow_left₀ (contrastCap_nonneg hBc (z i) (z j))
      (contrastCap_le_Bc Bc (z i) (z j)) 2

/-- Induced Gaussian graph Laplacian $\Delta_z = \Delta_{\omega_z}$ on $P \to \mathbb{R}$. -/
noncomputable def gaussianLaplacian [Fintype P] (G : SimpleGraph P) (Bc σ : ℝ) (z : P → ℝ) :
    (P → ℝ) →ₗ[ℝ] (P → ℝ) :=
  graphLaplacian (gaussianWeight G Bc σ z)

/-- Definitional expansion of `gaussianLaplacian`. -/
lemma gaussianLaplacian_def [Fintype P] (G : SimpleGraph P) (Bc σ : ℝ) (z : P → ℝ) :
    gaussianLaplacian G Bc σ z = graphLaplacian (gaussianWeight G Bc σ z) := rfl

@[simp, grind =]
lemma gaussianLaplacian_apply [Fintype P] (G : SimpleGraph P) (Bc σ : ℝ) (z u : P → ℝ) (i : P) :
    gaussianLaplacian G Bc σ z u i = ∑ j : P, gaussianWeight G Bc σ z i j * (u i - u j) := rfl

/-- Graph Laplacian regularizer $\mathcal{R}_z^q(u) = \frac{1}{q} \|\Delta_z u\|_q^q$. -/
noncomputable def graphReg [Fintype P] (G : SimpleGraph P) (Bc σ q : ℝ) (z u : P → ℝ) : ℝ :=
  (1 / q) * (normQ q (gaussianLaplacian G Bc σ z u)) ^ q

/-- Definitional expansion of `graphReg`. -/
lemma graphReg_def [Fintype P] (G : SimpleGraph P) (Bc σ q : ℝ) (z u : P → ℝ) :
    graphReg G Bc σ q z u = (1 / q) * (normQ q (gaussianLaplacian G Bc σ z u)) ^ q := rfl

@[simp, grind =]
lemma graphReg_apply [Fintype P] (G : SimpleGraph P) (Bc σ q : ℝ) (z u : P → ℝ) :
    graphReg G Bc σ q z u = (1 / q) * (normQ q (gaussianLaplacian G Bc σ z u)) ^ q := rfl

/-- Nonnegativity of `graphReg` for $0 \le q$. -/
lemma graphReg_nonneg [Fintype P] (G : SimpleGraph P) (Bc σ : ℝ) {q : ℝ} (hq : 0 ≤ q)
    (z u : P → ℝ) : 0 ≤ graphReg G Bc σ q z u :=
  mul_nonneg (one_div_nonneg.mpr hq) (Real.rpow_nonneg (normQ_nonneg _ _) _)

@[simp 1100]
lemma graphReg_zero [Fintype P] (G : SimpleGraph P) (Bc σ : ℝ) {q : ℝ} (hq : 0 < q)
    (z : P → ℝ) : graphReg G Bc σ q z 0 = 0 := by
  rw [graphReg_apply, map_zero, normQ_zero hq, Real.zero_rpow hq.ne', mul_zero]

/-- Explicit sum representation of `graphReg` for $0 < q$. -/
lemma graphReg_eq [Fintype P] (G : SimpleGraph P) (Bc σ : ℝ) {q : ℝ} (hq : 0 < q)
    (z u : P → ℝ) :
    graphReg G Bc σ q z u =
      (∑ i : P, |gaussianLaplacian G Bc σ z u i| ^ q) / (q * Fintype.card P) := by
  rw [graphReg_apply, normQ_rpow_q hq]; ring

/-- Continuity of $u \mapsto \mathcal{R}_z^q(u)$ for $0 < q$. -/
lemma continuous_graphReg [Fintype P] (G : SimpleGraph P) (Bc σ : ℝ) {q : ℝ} (hq : 0 < q)
    (z : P → ℝ) : Continuous (graphReg G Bc σ q z) := by
  have hfn : graphReg G Bc σ q z = fun u ↦
      (1 / q) * (normQ q (gaussianLaplacian G Bc σ z u)) ^ q :=
    funext (graphReg_apply G Bc σ q z)
  rw [hfn]
  exact continuous_const.mul (((continuous_normQ hq).comp
    (gaussianLaplacian G Bc σ z).continuous_of_finiteDimensional).rpow_const
      fun _ ↦ Or.inr hq.le)

private lemma abs_rpow_convex_step {q : ℝ} (hq : 1 ≤ q) {a b r₁ r₂ : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    |a * r₁ + b * r₂| ^ q ≤ a * |r₁| ^ q + b * |r₂| ^ q := by
  have habs : |a * r₁ + b * r₂| ≤ a * |r₁| + b * |r₂| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hrpow1 := Real.rpow_le_rpow (abs_nonneg _) habs (zero_le_one.trans hq)
  have hrpow2 := (convexOn_rpow hq).2 (Set.mem_Ici.mpr (abs_nonneg r₁))
    (Set.mem_Ici.mpr (abs_nonneg r₂)) ha hb hab
  simpa only [smul_eq_mul] using hrpow1.trans hrpow2

private lemma abs_rpow_strictConvex_step {q : ℝ} (hq : 1 < q) {a b r₁ r₂ : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) (hne : r₁ ≠ r₂) :
    |a * r₁ + b * r₂| ^ q < a * |r₁| ^ q + b * |r₂| ^ q := by
  by_cases habs_eq : |r₁| = |r₂|
  · have hr₂ : r₂ = -r₁ := by
      rcases abs_eq_abs.mp habs_eq with h | h
      · exact absurd h hne
      · linarith
    have hr₁_ne : r₁ ≠ 0 := by intro h; subst h; simp at hr₂; exact hne hr₂.symm
    have hdiff : |a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have habs_lt : |a * r₁ + b * r₂| < |r₁| := by
      rw [hr₂, show a * r₁ + b * -r₁ = (a - b) * r₁ by ring, abs_mul]
      simpa only [one_mul] using mul_lt_mul_of_pos_right hdiff (abs_pos.mpr hr₁_ne)
    calc |a * r₁ + b * r₂| ^ q < |r₁| ^ q :=
          Real.rpow_lt_rpow (abs_nonneg _) habs_lt (zero_lt_one.trans hq)
      _ = a * |r₁| ^ q + b * |r₂| ^ q := by rw [← habs_eq, ← add_mul, hab, one_mul]
  · have habs : |a * r₁ + b * r₂| ≤ a * |r₁| + b * |r₂| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha.le, abs_of_nonneg hb.le])
    have hrpow1 := Real.rpow_le_rpow (abs_nonneg _) habs (zero_lt_one.trans hq).le
    have hrpow2 := (strictConvexOn_rpow hq).2 (Set.mem_Ici.mpr (abs_nonneg r₁))
      (Set.mem_Ici.mpr (abs_nonneg r₂)) habs_eq ha hb hab
    simpa only [smul_eq_mul] using hrpow1.trans_lt hrpow2

/-- Convexity of $u \mapsto \mathcal{R}_z^q(u)$ on $P \to \mathbb{R}$ for $1 \le q$. -/
theorem convexOn_graphReg [Fintype P] [Nonempty P] (G : SimpleGraph P) (Bc σ : ℝ) {q : ℝ}
    (hq : 1 ≤ q) (z : P → ℝ) : ConvexOn ℝ Set.univ (graphReg G Bc σ q z) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hden : 0 < q * Fintype.card P := mul_pos hq0 (Nat.cast_pos.mpr Fintype.card_pos)
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  simp only [graphReg_eq G Bc σ hq0]
  rw [smul_eq_mul, smul_eq_mul, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hden.le
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact abs_rpow_convex_step hq ha hb hab

/-- Strict convexity of $u \mapsto \mathcal{R}_z^q(u)$ along any segment where
$\Delta_z(u_1 - u_2) \ne 0$ for $1 < q$. -/
theorem strictConvexOn_graphReg_segment [Fintype P] [Nonempty P] (G : SimpleGraph P) (Bc σ : ℝ)
    {q : ℝ} (hq : 1 < q) (z : P → ℝ) {u₁ u₂ : P → ℝ}
    (hlap : gaussianLaplacian G Bc σ z (u₁ - u₂) ≠ 0) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    graphReg G Bc σ q z ((1 - t) • u₁ + t • u₂) <
      (1 - t) * graphReg G Bc σ q z u₁ + t * graphReg G Bc σ q z u₂ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hden : 0 < q * Fintype.card P := mul_pos hq0 (Nat.cast_pos.mpr Fintype.card_pos)
  have ht0' : 0 < 1 - t := sub_pos.mpr ht₁
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : P,
      gaussianLaplacian G Bc σ z u₁ i₀ ≠ gaussianLaplacian G Bc σ z u₂ i₀ := by
    by_contra hno; push Not at hno; apply hlap; rw [map_sub, sub_eq_zero]; exact funext hno
  simp only [graphReg_eq G Bc σ hq0]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_lt_div_of_pos_right ?_ hden
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact abs_rpow_convex_step hq.le ht0'.le ht₀.le (sub_add_cancel 1 t)
  · simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact abs_rpow_strictConvex_step hq ht0' ht₀ (sub_add_cancel 1 t) hi₀

end GraphOperators

end Papers.arxiv_2607_17313
