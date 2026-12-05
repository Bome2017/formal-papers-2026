module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Steier, "Adjacency Spectral Radius
   Under Laplacian Sparsification: Deterministic and Probabilistic Bounds",
   arXiv:2606.07459 (v1), https://arxiv.org/abs/2606.07459. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07459.GraphSpectra
public import Papers.arxiv_2606_07459.MatrixBernstein

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Distortion Bounds Under Eigenvector Delocalization and Resolvent Thresholds

First-order perturbation concentration,
resolvent remainder control, the delocalized distortion theorem, the $d$-regular specialization, and
deterministic graph-family resolvent evaluations of Joshua Steier, *Adjacency Spectral Radius
Under Laplacian
Sparsification: Deterministic and Probabilistic Bounds* (`arXiv:2606.07459v1`), formalized in
Lean under standard Lean axioms.

## Main declarations
- **First-order scalar concentration**: `ssFirstOrderTerm`, `sum_ssFirstOrderTerm_eq`,
  `iIndepFun_ssFirstOrderTerm`, `integral_ssFirstOrderTerm_eq_zero`, `abs_ssFirstOrderTerm_le`,
  `sum_edgeFinset_perronVec_sq_add_eq_eigenvectorDegreeAlpha`,
  `sum_integral_sq_ssFirstOrderTerm_le`, `integral_firstOrder_sq_eq_sum`,
  `delocSampleThreshold`, `two_le_delocSampleThreshold`, `delocSampleThreshold_one_eq_two`,
  `le_sqrt_div_log_of_delocSampleThreshold_le`,
  `ssSparsifier_firstOrder_probReal_ge_of_sqrt_div_log_of_budget_le`,
  `ssSparsifier_firstOrder_probReal_ge_of_budget_le`, `ssSparsifier_firstOrder_probReal_ge`,
  `exists_threshold_ssSparsifier_firstOrder_probReal_ge`.
- **Second-order resolvent remainder control**:
  `resolvent_adjSpectralRadius_remainder_le_of_opNorm_le`,
  `ssSparsifier_resolvent_remainder_probReal_ge_of_budget_le`,
  `ssSparsifier_resolvent_remainder_probReal_ge`.
- **Main delocalized distortion theorem and $d$-regular corollary**:
  `delocalized_adjSpectralRadius_distortion_probReal_ge_of_sqrt_div_log_of_budget_le`,
  `delocalized_adjSpectralRadius_distortion_probReal_ge_of_budget_le`,
  `delocalized_adjSpectralRadius_distortion_probReal_ge`,
  `delocalized_adjSpectralRadius_distortion_probReal_ge_four`,
  `maxDegreeNat_eq_of_isRegularOfDegree`, `adjSpectralGap_of_isRegularOfDegree`,
  `regular_adjSpectralRadius_distortion_probReal_ge_of_budget_le`,
  `regular_adjSpectralRadius_distortion_probReal_ge`.
- **Resolvent condition for deterministic graph families and benchmark**:
  `resolventCondition_iff`, `resolventCondition_four_iff`,
  `resolventCondition_regular_expander`, `resolventCondition_isSpectralExpander`,
  `resolventCondition_ramanujan_of_ten_le`, `not_resolventCondition_rooksGraphEightFour_one_eighth`,
  `resolventCondition_ramanujan_of_fifteen_le`, `resolventCondition_starGraph_iff`,
  `resolventCondition_barbellGraph_of_le`, `le_of_resolventCondition_barbellGraph`,
  `rooksGraphEightFour_delocalized_distortion_benchmark`.

## Source correspondence
- `\label{lem:first-order}` & `\label{rem:correction}`: `ssFirstOrderTerm`,
  `abs_ssFirstOrderTerm_le`, `sum_integral_sq_ssFirstOrderTerm_le`, `delocSampleThreshold`,
  `le_sqrt_div_log_of_delocSampleThreshold_le`,
  `ssSparsifier_firstOrder_probReal_ge_of_sqrt_div_log_of_budget_le`,
  `ssSparsifier_firstOrder_probReal_ge`, `exists_threshold_ssSparsifier_firstOrder_probReal_ge`.
- `\label{lem:remainder}`: `resolvent_adjSpectralRadius_remainder_le_of_opNorm_le`,
  `ssSparsifier_resolvent_remainder_probReal_ge_of_budget_le`,
  `ssSparsifier_resolvent_remainder_probReal_ge` (proved for all connected graphs without needing
  delocalization).
- `\label{thm:delocalized}`: `delocalized_adjSpectralRadius_distortion_probReal_ge_of_budget_le`,
  `delocalized_adjSpectralRadius_distortion_probReal_ge`,
  `delocalized_adjSpectralRadius_distortion_probReal_ge_four`.
- `\label{cor:regular-deloc}`: `regular_adjSpectralRadius_distortion_probReal_ge_of_budget_le`,
  `regular_adjSpectralRadius_distortion_probReal_ge`.
- `\label{eq:resolvent-condition}` & `\label{prop:resolvent-families}` (rows 1, 2, 5, 6):
  `resolventCondition_iff`, `resolventCondition_four_iff`, `resolventCondition_regular_expander`,
  `resolventCondition_ramanujan_of_ten_le`, `resolventCondition_ramanujan_of_fifteen_le`,
  `resolventCondition_starGraph_iff`, `resolventCondition_barbellGraph_of_le`,
  `le_of_resolventCondition_barbellGraph`.

## Formalization Notes
In the proof of `\label{prop:resolvent-families}` (`arXiv:2606.07459v1`), the text
asserts for $d$-regular Ramanujan graphs ($\lambda_2 \le 2\sqrt{d - 1}$) that *"For $d \ge 10$:
$\delta_{\mathrm{gap}} \ge d / 2$, giving $\varepsilon \le 1 / 8$."* At $d = 10$, however,
$d - 2\sqrt{d - 1} = 10 - 6 = 4 < 5 = d / 2$; on the connected $10$-regular Ramanujan Rook's graph
$K_8 \square K_4$ (`rooksGraphEightFour`), $\delta_{\mathrm{gap}} = 4$ so the $c = 4$ resolvent
condition $8 \varepsilon \Delta / \sqrt{4} \le \delta_{\mathrm{gap}}$ fails at $\varepsilon = 1 / 8$
(`not_resolventCondition_rooksGraphEightFour_one_eighth`). For $d \ge 10$ the sharp uniform
sufficient condition is $\varepsilon \le 1 / 10$ (`resolventCondition_ramanujan_of_ten_le`), whereas
$\varepsilon \le 1 / 8$ holds uniformly for $d \ge 15$
(`resolventCondition_ramanujan_of_fifteen_le`).
-/

public section

open ElectricalNetwork Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_07459

/-! ### 1. Scalar Concentration of the First-Order Term -/

section FirstOrderConcentration

/-- Single-sample scalar first-order perturbation summand
$Z_k(\omega) = v_1(G)^\top X_k(\omega) v_1(G)$ associated with the $k$-th i.i.d.
Spielman–Srivastava edge draw. -/
noncomputable def ssFirstOrderTerm {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ}
    (ω : Fin q → GraphEdge G) (k : Fin q) : ℝ :=
  perronVec G ⬝ᵥ (ssSampleTerm ω k *ᵥ perronVec G)

/-- Function-level definitional expansion of `ssFirstOrderTerm`. -/
theorem ssFirstOrderTerm_def {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ} :
    ssFirstOrderTerm (G := G) (q := q) =
      fun ω k ↦ perronVec G ⬝ᵥ (ssSampleTerm ω k *ᵥ perronVec G) := by rfl

/-- Pointwise evaluation of `ssFirstOrderTerm`. -/
@[simp, grind =]
theorem ssFirstOrderTerm_apply {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ}
    (ω : Fin q → GraphEdge G) (k : Fin q) :
    ssFirstOrderTerm ω k = perronVec G ⬝ᵥ (ssSampleTerm ω k *ᵥ perronVec G) := by rfl

/-- Exact scalar decomposition $\sum_{k=1}^q Z_k(\omega) = v_1(G)^\top \Phi(\omega) v_1(G)$
for `0 < q`. -/
theorem sum_ssFirstOrderTerm_eq {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {q : ℕ} (hq : 0 < q) (ω : Fin q → GraphEdge G) :
    ∑ k : Fin q, ssFirstOrderTerm ω k =
      perronVec G ⬝ᵥ (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G) := by
  simp_rw [ssFirstOrderTerm_apply, ← dotProduct_sum, ← Matrix.sum_mulVec,
    sum_ssSampleTerm_eq_perturbationMatrix hG hq ω]

/-- Mutual independence of the scalar first-order summands `k ↦ ssFirstOrderTerm · k` under
`ssSampleMeasure hG q`. -/
theorem iIndepFun_ssFirstOrderTerm {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (q : ℕ) :
    iIndepFun (fun k ω ↦ ssFirstOrderTerm ω k) (ssSampleMeasure hG q) :=
  (iIndepFun_ssSampleTerm hG q).comp
    (fun _ M ↦ perronVec G ⬝ᵥ (M *ᵥ perronVec G))
    (fun _ ↦ by
      change Measurable fun M : Matrix V V ℝ ↦
        ∑ u : V, perronVec G u * ∑ v : V, M u v * perronVec G v
      fun_prop)

/-- Centering $\mathbb{E}[Z_k] = 0$ of each scalar first-order summand `ssFirstOrderTerm ω k`. -/
theorem integral_ssFirstOrderTerm_eq_zero {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {q : ℕ} (k : Fin q) :
    ∫ ω, ssFirstOrderTerm ω k ∂(ssSampleMeasure hG q) = 0 := by
  simp_rw [ssFirstOrderTerm_apply]
  exact integral_dotProduct_ssSampleTerm_mulVec_eq_zero hG k (perronVec G) (perronVec G)

/-- Pointwise bound $|Z_k(\omega)| \le (2 K^2 + 1) \Delta(G) / q$ for any connected
`K`-delocalized graph `G`. -/
theorem abs_ssFirstOrderTerm_le {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {K : ℝ} (hdeloc : IsDelocalized G K) {q : ℕ}
    (ω : Fin q → GraphEdge G) (k : Fin q) :
    |ssFirstOrderTerm ω k| ≤ (2 * K ^ 2 + 1) * (maxDegreeNat G : ℝ) / (q : ℝ) := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  set Δ : ℝ := (maxDegreeNat G : ℝ)
  have hΔ_nn : 0 ≤ Δ := Nat.cast_nonneg _
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr k.pos
  have hn : 2 ≤ n := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hn1_nn : 0 ≤ n - 1 := by linarith
  have hn_pos : 0 < n := by linarith
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hK1 : 1 ≤ K := one_le_of_isDelocalized hG hdeloc
  have hK0 : 0 ≤ K := by linarith
  rcases hωk : ω k with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := mem_edgeFinsetClassical.mp he
    have huv : u ≠ v := G.ne_of_adj hadj
    have hp_pos : 0 < ssEdgeProb G s(u, v) := ssEdgeProb_pos hG hadj
    have hsplit : ssFirstOrderTerm ω k =
        (1 / ((q : ℝ) * ssEdgeProb G s(u, v))) *
            (perronVec G ⬝ᵥ (edgeAdjMatrix s(u, v) *ᵥ perronVec G)) -
          (1 / (q : ℝ)) * G.adjSpectralRadius := by
      rw [ssFirstOrderTerm_apply, ssSampleTerm_def, hωk, Matrix.sub_mulVec, dotProduct_sub,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.smul_mulVec,
        adjMatrixReal_mulVec_perronVec hG, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, perronVec_dotProduct_self hG, mul_one]
    have hquad_le : |perronVec G ⬝ᵥ (edgeAdjMatrix s(u, v) *ᵥ perronVec G)| ≤ 2 * K ^ 2 / n := by
      rw [dotProduct_edgeAdjMatrix_mulVec_of_ne huv (perronVec G), abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hu : |perronVec G u| ≤ K / Real.sqrt n := (isDelocalized_iff G K).mp hdeloc u
      have hv : |perronVec G v| ≤ K / Real.sqrt n := (isDelocalized_iff G K).mp hdeloc v
      have hprod : |perronVec G u| * |perronVec G v| ≤ (K / Real.sqrt n) * (K / Real.sqrt n) :=
        mul_le_mul hu hv (abs_nonneg _) (by positivity)
      calc 2 * |perronVec G u| * |perronVec G v|
          = 2 * (|perronVec G u| * |perronVec G v|) := by ring
        _ ≤ 2 * ((K / Real.sqrt n) * (K / Real.sqrt n)) :=
            mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = 2 * K ^ 2 / (Real.sqrt n * Real.sqrt n) := by ring
        _ = 2 * K ^ 2 / n := by rw [Real.mul_self_sqrt hn_pos.le]
    have hterm1 : |(1 / ((q : ℝ) * ssEdgeProb G s(u, v))) *
        (perronVec G ⬝ᵥ (edgeAdjMatrix s(u, v) *ᵥ perronVec G))| ≤ 2 * K ^ 2 * Δ / (q : ℝ) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have hinv : 1 / ((q : ℝ) * ssEdgeProb G s(u, v)) ≤ (n - 1) * Δ / (q : ℝ) := by
        rw [one_div, mul_inv, mul_comm ((q : ℝ)⁻¹), ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right
          ((one_div (ssEdgeProb G s(u, v))) ▸ inv_ssEdgeProb_le hG hadj) hq.le
      calc (1 / ((q : ℝ) * ssEdgeProb G s(u, v))) *
            |perronVec G ⬝ᵥ (edgeAdjMatrix s(u, v) *ᵥ perronVec G)|
          ≤ ((n - 1) * Δ / (q : ℝ)) * (2 * K ^ 2 / n) :=
            mul_le_mul hinv hquad_le (abs_nonneg _) (by positivity)
        _ = (2 * K ^ 2 * Δ / (q : ℝ)) * ((n - 1) / n) := by ring
        _ ≤ (2 * K ^ 2 * Δ / (q : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hn_pos).mpr (by linarith)) (by positivity)
        _ = 2 * K ^ 2 * Δ / (q : ℝ) := mul_one _
    have hterm2 : |(1 / (q : ℝ)) * G.adjSpectralRadius| ≤ Δ / (q : ℝ) := by
      rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg G.adjSpectralRadius_nonneg,
        one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (adjSpectralRadius_le_maxDegreeNat G) hq.le
    rw [hsplit]
    calc |(1 / ((q : ℝ) * ssEdgeProb G s(u, v))) *
            (perronVec G ⬝ᵥ (edgeAdjMatrix s(u, v) *ᵥ perronVec G)) -
          (1 / (q : ℝ)) * G.adjSpectralRadius|
        ≤ |(1 / ((q : ℝ) * ssEdgeProb G s(u, v))) *
            (perronVec G ⬝ᵥ (edgeAdjMatrix s(u, v) *ᵥ perronVec G))| +
          |(1 / (q : ℝ)) * G.adjSpectralRadius| := abs_sub _ _
      _ ≤ 2 * K ^ 2 * Δ / (q : ℝ) + Δ / (q : ℝ) := add_le_add hterm1 hterm2
      _ = (2 * K ^ 2 + 1) * Δ / (q : ℝ) := by ring

private lemma sum_adj_pairs_eq_two_mul_edgeFinset_local {V : Type*} [Fintype V]
    (G : SimpleGraph V) (g : Sym2 V → ℝ) :
    (∑ u : V, ∑ v : V, let _ := Classical.decRel G.Adj; if G.Adj u v then g s(u, v) else 0) =
      2 * ∑ e ∈ edgeFinsetClassical G, g e := by
  classical
  rw [edgeFinsetClassical_eq]
  let S : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2
  have hlhs : (∑ u : V, ∑ v : V, if G.Adj u v then g s(u, v) else 0) =
      ∑ p ∈ S, g s(p.1, p.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
  have hmaps : ∀ p ∈ S, s(p.1, p.2) ∈ G.edgeFinset := fun p hp ↦ by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact (Finset.mem_filter.mp hp).2
  rw [hlhs, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have huv : u ≠ v := G.ne_of_adj hadj
    have hfib : S.filter (fun p : V × V ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hadj.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair (fun h ↦ huv (Prod.mk.inj h).1), Sym2.eq_swap]; ring

/-- Edge-sum handshake identity for the squared Perron eigenvector entries:
$\sum_{e = \{u, v\} \in E(G)} (v_{1,u}^2 + v_{1,v}^2) = \sum_{i \in V} d_i v_{1,i}^2 =
\alpha(G)$. -/
theorem sum_edgeFinset_perronVec_sq_add_eq_eigenvectorDegreeAlpha {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∑ e ∈ edgeFinsetClassical G,
        Sym2.lift ⟨fun u v ↦ (perronVec G u) ^ 2 + (perronVec G v) ^ 2, fun u v ↦ by ring⟩ e =
      eigenvectorDegreeAlpha G := by
  classical
  let g : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ (perronVec G u) ^ 2 + (perronVec G v) ^ 2, fun u v ↦ by ring⟩
  have hdouble := sum_adj_pairs_eq_two_mul_edgeFinset_local G g
  have hite : ∀ u v : V, (if G.Adj u v then g s(u, v) else 0) =
      (if G.Adj u v then (perronVec G u) ^ 2 else 0) +
        (if G.Adj u v then (perronVec G v) ^ 2 else 0) :=
    fun _ _ ↦ by split_ifs <;> simp [g]
  simp_rw [hite, Finset.sum_add_distrib] at hdouble
  have hdeg1 : (∑ u : V, ∑ v : V, if G.Adj u v then (perronVec G u) ^ 2 else 0) =
      eigenvectorDegreeAlpha G := by
    rw [eigenvectorDegreeAlpha_eq_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hpt : ∀ v : V, (if G.Adj u v then (perronVec G u) ^ 2 else 0) =
        (if G.Adj u v then (1 : ℝ) else 0) * (perronVec G u) ^ 2 := fun _ ↦ by split_ifs <;> ring
    simp_rw [hpt, ← Finset.sum_mul, degreeNat_eq, G.degree_eq_sum_if_adj]
  have hdeg2 : (∑ u : V, ∑ v : V, if G.Adj u v then (perronVec G v) ^ 2 else 0) =
      eigenvectorDegreeAlpha G := by
    rw [Finset.sum_comm]
    have hcomm : (∑ v : V, ∑ u : V, if G.Adj u v then (perronVec G v) ^ 2 else 0) =
        ∑ v : V, ∑ u : V, if G.Adj v u then (perronVec G v) ^ 2 else 0 :=
      Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by rw [G.adj_comm]
    rw [hcomm]; exact hdeg1
  linarith

/-- Variance sum bound for the scalar first-order summands: for `0 < q` and any connected
`K`-delocalized graph `G`,
$\sum_{k=1}^q \mathbb{E}[Z_k^2] \le \frac{2 K^2 (|V| - 1) \Delta(G)^2}{q \, |V|}$. -/
theorem sum_integral_sq_ssFirstOrderTerm_le {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {K : ℝ} (hdeloc : IsDelocalized G K) {q : ℕ}
    (hq : 0 < q) :
    ∑ k : Fin q, ∫ ω, (ssFirstOrderTerm ω k) ^ 2 ∂(ssSampleMeasure hG q) ≤
      2 * K ^ 2 * ((Fintype.card V : ℝ) - 1) * (maxDegreeNat G : ℝ) ^ 2 /
        ((q : ℝ) * (Fintype.card V : ℝ)) := by
  classical
  set μ := ssSampleMeasure hG q
  set n : ℝ := (Fintype.card V : ℝ)
  set Δ : ℝ := (maxDegreeNat G : ℝ)
  have hn : 2 ≤ n := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hn_pos : 0 < n := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hΔ_pos : 0 < Δ := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (one_le_maxDegreeNat hG))
  have hK1 : 1 ≤ K := one_le_of_isDelocalized hG hdeloc
  have hsingle : ∀ k : Fin q,
      ∫ ω, (ssFirstOrderTerm ω k) ^ 2 ∂μ ≤
        2 * K ^ 2 * (n - 1) * Δ ^ 2 / ((q : ℝ) ^ 2 * n) := by
    intro k
    let Y : (Fin q → GraphEdge G) → ℝ := fun ω ↦
      (1 / ((q : ℝ) * ssEdgeProb G (ω k).val)) *
        (perronVec G ⬝ᵥ (edgeAdjMatrix (ω k).val *ᵥ perronVec G))
    set m : ℝ := (1 / (q : ℝ)) * (perronVec G ⬝ᵥ (adjMatrixReal G *ᵥ perronVec G))
    have hle_Y : ∫ ω, (ssFirstOrderTerm ω k) ^ 2 ∂μ ≤ ∫ ω, (Y ω) ^ 2 ∂μ := by
      have hsq : ∀ ω : Fin q → GraphEdge G,
          (Y ω) ^ 2 = (ssFirstOrderTerm ω k) ^ 2 + 2 * m * ssFirstOrderTerm ω k + m ^ 2 := by
        intro ω
        have hrel : Y ω = ssFirstOrderTerm ω k + m := by
          simp [Y, m, ssFirstOrderTerm_apply, ssSampleTerm_def, Matrix.sub_mulVec, dotProduct_sub,
            Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        rw [hrel]; ring
      simp_rw [hsq]
      rw [integral_add
          (Integrable.of_finite (f := fun ω : Fin q → GraphEdge G ↦
            (ssFirstOrderTerm ω k) ^ 2 + 2 * m * ssFirstOrderTerm ω k))
          (integrable_const _),
        integral_add
          (Integrable.of_finite (f := fun ω : Fin q → GraphEdge G ↦
            (ssFirstOrderTerm ω k) ^ 2))
          (Integrable.of_finite (f := fun ω : Fin q → GraphEdge G ↦
            2 * m * ssFirstOrderTerm ω k)),
        integral_const_mul, integral_ssFirstOrderTerm_eq_zero hG k, mul_zero, add_zero,
        integral_const, probReal_univ, one_smul]
      linarith [sq_nonneg m]
    refine hle_Y.trans ?_
    let gY : GraphEdge G → ℝ := fun e ↦
      ((1 / ((q : ℝ) * ssEdgeProb G e.val)) *
        (perronVec G ⬝ᵥ (edgeAdjMatrix e.val *ᵥ perronVec G))) ^ 2
    have hmp := measurePreserving_eval (fun _ : Fin q ↦ (ssEdgePMF hG).toMeasure) k
    have heval : ∫ ω, (Y ω) ^ 2 ∂μ = ∫ e, gY e ∂(ssEdgePMF hG).toMeasure := by
      change ∫ ω, gY (ω k) ∂μ = ∫ e, gY e ∂(ssEdgePMF hG).toMeasure
      dsimp only [μ]
      rw [← hmp.map_eq, ssSampleMeasure_def]
      exact (integral_map (measurable_pi_apply k).aemeasurable
        (measurable_of_finite gY).aestronglyMeasurable).symm
    rw [heval, PMF.integral_eq_sum]
    let f_edge : Sym2 V → ℝ := Sym2.lift
      ⟨fun u v ↦ (perronVec G u) ^ 2 * (perronVec G v) ^ 2 /
          (G.resistorNetwork 1).mpEffectiveResistanceSym2 s(u, v),
        fun u v ↦ by dsimp only; rw [Sym2.eq_swap]; ring⟩
    have hterm_e : ∀ e : GraphEdge G,
        (ssEdgePMF hG e).toReal • gY e = (4 * (n - 1) / (q : ℝ) ^ 2) * f_edge e.val :=
      fun e ↦ by
        rcases e with ⟨e₀, he₀⟩
        induction e₀ using Sym2.ind with
        | _ u v =>
          have hadj : G.Adj u v := mem_edgeFinsetClassical.mp he₀
          have huv : u ≠ v := G.ne_of_adj hadj
          have hRe : G.effectiveResistance 1 u v ≠ 0 := (effectiveResistance_pos hG hadj).ne'
          rw [ssEdgePMF_toReal, smul_eq_mul]
          dsimp only [gY, f_edge]
          rw [Sym2.lift_mk]
          dsimp only
          rw [dotProduct_edgeAdjMatrix_mulVec_of_ne huv (perronVec G),
            ssEdgeProb_mk_of_connected hG u v,
            mpEffectiveResistanceSym2_mk_eq_effectiveResistance hG u v]
          field_simp [hq_pos.ne', hRe, hn1_pos.ne']; ring
    simp_rw [hterm_e, ← Finset.mul_sum, GraphEdge.sum_eq_sum_edgeFinsetClassical G f_edge]
    let h_add : Sym2 V → ℝ :=
      Sym2.lift ⟨fun u v ↦ (perronVec G u) ^ 2 + (perronVec G v) ^ 2, fun u v ↦ by ring⟩
    have hsq_le : ∀ w : V, (perronVec G w) ^ 2 ≤ K ^ 2 / n := fun w ↦ by
      have hm := pow_le_pow_left₀ (abs_nonneg _) ((isDelocalized_iff G K).mp hdeloc w) 2
      rwa [sq_abs, div_pow, Real.sq_sqrt hn_pos.le] at hm
    have hedge_le : ∀ e ∈ edgeFinsetClassical G,
        f_edge e ≤ (K ^ 2 * Δ / (2 * n)) * h_add e := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := mem_edgeFinsetClassical.mp he
        have hRe_pos := effectiveResistance_pos hG hadj
        have hinv_Re : 1 / G.effectiveResistance 1 u v ≤ Δ := by
          rw [div_le_iff₀ hRe_pos]
          have hm := mul_le_mul_of_nonneg_left (inv_maxDegree_le_effectiveResistance hG hadj)
            hΔ_pos.le
          rwa [mul_one_div_cancel hΔ_pos.ne'] at hm
        have hprod_le : (perronVec G u) ^ 2 * (perronVec G v) ^ 2 ≤
            (K ^ 2 / (2 * n)) * ((perronVec G u) ^ 2 + (perronVec G v) ^ 2) := by
          have h1 : (perronVec G u) ^ 2 * (perronVec G v) ^ 2 ≤
              (K ^ 2 / n) * (perronVec G v) ^ 2 :=
            mul_le_mul_of_nonneg_right (hsq_le u) (sq_nonneg _)
          have h2 : (perronVec G u) ^ 2 * (perronVec G v) ^ 2 ≤
              (perronVec G u) ^ 2 * (K ^ 2 / n) :=
            mul_le_mul_of_nonneg_left (hsq_le v) (sq_nonneg _)
          calc (perronVec G u) ^ 2 * (perronVec G v) ^ 2
              = ((perronVec G u) ^ 2 * (perronVec G v) ^ 2 +
                  (perronVec G u) ^ 2 * (perronVec G v) ^ 2) / 2 := by ring
            _ ≤ ((K ^ 2 / n) * (perronVec G v) ^ 2 +
                  (perronVec G u) ^ 2 * (K ^ 2 / n)) / 2 := by linarith
            _ = (K ^ 2 / (2 * n)) * ((perronVec G u) ^ 2 + (perronVec G v) ^ 2) := by ring
        change (perronVec G u) ^ 2 * (perronVec G v) ^ 2 /
            (G.resistorNetwork 1).mpEffectiveResistanceSym2 s(u, v) ≤
          (K ^ 2 * Δ / (2 * n)) * ((perronVec G u) ^ 2 + (perronVec G v) ^ 2)
        rw [mpEffectiveResistanceSym2_mk_eq_effectiveResistance hG u v]
        calc (perronVec G u) ^ 2 * (perronVec G v) ^ 2 / G.effectiveResistance 1 u v
            = ((perronVec G u) ^ 2 * (perronVec G v) ^ 2) *
                (1 / G.effectiveResistance 1 u v) := div_eq_mul_one_div _ _
          _ ≤ ((K ^ 2 / (2 * n)) * ((perronVec G u) ^ 2 + (perronVec G v) ^ 2)) * Δ :=
              mul_le_mul hprod_le hinv_Re (by positivity) (by positivity)
          _ = (K ^ 2 * Δ / (2 * n)) * ((perronVec G u) ^ 2 + (perronVec G v) ^ 2) := by ring
    have hsum_f : ∑ e ∈ edgeFinsetClassical G, f_edge e ≤ K ^ 2 * Δ ^ 2 / (2 * n) := by
      calc ∑ e ∈ edgeFinsetClassical G, f_edge e
          ≤ ∑ e ∈ edgeFinsetClassical G, (K ^ 2 * Δ / (2 * n)) * h_add e :=
            Finset.sum_le_sum hedge_le
        _ = (K ^ 2 * Δ / (2 * n)) * eigenvectorDegreeAlpha G := by
            rw [← Finset.mul_sum, sum_edgeFinset_perronVec_sq_add_eq_eigenvectorDegreeAlpha]
        _ ≤ (K ^ 2 * Δ / (2 * n)) * Δ :=
            mul_le_mul_of_nonneg_left (eigenvectorDegreeAlpha_le_maxDegreeNat G) (by positivity)
        _ = K ^ 2 * Δ ^ 2 / (2 * n) := by ring
    calc (4 * (n - 1) / (q : ℝ) ^ 2) * ∑ e ∈ edgeFinsetClassical G, f_edge e
        ≤ (4 * (n - 1) / (q : ℝ) ^ 2) * (K ^ 2 * Δ ^ 2 / (2 * n)) :=
          mul_le_mul_of_nonneg_left hsum_f (by positivity)
      _ = 2 * K ^ 2 * (n - 1) * Δ ^ 2 / ((q : ℝ) ^ 2 * n) := by ring
  calc ∑ k : Fin q, ∫ ω, (ssFirstOrderTerm ω k) ^ 2 ∂μ
      ≤ ∑ _k : Fin q, 2 * K ^ 2 * (n - 1) * Δ ^ 2 / ((q : ℝ) ^ 2 * n) :=
        Finset.sum_le_sum fun k _ ↦ hsingle k
    _ = 2 * K ^ 2 * (n - 1) * Δ ^ 2 / ((q : ℝ) * n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hq_pos.ne']

/-- Exact second-moment additivity
$\mathbb{E}[(v_1^\top \Phi v_1)^2] = \sum_{k=1}^q \mathbb{E}[Z_k^2]$ for `0 < q`. -/
theorem integral_firstOrder_sq_eq_sum {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {q : ℕ} (hq : 0 < q) :
    ∫ ω, (perronVec G ⬝ᵥ (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G)) ^ 2
        ∂(ssSampleMeasure hG q) =
      ∑ k : Fin q, ∫ ω, (ssFirstOrderTerm ω k) ^ 2 ∂(ssSampleMeasure hG q) := by
  set μ := ssSampleMeasure hG q
  have hind := iIndepFun_ssFirstOrderTerm hG q
  have hexp : ∀ ω : Fin q → GraphEdge G,
      (perronVec G ⬝ᵥ (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G)) ^ 2 =
        ∑ k : Fin q, ∑ l : Fin q, ssFirstOrderTerm ω k * ssFirstOrderTerm ω l := fun ω ↦ by
    rw [← sum_ssFirstOrderTerm_eq hG hq ω, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite, Finset.sum_eq_single k]
  · simp only [sq]
  · intro l _ hlk
    rw [(hind.indepFun hlk.symm).integral_fun_mul_eq_mul_integral
      (measurable_of_finite _).aestronglyMeasurable
      (measurable_of_finite _).aestronglyMeasurable,
      integral_ssFirstOrderTerm_eq_zero hG k, zero_mul]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Explicit graph-independent vertex-count threshold
$n_0(K, c) = \max(2, \lceil 4 ((2 K^2 + 1) / (3 K \sqrt{c}))^4 \rceil)$
above which the scalar Bernstein correction term is dominated by the variance bound for all
$\varepsilon \in (0, 1 / 2]$. -/
noncomputable def delocSampleThreshold (K c : ℝ) : ℕ :=
  max 2 (Nat.ceil (4 * ((2 * K ^ 2 + 1) / (3 * K * Real.sqrt c)) ^ 4))

/-- Definitional expansion of `delocSampleThreshold`. -/
theorem delocSampleThreshold_def (K c : ℝ) :
    delocSampleThreshold K c =
      max 2 (Nat.ceil (4 * ((2 * K ^ 2 + 1) / (3 * K * Real.sqrt c)) ^ 4)) := by rfl

/-- `delocSampleThreshold K c` is always at least `2`. -/
theorem two_le_delocSampleThreshold (K c : ℝ) : 2 ≤ delocSampleThreshold K c :=
  le_max_left _ _

/-- For `K = 1` (e.g., regular graphs) and `4 ≤ c`, `delocSampleThreshold 1 c = 2`. -/
theorem delocSampleThreshold_one_eq_two {c : ℝ} (hc : 4 ≤ c) :
    delocSampleThreshold 1 c = 2 := by
  rw [delocSampleThreshold_def]
  have hsc : 2 ≤ Real.sqrt c := by
    have hs4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    rw [hs4]; exact Real.sqrt_le_sqrt hc
  have hfrac : (2 * (1 : ℝ) ^ 2 + 1) / (3 * 1 * Real.sqrt c) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; linarith
  have hpow : 4 * ((2 * (1 : ℝ) ^ 2 + 1) / (3 * 1 * Real.sqrt c)) ^ 4 ≤ 2 := by
    have hp := pow_le_pow_left₀ (by positivity) hfrac 4
    linarith [show 4 * (1 / 2 : ℝ) ^ 4 = 1 / 4 by norm_num]
  have hceil : Nat.ceil (4 * ((2 * (1 : ℝ) ^ 2 + 1) / (3 * 1 * Real.sqrt c)) ^ 4) ≤ 2 :=
    Nat.ceil_le.mpr (by exact_mod_cast hpow)
  exact max_eq_left hceil

/-- For any `0 < K`, `0 < c`, `0 < ε ≤ 1 / 2`, and `n ≥ delocSampleThreshold K c`, the explicit
variance-domination inequality `2 * (2 * K ^ 2 + 1) * ε ≤ 3 * K * √c * √(n / log n)` holds. -/
theorem le_sqrt_div_log_of_delocSampleThreshold_le {K c ε : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hε : ε ≤ 1 / 2) {n : ℕ} (hn : delocSampleThreshold K c ≤ n) :
    2 * (2 * K ^ 2 + 1) * ε ≤
      3 * K * Real.sqrt c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
  have hn2 : 2 ≤ n := (two_le_delocSampleThreshold K c).trans hn
  have hnr2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
  have hnr_pos : 0 < (n : ℝ) := by linarith
  have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnr_pos
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hlog_s : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
      have h1 := Real.add_one_le_exp (Real.log (Real.sqrt (n : ℝ)))
      rw [Real.exp_log hs_pos] at h1; linarith
    have hsq : (n : ℝ) = (Real.sqrt (n : ℝ)) ^ 2 := (Real.sq_sqrt hnr_pos.le).symm
    conv_lhs => rw [hsq, Real.log_pow, Nat.cast_ofNat]
    linarith
  have hdiv_ge : Real.sqrt (n : ℝ) / 2 ≤ (n : ℝ) / Real.log (n : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hlog_pos]
    have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hnr_pos.le
    nlinarith
  set A : ℝ := (2 * K ^ 2 + 1) / (3 * K * Real.sqrt c)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hceil : Nat.ceil (4 * A ^ 4) ≤ n := (le_max_right 2 _).trans hn
  have h4A : 4 * A ^ 4 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
  have h2A2 : 2 * A ^ 2 ≤ Real.sqrt (n : ℝ) := by
    have hsq : (2 * A ^ 2) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hnr_pos.le]; linarith [show (2 * A ^ 2) ^ 2 = 4 * A ^ 4 by ring]
    exact (sq_le_sq₀ (by positivity) hs_pos.le).mp hsq
  have hA_le : A ≤ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have h3K_pos : 0 < 3 * K * Real.sqrt c := by positivity
  calc 2 * (2 * K ^ 2 + 1) * ε
      ≤ (2 * K ^ 2 + 1) * 1 := by nlinarith
    _ = 3 * K * Real.sqrt c * A := by dsimp [A]; field_simp [h3K_pos.ne']
    _ ≤ 3 * K * Real.sqrt c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hA_le h3K_pos.le

private lemma perturbationMatrix_ssSparsifier_eq_zero_of_card_two {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (hcard : Fintype.card V = 2)
    {q : ℕ} (hq : 0 < q) (ω : Fin q → GraphEdge G) :
    perturbationMatrix G (ssSparsifier hG ω) = 0 := by
  classical
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  ext u v
  rw [perturbationMatrix_apply, Matrix.zero_apply, sub_eq_zero]
  by_cases hadj : G.Adj u v
  · have huv : u ≠ v := G.ne_of_adj hadj
    have huniv : (Finset.univ : Finset V) = {u, v} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, hcard, Finset.card_pair huv])).symm
    have hedges : edgeFinsetClassical G = {s(u, v)} := by
      ext e
      simp only [Finset.mem_singleton]
      refine ⟨fun he ↦ ?_, fun h ↦ h ▸ mem_edgeFinsetClassical.mpr hadj⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := G.ne_of_adj (mem_edgeFinsetClassical.mp he)
        have ha : a = u ∨ a = v := by
          simpa using (huniv ▸ Finset.mem_univ a : a ∈ ({u, v} : Finset V))
        have hb : b = u ∨ b = v := by
          simpa using (huniv ▸ Finset.mem_univ b : b ∈ ({u, v} : Finset V))
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hab
    have hp1 : ssEdgeProb G s(u, v) = 1 := by
      have hs := sum_ssEdgeProb_eq_one hG
      rwa [hedges, Finset.sum_singleton] at hs
    have hω_eq : ∀ k : Fin q, (ω k).val = s(u, v) := fun k ↦ by
      have hm : (ω k).val ∈ ({s(u, v)} : Finset (Sym2 V)) := hedges ▸ (ω k).property
      exact Finset.mem_singleton.mp hm
    have hcnt : (ssSampleCount ω s(u, v) : ℝ) = (q : ℝ) := by
      rw [ssSampleCount_eq_sum_boole]
      simp [hω_eq]
    rw [ssSparsifier_conductance_of_adj hG ω hadj, adjMatrixReal_apply_of_adj hadj, hcnt, hp1,
      mul_one, div_self hq_ne]
  · rw [ssSparsifier_conductance_of_not_adj hG ω hadj, adjMatrixReal_apply_of_not_adj hadj]

private lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have hnr : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hexp_le : Real.exp 1 ≤ 3 := by
    have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
    have h6 : (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-1 / 6 : ℝ)) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) h1 6
    rw [← Real.exp_nat_mul, show (6 : ℕ) * (-1 / 6 : ℝ) = -1 by norm_num, Real.exp_neg] at h6
    have hnum : (1 / 3 : ℝ) ≤ (5 / 6 : ℝ) ^ 6 := by norm_num
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hmul := mul_le_mul_of_nonneg_right (hnum.trans h6)
      (by positivity : 0 ≤ 3 * Real.exp 1)
    field_simp [hexp_pos.ne'] at hmul
    linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact hexp_le.trans hnr

/-- **First-order scalar perturbation concentration (explicit variance-domination condition,
general sample budget)**: whenever `0 < c`, `0 < ε`, `c * n * log n / ε ^ 2 ≤ q`, and
`2 * (2 * K ^ 2 + 1) * ε ≤ 3 * K * √c * √(n / log n)`, the first-order perturbation satisfies
`|v₁(G)ᵀ Φ v₁(G)| ≤ 4 * K * ε * Δ(G) * √(log n) / √(c * n)` with probability at least
`1 - 2 * n ^ (-3 / 2)`. -/
theorem ssSparsifier_firstOrder_probReal_ge_of_sqrt_div_log_of_budget_le
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {K : ℝ} (hdeloc : IsDelocalized G K) {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε)
    (hdom : 2 * (2 * K ^ 2 + 1) * ε ≤
      3 * K * Real.sqrt c *
        Real.sqrt ((Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)))
    {q : ℕ} (hq : c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ)) :
    1 - 2 * (Fintype.card V : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      (ssSampleMeasure hG q).real
        {ω | |perronVec G ⬝ᵥ (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G)| ≤
          4 * K * ε * (maxDegreeNat G : ℝ) * Real.sqrt (Real.log (Fintype.card V : ℝ)) /
            Real.sqrt (c * (Fintype.card V : ℝ))} := by
  set n : ℝ := (Fintype.card V : ℝ)
  set Δ : ℝ := (maxDegreeNat G : ℝ)
  have hn2_nat : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hn2 : 2 ≤ n := Nat.ofNat_le_cast.mpr hn2_nat
  have hn_pos : 0 < n := by linarith
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hq_rpos : 0 < (q : ℝ) := (by positivity : 0 < c * n * Real.log n / ε ^ 2).trans_le hq
  have hq_pos : 0 < q := Nat.cast_pos.mp hq_rpos
  have hK1 : 1 ≤ K := one_le_of_isDelocalized hG hdeloc
  have hK_pos : 0 < K := by linarith
  have hΔ_pos : 0 < Δ := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (one_le_maxDegreeNat hG))
  set t : ℝ := 4 * K * ε * Δ * Real.sqrt (Real.log n) / Real.sqrt (c * n)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  rcases eq_or_lt_of_le hn2_nat with hcard2 | hcard3
  · have hzero : ∀ ω : Fin q → GraphEdge G,
        |perronVec G ⬝ᵥ (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G)| ≤ t :=
      fun ω ↦ by
        rw [perturbationMatrix_ssSparsifier_eq_zero_of_card_two hG hcard2.symm hq_pos ω,
          Matrix.zero_mulVec, dotProduct_zero, abs_zero]
        exact ht_pos.le
    have huniv : {ω : Fin q → GraphEdge G |
        |perronVec G ⬝ᵥ (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G)| ≤ t} =
        Set.univ := Set.eq_univ_of_forall hzero
    rw [huniv, probReal_univ]
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hn_pos.le (-(3 / 2 : ℝ)))]
  · have hlog1 : 1 ≤ Real.log n := one_le_log_of_three_le hcard3
    set b : ℝ := (2 * K ^ 2 + 1) * Δ / (q : ℝ)
    set U : ℝ := 2 * K ^ 2 * ε ^ 2 * Δ ^ 2 / (c * n * Real.log n)
    have hb_nn : 0 ≤ b := by dsimp [b]; positivity
    have hU_pos : 0 < U := by dsimp [U]; positivity
    have hqε : c * n * Real.log n ≤ (q : ℝ) * ε ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hε0)).mp hq
    have hvar_le : ∑ k ∈ (Finset.univ : Finset (Fin q)),
        ∫ ω, (ssFirstOrderTerm ω k) ^ 2 ∂(ssSampleMeasure hG q) ≤ U := by
      refine (sum_integral_sq_ssFirstOrderTerm_le hG hdeloc hq_pos).trans ?_
      dsimp [U]
      rw [div_le_div_iff₀ (mul_pos hq_rpos hn_pos) (by positivity)]
      have h1 : (n - 1) * (c * n * Real.log n) ≤ n * ((q : ℝ) * ε ^ 2) := by
        calc (n - 1) * (c * n * Real.log n)
            ≤ n * (c * n * Real.log n) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ n * ((q : ℝ) * ε ^ 2) := mul_le_mul_of_nonneg_left hqε hn_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * K ^ 2 * Δ ^ 2 by positivity)
      linarith
    have hbt_le : b * t / 3 ≤ U := by
      have h1_div_q : 1 / (q : ℝ) ≤ ε ^ 2 / (c * n * Real.log n) := by
        rw [div_le_div_iff₀ hq_rpos (by positivity), one_mul]
        linarith
      have hb_le : b ≤ (2 * K ^ 2 + 1) * Δ * ε ^ 2 / (c * n * Real.log n) := by
        calc b = ((2 * K ^ 2 + 1) * Δ) * (1 / (q : ℝ)) := by dsimp [b]; ring
          _ ≤ ((2 * K ^ 2 + 1) * Δ) * (ε ^ 2 / (c * n * Real.log n)) :=
              mul_le_mul_of_nonneg_left h1_div_q (by positivity)
          _ = (2 * K ^ 2 + 1) * Δ * ε ^ 2 / (c * n * Real.log n) := by ring
      have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
      have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hslog_pos : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlog_pos
      have hsqrt_cn : Real.sqrt (c * n) = Real.sqrt c * Real.sqrt n := Real.sqrt_mul hc.le n
      have hsqrt_div : Real.sqrt (n / Real.log n) = Real.sqrt n / Real.sqrt (Real.log n) :=
        Real.sqrt_div hn_pos.le (Real.log n)
      have hdom' : 2 * (2 * K ^ 2 + 1) * ε * Real.sqrt (Real.log n) ≤
          3 * K * Real.sqrt c * Real.sqrt n := by
        rw [hsqrt_div, mul_div_assoc', le_div_iff₀ hslog_pos] at hdom
        exact hdom
      calc b * t / 3
          ≤ ((2 * K ^ 2 + 1) * Δ * ε ^ 2 / (c * n * Real.log n)) * t / 3 := by
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb_le ht_pos.le)
              (by norm_num)
        _ = (2 * K * ε ^ 2 * Δ ^ 2 / (3 * c * n * Real.log n * Real.sqrt c * Real.sqrt n)) *
              (2 * (2 * K ^ 2 + 1) * ε * Real.sqrt (Real.log n)) := by
            dsimp [t]; rw [hsqrt_cn]
            field_simp [hc.ne', hn_pos.ne', hlog_pos.ne', hsc_pos.ne', hsn_pos.ne']; ring
        _ ≤ (2 * K * ε ^ 2 * Δ ^ 2 / (3 * c * n * Real.log n * Real.sqrt c * Real.sqrt n)) *
              (3 * K * Real.sqrt c * Real.sqrt n) :=
            mul_le_mul_of_nonneg_left hdom' (by positivity)
        _ = U := by
            dsimp [U]
            field_simp [hc.ne', hn_pos.ne', hlog_pos.ne', hsc_pos.ne', hsn_pos.ne']
    have hbern := probReal_abs_sum_ge_le_two_mul_exp
      (iIndepFun_ssFirstOrderTerm hG q)
      (fun k ↦ (measurable_of_finite (fun ω ↦ ssFirstOrderTerm ω k)).aemeasurable)
      hb_nn hU_pos.le ht_pos.le
      (fun k _ ↦ integral_ssFirstOrderTerm_eq_zero hG k)
      (fun k _ ↦ Filter.Eventually.of_forall fun ω ↦ abs_ssFirstOrderTerm_le hG hdeloc ω k)
      hvar_le
    have hdenom_pos : 0 < U + b * t / 3 := by positivity
    have hdenom_le : U + b * t / 3 ≤ 2 * U := by linarith
    have hratio : (t ^ 2 / 2) / (2 * U) = 2 * (Real.log n) ^ 2 := by
      dsimp [t, U]
      rw [div_pow, mul_pow, Real.sq_sqrt hlog_pos.le, Real.sq_sqrt (mul_pos hc hn_pos).le]
      field_simp [hc.ne', hn_pos.ne', hlog_pos.ne', hK_pos.ne', hε0.ne', hΔ_pos.ne']; ring
    have hexp_ge : 2 * Real.log n ≤ (t ^ 2 / 2) / (U + b * t / 3) := by
      have h2log : 2 * Real.log n ≤ 2 * (Real.log n) ^ 2 := by nlinarith
      exact h2log.trans (hratio ▸ div_le_div_of_nonneg_left (by positivity) hdenom_pos hdenom_le)
    have htail_le : (ssSampleMeasure hG q).real
        {ω | t < |perronVec G ⬝ᵥ (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G)|} ≤
          2 * n ^ (-(3 / 2 : ℝ)) := by
      refine (measureReal_mono ?_).trans (hbern.trans ?_)
      · intro ω hω
        rw [Set.mem_ofPred_eq] at hω ⊢
        rw [sum_ssFirstOrderTerm_eq hG hq_pos ω]
        exact hω.le
      · have hexp_le : Real.exp (-(t ^ 2 / 2) / (U + b * t / 3)) ≤ n ^ (-(2 : ℝ)) := by
          rw [neg_div, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log n) (-(2 : ℝ))]
          exact Real.exp_le_exp.mpr (by linarith)
        have hrpow_le : n ^ (-(2 : ℝ)) ≤ n ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact mul_le_mul_of_nonneg_left (hexp_le.trans hrpow_le) (by norm_num)
    set E : Set (Fin q → GraphEdge G) :=
      {ω | |perronVec G ⬝ᵥ (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G)| ≤ t}
    have hcompl : Eᶜ =
        {ω | t < |perronVec G ⬝ᵥ (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G)|} := by
      ext ω; simp [E, not_le]
    rw [← hcompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ] at htail_le
    linarith

/-- **First-order scalar perturbation concentration (general sample budget)**:
for any connected `K`-delocalized graph `G` with `delocSampleThreshold K c ≤ |V|`, `0 < c`,
`0 < ε ≤ 1 / 2`, and `c * n * log n / ε ^ 2 ≤ q`,
`|v₁(G)ᵀ Φ v₁(G)| ≤ 4 * K * ε * Δ(G) * √(log n) / √(c * n)` holds with probability at least
`1 - 2 * n ^ (-3 / 2)`. -/
theorem ssSparsifier_firstOrder_probReal_ge_of_budget_le
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {K : ℝ} (hdeloc : IsDelocalized G K) {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 2) (hn : delocSampleThreshold K c ≤ Fintype.card V)
    {q : ℕ} (hq : c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ)) :
    1 - 2 * (Fintype.card V : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      (ssSampleMeasure hG q).real
        {ω | |perronVec G ⬝ᵥ (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G)| ≤
          4 * K * ε * (maxDegreeNat G : ℝ) * Real.sqrt (Real.log (Fintype.card V : ℝ)) /
            Real.sqrt (c * (Fintype.card V : ℝ))} :=
  ssSparsifier_firstOrder_probReal_ge_of_sqrt_div_log_of_budget_le hG hdeloc hc hε0
    (le_sqrt_div_log_of_delocSampleThreshold_le
      (zero_lt_one.trans_le (one_le_of_isDelocalized hG hdeloc)) hc hε hn) hq

/-- **First-order scalar perturbation concentration** at canonical sample budget
`q = ssSampleBudget c (Fintype.card V) ε`. -/
theorem ssSparsifier_firstOrder_probReal_ge
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {K : ℝ} (hdeloc : IsDelocalized G K) {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 2) (hn : delocSampleThreshold K c ≤ Fintype.card V) :
    1 - 2 * (Fintype.card V : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      (ssSampleMeasure hG (ssSampleBudget c (Fintype.card V) ε)).real
        {ω | |perronVec G ⬝ᵥ (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G)| ≤
          4 * K * ε * (maxDegreeNat G : ℝ) * Real.sqrt (Real.log (Fintype.card V : ℝ)) /
            Real.sqrt (c * (Fintype.card V : ℝ))} :=
  ssSparsifier_firstOrder_probReal_ge_of_budget_le hG hdeloc hc hε0 hε hn
    (le_ssSampleBudget c (Fintype.card V) ε)

/-- Existential threshold formulation of the first-order scalar perturbation concentration bound
witnessed by `n₀ = delocSampleThreshold K c`. -/
theorem exists_threshold_ssSparsifier_firstOrder_probReal_ge (K c : ℝ) (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V) (hG : G.Connected),
      IsDelocalized G K → n₀ ≤ Fintype.card V →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        1 - 2 * (Fintype.card V : ℝ) ^ (-(3 / 2 : ℝ)) ≤
          (ssSampleMeasure hG (ssSampleBudget c (Fintype.card V) ε)).real
            {ω | |perronVec G ⬝ᵥ (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G)| ≤
              4 * K * ε * (maxDegreeNat G : ℝ) * Real.sqrt (Real.log (Fintype.card V : ℝ)) /
                Real.sqrt (c * (Fintype.card V : ℝ))} :=
  ⟨delocSampleThreshold K c, fun _ hG hdeloc hn _ hε0 hε ↦
    ssSparsifier_firstOrder_probReal_ge hG hdeloc hc hε0 hε hn⟩

end FirstOrderConcentration

/-! ### 2. Remainder Control via the Operator Norm -/

section RemainderControl

/-- Deterministic second-order resolvent remainder bound under the operator-norm event
`‖perturbationMatrix G H‖ ≤ 2 * ε * Δ(G) / √c` and spectral-gap condition
`8 * ε * Δ(G) / √c ≤ adjSpectralGap G`:
`0 ≤ (λ₁(A_H) - λ₁(A_G)) - v₁(G)ᵀ Φ v₁(G) ≤ 8 * ε ^ 2 * Δ(G) ^ 2 / (c * adjSpectralGap G)`. -/
theorem resolvent_adjSpectralRadius_remainder_le_of_opNorm_le
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (H : ResistorNetwork V)
    {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε)
    (hgap : 8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c ≤ adjSpectralGap G)
    (hΦ : ‖perturbationMatrix G H‖ ≤ 2 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c) :
    0 ≤ (networkAdjSpectralRadius H - G.adjSpectralRadius) -
          perronVec G ⬝ᵥ (perturbationMatrix G H *ᵥ perronVec G) ∧
      (networkAdjSpectralRadius H - G.adjSpectralRadius) -
          perronVec G ⬝ᵥ (perturbationMatrix G H *ᵥ perronVec G) ≤
        8 * ε ^ 2 * (maxDegreeNat G : ℝ) ^ 2 / (c * adjSpectralGap G) := by
  set Δ : ℝ := (maxDegreeNat G : ℝ)
  set δ : ℝ := adjSpectralGap G
  set Φ : Matrix V V ℝ := perturbationMatrix G H
  change ‖Φ‖ ≤ 2 * ε * Δ / Real.sqrt c at hΦ
  have hΔ_pos : 0 < Δ := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (one_le_maxDegreeNat hG))
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hδ_pos : 0 < δ := adjSpectralGap_pos hG
  have h2ε_pos : 0 < 2 * ε * Δ / Real.sqrt c := by positivity
  have htwo : 2 * (2 * ε * Δ / Real.sqrt c) = 4 * ε * Δ / Real.sqrt c := by ring
  have h4ε_le : 4 * ε * Δ / Real.sqrt c ≤ δ / 2 := by
    have h8 : 4 * ε * Δ / Real.sqrt c = (8 * ε * Δ / Real.sqrt c) / 2 := by ring
    rw [h8]; exact div_le_div_of_nonneg_right hgap (by norm_num)
  have hΦ_lt : ‖Φ‖ < δ / 2 := by linarith
  obtain ⟨hlo, hhi⟩ := resolvent_adjSpectralRadius_remainder_bounds hG H hΦ_lt
  change (networkAdjSpectralRadius H - G.adjSpectralRadius) -
      perronVec G ⬝ᵥ (Φ *ᵥ perronVec G) ≤
    ((Φ *ᵥ perronVec G) ⬝ᵥ (Φ *ᵥ perronVec G)) / (δ - 2 * ‖Φ‖) at hhi
  refine ⟨hlo, hhi.trans ?_⟩
  have hnum : (Φ *ᵥ perronVec G) ⬝ᵥ (Φ *ᵥ perronVec G) ≤ 4 * ε ^ 2 * Δ ^ 2 / c := by
    have hlp_v : ‖(WithLp.toLp 2 (perronVec G) : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        perronVec_dotProduct_self hG]
    have hlp_Φv : ‖(WithLp.toLp 2 (Φ *ᵥ perronVec G) : EuclideanSpace ℝ V)‖ ≤
        ‖Φ‖ * ‖(WithLp.toLp 2 (perronVec G) : EuclideanSpace ℝ V)‖ := by
      have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) Φ).le_opNorm (WithLp.toLp 2 (perronVec G))
      rwa [Matrix.l2_opNorm_toEuclideanCLM] at h
    have hsq1 : (Φ *ᵥ perronVec G) ⬝ᵥ (Φ *ᵥ perronVec G) ≤ ‖Φ‖ ^ 2 := by
      have hsq_lp : ‖(WithLp.toLp 2 (Φ *ᵥ perronVec G) : EuclideanSpace ℝ V)‖ ^ 2 ≤
          (‖Φ‖ * ‖(WithLp.toLp 2 (perronVec G) : EuclideanSpace ℝ V)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hlp_Φv 2
      rwa [mul_pow, hlp_v, mul_one, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsq_lp
    have hsq2 : ‖Φ‖ ^ 2 ≤ 4 * ε ^ 2 * Δ ^ 2 / c := by
      calc ‖Φ‖ ^ 2 ≤ (2 * ε * Δ / Real.sqrt c) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΦ 2
        _ = 4 * ε ^ 2 * Δ ^ 2 / c := by rw [div_pow, Real.sq_sqrt hc.le]; ring
    exact hsq1.trans hsq2
  have hden : δ / 2 ≤ δ - 2 * ‖Φ‖ := by linarith
  calc ((Φ *ᵥ perronVec G) ⬝ᵥ (Φ *ᵥ perronVec G)) / (δ - 2 * ‖Φ‖)
      ≤ (4 * ε ^ 2 * Δ ^ 2 / c) / (δ - 2 * ‖Φ‖) :=
        div_le_div_of_nonneg_right hnum (by linarith)
    _ ≤ (4 * ε ^ 2 * Δ ^ 2 / c) / (δ / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 8 * ε ^ 2 * Δ ^ 2 / (c * δ) := by field_simp [hc.ne', hδ_pos.ne']; ring

/-- **High-probability resolvent remainder bound (general sample budget)**:
for any connected simple graph `G` on `n = |V| ≥ 2` vertices (holding without requiring
delocalization), `4 ≤ c`, `0 < ε ≤ 1 / 2`, `8 * ε * Δ(G) / √c ≤ adjSpectralGap G`, and
`c * n * log n / ε ^ 2 ≤ q`, with probability at least `1 - 2 * n ^ (-1 / 2)`:
`0 ≤ (λ₁(A_H) - λ₁(A_G)) - v₁(G)ᵀ Φ v₁(G) ≤ 8 * ε ^ 2 * Δ(G) ^ 2 / (c * adjSpectralGap G)`. -/
theorem ssSparsifier_resolvent_remainder_probReal_ge_of_budget_le
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hgap : 8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c ≤ adjSpectralGap G) {q : ℕ}
    (hq : c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ)) :
    1 - 2 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (ssSampleMeasure hG q).real
        {ω | 0 ≤ (networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius) -
              perronVec G ⬝ᵥ (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G) ∧
          (networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius) -
              perronVec G ⬝ᵥ (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G) ≤
            8 * ε ^ 2 * (maxDegreeNat G : ℝ) ^ 2 / (c * adjSpectralGap G)} := by
  classical
  refine (ssSparsifier_opNorm_perturbation_probReal_ge_of_budget_le hG hc hε0 hε hq).trans
    (measureReal_mono fun ω hω ↦
      resolvent_adjSpectralRadius_remainder_le_of_opNorm_le hG (ssSparsifier hG ω)
        (by linarith) hε0 hgap hω)

/-- **High-probability resolvent remainder bound** at canonical sample budget
`q = ssSampleBudget c (Fintype.card V) ε` (holding for every connected graph without requiring
delocalization). -/
theorem ssSparsifier_resolvent_remainder_probReal_ge
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hgap : 8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c ≤ adjSpectralGap G) :
    1 - 2 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (ssSampleMeasure hG (ssSampleBudget c (Fintype.card V) ε)).real
        {ω | 0 ≤ (networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius) -
              perronVec G ⬝ᵥ (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G) ∧
          (networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius) -
              perronVec G ⬝ᵥ (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G) ≤
            8 * ε ^ 2 * (maxDegreeNat G : ℝ) ^ 2 / (c * adjSpectralGap G)} :=
  ssSparsifier_resolvent_remainder_probReal_ge_of_budget_le hG hc hε0 hε hgap
    (le_ssSampleBudget c (Fintype.card V) ε)

end RemainderControl

/-! ### 3. Main Delocalized Distortion Theorem and $d$-Regular Graph Corollary -/

section MainDelocalizedTheorem

private lemma probReal_inter_ge_of_discrete {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E₁ E₂ : Set Ω}
    {p₁ p₂ : ℝ} (h₁ : 1 - p₁ ≤ μ.real E₁) (h₂ : 1 - p₂ ≤ μ.real E₂) :
    1 - p₁ - p₂ ≤ μ.real (E₁ ∩ E₂) := by
  have hc₁ : μ.real E₁ᶜ ≤ p₁ := by
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]; linarith
  have hc₂ : μ.real E₂ᶜ ≤ p₂ := by
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]; linarith
  have hci : μ.real (E₁ ∩ E₂)ᶜ ≤ p₁ + p₂ := by
    rw [Set.compl_inter]
    exact (measureReal_union_le E₁ᶜ E₂ᶜ).trans (add_le_add hc₁ hc₂)
  rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hci
  linarith

private lemma one_sub_four_rpow_le {n : ℝ} (hn : 1 ≤ n) :
    1 - 4 * n ^ (-(1 / 2 : ℝ)) ≤ 1 - 2 * n ^ (-(1 / 2 : ℝ)) - 2 * n ^ (-(3 / 2 : ℝ)) := by
  linarith [Real.rpow_le_rpow_of_exponent_le hn (by norm_num : -(3 / 2 : ℝ) ≤ -(1 / 2 : ℝ))]

/-- **Delocalized adjacency spectral radius distortion bound (explicit variance-domination
condition, general sample budget)**: under `4 ≤ c`, `0 < ε ≤ 1 / 2`,
`8 * ε * Δ(G) / √c ≤ adjSpectralGap G`,
`2 * (2 * K ^ 2 + 1) * ε ≤ 3 * K * √c * √(n / log n)`, and `c * n * log n / ε ^ 2 ≤ q`,
with probability at least `1 - 2 * n ^ (-1 / 2) - 2 * n ^ (-3 / 2)`:
`|λ₁(A_H) - λ₁(A_G)| ≤ 4 * K * ε * Δ(G) * √(log n) / √(c * n) +
8 * ε ^ 2 * Δ(G) ^ 2 / (c * adjSpectralGap G)`. -/
theorem delocalized_adjSpectralRadius_distortion_probReal_ge_of_sqrt_div_log_of_budget_le
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {K : ℝ} (hdeloc : IsDelocalized G K)
    {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hgap : 8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c ≤ adjSpectralGap G)
    (hdom : 2 * (2 * K ^ 2 + 1) * ε ≤
      3 * K * Real.sqrt c *
        Real.sqrt ((Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ)))
    {q : ℕ} (hq : c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ)) :
    1 - 2 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) -
        2 * (Fintype.card V : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      (ssSampleMeasure hG q).real
        {ω | |networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius| ≤
          4 * K * ε * (maxDegreeNat G : ℝ) * Real.sqrt (Real.log (Fintype.card V : ℝ)) /
              Real.sqrt (c * (Fintype.card V : ℝ)) +
            8 * ε ^ 2 * (maxDegreeNat G : ℝ) ^ 2 / (c * adjSpectralGap G)} := by
  have hrem := ssSparsifier_resolvent_remainder_probReal_ge_of_budget_le hG hc hε0 hε hgap hq
  have hfo := ssSparsifier_firstOrder_probReal_ge_of_sqrt_div_log_of_budget_le hG hdeloc
    (by linarith) hε0 hdom hq
  refine (probReal_inter_ge_of_discrete hrem hfo).trans (measureReal_mono fun ω ⟨hR, hF⟩ ↦ ?_)
  set fo : ℝ := perronVec G ⬝ᵥ (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G)
  set R : ℝ := (networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius) - fo
  have hsplit :
      networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius = fo + R := by
    dsimp [R]; ring
  rw [Set.mem_ofPred_eq, hsplit]
  calc |fo + R| ≤ |fo| + |R| := abs_add_le fo R
    _ = |fo| + R := by rw [abs_of_nonneg hR.1]
    _ ≤ _ := add_le_add hF hR.2

/-- **Delocalized adjacency spectral radius distortion bound (general sample budget)**:
for any connected `K`-delocalized graph `G` with `delocSampleThreshold K c ≤ |V|`, `4 ≤ c`,
`0 < ε ≤ 1 / 2`, `8 * ε * Δ(G) / √c ≤ adjSpectralGap G`, and `c * n * log n / ε ^ 2 ≤ q`,
with probability at least `1 - 2 * n ^ (-1 / 2) - 2 * n ^ (-3 / 2)`:
`|λ₁(A_H) - λ₁(A_G)| ≤ 4 * K * ε * Δ(G) * √(log n) / √(c * n) +
8 * ε ^ 2 * Δ(G) ^ 2 / (c * adjSpectralGap G)`. -/
theorem delocalized_adjSpectralRadius_distortion_probReal_ge_of_budget_le
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {K : ℝ} (hdeloc : IsDelocalized G K)
    {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hgap : 8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c ≤ adjSpectralGap G)
    (hn : delocSampleThreshold K c ≤ Fintype.card V)
    {q : ℕ} (hq : c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ)) :
    1 - 2 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) -
        2 * (Fintype.card V : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      (ssSampleMeasure hG q).real
        {ω | |networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius| ≤
          4 * K * ε * (maxDegreeNat G : ℝ) * Real.sqrt (Real.log (Fintype.card V : ℝ)) /
              Real.sqrt (c * (Fintype.card V : ℝ)) +
            8 * ε ^ 2 * (maxDegreeNat G : ℝ) ^ 2 / (c * adjSpectralGap G)} :=
  delocalized_adjSpectralRadius_distortion_probReal_ge_of_sqrt_div_log_of_budget_le
    hG hdeloc hc hε0 hε hgap
    (le_sqrt_div_log_of_delocSampleThreshold_le
      (zero_lt_one.trans_le (one_le_of_isDelocalized hG hdeloc)) (by linarith) hε hn) hq

/-- **Delocalized adjacency spectral radius distortion bound** at canonical sample budget
`q = ssSampleBudget c (Fintype.card V) ε` with probability lower bound
`1 - 2 * n ^ (-1 / 2) - 2 * n ^ (-3 / 2)`. -/
theorem delocalized_adjSpectralRadius_distortion_probReal_ge
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {K : ℝ} (hdeloc : IsDelocalized G K)
    {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hgap : 8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c ≤ adjSpectralGap G)
    (hn : delocSampleThreshold K c ≤ Fintype.card V) :
    1 - 2 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) -
        2 * (Fintype.card V : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      (ssSampleMeasure hG (ssSampleBudget c (Fintype.card V) ε)).real
        {ω | |networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius| ≤
          4 * K * ε * (maxDegreeNat G : ℝ) * Real.sqrt (Real.log (Fintype.card V : ℝ)) /
              Real.sqrt (c * (Fintype.card V : ℝ)) +
            8 * ε ^ 2 * (maxDegreeNat G : ℝ) ^ 2 / (c * adjSpectralGap G)} :=
  delocalized_adjSpectralRadius_distortion_probReal_ge_of_budget_le hG hdeloc hc hε0 hε hgap hn
    (le_ssSampleBudget c (Fintype.card V) ε)

/-- **Delocalized adjacency spectral radius distortion bound (`1 - 4 * n ^ (-1 / 2)` form)** at
canonical sample budget `q = ssSampleBudget c (Fintype.card V) ε`. -/
theorem delocalized_adjSpectralRadius_distortion_probReal_ge_four
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {K : ℝ} (hdeloc : IsDelocalized G K)
    {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hgap : 8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c ≤ adjSpectralGap G)
    (hn : delocSampleThreshold K c ≤ Fintype.card V) :
    1 - 4 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (ssSampleMeasure hG (ssSampleBudget c (Fintype.card V) ε)).real
        {ω | |networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius| ≤
          4 * K * ε * (maxDegreeNat G : ℝ) * Real.sqrt (Real.log (Fintype.card V : ℝ)) /
              Real.sqrt (c * (Fintype.card V : ℝ)) +
            8 * ε ^ 2 * (maxDegreeNat G : ℝ) ^ 2 / (c * adjSpectralGap G)} :=
  (one_sub_four_rpow_le (Nat.one_le_cast.mpr Fintype.card_pos)).trans
    (delocalized_adjSpectralRadius_distortion_probReal_ge hG hdeloc hc hε0 hε hgap hn)

/-- For any `d`-regular graph on a nonempty finite vertex set, `maxDegreeNat G = d`. -/
theorem maxDegreeNat_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    maxDegreeNat G = d := by
  rw [maxDegreeNat_eq]
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv, hreg.degree_eq v]
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    exact (hreg.degree_eq v₀).symm.le.trans (G.degree_le_maxDegree v₀)

/-- For any connected `d`-regular graph on at least two vertices,
`adjSpectralGap G = (d : ℝ) - secondAdjEigenvalue G`. -/
theorem adjSpectralGap_of_isRegularOfDegree {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    adjSpectralGap G = (d : ℝ) - secondAdjEigenvalue G := by
  rw [adjSpectralGap_def, (eigenvectorDegreeGamma_of_isRegularOfDegree hG hreg).2.2.1]

/-- **$d$-regular delocalized distortion bound (general sample budget)**:
for any connected `d`-regular graph `G` on `n = |V| ≥ 2` vertices, `4 ≤ c`, `0 < ε ≤ 1 / 2`,
`8 * ε * d / √c ≤ adjSpectralGap G`, and `c * n * log n / ε ^ 2 ≤ q`, with probability at least
`1 - 4 * n ^ (-1 / 2)`:
`|λ₁(A_H) - λ₁(A_G)| ≤ 4 * ε * d * √(log n) / √(c * n) +
8 * ε ^ 2 * d ^ 2 / (c * adjSpectralGap G)`. -/
theorem regular_adjSpectralRadius_distortion_probReal_ge_of_budget_le
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hgap : 8 * ε * (d : ℝ) / Real.sqrt c ≤ adjSpectralGap G)
    {q : ℕ} (hq : c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ)) :
    1 - 4 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (ssSampleMeasure hG q).real
        {ω | |networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius| ≤
          4 * ε * (d : ℝ) * Real.sqrt (Real.log (Fintype.card V : ℝ)) /
              Real.sqrt (c * (Fintype.card V : ℝ)) +
            8 * ε ^ 2 * (d : ℝ) ^ 2 / (c * adjSpectralGap G)} := by
  have : Nonempty V := hG.nonempty
  have hmax : maxDegreeNat G = d := maxDegreeNat_eq_of_isRegularOfDegree hreg
  have hdeloc : IsDelocalized G 1 := isDelocalized_one_of_isRegularOfDegree hG hreg
  have hthresh : delocSampleThreshold 1 c ≤ Fintype.card V := by
    rw [delocSampleThreshold_one_eq_two hc]; exact Fintype.one_lt_card
  have hmain := (one_sub_four_rpow_le (Nat.one_le_cast.mpr Fintype.card_pos)).trans
    (delocalized_adjSpectralRadius_distortion_probReal_ge_of_budget_le hG hdeloc hc hε0 hε
      (by rwa [hmax]) hthresh hq)
  simpa only [hmax, mul_one] using hmain

/-- **$d$-regular delocalized distortion bound** at canonical sample budget
`q = ssSampleBudget c (Fintype.card V) ε`, valid unconditionally for every `n = |V| ≥ 2`. -/
theorem regular_adjSpectralRadius_distortion_probReal_ge
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hgap : 8 * ε * (d : ℝ) / Real.sqrt c ≤ adjSpectralGap G) :
    1 - 4 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (ssSampleMeasure hG (ssSampleBudget c (Fintype.card V) ε)).real
        {ω | |networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius| ≤
          4 * ε * (d : ℝ) * Real.sqrt (Real.log (Fintype.card V : ℝ)) /
              Real.sqrt (c * (Fintype.card V : ℝ)) +
            8 * ε ^ 2 * (d : ℝ) ^ 2 / (c * adjSpectralGap G)} :=
  regular_adjSpectralRadius_distortion_probReal_ge_of_budget_le hG hreg hc hε0 hε hgap
    (le_ssSampleBudget c (Fintype.card V) ε)

end MainDelocalizedTheorem

/-! ### 4. Resolvent Condition for Deterministic Graph Families and Non-Vacuity Benchmark -/

section ResolventFamilies

/-- Rearranged form of the resolvent condition for any connected graph `G` on `|V| ≥ 2` vertices
and `0 < c`: `8 * ε * Δ(G) / √c ≤ adjSpectralGap G ↔ ε ≤ √c * adjSpectralGap G / (8 * Δ(G))`. -/
theorem resolventCondition_iff {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c : ℝ} (hc : 0 < c) (ε : ℝ) :
    8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c ≤ adjSpectralGap G ↔
      ε ≤ Real.sqrt c * adjSpectralGap G / (8 * (maxDegreeNat G : ℝ)) := by
  have hΔ_pos : 0 < (maxDegreeNat G : ℝ) :=
    Nat.cast_pos.mpr (Nat.zero_lt_of_lt (one_le_maxDegreeNat hG))
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  rw [div_le_iff₀ hsc_pos, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Specialization of the resolvent condition to `c = 4`:
`8 * ε * Δ(G) / √4 ≤ adjSpectralGap G ↔ ε ≤ adjSpectralGap G / (4 * Δ(G))`. -/
theorem resolventCondition_four_iff {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (ε : ℝ) :
    8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt 4 ≤ adjSpectralGap G ↔
      ε ≤ adjSpectralGap G / (4 * (maxDegreeNat G : ℝ)) := by
  have hs4 : Real.sqrt 4 = 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  rw [resolventCondition_iff hG (by norm_num : (0 : ℝ) < 4) ε, hs4]
  have hΔ_ne : (maxDegreeNat G : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (one_le_maxDegreeNat hG))).ne'
  have hsimpl : 2 * adjSpectralGap G / (8 * (maxDegreeNat G : ℝ)) =
      adjSpectralGap G / (4 * (maxDegreeNat G : ℝ)) := by field_simp [hΔ_ne]; ring
  rw [hsimpl]

/-- **$d$-regular expander resolvent condition**: if `G` is a connected `d`-regular graph on
`|V| ≥ 2` vertices with `c₀ * d ≤ adjSpectralGap G`, then the `c = 4` resolvent threshold is at
least `c₀ / 4`, so every `ε ≤ c₀ / 4` satisfies `8 * ε * Δ(G) / √4 ≤ adjSpectralGap G`. -/
theorem resolventCondition_regular_expander {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {c₀ : ℝ} (hgap : c₀ * (d : ℝ) ≤ adjSpectralGap G) :
    c₀ / 4 ≤ adjSpectralGap G / (4 * (maxDegreeNat G : ℝ)) ∧
      ∀ {ε : ℝ}, ε ≤ c₀ / 4 →
        8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt 4 ≤ adjSpectralGap G := by
  have : Nonempty V := hG.nonempty
  have hmax : maxDegreeNat G = d := maxDegreeNat_eq_of_isRegularOfDegree hreg
  have hd_pos : 0 < (d : ℝ) := by
    rw [← hmax]; exact Nat.cast_pos.mpr (Nat.zero_lt_of_lt (one_le_maxDegreeNat hG))
  have hthresh : c₀ / 4 ≤ adjSpectralGap G / (4 * (maxDegreeNat G : ℝ)) := by
    rw [hmax]
    calc c₀ / 4 = (c₀ * (d : ℝ)) / (4 * (d : ℝ)) := by field_simp [hd_pos.ne']
      _ ≤ adjSpectralGap G / (4 * (d : ℝ)) :=
          div_le_div_of_nonneg_right hgap (by positivity)
  exact ⟨hthresh, fun hε ↦ (resolventCondition_four_iff hG _).mpr (hε.trans hthresh)⟩

/-- **$(d, \mu)$-spectral expander resolvent condition**: for any nontrivial
`G.IsSpectralExpander d μ`, `(d - μ) / (4 * d) ≤ adjSpectralGap G / (4 * Δ(G))`, so every
`ε ≤ (d - μ) / (4 * d)` satisfies `8 * ε * Δ(G) / √4 ≤ adjSpectralGap G`. -/
theorem resolventCondition_isSpectralExpander {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {d : ℕ} {μ : ℝ} (hG : G.IsSpectralExpander d μ) :
    ((d : ℝ) - μ) / (4 * (d : ℝ)) ≤ adjSpectralGap G / (4 * (maxDegreeNat G : ℝ)) ∧
      ∀ {ε : ℝ}, ε ≤ ((d : ℝ) - μ) / (4 * (d : ℝ)) →
        8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt 4 ≤ adjSpectralGap G := by
  classical
  have hconn := hG.connected
  have : Nonempty V := hconn.nonempty
  have hmax : maxDegreeNat G = d := maxDegreeNat_eq_of_isRegularOfDegree hG.isRegularOfDegree
  have hd_pos : 0 < (d : ℝ) := by
    rw [← hmax]; exact Nat.cast_pos.mpr (Nat.zero_lt_of_lt (one_le_maxDegreeNat hconn))
  have hgap : (((d : ℝ) - μ) / (d : ℝ)) * (d : ℝ) ≤ adjSpectralGap G := by
    rw [div_mul_cancel₀ _ hd_pos.ne']
    exact adjSpectralGap_ge_of_isSpectralExpander hG
  have hexp := resolventCondition_regular_expander hconn hG.isRegularOfDegree hgap
  have hsimpl : (((d : ℝ) - μ) / (d : ℝ)) / 4 = ((d : ℝ) - μ) / (4 * (d : ℝ)) := by ring
  rwa [hsimpl] at hexp

/-- **Sharp repaired $d$-regular Ramanujan resolvent condition for $d \ge 10$**:
for every nontrivial `d`-regular Ramanujan graph (`G.IsSpectralExpander d (2 * √(d - 1))`) with
`10 ≤ d`, every `ε ≤ 1 / 10` satisfies `8 * ε * Δ(G) / √4 ≤ adjSpectralGap G`. -/
theorem resolventCondition_ramanujan_of_ten_le {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {d : ℕ} (hd : 10 ≤ d)
    (hG : G.IsSpectralExpander d (2 * Real.sqrt ((d : ℝ) - 1)))
    {ε : ℝ} (hε : ε ≤ 1 / 10) :
    8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt 4 ≤ adjSpectralGap G :=
  (resolventCondition_four_iff hG.connected ε).mpr
    (hε.trans (adjSpectralGap_ramanujan_of_ten_le hd hG).2)

/-- **Failure of the $\varepsilon = 1 / 8$ Ramanujan resolvent condition at $d = 10$**:
on the connected $10$-regular Ramanujan Rook's graph `rooksGraphEightFour` ($K_8 \square K_4$),
`8 * (1 / 8) * Δ / √4 = 5 > 4 = adjSpectralGap rooksGraphEightFour`. -/
theorem not_resolventCondition_rooksGraphEightFour_one_eighth :
    ¬ (8 * (1 / 8 : ℝ) * (maxDegreeNat rooksGraphEightFour : ℝ) / Real.sqrt 4 ≤
        adjSpectralGap rooksGraphEightFour) := by
  rw [resolventCondition_four_iff connected_rooksGraphEightFour (1 / 8 : ℝ)]
  linarith [rooksGraphEightFour_ramanujan_counterexample.2.2.2.2.2]

/-- **Repaired $d$-regular Ramanujan resolvent condition for $d \ge 15$**:
for every nontrivial `d`-regular Ramanujan graph (`G.IsSpectralExpander d (2 * √(d - 1))`) with
`15 ≤ d`, every `ε ≤ 1 / 8` satisfies `8 * ε * Δ(G) / √4 ≤ adjSpectralGap G`. -/
theorem resolventCondition_ramanujan_of_fifteen_le {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {d : ℕ} (hd : 15 ≤ d)
    (hG : G.IsSpectralExpander d (2 * Real.sqrt ((d : ℝ) - 1)))
    {ε : ℝ} (hε : ε ≤ 1 / 8) :
    8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt 4 ≤ adjSpectralGap G :=
  (resolventCondition_four_iff hG.connected ε).mpr
    (hε.trans (adjSpectralGap_ramanujan_of_fifteen_le hd hG).2)

/-- **Star graph $K_{1, n-1}$ resolvent condition**: on `|V| ≥ 3` vertices,
`8 * ε * Δ(K_{1, n-1}) / √4 ≤ adjSpectralGap (K_{1, n-1}) ↔ ε ≤ 1 / (4 * √(|V| - 1))`. -/
theorem resolventCondition_starGraph_iff {V : Type*} [Fintype V] (r : V)
    (hcard : 3 ≤ Fintype.card V) (ε : ℝ) :
    8 * ε * (maxDegreeNat (SimpleGraph.starGraph r) : ℝ) / Real.sqrt 4 ≤
        adjSpectralGap (SimpleGraph.starGraph r) ↔
      ε ≤ 1 / (4 * Real.sqrt ((Fintype.card V : ℝ) - 1)) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [resolventCondition_four_iff (SimpleGraph.isTree_starGraph r).connected ε,
    resolventThreshold_starGraph r hcard]

/-- **Barbell graph $K_m\text{--}K_m$ sufficient resolvent condition ($\Theta(1 / m^2)$)**:
for `2 ≤ m` and `ε ≤ 1 / (4 * m ^ 2)`, the `c = 4` resolvent condition
`8 * ε * Δ(G) / √4 ≤ adjSpectralGap G` holds for `G = SimpleGraph.barbellGraph m 0 m`. -/
theorem resolventCondition_barbellGraph_of_le {m : ℕ} (hm : 2 ≤ m) {ε : ℝ}
    (hε : ε ≤ 1 / (4 * (m : ℝ) ^ 2)) :
    8 * ε * (maxDegreeNat (SimpleGraph.barbellGraph m 0 m) : ℝ) / Real.sqrt 4 ≤
      adjSpectralGap (SimpleGraph.barbellGraph m 0 m) := by
  have : Nontrivial (Fin m ⊕ Fin 0 ⊕ Fin m) :=
    ⟨⟨.inl ⟨0, by omega⟩, .inr (.inr ⟨0, by omega⟩), fun h ↦ by cases h⟩⟩
  exact (resolventCondition_four_iff
    (SimpleGraph.connected_barbellGraph (by omega) (by omega)) ε).mpr
    (hε.trans (resolventThreshold_barbellGraph_bounds hm).1)

/-- **Barbell graph $K_m\text{--}K_m$ necessary resolvent upper bound ($\Theta(1 / m^2)$)**:
for `2 ≤ m`, if `8 * ε * Δ(G) / √4 ≤ adjSpectralGap G` for `G = SimpleGraph.barbellGraph m 0 m`,
then `ε ≤ 3 / (4 * m ^ 2)`. -/
theorem le_of_resolventCondition_barbellGraph {m : ℕ} (hm : 2 ≤ m) {ε : ℝ}
    (hcond : 8 * ε * (maxDegreeNat (SimpleGraph.barbellGraph m 0 m) : ℝ) / Real.sqrt 4 ≤
      adjSpectralGap (SimpleGraph.barbellGraph m 0 m)) :
    ε ≤ 3 / (4 * (m : ℝ) ^ 2) := by
  have : Nontrivial (Fin m ⊕ Fin 0 ⊕ Fin m) :=
    ⟨⟨.inl ⟨0, by omega⟩, .inr (.inr ⟨0, by omega⟩), fun h ↦ by cases h⟩⟩
  exact ((resolventCondition_four_iff
    (SimpleGraph.connected_barbellGraph (by omega) (by omega)) ε).mp hcond).trans
    (resolventThreshold_barbellGraph_bounds hm).2

/-- **Intended-domain non-vacuity benchmark on the $32$-vertex Ramanujan Rook's graph
`rooksGraphEightFour` ($K_8 \square K_4$)**: at `c = 4` and `ε = 1 / 10`, the threshold condition
`delocSampleThreshold 1 4 ≤ 32`, the resolvent gap condition `8 * ε * Δ / √4 ≤ adjSpectralGap G`,
and strict positivity of the probability lower bound `1 / 5 < 1 - 4 * 32 ^ (-1 / 2)` all hold
simultaneously, instantiating the delocalized distortion bound with probability `> 1 / 5`. -/
theorem rooksGraphEightFour_delocalized_distortion_benchmark :
    let G := rooksGraphEightFour
    let hG := connected_rooksGraphEightFour
    let c : ℝ := 4
    let ε : ℝ := 1 / 10
    delocSampleThreshold 1 c ≤ Fintype.card (Fin 8 × Fin 4) ∧
      8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c ≤ adjSpectralGap G ∧
      (1 / 5 : ℝ) < 1 - 4 * (Fintype.card (Fin 8 × Fin 4) : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      1 - 4 * (Fintype.card (Fin 8 × Fin 4) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (ssSampleMeasure hG (ssSampleBudget c (Fintype.card (Fin 8 × Fin 4)) ε)).real
          {ω | |networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius| ≤
            4 * ε * (10 : ℝ) *
                Real.sqrt (Real.log (Fintype.card (Fin 8 × Fin 4) : ℝ)) /
                Real.sqrt (c * (Fintype.card (Fin 8 × Fin 4) : ℝ)) +
              8 * ε ^ 2 * (10 : ℝ) ^ 2 / (c * adjSpectralGap G)} := by
  intro G hG c ε
  have hcard : Fintype.card (Fin 8 × Fin 4) = 32 := by decide
  have hthresh : delocSampleThreshold 1 c ≤ Fintype.card (Fin 8 × Fin 4) := by
    rw [delocSampleThreshold_one_eq_two (by dsimp [c]; norm_num), hcard]; norm_num
  have hram := rooksGraphEightFour_ramanujan_counterexample.2.2.1.1
  have hgap : 8 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c ≤ adjSpectralGap G :=
    resolventCondition_ramanujan_of_ten_le (by norm_num) hram (by dsimp [ε]; norm_num)
  have hprob_gt : (1 / 5 : ℝ) < 1 - 4 * (Fintype.card (Fin 8 × Fin 4) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hcard, Nat.cast_ofNat, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    have hs32 : (5 : ℝ) < Real.sqrt 32 := by
      have hs25 : (5 : ℝ) = Real.sqrt 25 := by
        rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
      rw [hs25]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hinv : 4 * (Real.sqrt 32)⁻¹ < 4 / 5 := by
      rw [← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 5)]
      linarith
    linarith
  have hgap10 : 8 * ε * (10 : ℝ) / Real.sqrt c ≤ adjSpectralGap G := by
    simpa only [G, maxDegreeNat_rooksGraphEightFour, Nat.cast_ofNat] using hgap
  exact ⟨hthresh, hgap, hprob_gt,
    regular_adjSpectralRadius_distortion_probReal_ge hG isRegularOfDegree_rooksGraphEightFour
      (by dsimp [c]; norm_num) (by dsimp [ε]; norm_num) (by dsimp [ε]; norm_num) hgap10⟩

end ResolventFamilies

end Papers.arxiv_2606_07459
