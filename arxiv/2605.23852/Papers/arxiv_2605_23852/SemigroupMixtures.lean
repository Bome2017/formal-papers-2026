module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Xu, Vinayak Jagadish, "Convexity and
   non-Markovianity of Weyl Maps", arXiv:2605.23852 (v1), https://arxiv.org/abs/2605.23852.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.GroupTheory.SpecificGroups.WeylHeisenbergTorsion.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2605_23852.PhaseSpaceSubgroups
public import Papers.arxiv_2605_23852.WeylMaps
public import Papers.arxiv_2605_23852.Semigroups

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex Mixtures of Isotropic Weyl Semigroups and Eternal Non-Markovianity

Formalization of convex combinations $\tilde{\mathcal{E}}(t) = \sum_{k=1}^N x_k
\mathcal{E}_{\mathrm{iso}}^{(k)}(t)$ of $N$ isotropic Weyl Markovian semigroups associated with
additive subgroups $G_k \le \mathbb{Z}_d \times \mathbb{Z}_d$ of uniform order $|G_k| = K \ge 2$,
spectral decomposition via the dual weight sum $X_u = \sum_{k=1}^N x_k \mathbb{I}_{G_k^\perp}(u)$,
the nonnegative overlap gap $M(u, t)$ supported on $S_{\mathrm{int}} = \bigcup_{i \neq j}
(G_i^\perp \cap G_j^\perp)$, exact GKLS decay-rate formulas for uncovered and covered channels,
and sharp criteria for eternal non-Markovianity (ENM).

## Main declarations

- `Papers.arxiv_2605_23852.mixWeights`, `Papers.arxiv_2605_23852.mixWeightsDeriv`,
  `Papers.arxiv_2605_23852.mixWeylMap`,
  `Papers.arxiv_2605_23852.mixWeylMap_eq_sum_isoWeylMap`,
  `Papers.arxiv_2605_23852.mixWeylMap_isCPTP`,
  `Papers.arxiv_2605_23852.hasDerivAt_mixWeights`:
  convex-mixture probability weights, time derivatives, CPTP Weyl dynamical maps, and
  differentiability.
- `Papers.arxiv_2605_23852.dualWeightSum`,
  `Papers.arxiv_2605_23852.dualWeightSum_zero`,
  `Papers.arxiv_2605_23852.dualWeightSum_nonneg`,
  `Papers.arxiv_2605_23852.dualWeightSum_le_one`,
  `Papers.arxiv_2605_23852.weylEigenvalue_mixWeights`,
  `Papers.arxiv_2605_23852.weylEigenvalue_mixWeights_pos`:
  dual-subgroup weight sum $X_u \in [0, 1]$ and exact positive-real eigenvalues
  $\tilde{\lambda}_u(t) = X_u + (1 - X_u)e^{-ct}$.
- `Papers.arxiv_2605_23852.rateAuxFunc`,
  `Papers.arxiv_2605_23852.rateAuxFunc_zero`,
  `Papers.arxiv_2605_23852.rateAuxFunc_strictAntiOn_div`,
  `Papers.arxiv_2605_23852.rateAuxFunc_sum_le`,
  `Papers.arxiv_2605_23852.sum_rateAuxFunc_gt_of_pos`:
  auxiliary rate function $f(y) = cy / (y + (1 - y)e^{-ct})$, strict monotonicity of $f(y)/y$,
  subadditivity on $[0, 1]$, and strict super-additivity above $c$ for $N \ge 2$.
- `Papers.arxiv_2605_23852.dualOverlapSet`,
  `Papers.arxiv_2605_23852.overlapGap`,
  `Papers.arxiv_2605_23852.overlapGap_nonneg`,
  `Papers.arxiv_2605_23852.overlapGap_eq_zero_of_not_mem`,
  `Papers.arxiv_2605_23852.overlapGap_pos_of_mem`:
  dual intersection set $S_{\mathrm{int}}$ and nonnegative overlap gap $M(u, t)$ vanishing
  outside $S_{\mathrm{int}}$ and strictly positive on $S_{\mathrm{int}}$ for $t > 0$.
- `Papers.arxiv_2605_23852.decayRate_mixWeights_uncovered`,
  `Papers.arxiv_2605_23852.decayRate_mixWeights_covered`,
  `Papers.arxiv_2605_23852.decayRate_mixWeights_unique_covered`:
  exact GKLS decay rates $\gamma_\alpha(t)$ for uncovered, general, and uniquely covered channels.
- `Papers.arxiv_2605_23852.theorem2_repaired`,
  `Papers.arxiv_2605_23852.theorem2_of_pairwise_disjoint_duals`,
  `Papers.arxiv_2605_23852.theorem2_of_prime_dim`,
  `Papers.arxiv_2605_23852.qubitPauliSubgroups`,
  `Papers.arxiv_2605_23852.theorem2_qubit_pauli_witness`,
  `Papers.arxiv_2605_23852.counterexampleSubgroups`,
  `Papers.arxiv_2605_23852.theorem2_unrepaired_counterexample`:
  repaired eternal non-Markovianity theorem, unconditional corollaries for pairwise-trivial dual
  intersections and prime dimensions, and a dimension-$4$ counterexample to the un-repaired bound.

## Source correspondence

Corresponds to `Final.tex` (`arXiv:2605.23852v1`, Section IV.B
and Appendix F):
- Eq. `\eqref{cc-n-Weyl-semigroups}`: `mixWeights`, `mixWeylMap`, `mixWeylMap_eq_sum_isoWeylMap`,
  `mixWeylMap_isCPTP`.
- `\label{sec:AppendixE}` (Eqs. `\eqref{eig:mixtures}`–`\eqref{Eq:N_strict_bound}`):
  - Eqs. `\eqref{eig:mixtures}`–`\eqref{D_sign}`: `dualWeightSum`, `weylEigenvalue_mixWeights`,
    `weylEigenvalue_mixWeights_pos`, `rateAuxFunc`.
  - Eqs. `\eqref{subadditive_property}`–`\eqref{eq:gamma_rigorous}`:
    `rateAuxFunc_strictAntiOn_div`, `rateAuxFunc_sum_le`, `sum_rateAuxFunc_gt_of_pos`,
    `dualOverlapSet`, `overlapGap`, `overlapGap_nonneg`, `overlapGap_eq_zero_of_not_mem`,
    `overlapGap_pos_of_mem`, `decayRate_mixWeights_uncovered`.
  - Eqs. `\eqref{decay_case2}`–`\eqref{simplify_decay_rate}`: `decayRate_mixWeights_covered`,
    `decayRate_mixWeights_unique_covered`.
- `\label{Thm:General_NM_Overlap}` and `\label{rem:compare_with_pauli_mixture}`:
  `theorem2_repaired`, `theorem2_of_pairwise_disjoint_duals`, `theorem2_of_prime_dim`,
  `theorem2_qubit_pauli_witness`, `theorem2_unrepaired_counterexample`.

## Formalization Notes

- In `arXiv:2605.23852v1` (Section IV.B, and Appendix F,
  `\label{sec:AppendixE}` Case 1(ii)), it is stated that any convex mixture of $N$ distinct
  isotropic Weyl semigroups of uniform subgroup order $K \ge 2$ is eternally non-Markovian
  whenever $2 \le N < \min\{(d^2 - 1)/(K - 1), \mathcal{N}(K)\}$. The proof in Appendix F
  Case 1(ii) relies on choosing an uncovered channel $\alpha \notin \bigcup_{k=1}^N G_k$ that
  is symplectically orthogonal to $S_{\mathrm{int}} = \bigcup_{i \neq j} (G_i^\perp \cap G_j^\perp)$
  (so $\omega^{-\alpha \wedge u} = 1$ for all $u \in S_{\mathrm{int}}$). When dual overlaps are
  nontrivial, $S_{\mathrm{int}}^\perp$ can lie inside $\bigcup_{k=1}^N G_k$: for $d = 4$, $K = 4$,
  $N = 3$ with $G_1 = \langle (1, 0) \rangle$, $G_2 = \langle (1, 2) \rangle$, and
  $G_3 = \langle (2, 0), (0, 2) \rangle$, the bound $2 \le 3 < \min\{5, 7\} = 5$ holds, yet
  $S_{\mathrm{int}} = \{(0, 0), (2, 0)\}$ satisfies $S_{\mathrm{int}}^\perp =
  \mathbb{Z}_4 \times 2\mathbb{Z}_4 = \bigcup_{k=1}^3 G_k$, and for uniform weights $x_k = 1/3$
  and $c = 1$ all decay rates $\gamma_\alpha(t)$ are nonnegative
  (`theorem2_unrepaired_counterexample`).
  Adding the existence of $\alpha \in S_{\mathrm{int}}^\perp \setminus \bigcup_{k=1}^N G_k$
  repairs the theorem (`theorem2_repaired`), and this condition holds unconditionally whenever
  the dual subgroups intersect trivially (`theorem2_of_pairwise_disjoint_duals`), in particular
  for all prime dimensions $d$ with $K = d$ and $2 \le N < d + 1$ (`theorem2_of_prime_dim`).
- In Appendix F (`\eqref{eq:gamma_rigorous}` and `\eqref{simplify_decay_rate}`), the overlap sum
  $\sum_{u \neq 0} \omega^{-\alpha \wedge u} M(u, t)$ is written as
  $\sum_{u \in S_{\mathrm{int}}} \omega^{-\alpha \wedge u} M(u, t)$. Because $0 \in G_i^\perp \cap
  G_j^\perp$ for all $i \neq j$ and $M(0, t) = \sum_{k=1}^N f(x_k) - c$, the $u = 0$ contribution
  is already separated as $c - \sum_{k=1}^N f(x_k)$, so the remaining sum ranges over nonzero
  overlap elements $u \in S_{\mathrm{int}} \setminus \{0\}$.
-/

@[expose] public section

namespace Papers.arxiv_2605_23852

/-! ### 1. Convex mixtures of isotropic Weyl semigroups -/

section MixtureDefinitions

/-- Probability weight vector on `PhaseSpace d` for a convex combination of $N$ isotropic Weyl
semigroups associated with subgroups `G k` of uniform order `K` and rate `c`. -/
noncomputable def mixWeights (d K N : ℕ) (G : Fin N → AddSubgroup (PhaseSpace d))
    (x : Fin N → ℝ) (c t : ℝ) : PhaseSpace d → ℝ :=
  fun u ↦ ∑ k : Fin N, x k * isoWeights d (G k) (isoSemigroupParam K c t) u

/-- Definitional expansion of `mixWeights`. -/
theorem mixWeights_def (d K N : ℕ) (G : Fin N → AddSubgroup (PhaseSpace d))
    (x : Fin N → ℝ) (c t : ℝ) :
    mixWeights d K N G x c t =
      fun u ↦ ∑ k : Fin N, x k * isoWeights d (G k) (isoSemigroupParam K c t) u := rfl

/-- Pointwise evaluation of `mixWeights` on a phase-space index `u`. -/
@[simp, grind =]
theorem mixWeights_apply (d K N : ℕ) (G : Fin N → AddSubgroup (PhaseSpace d))
    (x : Fin N → ℝ) (c t : ℝ) (u : PhaseSpace d) :
    mixWeights d K N G x c t u =
      ∑ k : Fin N, x k * isoWeights d (G k) (isoSemigroupParam K c t) u := rfl

/-- Total probability mass of `mixWeights d K N G x c t` equals `1` when each subgroup has
cardinality at least `2` and the mixing coefficients sum to `1`. -/
theorem sum_mixWeights (d K N : ℕ) [NeZero d] (G : Fin N → AddSubgroup (PhaseSpace d))
    (hG : ∀ k : Fin N, 2 ≤ Nat.card (G k)) {x : Fin N → ℝ}
    (hx1 : ∑ k : Fin N, x k = 1) (c t : ℝ) :
    ∑ u : PhaseSpace d, mixWeights d K N G x c t u = 1 := by
  simp_rw [mixWeights_apply]
  rw [Finset.sum_comm]
  have hterm : ∀ k : Fin N,
      (∑ u : PhaseSpace d, x k * isoWeights d (G k) (isoSemigroupParam K c t) u) = x k := by
    intro k
    rw [← Finset.mul_sum, sum_isoWeights d (hG k), mul_one]
  simp_rw [hterm, hx1]

/-- Time-derivative weight vector on `PhaseSpace d` associated with `mixWeights d K N G x c t`. -/
noncomputable def mixWeightsDeriv (d K N : ℕ) (G : Fin N → AddSubgroup (PhaseSpace d))
    (x : Fin N → ℝ) (c t : ℝ) : PhaseSpace d → ℝ :=
  fun u ↦ ∑ k : Fin N,
    x k * isoWeightsDeriv d (G k) (((K : ℝ) - 1) / (K : ℝ) * (c * Real.exp (-c * t))) u

/-- Definitional expansion of `mixWeightsDeriv`. -/
theorem mixWeightsDeriv_def (d K N : ℕ) (G : Fin N → AddSubgroup (PhaseSpace d))
    (x : Fin N → ℝ) (c t : ℝ) :
    mixWeightsDeriv d K N G x c t =
      fun u ↦ ∑ k : Fin N,
        x k * isoWeightsDeriv d (G k) (((K : ℝ) - 1) / (K : ℝ) * (c * Real.exp (-c * t))) u :=
  rfl

/-- Pointwise evaluation of `mixWeightsDeriv` on a phase-space index `u`. -/
@[simp, grind =]
theorem mixWeightsDeriv_apply (d K N : ℕ) (G : Fin N → AddSubgroup (PhaseSpace d))
    (x : Fin N → ℝ) (c t : ℝ) (u : PhaseSpace d) :
    mixWeightsDeriv d K N G x c t u =
      ∑ k : Fin N,
        x k * isoWeightsDeriv d (G k) (((K : ℝ) - 1) / (K : ℝ) * (c * Real.exp (-c * t))) u :=
  rfl

/-- Convex combination $\tilde{\mathcal{E}}(t)$ of $N$ isotropic Weyl semigroups. -/
noncomputable def mixWeylMap (d K N : ℕ) [NeZero d] (G : Fin N → AddSubgroup (PhaseSpace d))
    (x : Fin N → ℝ) (c t : ℝ) : Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ) :=
  weylMap d (mixWeights d K N G x c t)

/-- Definitional expansion of `mixWeylMap`. -/
theorem mixWeylMap_def (d K N : ℕ) [NeZero d] (G : Fin N → AddSubgroup (PhaseSpace d))
    (x : Fin N → ℝ) (c t : ℝ) :
    mixWeylMap d K N G x c t = weylMap d (mixWeights d K N G x c t) := rfl

private lemma weylMap_sum {ι : Type*} (d : ℕ) [NeZero d] (s : Finset ι)
    (p : ι → ZMod d × ZMod d → ℝ) :
    weylMap d (∑ i ∈ s, p i) = ∑ i ∈ s, weylMap d (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext ρ i j
    simp [weylMap_apply, Matrix.sum_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, weylMap_add, ih]

/-- Expansion of `mixWeylMap` as the linear combination $\sum_{k=1}^N x_k
\mathcal{E}_{\mathrm{iso}}^{(k)}(t)$ of isotropic Weyl semigroups. -/
theorem mixWeylMap_eq_sum_isoWeylMap (d K N : ℕ) [NeZero d]
    (G : Fin N → AddSubgroup (PhaseSpace d)) (x : Fin N → ℝ) (c t : ℝ) :
    mixWeylMap d K N G x c t =
      ∑ k : Fin N, x k • isoWeylMap d (G k) (isoSemigroupParam K c) t := by
  have hw : mixWeights d K N G x c t =
      ∑ k : Fin N, x k • isoWeights d (G k) (isoSemigroupParam K c t) := by
    ext u
    simp [mixWeights_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [mixWeylMap_def, hw, weylMap_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [weylMap_smul, isoWeylMap_def]

private lemma isoSemigroupParam_nonneg (K : ℕ) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    0 ≤ isoSemigroupParam K c t := by
  rw [isoSemigroupParam_def]
  have hfac : 0 ≤ ((K : ℝ) - 1) / (K : ℝ) := by
    rcases K with _ | _ | K
    · simp
    · simp
    · have h1 : (0 : ℝ) ≤ ((K + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
      exact div_nonneg h1 (Nat.cast_nonneg _)
  have hexp : Real.exp (-c * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  exact mul_nonneg hfac (sub_nonneg.mpr hexp)

private lemma isoSemigroupParam_le_one (K : ℕ) (t : ℝ) (c : ℝ) :
    isoSemigroupParam K c t ≤ 1 := by
  rw [isoSemigroupParam_def]
  have hfac : ((K : ℝ) - 1) / (K : ℝ) ≤ 1 := by
    rcases K with _ | K
    · simp
    · have hpos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K)
      rw [div_le_one hpos]
      linarith
  have hfac0 : 0 ≤ ((K : ℝ) - 1) / (K : ℝ) := by
    rcases K with _ | K
    · simp
    · have h1 : (0 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
      exact div_nonneg h1 (Nat.cast_nonneg _)
  have hexp0 : 0 ≤ Real.exp (-c * t) := (Real.exp_pos _).le
  by_cases h1 : 0 ≤ 1 - Real.exp (-c * t)
  · calc (((K : ℝ) - 1) / (K : ℝ)) * (1 - Real.exp (-c * t))
        ≤ 1 * 1 := mul_le_mul hfac (by linarith) h1 zero_le_one
      _ = 1 := one_mul 1
  · push Not at h1
    have hneg : (((K : ℝ) - 1) / (K : ℝ)) * (1 - Real.exp (-c * t)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hfac0 h1.le
    linarith

/-- Complete positivity and trace preservation of `mixWeylMap d K N G x c t` for `0 ≤ c`, `0 ≤ t`,
nonnegative normalized mixing weights `x`, and subgroups of order at least `2`. -/
theorem mixWeylMap_isCPTP (d K N : ℕ) [NeZero d] (G : Fin N → AddSubgroup (PhaseSpace d))
    (hG : ∀ k : Fin N, 2 ≤ Nat.card (G k)) {x : Fin N → ℝ} (hx0 : ∀ k : Fin N, 0 ≤ x k)
    (hx1 : ∑ k : Fin N, x k = 1) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    Matrix.IsCPTP (mixWeylMap d K N G x c t) := by
  refine weylMap_isCPTP d (fun u ↦ ?_) (sum_mixWeights d K N G hG hx1 c t)
  rw [mixWeights_apply]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hx0 k) ?_
  have hcptp := isoWeylMap_isCPTP d (hG k) (isoSemigroupParam_nonneg K hc ht)
    (isoSemigroupParam_le_one K t c)
  rw [isoWeylMap_def, weylMap_isCPTP_iff] at hcptp
  exact hcptp.1 u

private lemma hasDerivAt_sum_finset {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) {f : ι → ℝ → F} {f' : ι → F} {t : ℝ}
    (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t :=
  (HasDerivAt.sum (u := s) h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (Finset.sum_apply x s f).symm)

private lemma hasDerivAt_isoSemigroupParam_aux (K : ℕ) (c t : ℝ) :
    HasDerivAt (fun s ↦ isoSemigroupParam K c s)
      (((K : ℝ) - 1) / (K : ℝ) * (c * Real.exp (-c * t))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
    simpa using (hasDerivAt_id t).const_mul (-c)
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-c * s)) (c * Real.exp (-c * t)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub h1.exp using 1
    ring
  have hfun : (fun s ↦ isoSemigroupParam K c s) =
      fun s ↦ ((K : ℝ) - 1) / (K : ℝ) * (1 - Real.exp (-c * s)) :=
    funext fun s ↦ isoSemigroupParam_def K c s
  rw [hfun]
  exact h2.const_mul (((K : ℝ) - 1) / (K : ℝ))

/-- Componentwise differentiability of `mixWeights d K N G x c s u` with respect to time `s`,
with derivative `mixWeightsDeriv d K N G x c t u`. -/
theorem hasDerivAt_mixWeights (d K N : ℕ) (G : Fin N → AddSubgroup (PhaseSpace d))
    (x : Fin N → ℝ) (c t : ℝ) (u : PhaseSpace d) :
    HasDerivAt (fun s ↦ mixWeights d K N G x c s u) (mixWeightsDeriv d K N G x c t u) t := by
  have hfun : (fun s ↦ mixWeights d K N G x c s u) =
      fun s ↦ ∑ k : Fin N, x k * isoWeights d (G k) (isoSemigroupParam K c s) u :=
    funext fun s ↦ mixWeights_apply d K N G x c s u
  rw [hfun, mixWeightsDeriv_apply]
  refine hasDerivAt_sum_finset Finset.univ fun k _ ↦ ?_
  exact (hasDerivAt_isoWeights d (G k) (hasDerivAt_isoSemigroupParam_aux K c t) u).const_mul (x k)

end MixtureDefinitions

/-! ### 2. Dual weight sum and spectral decomposition -/

section DualWeightSpectrum

/-- Dual-subgroup weight sum $X_u = \sum_{k=1}^N x_k \mathbb{I}_{G_k^\perp}(u)$ measuring the
total mixing weight of constituents whose symplectic dual contains $u$. -/
noncomputable def dualWeightSum (d N : ℕ) (G : Fin N → AddSubgroup (PhaseSpace d))
    (x : Fin N → ℝ) (u : PhaseSpace d) : ℝ := by
  classical
  exact ∑ k : Fin N, if u ∈ sympDual (G k) then x k else 0

/-- Definitional expansion of `dualWeightSum`. -/
theorem dualWeightSum_def (d N : ℕ) (G : Fin N → AddSubgroup (PhaseSpace d))
    (x : Fin N → ℝ) (u : PhaseSpace d) :
    dualWeightSum d N G x u =
      (by classical exact ∑ k : Fin N, if u ∈ sympDual (G k) then x k else 0) := rfl

/-- Evaluation of `dualWeightSum` using an explicit `Decidable` instance. -/
theorem dualWeightSum_eq_sum_ite (d N : ℕ) (G : Fin N → AddSubgroup (PhaseSpace d))
    (x : Fin N → ℝ) (u : PhaseSpace d) [∀ k : Fin N, Decidable (u ∈ sympDual (G k))] :
    dualWeightSum d N G x u = ∑ k : Fin N, if u ∈ sympDual (G k) then x k else 0 := by
  classical
  rw [dualWeightSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> rfl

/-- At $u = 0$, $X_0 = 1$ whenever the mixing weights sum to `1`. -/
@[simp]
theorem dualWeightSum_zero (d N : ℕ) (G : Fin N → AddSubgroup (PhaseSpace d))
    {x : Fin N → ℝ} (hx1 : ∑ k : Fin N, x k = 1) :
    dualWeightSum d N G x 0 = 1 := by
  classical
  rw [dualWeightSum_def]
  have hterm : ∀ k : Fin N, (if (0 : PhaseSpace d) ∈ sympDual (G k) then x k else 0) = x k := by
    intro k
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (sympDual (G k)).zero_mem)
  simp_rw [hterm, hx1]

/-- Nonnegativity of `dualWeightSum d N G x u` when all mixing weights are nonnegative. -/
theorem dualWeightSum_nonneg (d N : ℕ) (G : Fin N → AddSubgroup (PhaseSpace d))
    {x : Fin N → ℝ} (hx0 : ∀ k : Fin N, 0 ≤ x k) (u : PhaseSpace d) :
    0 ≤ dualWeightSum d N G x u := by
  classical
  rw [dualWeightSum_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · exact hx0 k
  · exact le_rfl

/-- Upper bound `dualWeightSum d N G x u ≤ 1` for nonnegative normalized mixing weights. -/
theorem dualWeightSum_le_one (d N : ℕ) (G : Fin N → AddSubgroup (PhaseSpace d))
    {x : Fin N → ℝ} (hx0 : ∀ k : Fin N, 0 ≤ x k) (hx1 : ∑ k : Fin N, x k = 1)
    (u : PhaseSpace d) :
    dualWeightSum d N G x u ≤ 1 := by
  classical
  rw [dualWeightSum_def, ← hx1]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hx0 k

/-- Symmetry of `dualWeightSum` under phase-space negation: $X_{-u} = X_u$. -/
theorem dualWeightSum_neg (d N : ℕ) (G : Fin N → AddSubgroup (PhaseSpace d))
    (x : Fin N → ℝ) (u : PhaseSpace d) :
    dualWeightSum d N G x (-u) = dualWeightSum d N G x u := by
  classical
  simp only [dualWeightSum_def, neg_mem_iff]

private lemma weylEigenvalue_sum {ι : Type*} (d : ℕ) [NeZero d] (s : Finset ι)
    (p : ι → ZMod d × ZMod d → ℝ) (v : ZMod d × ZMod d) :
    weylEigenvalue d (∑ i ∈ s, p i) v = ∑ i ∈ s, weylEigenvalue d (p i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, weylEigenvalue_def]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, weylEigenvalue_add, ih]

/-- Exact spectral formula $\tilde{\lambda}_u(t) = X_u + (1 - X_u)e^{-ct}$ for `mixWeights`
when all constituent subgroups have uniform order `K ≥ 2` and `∑ k, x k = 1`. -/
theorem weylEigenvalue_mixWeights (d K N : ℕ) [NeZero d]
    (G : Fin N → AddSubgroup (PhaseSpace d)) {x : Fin N → ℝ} (hx1 : ∑ k : Fin N, x k = 1)
    (hK : 2 ≤ K) (hcard : ∀ k : Fin N, Nat.card (G k) = K) (c t : ℝ) (u : PhaseSpace d) :
    weylEigenvalue d (mixWeights d K N G x c t) u =
      ((dualWeightSum d N G x u +
        (1 - dualWeightSum d N G x u) * Real.exp (-c * t) : ℝ) : ℂ) := by
  classical
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK1 : (K : ℂ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hr : (K : ℝ) - 1 ≠ 0 := by linarith
    exact_mod_cast hr
  have hw : mixWeights d K N G x c t =
      ∑ k : Fin N, x k • isoWeights d (G k) (isoSemigroupParam K c t) := by
    ext v
    simp [mixWeights_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hw, weylEigenvalue_sum]
  have hterm : ∀ k : Fin N,
      weylEigenvalue d (x k • isoWeights d (G k) (isoSemigroupParam K c t)) u =
        ((if u ∈ sympDual (G k) then x k else 0 : ℝ) : ℂ) *
          (1 - (Real.exp (-c * t) : ℂ)) + (x k : ℂ) * (Real.exp (-c * t) : ℂ) := by
    intro k
    have hGk : 2 ≤ Nat.card (G k) := hcard k ▸ hK
    rw [weylEigenvalue_smul, weylEigenvalue_isoWeights d hGk (isoSemigroupParam K c t) u]
    split_ifs with hu
    · push_cast
      ring
    · rw [hcard k, isoSemigroupParam_def]
      push_cast
      field_simp [hK0, hK1]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum,
    ← dualWeightSum_eq_sum_ite, hx1]
  push_cast
  ring

/-- Strictly positive real part of every Weyl eigenvalue $\tilde{\lambda}_u(t)$ of `mixWeights`
for nonnegative normalized mixing weights and uniform subgroup order `K ≥ 2`. -/
theorem weylEigenvalue_mixWeights_pos (d K N : ℕ) [NeZero d]
    (G : Fin N → AddSubgroup (PhaseSpace d)) {x : Fin N → ℝ}
    (hx0 : ∀ k : Fin N, 0 ≤ x k) (hx1 : ∑ k : Fin N, x k = 1)
    (hK : 2 ≤ K) (hcard : ∀ k : Fin N, Nat.card (G k) = K) (c t : ℝ) (u : PhaseSpace d) :
    0 < (weylEigenvalue d (mixWeights d K N G x c t) u).re := by
  rw [weylEigenvalue_mixWeights d K N G hx1 hK hcard c t u, Complex.ofReal_re]
  have hX0 : 0 ≤ dualWeightSum d N G x u := dualWeightSum_nonneg d N G hx0 u
  have hX1 : dualWeightSum d N G x u ≤ 1 := dualWeightSum_le_one d N G hx0 hx1 u
  have hexp : 0 < Real.exp (-c * t) := Real.exp_pos _
  rcases eq_or_lt_of_le hX0 with h0 | hpos
  · rw [← h0]
    linarith
  · have hrem : 0 ≤ (1 - dualWeightSum d N G x u) * Real.exp (-c * t) :=
      mul_nonneg (sub_nonneg.mpr hX1) hexp.le
    linarith

/-- Non-vanishing of every Weyl eigenvalue $\tilde{\lambda}_u(t)$ of `mixWeights`. -/
theorem weylEigenvalue_mixWeights_ne_zero (d K N : ℕ) [NeZero d]
    (G : Fin N → AddSubgroup (PhaseSpace d)) {x : Fin N → ℝ}
    (hx0 : ∀ k : Fin N, 0 ≤ x k) (hx1 : ∑ k : Fin N, x k = 1)
    (hK : 2 ≤ K) (hcard : ∀ k : Fin N, Nat.card (G k) = K) (c t : ℝ) (u : PhaseSpace d) :
    weylEigenvalue d (mixWeights d K N G x c t) u ≠ 0 := by
  intro h0
  have hpos := weylEigenvalue_mixWeights_pos d K N G hx0 hx1 hK hcard c t u
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Time-local master equation satisfied by the convex mixture `mixWeylMap d K N G x c`. -/
theorem hasDerivAt_mixWeylMap_eq_weylGenerator (d K N : ℕ) [NeZero d]
    (G : Fin N → AddSubgroup (PhaseSpace d)) {x : Fin N → ℝ}
    (hx0 : ∀ k : Fin N, 0 ≤ x k) (hx1 : ∑ k : Fin N, x k = 1)
    (hK : 2 ≤ K) (hcard : ∀ k : Fin N, Nat.card (G k) = K) (c t : ℝ)
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    HasDerivAt (fun s ↦ mixWeylMap d K N G x c s ρ)
      (weylGenerator d (decayRate d (mixWeights d K N G x c t) (mixWeightsDeriv d K N G x c t))
        (mixWeylMap d K N G x c t ρ)) t := by
  have hG : ∀ k : Fin N, 2 ≤ Nat.card (G k) := fun k ↦ hcard k ▸ hK
  exact hasDerivAt_weylMap_eq_weylGenerator_of_sum_eq_one d
    (hasDerivAt_mixWeights d K N G x c t)
    (fun s ↦ sum_mixWeights d K N G hG hx1 c s)
    (weylEigenvalue_mixWeights_ne_zero d K N G hx0 hx1 hK hcard c t) ρ

end DualWeightSpectrum

/-! ### 3. Auxiliary rate function and subadditivity -/

section RateAuxFunction

/-- Auxiliary decay-rate function $f(y) = \frac{c y}{y + (1 - y)e^{-ct}}$ governing the
generator eigenvalues $\mu_u(t) = -c + f(X_u)$. -/
noncomputable def rateAuxFunc (c t y : ℝ) : ℝ :=
  c * y / (y + (1 - y) * Real.exp (-c * t))

/-- Definitional expansion of `rateAuxFunc`. -/
theorem rateAuxFunc_def (c t y : ℝ) :
    rateAuxFunc c t y = c * y / (y + (1 - y) * Real.exp (-c * t)) := rfl

/-- Evaluation of `rateAuxFunc` at `y = 0`. -/
@[simp]
theorem rateAuxFunc_zero (c t : ℝ) :
    rateAuxFunc c t 0 = 0 := by
  simp [rateAuxFunc]

/-- Evaluation of `rateAuxFunc` at `y = 1`. -/
@[simp]
theorem rateAuxFunc_one (c t : ℝ) :
    rateAuxFunc c t 1 = c := by
  simp [rateAuxFunc]

/-- Evaluation of `rateAuxFunc` at `t = 0`. -/
@[simp]
theorem rateAuxFunc_at_zero (c y : ℝ) :
    rateAuxFunc c 0 y = c * y := by
  simp [rateAuxFunc]

private lemma denom_pos_of_mem_Icc (c t : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 < y + (1 - y) * Real.exp (-c * t) := by
  have hexp : 0 < Real.exp (-c * t) := Real.exp_pos _
  rcases eq_or_lt_of_le hy.1 with rfl | hpos
  · linarith
  · have hrem : 0 ≤ (1 - y) * Real.exp (-c * t) := mul_nonneg (sub_nonneg.mpr hy.2) hexp.le
    linarith

/-- Nonnegativity of `rateAuxFunc c t y` for `0 ≤ c` and `y ∈ [0, 1]`. -/
theorem rateAuxFunc_nonneg {c : ℝ} (hc : 0 ≤ c) (t : ℝ) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ rateAuxFunc c t y := by
  rw [rateAuxFunc_def]
  exact div_nonneg (mul_nonneg hc hy0) (denom_pos_of_mem_Icc c t ⟨hy0, hy1⟩).le

/-- Upper bound `rateAuxFunc c t y ≤ c` for `0 ≤ c`, `0 ≤ t`, and `y ∈ [0, 1]`. -/
theorem rateAuxFunc_le_self {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    rateAuxFunc c t y ≤ c := by
  rw [rateAuxFunc_def, div_le_iff₀ (denom_pos_of_mem_Icc c t ⟨hy0, hy1⟩)]
  have hexp_le : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : y ≤ y + (1 - y) * Real.exp (-c * t) := by
    have : 0 ≤ (1 - y) * Real.exp (-c * t) := mul_nonneg (sub_nonneg.mpr hy1) (Real.exp_pos _).le
    linarith
  exact mul_le_mul_of_nonneg_left h1 hc

/-- Strict anti-monotonicity of $g(y) = \frac{c}{y + (1 - y)e^{-ct}}$ on $[0, 1]$ when
$c > 0$ and $t > 0$. -/
theorem rateAuxFunc_strictAntiOn_div {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    StrictAntiOn (fun y : ℝ ↦ c / (y + (1 - y) * Real.exp (-c * t))) (Set.Icc 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hexp_lt : Real.exp (-c * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hpos : 0 < (y₂ - y₁) * (1 - Real.exp (-c * t)) :=
    mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hexp_lt)
  exact div_lt_div_of_pos_left hc (denom_pos_of_mem_Icc c t hy₁) (by linarith)

private lemma rateAuxFunc_antitoneOn_div {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    AntitoneOn (fun y : ℝ ↦ c / (y + (1 - y) * Real.exp (-c * t))) (Set.Icc 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hle
  have hexp_le : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hnn : 0 ≤ (y₂ - y₁) * (1 - Real.exp (-c * t)) :=
    mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hexp_le)
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp
  · exact div_le_div_of_nonneg_left hc (denom_pos_of_mem_Icc c t hy₁) (by linarith)

/-- Subadditivity of `rateAuxFunc`: $f\left(\sum_{i \in s} y_i\right) \le \sum_{i \in s} f(y_i)$
whenever $c \ge 0$, $t \ge 0$, $y_i \ge 0$, and $\sum_{i \in s} y_i \le 1$. -/
theorem rateAuxFunc_sum_le {ι : Type*} (s : Finset ι) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    {y : ι → ℝ} (hy0 : ∀ i ∈ s, 0 ≤ y i) (hy1 : ∑ i ∈ s, y i ≤ 1) :
    rateAuxFunc c t (∑ i ∈ s, y i) ≤ ∑ i ∈ s, rateAuxFunc c t (y i) := by
  let S : ℝ := ∑ i ∈ s, y i
  let g : ℝ → ℝ := fun z ↦ c / (z + (1 - z) * Real.exp (-c * t))
  have hS_mem : S ∈ Set.Icc (0 : ℝ) 1 := ⟨Finset.sum_nonneg hy0, hy1⟩
  have hanti := rateAuxFunc_antitoneOn_div hc ht
  have hdecomp : rateAuxFunc c t S = ∑ i ∈ s, y i * g S := by
    rw [rateAuxFunc_def, ← Finset.sum_mul]; dsimp [S, g]; ring
  rw [hdecomp]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hyi_le_S : y i ≤ S := Finset.single_le_sum hy0 hi
  calc y i * g S ≤ y i * g (y i) :=
        mul_le_mul_of_nonneg_left
          (hanti ⟨hy0 i hi, hyi_le_S.trans hy1⟩ hS_mem hyi_le_S) (hy0 i hi)
    _ = rateAuxFunc c t (y i) := by rw [rateAuxFunc_def]; dsimp [g]; ring

private lemma rateAuxFunc_sum_lt_of_two_pos {ι : Type*} (s : Finset ι) {c t : ℝ}
    (hc : 0 < c) (ht : 0 < t) {y : ι → ℝ} (hy0 : ∀ i ∈ s, 0 ≤ y i) (hy1 : ∑ i ∈ s, y i ≤ 1)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (hyi : 0 < y i) (hyj : 0 < y j) :
    rateAuxFunc c t (∑ k ∈ s, y k) < ∑ k ∈ s, rateAuxFunc c t (y k) := by
  classical
  let S : ℝ := ∑ k ∈ s, y k
  let g : ℝ → ℝ := fun z ↦ c / (z + (1 - z) * Real.exp (-c * t))
  have hS_mem : S ∈ Set.Icc (0 : ℝ) 1 := ⟨Finset.sum_nonneg hy0, hy1⟩
  have hstrict := rateAuxFunc_strictAntiOn_div hc ht
  have hanti := rateAuxFunc_antitoneOn_div hc.le ht.le
  have hyi_lt_S : y i < S := by
    have hij_le : y i + y j ≤ S := Finset.add_le_sum hy0 hi hj hij
    linarith
  have hdecomp : rateAuxFunc c t S = ∑ k ∈ s, y k * g S := by
    rw [rateAuxFunc_def, ← Finset.sum_mul]; dsimp [S, g]; ring
  rw [hdecomp]
  refine Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨i, hi, ?_⟩
  · have hyk_le_S : y k ≤ S := Finset.single_le_sum hy0 hk
    calc y k * g S ≤ y k * g (y k) :=
          mul_le_mul_of_nonneg_left
            (hanti ⟨hy0 k hk, hyk_le_S.trans hy1⟩ hS_mem hyk_le_S) (hy0 k hk)
      _ = rateAuxFunc c t (y k) := by rw [rateAuxFunc_def]; dsimp [g]; ring
  · calc y i * g S < y i * g (y i) :=
          mul_lt_mul_of_pos_left (hstrict ⟨hy0 i hi, hyi_lt_S.le.trans hy1⟩ hS_mem hyi_lt_S) hyi
      _ = rateAuxFunc c t (y i) := by rw [rateAuxFunc_def]; dsimp [g]; ring

/-- Strict inequality $\sum_{k=1}^N f(x_k) > c$ when $N \ge 2$, $c > 0$, $t > 0$, $x_k > 0$,
and $\sum_{k=1}^N x_k = 1$. -/
theorem sum_rateAuxFunc_gt_of_pos {N : ℕ} (hN : 2 ≤ N) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    {x : Fin N → ℝ} (hx0 : ∀ k : Fin N, 0 < x k) (hx1 : ∑ k : Fin N, x k = 1) :
    c < ∑ k : Fin N, rateAuxFunc c t (x k) := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := fun h ↦ by
    have := congrArg Fin.val h; simp [i₀, i₁] at this
  have hlt := rateAuxFunc_sum_lt_of_two_pos Finset.univ hc ht (fun k _ ↦ (hx0 k).le) hx1.le
    (Finset.mem_univ i₀) (Finset.mem_univ i₁) hij (hx0 i₀) (hx0 i₁)
  rwa [hx1, rateAuxFunc_one] at hlt

/-- Variant of `sum_rateAuxFunc_gt_of_pos` assuming `∃ k, x k < 1` instead of `2 ≤ N`. -/
theorem sum_rateAuxFunc_gt_of_lt_one {N : ℕ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    {x : Fin N → ℝ} (hx0 : ∀ k : Fin N, 0 < x k) (hx1 : ∑ k : Fin N, x k = 1)
    (hlt1 : ∃ k : Fin N, x k < 1) :
    c < ∑ k : Fin N, rateAuxFunc c t (x k) := by
  obtain ⟨k₀, hk₀⟩ := hlt1
  have hN : 2 ≤ N := by
    by_contra hN_lt
    rcases N with _ | _ | N
    · simp at hx1
    · have hk₀_eq : k₀ = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      have hx1' : x ⟨0, Nat.zero_lt_succ 0⟩ = 1 := by simpa using hx1
      rw [hk₀_eq] at hk₀
      linarith
    · omega
  exact sum_rateAuxFunc_gt_of_pos hN hc ht hx0 hx1

end RateAuxFunction

/-! ### 4. Dual intersection set and overlap gap -/

section OverlapGap

/-- Dual intersection set $S_{\mathrm{int}} = \bigcup_{i \neq j} (G_i^\perp \cap G_j^\perp)$
consisting of phase-space indices belonging to at least two distinct dual subgroups. -/
noncomputable def dualOverlapSet (d N : ℕ) [NeZero d]
    (G : Fin N → AddSubgroup (PhaseSpace d)) : Finset (PhaseSpace d) := by
  classical
  exact Finset.univ.filter fun u : PhaseSpace d ↦
    ∃ i j : Fin N, i ≠ j ∧ u ∈ sympDual (G i) ∧ u ∈ sympDual (G j)

/-- Definitional expansion of `dualOverlapSet`. -/
theorem dualOverlapSet_def (d N : ℕ) [NeZero d]
    (G : Fin N → AddSubgroup (PhaseSpace d)) :
    dualOverlapSet d N G =
      (by classical
        exact Finset.univ.filter fun u : PhaseSpace d ↦
          ∃ i j : Fin N, i ≠ j ∧ u ∈ sympDual (G i) ∧ u ∈ sympDual (G j)) := rfl

/-- Membership characterization for `dualOverlapSet d N G`. -/
@[simp, grind =]
theorem mem_dualOverlapSet {d N : ℕ} [NeZero d]
    {G : Fin N → AddSubgroup (PhaseSpace d)} {u : PhaseSpace d} :
    u ∈ dualOverlapSet d N G ↔
      ∃ i j : Fin N, i ≠ j ∧ u ∈ sympDual (G i) ∧ u ∈ sympDual (G j) := by
  classical
  simp [dualOverlapSet]

/-- Nonnegative overlap gap $M(u, t) = \sum_{k=1}^N f(x_k)\mathbb{I}_{G_k^\perp}(u) - f(X_u)$
quantifying the subadditivity defect caused by overlapping dual subgroups. -/
noncomputable def overlapGap (d N : ℕ) (G : Fin N → AddSubgroup (PhaseSpace d))
    (x : Fin N → ℝ) (c : ℝ) (u : PhaseSpace d) (t : ℝ) : ℝ := by
  classical
  exact (∑ k : Fin N, if u ∈ sympDual (G k) then rateAuxFunc c t (x k) else 0) -
    rateAuxFunc c t (dualWeightSum d N G x u)

/-- Definitional expansion of `overlapGap`. -/
theorem overlapGap_def (d N : ℕ) (G : Fin N → AddSubgroup (PhaseSpace d))
    (x : Fin N → ℝ) (c : ℝ) (u : PhaseSpace d) (t : ℝ) :
    overlapGap d N G x c u t =
      (by classical
        exact (∑ k : Fin N, if u ∈ sympDual (G k) then rateAuxFunc c t (x k) else 0) -
          rateAuxFunc c t (dualWeightSum d N G x u)) := rfl

private lemma overlapGap_eq_sum_sub_sum (d N : ℕ) (G : Fin N → AddSubgroup (PhaseSpace d))
    (x : Fin N → ℝ) (c : ℝ) (u : PhaseSpace d) (t : ℝ)
    [hdec : ∀ k : Fin N, Decidable (u ∈ sympDual (G k))] :
    overlapGap d N G x c u t =
      (∑ k : Fin N, rateAuxFunc c t (if u ∈ sympDual (G k) then x k else 0)) -
        rateAuxFunc c t (∑ k : Fin N, if u ∈ sympDual (G k) then x k else 0) := by
  rw [overlapGap_def, dualWeightSum_def]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hu : u ∈ sympDual (G k) <;> simp [hu]
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hu : u ∈ sympDual (G k) <;> simp [hu]

private lemma overlapGap_at_zero (d N : ℕ) (G : Fin N → AddSubgroup (PhaseSpace d))
    (x : Fin N → ℝ) (c : ℝ) (u : PhaseSpace d) :
    overlapGap d N G x c u 0 = 0 := by
  rw [overlapGap_eq_sum_sub_sum (hdec := fun _ ↦ Classical.propDecidable _)]
  simp_rw [rateAuxFunc_at_zero]
  rw [Finset.mul_sum, sub_self]

/-- Nonnegativity of `overlapGap d N G x c u t` for $c \ge 0$, $t \ge 0$, and nonnegative
normalized mixing weights. -/
theorem overlapGap_nonneg (d N : ℕ) (G : Fin N → AddSubgroup (PhaseSpace d))
    {x : Fin N → ℝ} (hx0 : ∀ k : Fin N, 0 ≤ x k) (hx1 : ∑ k : Fin N, x k = 1)
    {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (u : PhaseSpace d) :
    0 ≤ overlapGap d N G x c u t := by
  classical
  rw [overlapGap_eq_sum_sub_sum (hdec := fun _ ↦ Classical.propDecidable _)]
  let y : Fin N → ℝ := fun k ↦ if u ∈ sympDual (G k) then x k else 0
  have hy0 : ∀ k ∈ Finset.univ, 0 ≤ y k := fun k _ ↦ by
    dsimp [y]
    split_ifs
    · exact hx0 k
    · exact le_rfl
  have hy1 : ∑ k ∈ Finset.univ, y k ≤ 1 := by
    rw [← dualWeightSum_eq_sum_ite]
    exact dualWeightSum_le_one d N G hx0 hx1 u
  exact sub_nonneg.mpr (rateAuxFunc_sum_le Finset.univ hc ht hy0 hy1)

/-- Vanishing of `overlapGap d N G x c u t` outside `dualOverlapSet d N G`. -/
theorem overlapGap_eq_zero_of_not_mem (d N : ℕ) [NeZero d]
    (G : Fin N → AddSubgroup (PhaseSpace d)) (x : Fin N → ℝ) (c : ℝ)
    {u : PhaseSpace d} (hu : u ∉ dualOverlapSet d N G) (t : ℝ) :
    overlapGap d N G x c u t = 0 := by
  classical
  rw [mem_dualOverlapSet] at hu
  push Not at hu
  rw [overlapGap_eq_sum_sub_sum (hdec := fun _ ↦ Classical.propDecidable _)]
  by_cases hex : ∃ k : Fin N, u ∈ sympDual (G k)
  · obtain ⟨k₀, hk₀⟩ := hex
    have huniq : ∀ k : Fin N, k ≠ k₀ → u ∉ sympDual (G k) := fun k hne hk ↦ hu k k₀ hne hk hk₀
    have h1 : (∑ k : Fin N, rateAuxFunc c t (if u ∈ sympDual (G k) then x k else 0)) =
        rateAuxFunc c t (x k₀) :=
      Finset.sum_eq_single k₀ (fun k _ hne ↦ by simp [huniq k hne])
        (fun h ↦ (h (Finset.mem_univ k₀)).elim) |>.trans (by simp [hk₀])
    have h2 : (∑ k : Fin N, if u ∈ sympDual (G k) then x k else 0) = x k₀ :=
      Finset.sum_eq_single k₀ (fun k _ hne ↦ by simp [huniq k hne])
        (fun h ↦ (h (Finset.mem_univ k₀)).elim) |>.trans (by simp [hk₀])
    rw [h1, h2, sub_self]
  · push Not at hex
    have h1 : (∑ k : Fin N, rateAuxFunc c t (if u ∈ sympDual (G k) then x k else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hex k]
    have h2 : (∑ k : Fin N, if u ∈ sympDual (G k) then x k else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hex k]
    rw [h1, h2, rateAuxFunc_zero, sub_self]

/-- Strict positivity of `overlapGap d N G x c u t` for $u \in S_{\mathrm{int}}$, $c > 0$,
$t > 0$, and strictly positive normalized mixing weights. -/
theorem overlapGap_pos_of_mem (d N : ℕ) [NeZero d]
    (G : Fin N → AddSubgroup (PhaseSpace d)) {x : Fin N → ℝ}
    (hx0 : ∀ k : Fin N, 0 < x k) (hx1 : ∑ k : Fin N, x k = 1)
    {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    {u : PhaseSpace d} (hu : u ∈ dualOverlapSet d N G) :
    0 < overlapGap d N G x c u t := by
  classical
  obtain ⟨i, j, hij, hui, huj⟩ := mem_dualOverlapSet.mp hu
  rw [overlapGap_eq_sum_sub_sum (hdec := fun _ ↦ Classical.propDecidable _)]
  let y : Fin N → ℝ := fun k ↦ if u ∈ sympDual (G k) then x k else 0
  have hy0 : ∀ k ∈ Finset.univ, 0 ≤ y k := fun k _ ↦ by
    dsimp [y]
    split_ifs
    · exact (hx0 k).le
    · exact le_rfl
  have hy1 : ∑ k ∈ Finset.univ, y k ≤ 1 := by
    rw [← dualWeightSum_eq_sum_ite]
    exact dualWeightSum_le_one d N G (fun k ↦ (hx0 k).le) hx1 u
  have hyi : 0 < y i := by
    dsimp [y]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hui))]; exact hx0 i
  have hyj : 0 < y j := by
    dsimp [y]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h huj))]; exact hx0 j
  exact sub_pos.mpr (rateAuxFunc_sum_lt_of_two_pos Finset.univ hc ht hy0 hy1
    (Finset.mem_univ i) (Finset.mem_univ j) hij hyi hyj)

end OverlapGap

/-! ### 5. Exact GKLS decay rates for uncovered and covered channels -/

section DecayRateFormulas

private lemma weylEigenvalue_mixWeightsDeriv (d K N : ℕ) [NeZero d]
    (G : Fin N → AddSubgroup (PhaseSpace d)) {x : Fin N → ℝ} (hx1 : ∑ k : Fin N, x k = 1)
    (hK : 2 ≤ K) (hcard : ∀ k : Fin N, Nat.card (G k) = K) (c t : ℝ) (v : PhaseSpace d) :
    weylEigenvalue d (mixWeightsDeriv d K N G x c t) v =
      ((-c * (1 - dualWeightSum d N G x v) * Real.exp (-c * t) : ℝ) : ℂ) := by
  classical
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK1 : (K : ℂ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hr : (K : ℝ) - 1 ≠ 0 := by linarith
    exact_mod_cast hr
  let r' : ℝ := ((K : ℝ) - 1) / (K : ℝ) * (c * Real.exp (-c * t))
  have hw : mixWeightsDeriv d K N G x c t =
      ∑ k : Fin N, x k • isoWeightsDeriv d (G k) r' := by
    ext u; simp [mixWeightsDeriv_apply, r', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hw, weylEigenvalue_sum]
  have hiso_deriv : ∀ k : Fin N,
      weylEigenvalue d (isoWeightsDeriv d (G k) r') v =
        if v ∈ sympDual (G k) then 0 else -(c : ℂ) * (Real.exp (-c * t) : ℂ) := by
    intro k
    have hGk : 2 ≤ Nat.card (G k) := hcard k ▸ hK
    have hsub : isoWeights d (G k) r' = isoWeightsDeriv d (G k) r' + isoWeights d (G k) 0 := by
      ext u; simp only [Pi.add_apply]
      by_cases hu0 : u = 0
      · subst hu0; simp; ring
      · by_cases huG : u ∈ G k
        · rw [isoWeights_of_mem_ne_zero r' huG hu0, isoWeightsDeriv_of_mem_ne_zero r' huG hu0,
            isoWeights_of_mem_ne_zero 0 huG hu0, zero_div, add_zero]
        · rw [isoWeights_of_not_mem r' huG, isoWeightsDeriv_of_not_mem r' huG,
            isoWeights_of_not_mem 0 huG, add_zero]
    have heig := congrArg (fun q ↦ weylEigenvalue d q v) hsub
    rw [weylEigenvalue_add, weylEigenvalue_isoWeights d hGk r' v,
      weylEigenvalue_isoWeights d hGk 0 v] at heig
    split_ifs at heig ⊢ with hv
    · linear_combination -heig
    · simp only [Complex.ofReal_zero, mul_zero, sub_zero] at heig
      have hval : weylEigenvalue d (isoWeightsDeriv d (G k) r') v =
          -((Nat.card (G k) : ℂ) / ((Nat.card (G k) : ℂ) - 1)) * (r' : ℂ) := by
        linear_combination -heig
      rw [hval, hcard k]; dsimp [r']; push_cast; field_simp [hK0, hK1]
  have hterm : ∀ k : Fin N,
      weylEigenvalue d (x k • isoWeightsDeriv d (G k) r') v =
        (x k : ℂ) * (-(c : ℂ) * (Real.exp (-c * t) : ℂ)) -
          ((if v ∈ sympDual (G k) then x k else 0 : ℝ) : ℂ) *
            (-(c : ℂ) * (Real.exp (-c * t) : ℂ)) := by
    intro k; rw [weylEigenvalue_smul, hiso_deriv k]; split_ifs <;> push_cast <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum,
    ← dualWeightSum_eq_sum_ite, hx1]
  push_cast; ring

private lemma genEigenvalue_mixWeights (d K N : ℕ) [NeZero d]
    (G : Fin N → AddSubgroup (PhaseSpace d)) {x : Fin N → ℝ} (hx0 : ∀ k : Fin N, 0 ≤ x k)
    (hx1 : ∑ k : Fin N, x k = 1) (hK : 2 ≤ K) (hcard : ∀ k : Fin N, Nat.card (G k) = K)
    (c t : ℝ) (v : PhaseSpace d) :
    genEigenvalue d (mixWeights d K N G x c t) (mixWeightsDeriv d K N G x c t) v =
      ((-c + rateAuxFunc c t (dualWeightSum d N G x v) : ℝ) : ℂ) := by
  rw [genEigenvalue_def, weylEigenvalue_mixWeightsDeriv d K N G hx1 hK hcard c t v,
    weylEigenvalue_mixWeights d K N G hx1 hK hcard c t v, ← Complex.ofReal_div]
  congr 1
  have hX0 : 0 ≤ dualWeightSum d N G x v := dualWeightSum_nonneg d N G hx0 v
  have hX1 : dualWeightSum d N G x v ≤ 1 := dualWeightSum_le_one d N G hx0 hx1 v
  have hden : dualWeightSum d N G x v + (1 - dualWeightSum d N G x v) * Real.exp (-c * t) ≠ 0 :=
    (denom_pos_of_mem_Icc c t ⟨hX0, hX1⟩).ne'
  rw [rateAuxFunc_def]
  set e : ℝ := Real.exp (-c * t)
  field_simp [hden]; ring

private lemma sum_sympDual_rootOfUnity_neg (d : ℕ) [NeZero d]
    (G : AddSubgroup (PhaseSpace d)) (α : PhaseSpace d)
    [DecidablePred (· ∈ sympDual G)] [Decidable (α ∈ G)] :
    (∑ v ∈ Finset.univ.filter (fun v : PhaseSpace d ↦ v ∈ sympDual G),
        WeylHeisenberg.rootOfUnity (-sympInner α v)) =
      if α ∈ G then (Nat.card (sympDual G) : ℂ) else 0 := by
  classical
  let _ := Fintype.ofFinite (sympDual G)
  have hsub : (∑ v : sympDual G, WeylHeisenberg.rootOfUnity (sympInner v.1 (-α))) =
      ∑ v ∈ Finset.univ.filter (fun v : PhaseSpace d ↦ v ∈ sympDual G),
        WeylHeisenberg.rootOfUnity (-sympInner α v) := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter fun v : PhaseSpace d ↦ v ∈ sympDual G)]
    refine Fintype.sum_equiv
      (Equiv.subtypeEquiv (Equiv.neg _) fun _ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.neg_apply, neg_mem_iff])
      _ _ fun v ↦ ?_
    simp only [Equiv.subtypeEquiv_apply, Equiv.neg_apply, sympInner_neg_right,
      sympInner_skew v.1 α, neg_neg]
  have horth := sum_rootOfUnity_sympInner_subgroup (sympDual G) (-α)
  rw [hsub, sympDual_sympDual G, neg_mem_iff] at horth
  split_ifs at horth ⊢ <;> exact horth

/-- Dual-subgroup cardinality identity $|G^\perp| = d^2 / K$ in $\mathbb{R}$ when
$|G| = K \ge 2$. -/
theorem card_sympDual_eq_sq_div (d K : ℕ) [NeZero d] {G : AddSubgroup (PhaseSpace d)}
    (hK : 2 ≤ K) (hcard : Nat.card G = K) :
    (Nat.card (sympDual G) : ℝ) = (d : ℝ) ^ 2 / (K : ℝ) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc := congrArg (Nat.cast : ℕ → ℝ) (card_mul_card_sympDual G)
  rw [hcard] at hc; push_cast at hc
  exact eq_div_of_mul_eq hK0 (by linear_combination hc)

/-- General GKLS decay-rate formula for any nonzero channel $\alpha \in \mathbb{Z}_d \times
\mathbb{Z}_d \setminus \{0\}$. -/
theorem decayRate_mixWeights_covered (d K N : ℕ) [NeZero d]
    (G : Fin N → AddSubgroup (PhaseSpace d)) {x : Fin N → ℝ} (hx0 : ∀ k : Fin N, 0 ≤ x k)
    (hx1 : ∑ k : Fin N, x k = 1) (hK : 2 ≤ K) (hcard : ∀ k : Fin N, Nat.card (G k) = K)
    (c t : ℝ) {α : PhaseSpace d} (hα : α ≠ 0) [∀ j : Fin N, Decidable (α ∈ G j)] :
    decayRate d (mixWeights d K N G x c t) (mixWeightsDeriv d K N G x c t) α =
      (1 / (d : ℝ) ^ 2) *
        ((c + ∑ j : Fin N,
          (if α ∈ G j then (Nat.card (sympDual (G j)) : ℝ) - 1 else -1) *
            rateAuxFunc c t (x j)) -
          ∑ u ∈ (dualOverlapSet d N G).erase 0,
            (WeylHeisenberg.rootOfUnity (-sympInner α u)).re *
              overlapGap d N G x c u t) := by
  classical
  have hC : (decayRate d (mixWeights d K N G x c t) (mixWeightsDeriv d K N G x c t) α : ℂ) =
      (1 / (d : ℂ) ^ 2) *
        (((c + ∑ j : Fin N,
          (if α ∈ G j then (Nat.card (sympDual (G j)) : ℝ) - 1 else -1) *
            rateAuxFunc c t (x j) : ℝ) : ℂ) -
          ∑ u ∈ (dualOverlapSet d N G).erase 0,
            WeylHeisenberg.rootOfUnity (-sympInner α u) *
              (overlapGap d N G x c u t : ℂ)) := by
    rw [ofReal_decayRate_sympInner]
    congr 1
    simp_rw [genEigenvalue_mixWeights d K N G hx0 hx1 hK hcard c t, Complex.ofReal_add,
      Complex.ofReal_neg, mul_add, Finset.sum_add_distrib]
    have hconst : (∑ v : PhaseSpace d, WeylHeisenberg.rootOfUnity (-sympInner α v) * -(c : ℂ)) =
        0 := by
      have hf : (∑ v : PhaseSpace d, WeylHeisenberg.rootOfUnity (-sympInner α v) * -(c : ℂ)) =
          -(c : ℂ) * ∑ v : PhaseSpace d, WeylHeisenberg.rootOfUnity (sympInner (-α) v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [sympInner_neg_left]; ring
      rw [hf, sum_rootOfUnity_sympInner_univ (-α),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (neg_ne_zero.mpr hα h)), mul_zero]
    rw [hconst, zero_add]
    have hgap_split : ∀ v : PhaseSpace d, (rateAuxFunc c t (dualWeightSum d N G x v) : ℂ) =
        (∑ j : Fin N, if v ∈ sympDual (G j) then (rateAuxFunc c t (x j) : ℂ) else 0) -
          (overlapGap d N G x c v t : ℂ) := by
      intro v; rw [overlapGap_def]; push_cast
      have hite : ∀ j : Fin N,
          ((if v ∈ sympDual (G j) then rateAuxFunc c t (x j) else 0 : ℝ) : ℂ) =
            if v ∈ sympDual (G j) then (rateAuxFunc c t (x j) : ℂ) else 0 := fun j ↦ by
        split_ifs <;> simp
      simp_rw [hite]; ring
    simp_rw [hgap_split, mul_sub, Finset.sum_sub_distrib]
    have hS1 : (∑ v : PhaseSpace d, WeylHeisenberg.rootOfUnity (-sympInner α v) *
          ∑ j : Fin N, if v ∈ sympDual (G j) then (rateAuxFunc c t (x j) : ℂ) else 0) =
        ∑ j : Fin N, (if α ∈ G j then (Nat.card (sympDual (G j)) : ℂ) else 0) *
          (rateAuxFunc c t (x j) : ℂ) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hinner : (∑ v : PhaseSpace d, WeylHeisenberg.rootOfUnity (-sympInner α v) *
            if v ∈ sympDual (G j) then (rateAuxFunc c t (x j) : ℂ) else 0) =
          (rateAuxFunc c t (x j) : ℂ) *
            ∑ v ∈ Finset.univ.filter (fun v : PhaseSpace d ↦ v ∈ sympDual (G j)),
              WeylHeisenberg.rootOfUnity (-sympInner α v) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs <;> ring
      rw [hinner, sum_sympDual_rootOfUnity_neg d (G j) α, mul_comm]
    have hgap0 : overlapGap d N G x c 0 t = (∑ j : Fin N, rateAuxFunc c t (x j)) - c := by
      rw [overlapGap_def, dualWeightSum_zero d N G hx1, rateAuxFunc_one]
      have hterm : ∀ j : Fin N,
          (if (0 : PhaseSpace d) ∈ sympDual (G j) then rateAuxFunc c t (x j) else 0) =
            rateAuxFunc c t (x j) := fun j ↦
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (sympDual (G j)).zero_mem)
      simp_rw [hterm]
    have hS2 : (∑ v : PhaseSpace d,
          WeylHeisenberg.rootOfUnity (-sympInner α v) * (overlapGap d N G x c v t : ℂ)) =
        ((∑ j : Fin N, rateAuxFunc c t (x j) : ℝ) : ℂ) - (c : ℂ) +
          ∑ u ∈ (dualOverlapSet d N G).erase 0,
            WeylHeisenberg.rootOfUnity (-sympInner α u) * (overlapGap d N G x c u t : ℂ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : PhaseSpace d)),
        sympInner_zero_right, neg_zero, WeylHeisenberg.rootOfUnity_zero, one_mul, hgap0]
      push_cast; congr 1; symm
      refine Finset.sum_subset
        (Finset.erase_subset_erase 0 (Finset.subset_univ _)) fun v hv hnv ↦ ?_
      have hv_not : v ∉ dualOverlapSet d N G :=
        fun hmem ↦ hnv (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, hmem⟩)
      rw [overlapGap_eq_zero_of_not_mem d N G x c hv_not t, Complex.ofReal_zero, mul_zero]
    rw [hS1, hS2]
    have hcomb : (∑ j : Fin N, (if α ∈ G j then (Nat.card (sympDual (G j)) : ℂ) else 0) *
          (rateAuxFunc c t (x j) : ℂ)) -
        (((∑ j : Fin N, rateAuxFunc c t (x j) : ℝ) : ℂ) - (c : ℂ)) =
        (c : ℂ) + ∑ j : Fin N,
          ((if α ∈ G j then (Nat.card (sympDual (G j)) : ℝ) - 1 else -1) *
            rateAuxFunc c t (x j) : ℝ) := by
      push_cast
      rw [sub_sub_eq_add_sub, add_comm (∑ j : Fin N, _), add_sub_assoc]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> push_cast <;> ring
    rw [← sub_sub, hcomb]
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re] at hre
  rw [hre]
  have h1d : ((1 / (d : ℂ) ^ 2) : ℂ) = (((1 / (d : ℝ) ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
  rw [h1d, Complex.re_ofReal_mul]
  congr 1
  rw [Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Exact GKLS decay-rate formula for an uncovered channel $\alpha \neq 0$
($\alpha \notin \bigcup_{k=1}^N G_k$). -/
theorem decayRate_mixWeights_uncovered (d K N : ℕ) [NeZero d]
    (G : Fin N → AddSubgroup (PhaseSpace d)) {x : Fin N → ℝ} (hx0 : ∀ k : Fin N, 0 ≤ x k)
    (hx1 : ∑ k : Fin N, x k = 1) (hK : 2 ≤ K) (hcard : ∀ k : Fin N, Nat.card (G k) = K)
    (c t : ℝ) {α : PhaseSpace d} (hα : α ≠ 0) (huncov : ∀ k : Fin N, α ∉ G k) :
    decayRate d (mixWeights d K N G x c t) (mixWeightsDeriv d K N G x c t) α =
      (1 / (d : ℝ) ^ 2) *
        ((c - ∑ k : Fin N, rateAuxFunc c t (x k)) -
          ∑ u ∈ (dualOverlapSet d N G).erase 0,
            (WeylHeisenberg.rootOfUnity (-sympInner α u)).re *
              overlapGap d N G x c u t) := by
  classical
  rw [decayRate_mixWeights_covered d K N G hx0 hx1 hK hcard c t hα]
  congr 2
  have hterm : ∀ j : Fin N,
      (if α ∈ G j then (Nat.card (sympDual (G j)) : ℝ) - 1 else -1) * rateAuxFunc c t (x j) =
        -rateAuxFunc c t (x j) := by
    intro j
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (huncov j h))]
    ring
  simp_rw [hterm, Finset.sum_neg_distrib, ← sub_eq_add_neg]

/-- Exact GKLS decay-rate formula when $\alpha \neq 0$ belongs to a unique constituent subgroup
$G_k$ (`∀ j, α ∈ G j ↔ j = k`). -/
theorem decayRate_mixWeights_unique_covered (d K N : ℕ) [NeZero d]
    (G : Fin N → AddSubgroup (PhaseSpace d)) {x : Fin N → ℝ} (hx0 : ∀ k : Fin N, 0 ≤ x k)
    (hx1 : ∑ k : Fin N, x k = 1) (hK : 2 ≤ K) (hcard : ∀ k : Fin N, Nat.card (G k) = K)
    (c t : ℝ) {α : PhaseSpace d} (hα : α ≠ 0) (k : Fin N)
    (hunique : ∀ j : Fin N, α ∈ G j ↔ j = k) :
    decayRate d (mixWeights d K N G x c t) (mixWeightsDeriv d K N G x c t) α =
      (1 / (d : ℝ) ^ 2) *
        ((c - (∑ j ∈ Finset.univ.erase k, rateAuxFunc c t (x j)) +
          ((Nat.card (sympDual (G k)) : ℝ) - 1) * rateAuxFunc c t (x k)) -
          ∑ u ∈ (dualOverlapSet d N G).erase 0,
            (WeylHeisenberg.rootOfUnity (-sympInner α u)).re *
              overlapGap d N G x c u t) := by
  classical
  rw [decayRate_mixWeights_covered d K N G hx0 hx1 hK hcard c t hα]
  congr 2
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ((hunique k).mpr rfl)))]
  have herase : (∑ j ∈ Finset.univ.erase k,
        (if α ∈ G j then (Nat.card (sympDual (G j)) : ℝ) - 1 else -1) *
          rateAuxFunc c t (x j)) =
      -∑ j ∈ Finset.univ.erase k, rateAuxFunc c t (x j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hjk ((hunique j).mp h)))]
    ring
  rw [herase]
  ring

end DecayRateFormulas

/-! ### 6. Eternal non-Markovianity of Weyl semigroup mixtures -/

section EternalNonMarkovianity

/-- Repaired sufficient condition for eternal non-Markovianity of a convex mixture of $N \ge 2$
isotropic Weyl semigroups of uniform subgroup order $K \ge 2$: if there exists an uncovered
channel $\alpha \notin \bigcup_{k=1}^N G_k$ symplectically orthogonal to $S_{\mathrm{int}}$,
then $\gamma_\alpha(0) = 0$ and $\gamma_\alpha(t) < 0$ for all $t > 0$. -/
theorem theorem2_repaired (d K N : ℕ) [NeZero d]
    (G : Fin N → AddSubgroup (PhaseSpace d)) {x : Fin N → ℝ}
    (hx0 : ∀ k : Fin N, 0 < x k) (hx1 : ∑ k : Fin N, x k = 1)
    (hK : 2 ≤ K) (hcard : ∀ k : Fin N, Nat.card (G k) = K)
    (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c)
    (hα : ∃ α : PhaseSpace d, α ≠ 0 ∧ (∀ k : Fin N, α ∉ G k) ∧
      ∀ u ∈ dualOverlapSet d N G, sympInner α u = 0) :
    IsWeylEternallyNonMarkovian d (mixWeights d K N G x c) := by
  rw [isWeylEternallyNonMarkovian_iff_of_hasDerivAt d
    (p' := mixWeightsDeriv d K N G x c)
    (fun t _ u ↦ hasDerivAt_mixWeights d K N G x c t u)]
  obtain ⟨α, hα0, huncov, horth⟩ := hα
  have hx0_le : ∀ k : Fin N, 0 ≤ x k := fun k ↦ (hx0 k).le
  have hd_pos : 0 < (1 / (d : ℝ) ^ 2) := by
    have : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  refine ⟨α, hα0, ?_, ?_⟩
  · rw [decayRate_mixWeights_uncovered d K N G hx0_le hx1 hK hcard c 0 hα0 huncov]
    have hsum0 : (∑ k : Fin N, rateAuxFunc c 0 (x k)) = c := by
      simp_rw [rateAuxFunc_at_zero, ← Finset.mul_sum, hx1, mul_one]
    have hover0 : (∑ u ∈ (dualOverlapSet d N G).erase 0,
          (WeylHeisenberg.rootOfUnity (-sympInner α u)).re * overlapGap d N G x c u 0) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by rw [overlapGap_at_zero, mul_zero]
    rw [hsum0, sub_self, hover0, sub_zero, mul_zero]
  · intro t ht
    rw [decayRate_mixWeights_uncovered d K N G hx0_le hx1 hK hcard c t hα0 huncov]
    have hfirst : c - ∑ k : Fin N, rateAuxFunc c t (x k) < 0 :=
      sub_neg.mpr (sum_rateAuxFunc_gt_of_pos hN hc ht hx0 hx1)
    have hsecond : 0 ≤ ∑ u ∈ (dualOverlapSet d N G).erase 0,
        (WeylHeisenberg.rootOfUnity (-sympInner α u)).re * overlapGap d N G x c u t := by
      refine Finset.sum_nonneg fun u hu ↦ ?_
      rw [horth u (Finset.mem_erase.mp hu).2, neg_zero, WeylHeisenberg.rootOfUnity_zero,
        Complex.one_re, one_mul]
      exact overlapGap_nonneg d N G hx0_le hx1 hc.le ht.le u
    exact mul_neg_of_pos_of_neg hd_pos (by linarith)

/-- Unconditional eternal non-Markovianity when $N(K - 1) < d^2 - 1$ and the symplectic dual
subgroups intersect pairwise trivially ($G_i^\perp \cap G_j^\perp = \{0\}$ for $i \neq j$). -/
theorem theorem2_of_pairwise_disjoint_duals (d K N : ℕ) [NeZero d]
    (G : Fin N → AddSubgroup (PhaseSpace d)) {x : Fin N → ℝ}
    (hx0 : ∀ k : Fin N, 0 < x k) (hx1 : ∑ k : Fin N, x k = 1)
    (hK : 2 ≤ K) (hcard : ∀ k : Fin N, Nat.card (G k) = K)
    (hN : 2 ≤ N) (hbound : N * (K - 1) < d ^ 2 - 1)
    (hdisj : ∀ i j : Fin N, i ≠ j → sympDual (G i) ⊓ sympDual (G j) = ⊥)
    {c : ℝ} (hc : 0 < c) :
    IsWeylEternallyNonMarkovian d (mixWeights d K N G x c) := by
  classical
  refine theorem2_repaired d K N G hx0 hx1 hK hcard hN hc ?_
  let S : Finset (PhaseSpace d) :=
    Finset.univ.biUnion fun k : Fin N ↦ subgroupNonzeroFinset (G k)
  have hS_card : S.card ≤ N * (K - 1) := by
    calc S.card
        ≤ ∑ k : Fin N, (subgroupNonzeroFinset (G k)).card := Finset.card_biUnion_le
      _ = ∑ _k : Fin N, (K - 1) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [card_subgroupNonzeroFinset, hcard k]
      _ = N * (K - 1) := by simp
  have huniv_card : (Finset.univ.erase (0 : PhaseSpace d)).card = d ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      ZMod.card, sq]
  have hnot_sub : ¬ Finset.univ.erase (0 : PhaseSpace d) ⊆ S := fun hsub ↦ by
    have hle := Finset.card_le_card hsub; omega
  obtain ⟨α, hα_erase, hα_notS⟩ := Finset.not_subset.mp hnot_sub
  have hα0 : α ≠ 0 := (Finset.mem_erase.mp hα_erase).1
  refine ⟨α, hα0, fun k hk ↦ hα_notS
    (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, mem_subgroupNonzeroFinset.mpr ⟨hk, hα0⟩⟩), ?_⟩
  intro u hu
  obtain ⟨i, j, hij, hui, huj⟩ := mem_dualOverlapSet.mp hu
  have hu_bot : u ∈ (⊥ : AddSubgroup (PhaseSpace d)) := by
    rw [← hdisj i j hij]; exact ⟨hui, huj⟩
  rw [AddSubgroup.mem_bot.mp hu_bot, sympInner_zero_right]

/-- Unconditional eternal non-Markovianity in prime dimension $d$ for $N$ distinct subgroups of
order $K = d$ with $2 \le N < d + 1$ (covering qubits $d = 2, N = 2$, qutrits $d = 3,
N \in \{2, 3\}$, and all prime qudit dimensions). -/
theorem theorem2_of_prime_dim (d N : ℕ) [NeZero d] (hd : Nat.Prime d)
    (G : Fin N → AddSubgroup (PhaseSpace d)) (hinj : Function.Injective G)
    {x : Fin N → ℝ} (hx0 : ∀ k : Fin N, 0 < x k) (hx1 : ∑ k : Fin N, x k = 1)
    (hcard : ∀ k : Fin N, Nat.card (G k) = d)
    (hN : 2 ≤ N ∧ N < d + 1) {c : ℝ} (hc : 0 < c) :
    IsWeylEternallyNonMarkovian d (mixWeights d d N G x c) := by
  have hd2 : 2 ≤ d := hd.two_le
  have hbound : N * (d - 1) < d ^ 2 - 1 := by
    have hsq : d ^ 2 - 1 = (d + 1) * (d - 1) := by
      zify [show 1 ≤ d ^ 2 by nlinarith, show 1 ≤ d by omega]; ring
    rw [hsq]
    exact Nat.mul_lt_mul_of_pos_right hN.2 (by omega)
  have hdisj : ∀ i j : Fin N, i ≠ j → sympDual (G i) ⊓ sympDual (G j) = ⊥ := by
    intro i j hij
    have hdual_card (k : Fin N) : Nat.card (sympDual (G k)) = d := by
      have hm := card_mul_card_sympDual (G k); rw [hcard k, sq] at hm
      exact Nat.eq_of_mul_eq_mul_left hd.pos hm
    have hdvd : Nat.card (sympDual (G i) ⊓ sympDual (G j) : AddSubgroup (PhaseSpace d)) ∣ d :=
      (AddSubgroup.card_dvd_of_le inf_le_left).trans (hdual_card i).dvd
    rcases (Nat.dvd_prime hd).mp hdvd with h1 | hd_eq
    · exact AddSubgroup.eq_bot_of_card_eq _ h1
    · exfalso
      have heq_i : sympDual (G i) ⊓ sympDual (G j) = sympDual (G i) :=
        AddSubgroup.eq_of_le_of_card_ge inf_le_left (by rw [hd_eq, hdual_card i])
      have heq_j : sympDual (G i) ⊓ sympDual (G j) = sympDual (G j) :=
        AddSubgroup.eq_of_le_of_card_ge inf_le_right (by rw [hd_eq, hdual_card j])
      have hG_eq : G i = G j := by
        rw [← sympDual_sympDual (G i), heq_i.symm.trans heq_j, sympDual_sympDual (G j)]
      exact hij (hinj hG_eq)
  exact theorem2_of_pairwise_disjoint_duals d d N G hx0 hx1 hd2 hcard hN.1 hbound hdisj hc

/-! ### 7. Concrete benchmarks and dimension-4 counterexample -/

section BenchmarksAndCounterexample

private lemma hnfSubgroup_ne_of_ne {d m₁ w₁ n₁ m₂ w₂ n₂ : ℕ} [NeZero d]
    (hv₁ : IsValidHNF d m₁ w₁ n₁) (hv₂ : IsValidHNF d m₂ w₂ n₂)
    (hne : (m₁, w₁, n₁) ≠ (m₂, w₂, n₂)) :
    hnfSubgroup d m₁ w₁ n₁ ≠ hnfSubgroup d m₂ w₂ n₂ := by
  intro heq
  exact hne ((existsUnique_hnf (hnfSubgroup d m₁ w₁ n₁)).unique ⟨hv₁, rfl⟩ ⟨hv₂, heq.symm⟩)

/-- Two distinct qubit Pauli subgroups $G_0 = \langle (1, 0) \rangle$ and
$G_1 = \langle (0, 1) \rangle$ of $\mathbb{Z}_2 \times \mathbb{Z}_2$. -/
def qubitPauliSubgroups : Fin 2 → AddSubgroup (PhaseSpace 2)
  | 0 => hnfSubgroup 2 1 0 2
  | 1 => hnfSubgroup 2 2 0 1

/-- Intended-domain inhabitation witness in qubit dimension $d = 2$ ($K = 2, N = 2$): mixing two
distinct Pauli dephasing semigroups with equal weights yields eternal non-Markovianity. -/
theorem theorem2_qubit_pauli_witness :
    IsWeylEternallyNonMarkovian 2
      (mixWeights 2 2 2 qubitPauliSubgroups (fun _ ↦ 1 / 2) 1) := by
  have hv0 : IsValidHNF 2 1 0 2 :=
    (isValidHNF_def 2 1 0 2).mpr ⟨⟨2, rfl⟩, ⟨1, rfl⟩, by decide, by decide⟩
  have hv1 : IsValidHNF 2 2 0 1 :=
    (isValidHNF_def 2 2 0 1).mpr ⟨⟨1, rfl⟩, ⟨2, rfl⟩, by decide, by decide⟩
  have hx0 : ∀ _k : Fin 2, (0 : ℝ) < 1 / 2 := fun _ ↦ by norm_num
  have hx1 : (∑ _k : Fin 2, (1 / 2 : ℝ)) = 1 := by rw [Fin.sum_univ_two]; norm_num
  refine theorem2_of_prime_dim 2 2 Nat.prime_two qubitPauliSubgroups ?_ hx0 hx1 ?_
    ⟨le_rfl, by decide⟩ zero_lt_one
  · intro i j hij
    have h2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun ⟨k, hk⟩ ↦ by
      rcases k with _ | _ | k
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rcases h2 i with rfl | rfl <;> rcases h2 j with rfl | rfl
    · rfl
    · exact absurd hij (hnfSubgroup_ne_of_ne hv0 hv1 (by decide))
    · exact absurd hij (hnfSubgroup_ne_of_ne hv1 hv0 (by decide))
    · rfl
  · intro k
    rcases k with ⟨_ | _ | k, hk⟩
    · dsimp [qubitPauliSubgroups]; rw [card_hnfSubgroup hv0]; decide
    · dsimp [qubitPauliSubgroups]; rw [card_hnfSubgroup hv1]; decide
    · omega

/-- Three distinct subgroups of order $4$ in $\mathbb{Z}_4 \times \mathbb{Z}_4$:
$G_0 = \langle (1, 0) \rangle$, $G_1 = \langle (1, 2) \rangle$, and
$G_2 = \langle (2, 0), (0, 2) \rangle$. -/
def counterexampleSubgroups : Fin 3 → AddSubgroup (PhaseSpace 4)
  | 0 => hnfSubgroup 4 1 0 4
  | 1 => hnfSubgroup 4 1 2 4
  | 2 => hnfSubgroup 4 2 0 2

private lemma fin3_eq_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma counterexampleSubgroups_valid0 : IsValidHNF 4 1 0 4 :=
  (isValidHNF_def 4 1 0 4).mpr ⟨⟨4, rfl⟩, ⟨1, rfl⟩, by decide, by decide⟩

private lemma counterexampleSubgroups_valid1 : IsValidHNF 4 1 2 4 :=
  (isValidHNF_def 4 1 2 4).mpr ⟨⟨4, rfl⟩, ⟨1, rfl⟩, by decide, by decide⟩

private lemma counterexampleSubgroups_valid2 : IsValidHNF 4 2 0 2 :=
  (isValidHNF_def 4 2 0 2).mpr ⟨⟨2, rfl⟩, ⟨2, rfl⟩, by decide, by decide⟩

private lemma counterexampleSubgroups_card (k : Fin 3) :
    Nat.card (counterexampleSubgroups k) = 4 := by
  rcases fin3_eq_cases k with rfl | rfl | rfl
  · dsimp [counterexampleSubgroups]; rw [card_hnfSubgroup counterexampleSubgroups_valid0]; decide
  · dsimp [counterexampleSubgroups]; rw [card_hnfSubgroup counterexampleSubgroups_valid1]; decide
  · dsimp [counterexampleSubgroups]; rw [card_hnfSubgroup counterexampleSubgroups_valid2]; decide

private lemma counterexampleSubgroups_injective :
    Function.Injective counterexampleSubgroups := by
  have hv0 := counterexampleSubgroups_valid0
  have hv1 := counterexampleSubgroups_valid1
  have hv2 := counterexampleSubgroups_valid2
  intro i j hij
  rcases fin3_eq_cases i with rfl | rfl | rfl <;> rcases fin3_eq_cases j with rfl | rfl | rfl
  · rfl
  · exact absurd hij (hnfSubgroup_ne_of_ne hv0 hv1 (by decide))
  · exact absurd hij (hnfSubgroup_ne_of_ne hv0 hv2 (by decide))
  · exact absurd hij (hnfSubgroup_ne_of_ne hv1 hv0 (by decide))
  · rfl
  · exact absurd hij (hnfSubgroup_ne_of_ne hv1 hv2 (by decide))
  · exact absurd hij (hnfSubgroup_ne_of_ne hv2 hv0 (by decide))
  · exact absurd hij (hnfSubgroup_ne_of_ne hv2 hv1 (by decide))
  · rfl

private lemma zmod4_two_mul_eq_zero_iff (c : ZMod 4) :
    (2 : ZMod 4) * c = 0 ↔ c = 0 ∨ c = 2 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> decide⟩
  have hval : ((2 : ZMod 4) * c).val = 0 := by rw [h, ZMod.val_zero]
  rw [ZMod.val_mul] at hval
  have h2 : (2 : ZMod 4).val = 2 := by decide
  have hc : c.val < 4 := ZMod.val_lt c
  rw [h2] at hval
  rcases (show c.val = 0 ∨ c.val = 2 by omega) with hc0 | hc2
  · exact Or.inl ((ZMod.val_eq_zero c).mp hc0)
  · exact Or.inr (by rw [← ZMod.natCast_zmod_val c, hc2]; norm_num)

private lemma mem_counterexampleSubgroups_iff (α : PhaseSpace 4) :
    (∃ k : Fin 3, α ∈ counterexampleSubgroups k) ↔ α.2 = 0 ∨ α.2 = 2 := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  have hm0 : α ∈ counterexampleSubgroups 0 ↔ α.2 = 0 := by
    dsimp [counterexampleSubgroups]; rw [hnfSubgroup_mem_iff counterexampleSubgroups_valid0]
    refine ⟨by rintro ⟨u, v, rfl⟩; simp [h4], fun h ↦
      ⟨⟨α.1.val, ZMod.val_lt α.1⟩, ⟨0, by decide⟩, Prod.ext (by simp) (by simp [h4, h])⟩⟩
  have hm1 : α ∈ counterexampleSubgroups 1 ↔ (2 : ZMod 4) * α.1 - α.2 = 0 := by
    dsimp [counterexampleSubgroups]; rw [hnfSubgroup_mem_iff counterexampleSubgroups_valid1]
    refine ⟨by rintro ⟨u, v, rfl⟩; simp only [h4, zero_mul, add_zero, Nat.cast_ofNat]; ring,
      fun h ↦ ⟨⟨α.1.val, ZMod.val_lt α.1⟩, ⟨0, by decide⟩, Prod.ext (by simp)
        (by simp only [h4, zero_mul, add_zero, Nat.cast_ofNat, ZMod.natCast_zmod_val]
            linear_combination -h)⟩⟩
  have hm2 : α ∈ counterexampleSubgroups 2 ↔ (2 : ZMod 4) * α.1 = 0 ∧ (2 : ZMod 4) * α.2 = 0 := by
    dsimp [counterexampleSubgroups]; rw [hnfSubgroup_mem_iff counterexampleSubgroups_valid2]
    refine ⟨by rintro ⟨u, v, rfl⟩; simp only [Nat.cast_ofNat]
               exact ⟨by linear_combination (u.1 : ZMod 4) * h4,
                 by linear_combination (v.1 : ZMod 4) * h4⟩, ?_⟩
    rintro ⟨h1, h2⟩
    have hex : ∀ c : ZMod 4, (2 : ZMod 4) * c = 0 →
        ∃ w : Fin (4 / 2), (2 : ZMod 4) * (w.1 : ZMod 4) = c := fun c hc ↦ by
      rcases (zmod4_two_mul_eq_zero_iff c).mp hc with rfl | rfl
      · exact ⟨⟨0, by decide⟩, by decide⟩
      · exact ⟨⟨1, by decide⟩, by decide⟩
    obtain ⟨u, hu⟩ := hex α.1 h1
    obtain ⟨v, hv⟩ := hex α.2 h2
    exact ⟨u, v, Prod.ext (by simpa using hu.symm) (by simpa using hv.symm)⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hmem⟩
    rcases fin3_eq_cases k with rfl | rfl | rfl
    · exact Or.inl (hm0.mp hmem)
    · have h1 := hm1.mp hmem
      exact (zmod4_two_mul_eq_zero_iff α.2).mp (by linear_combination α.1 * h4 - 2 * h1)
    · exact (zmod4_two_mul_eq_zero_iff α.2).mp (hm2.mp hmem).2
  · rintro (h0 | h2)
    · exact ⟨0, hm0.mpr h0⟩
    · rcases (zmod4_two_mul_eq_zero_iff ((2 : ZMod 4) * α.1)).mp
        (by linear_combination α.1 * h4) with h10 | h12
      · exact ⟨2, hm2.mpr ⟨h10, by rw [h2]; decide⟩⟩
      · exact ⟨1, hm1.mpr (by rw [h12, h2]; decide)⟩

private lemma mem_sympDual_closure_iff {d : ℕ} (S : Set (PhaseSpace d)) (u : PhaseSpace d) :
    u ∈ sympDual (AddSubgroup.closure S) ↔ ∀ g ∈ S, sympInner g u = 0 := by
  rw [mem_sympDual]
  refine ⟨fun hu g hg ↦ hu g (AddSubgroup.subset_closure hg), fun h ↦ ?_⟩
  let K : AddSubgroup (PhaseSpace d) :=
    { carrier := {g : PhaseSpace d | sympInner g u = 0}
      zero_mem' := sympInner_zero_left u
      add_mem' := fun {a b} ha hb ↦ by
        change sympInner (a + b) u = 0; rw [sympInner_add_left, ha, hb, add_zero]
      neg_mem' := fun {a} ha ↦ by
        change sympInner (-a) u = 0; rw [sympInner_neg_left, ha, neg_zero] }
  have hle : AddSubgroup.closure S ≤ K := (AddSubgroup.closure_le (K := K)).mpr h
  exact fun g hg ↦ hle hg

private lemma dualOverlapSet_counterexample :
    dualOverlapSet 4 3 counterexampleSubgroups = {0, ((2 : ZMod 4), (0 : ZMod 4))} := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  have hd0 : ∀ u : PhaseSpace 4, u ∈ sympDual (counterexampleSubgroups 0) ↔ u.2 = 0 := fun u ↦ by
    dsimp [counterexampleSubgroups]; rw [hnfSubgroup_def, mem_sympDual_closure_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      sympInner_def, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, h4, zero_mul, one_mul,
      sub_zero, zero_sub, neg_eq_zero]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩
  have hd1 : ∀ u : PhaseSpace 4,
      u ∈ sympDual (counterexampleSubgroups 1) ↔ (2 : ZMod 4) * u.1 - u.2 = 0 := fun u ↦ by
    dsimp [counterexampleSubgroups]; rw [hnfSubgroup_def, mem_sympDual_closure_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      sympInner_def, Nat.cast_ofNat, Nat.cast_one, h4, zero_mul, one_mul, sub_zero]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩
  have hd2 : ∀ u : PhaseSpace 4, u ∈ sympDual (counterexampleSubgroups 2) ↔
      (2 : ZMod 4) * u.1 = 0 ∧ (2 : ZMod 4) * u.2 = 0 := fun u ↦ by
    dsimp [counterexampleSubgroups]; rw [hnfSubgroup_def, mem_sympDual_closure_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      sympInner_def, Nat.cast_ofNat, Nat.cast_zero, zero_mul, sub_zero, zero_sub, neg_eq_zero,
      and_comm]
  ext u
  rw [mem_dualOverlapSet, Finset.mem_insert, Finset.mem_singleton]
  have hpair : (∃ i j : Fin 3, i ≠ j ∧ u ∈ sympDual (counterexampleSubgroups i) ∧
      u ∈ sympDual (counterexampleSubgroups j)) ↔ (2 : ZMod 4) * u.1 = 0 ∧ u.2 = 0 := by
    refine ⟨?_, fun ⟨hu1, hu2⟩ ↦ ⟨0, 1, by decide,
      (hd0 u).mpr hu2, (hd1 u).mpr (by rw [hu1, hu2, sub_zero])⟩⟩
    rintro ⟨i, j, hij, hui, huj⟩
    rcases fin3_eq_cases i with rfl | rfl | rfl <;> rcases fin3_eq_cases j with rfl | rfl | rfl
    · exact (hij rfl).elim
    · exact ⟨by linear_combination (hd1 u).mp huj + (hd0 u).mp hui, (hd0 u).mp hui⟩
    · exact ⟨((hd2 u).mp huj).1, (hd0 u).mp hui⟩
    · exact ⟨by linear_combination (hd1 u).mp hui + (hd0 u).mp huj, (hd0 u).mp huj⟩
    · exact (hij rfl).elim
    · exact ⟨((hd2 u).mp huj).1, by linear_combination -(hd1 u).mp hui + ((hd2 u).mp huj).1⟩
    · exact ⟨((hd2 u).mp hui).1, (hd0 u).mp huj⟩
    · exact ⟨((hd2 u).mp hui).1, by linear_combination -(hd1 u).mp huj + ((hd2 u).mp hui).1⟩
    · exact (hij rfl).elim
  rw [hpair, zmod4_two_mul_eq_zero_iff]
  rcases u with ⟨c, e⟩
  simp only [Prod.mk.injEq, Prod.zero_eq_mk]
  tauto

private lemma two_zero_mem_sympDual_counterexample (k : Fin 3) :
    ((2 : ZMod 4), (0 : ZMod 4)) ∈ sympDual (counterexampleSubgroups k) := by
  rcases fin3_eq_cases k with rfl | rfl | rfl
  · dsimp [counterexampleSubgroups]; rw [hnfSubgroup_def, mem_sympDual_closure_iff]
    rintro g (rfl | rfl) <;> rw [sympInner_def] <;> decide
  · dsimp [counterexampleSubgroups]; rw [hnfSubgroup_def, mem_sympDual_closure_iff]
    rintro g (rfl | rfl) <;> rw [sympInner_def] <;> decide
  · dsimp [counterexampleSubgroups]; rw [hnfSubgroup_def, mem_sympDual_closure_iff]
    rintro g (rfl | rfl) <;> rw [sympInner_def] <;> decide

private lemma rootOfUnity_zmod4_two :
    WeylHeisenberg.rootOfUnity (2 : ZMod 4) = -1 := by
  rw [WeylHeisenberg.rootOfUnity_def]
  have hval : ((2 : ZMod 4).val : ℂ) = 2 := by
    have hv : (2 : ZMod 4).val = 2 := by decide
    rw [hv]; norm_num
  have h4 : ((4 : ℕ) : ℂ) = 4 := by norm_num
  rw [hval, h4]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * 2 / 4 = (Real.pi : ℂ) * Complex.I := by ring
  rw [hexp, Complex.exp_pi_mul_I]

/-- Concrete dimension-$4$ counterexample ($d = 4, K = 4, N = 3$) to the un-repaired overlap
bound: three distinct subgroups of order $4$ satisfy $2 \le N < \min\{(d^2 - 1)/(K - 1),
\mathcal{N}(K)\} = 5$, yet no uncovered channel is orthogonal to $S_{\mathrm{int}}$ and the uniform
mixture is not eternally non-Markovian. -/
theorem theorem2_unrepaired_counterexample :
    Function.Injective counterexampleSubgroups ∧
      (∀ k : Fin 3, Nat.card (counterexampleSubgroups k) = 4) ∧
      2 ≤ 3 ∧ 3 < min ((4 ^ 2 - 1) / (4 - 1)) (subgroupCount 4 4) ∧
      (¬ ∃ α : PhaseSpace 4, α ≠ 0 ∧ (∀ k : Fin 3, α ∉ counterexampleSubgroups k) ∧
        ∀ u ∈ dualOverlapSet 4 3 counterexampleSubgroups, sympInner α u = 0) ∧
      ¬ IsWeylEternallyNonMarkovian 4
        (mixWeights 4 4 3 counterexampleSubgroups (fun _ ↦ 1 / 3) 1) := by
  classical
  have hcount : subgroupCount 4 4 = 7 := by rw [subgroupCount_self_eq_sum_div 4]; decide
  have hno_alpha : ¬ ∃ α : PhaseSpace 4, α ≠ 0 ∧
      (∀ k : Fin 3, α ∉ counterexampleSubgroups k) ∧
      ∀ u ∈ dualOverlapSet 4 3 counterexampleSubgroups, sympInner α u = 0 := by
    rintro ⟨⟨a, b⟩, _, huncov, horth⟩
    have hu0 : ((2 : ZMod 4), (0 : ZMod 4)) ∈ dualOverlapSet 4 3 counterexampleSubgroups := by
      rw [dualOverlapSet_counterexample]; simp
    have hsymp : sympInner (a, b) ((2 : ZMod 4), (0 : ZMod 4)) = 0 := horth _ hu0
    rw [sympInner_def] at hsymp
    simp only [mul_zero, sub_zero] at hsymp
    obtain ⟨k, hk⟩ := (mem_counterexampleSubgroups_iff (a, b)).mpr
      ((zmod4_two_mul_eq_zero_iff b).mp (by simpa [mul_comm] using hsymp))
    exact huncov k hk
  refine ⟨counterexampleSubgroups_injective, counterexampleSubgroups_card, by decide,
    by rw [hcount]; decide, hno_alpha, ?_⟩
  rw [isWeylEternallyNonMarkovian_iff_of_hasDerivAt 4
    (p' := mixWeightsDeriv 4 4 3 counterexampleSubgroups (fun _ ↦ 1 / 3) 1)
    (fun t _ u ↦ hasDerivAt_mixWeights 4 4 3 counterexampleSubgroups (fun _ ↦ 1 / 3) 1 t u)]
  rintro ⟨⟨a, b⟩, hα0, h0, ht⟩
  let x : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hx0 : ∀ k : Fin 3, 0 ≤ x k := fun _ ↦ by dsimp [x]; norm_num
  have hx1 : ∑ k : Fin 3, x k = 1 := by rw [Fin.sum_univ_three]; dsimp [x]; norm_num
  have herase : (dualOverlapSet 4 3 counterexampleSubgroups).erase 0 =
      {((2 : ZMod 4), (0 : ZMod 4))} := by
    rw [dualOverlapSet_counterexample]
    ext u
    simp only [Finset.mem_erase, ne_eq, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hu0, rfl | rfl⟩
      · exact (hu0 rfl).elim
      · rfl
    · rintro rfl
      exact ⟨by decide, Or.inr rfl⟩
  by_cases hcov : ∃ k : Fin 3, (a, b) ∈ counterexampleSubgroups k
  · obtain ⟨k₀, hk₀⟩ := hcov
    have hdual_card (k : Fin 3) : (Nat.card (sympDual (counterexampleSubgroups k)) : ℝ) = 4 := by
      have hc := card_sympDual_eq_sq_div 4 4 (by decide) (counterexampleSubgroups_card k)
      rw [hc]; norm_num
    have hsum_ge : (1 : ℝ) / 3 ≤ ∑ j : Fin 3,
        (if (a, b) ∈ counterexampleSubgroups j then
          (Nat.card (sympDual (counterexampleSubgroups j)) : ℝ) - 1 else -1) *
          rateAuxFunc 1 0 (x j) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk₀)), hdual_card k₀]
      have herase_ge : (∑ _j ∈ Finset.univ.erase k₀, (-(1 / 3 : ℝ))) ≤
          ∑ j ∈ Finset.univ.erase k₀, (if (a, b) ∈ counterexampleSubgroups j then
            (Nat.card (sympDual (counterexampleSubgroups j)) : ℝ) - 1 else -1) *
            rateAuxFunc 1 0 (x j) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [hdual_card j, rateAuxFunc_at_zero]; dsimp [x]
        by_cases hj : (a, b) ∈ counterexampleSubgroups j
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj))]; norm_num
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hj h))]; norm_num
      have herase_val : (∑ _j ∈ Finset.univ.erase k₀, (-(1 / 3 : ℝ))) = -(2 / 3) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
          Fintype.card_fin]; norm_num
      rw [rateAuxFunc_at_zero]; dsimp [x]; linarith
    rw [decayRate_mixWeights_covered 4 4 3 counterexampleSubgroups hx0 hx1 (by decide)
      counterexampleSubgroups_card 1 0 hα0, herase, Finset.sum_singleton, overlapGap_at_zero,
      mul_zero, sub_zero] at h0
    linarith
  · push Not at hcov
    have h1 := ht 1 zero_lt_one
    rw [decayRate_mixWeights_uncovered 4 4 3 counterexampleSubgroups hx0 hx1 (by decide)
      counterexampleSubgroups_card 1 1 hα0 hcov, herase, Finset.sum_singleton] at h1
    have hb_not_even : ¬ (b = 0 ∨ b = 2) :=
      mt (mem_counterexampleSubgroups_iff (a, b)).mpr (not_exists.mpr hcov)
    have hb_odd : b = 1 ∨ b = 3 := by
      have hb_lt : b.val < 4 := ZMod.val_lt b
      have hb0 : b.val ≠ 0 := fun h ↦ hb_not_even (Or.inl ((ZMod.val_eq_zero b).mp h))
      have hb2 : b.val ≠ 2 := fun h ↦
        hb_not_even (Or.inr (by rw [← ZMod.natCast_zmod_val b, h]; norm_num))
      rcases (show b.val = 1 ∨ b.val = 3 by omega) with h1 | h3
      · exact Or.inl (by rw [← ZMod.natCast_zmod_val b, h1]; norm_num)
      · exact Or.inr (by rw [← ZMod.natCast_zmod_val b, h3]; norm_num)
    have hsymp2 : -sympInner (a, b) ((2 : ZMod 4), (0 : ZMod 4)) = 2 := by
      rw [sympInner_def]; simp only [mul_zero, sub_zero]; rcases hb_odd with rfl | rfl <;> decide
    have hk := two_zero_mem_sympDual_counterexample
    have hgap1 : overlapGap 4 3 counterexampleSubgroups x 1 ((2 : ZMod 4), (0 : ZMod 4)) 1 =
        3 * rateAuxFunc 1 1 (1 / 3) - 1 := by
      rw [overlapGap_eq_sum_sub_sum (hdec := fun _ ↦ Classical.propDecidable _),
        Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp [x]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hk 0))),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hk 1))),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hk 2)))]
      have hdws : (1 / 3 : ℝ) + 1 / 3 + 1 / 3 = 1 := by norm_num
      rw [hdws, rateAuxFunc_one]; ring
    rw [hsymp2, rootOfUnity_zmod4_two, hgap1, Fin.sum_univ_three] at h1
    simp only [Complex.neg_re, Complex.one_re, x] at h1
    linarith

end BenchmarksAndCounterexample

end EternalNonMarkovianity

end Papers.arxiv_2605_23852
