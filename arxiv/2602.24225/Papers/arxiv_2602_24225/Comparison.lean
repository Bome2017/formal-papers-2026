module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Weighted Unequal Error
   Protection over a Rayleigh Fading Channel", arXiv:2602.24225 (v2),
   https://arxiv.org/abs/2602.24225v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24225.FadingORAAsymptotics
public import Papers.arxiv_2602_24225.FadingPDSAsymptotics
public import Papers.arxiv_2602_24225.ORAMixedRoots
public import Papers.arxiv_2602_24225.PDSAlgorithms

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Basic

/-!
# Section V: Performance Metrics, Modified Algorithms, and Multi-Layer Comparison

This module formalizes the mathematical definitions and analytical guarantees of Section V of
Adeel Mahmood, *"Weighted Unequal Error Protection over a
Rayleigh Fading Channel"* (`arXiv:2602.24225v2`), proved under standard Lean axioms.

## Main declarations

1. **Exact performance metrics ($N_1, N_2, N_3, N_4$)**: finite-blocklength and asymptotic
   optimal objectives for PDS (`pdsFinitePerf`, `pdsFiniteUnionPerf`, `pdsAsympPerf`) and ORA
   (`oraFinitePerf`, `oraAsympPerf`), with exact convergence $N_1 \to N_2$,
   $N_1^{\mathrm{union}} \to N_2$, and $N_3 \to N_4$ as $n \to \infty$.
2. **v2 Modified Algorithm 2 ($N_5$), literal counterexample, and repaired $N_5^{\mathrm{full}}$**:
   candidate set `pdsModAlg1CandSet` (`main.tex:1617--1641`), finite-blocklength approximations
   `pdsApproxPerf` ($N_5$) and `pdsUnionApproxPerf` ($N_5^{\mathrm{union}}$), attainment
   `exists_pdsModAlg1Opt`, per-layer argmax identity `pdsApproxPerf_eq_sSup_layerMax`, bounds
   $N_5 \le N_1$ and $N_5^{\mathrm{union}} \le N_1^{\mathrm{union}}$, convergence in single-layer
   regimes (`tendsto_pdsApproxPerf_of_two_le_theta`,
   `tendsto_pdsApproxPerf_of_singleLayerThreshold_lt`, `tendsto_pdsApproxPerf_of_K_eq_one`), the
   literal suboptimality counterexample `pdsApproxPerf_literal_suboptimal_fin2_v2`, the repaired
   candidate set `pdsModAlg1FullCandSet` over $1 \le \ell \le \ell_{\mathrm{PDS}}$ with
   unconditional convergence $N_5^{\mathrm{full}} \to N_2$ (`tendsto_pdsFullApproxPerf`), and
   unconditional exactness of Algorithm 2 (`pdsGlobalApproxPerf`).
3. **Modified Algorithm 5 ($N_6$) and Algorithm 4**: candidate set `oraModAlg4CandSet`,
   approximation `oraApproxPerf` ($N_6 \le N_3$), convergence results for $N_6$, and unconditional
   asymptotic exactness of Algorithm 4 (`oraGlobalApproxPerf` and v2 mixed-root
   `oraGlobalApproxPerfV2`).
4. **Dyadic pairwise aggregation and ORA partitioning monotonicity**: pairwise aggregation
   $\vec{d}^{(i)}$ (`pairAggregateVec`) and the exact inequality
   $N_4(2R, \vec{d}', P, \sigma^2) \le N_4(R, \vec{d}, P, \sigma^2)$, together with a concrete
   joint non-vacuity verification on genuine domain parameters (`sectionV_joint_nonvacuity`).

## Formalization Notes

- **Note #4 (`main.tex:1617--1641`, `arXiv:2602.24225v2`)**: In v2 Section V, $N_5$ was updated
  from Modified Algorithm 3 to Modified Algorithm 2, but Bullet 3 (`main.tex:1633`) retained the
  index set $\ell \in \mathcal{L}_p(\theta, R, \vec{d})$ instead of Algorithm 2's range
  $1 \le \ell \le \ell_{\mathrm{PDS}}$. On $(K = 2, R = 6, P = 2520, \sigma^2 = 1, \theta = 1/40,
  \vec{d} = (51/100, 49/100))$, this omits the secondary-branch optimal point so the literal $N_5$
  fails to converge to $N_2$ (`pdsApproxPerf_literal_suboptimal_fin2_v2`). Replacing
  $\mathcal{L}_p(\theta, R, \vec{d})$ with $\{1, \dots, \ell_{\mathrm{PDS}}\}$ yields the sharp
  repaired candidate set `pdsModAlg1FullCandSet` (`pdsFullApproxPerf`), which satisfies
  unconditional convergence $N_5^{\mathrm{full}} \to N_2$ and $N_1 - N_5^{\mathrm{full}} \to 0$
  (`tendsto_pdsFullApproxPerf`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_24225

open Filter Real Set
open scoped BigOperators Topology

/-! ### 1. Exact Performance Metrics $N_1, N_2, N_3, N_4$ -/

section ExactMetrics

/-- Finite-blocklength PDS performance metric
$N_1 := \sup_{\vec{\alpha} \in \Delta^{K-1}} G_n(\vec{\alpha})$ (Section V). -/
def pdsFinitePerf {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) : ℝ :=
  sSup (pdsFiniteObj n R P σSq d '' probSimplex K)

theorem pdsFinitePerf_def {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) :
    pdsFinitePerf n R P σSq d = sSup (pdsFiniteObj n R P σSq d '' probSimplex K) := by rfl

/-- Repaired union-bound finite-blocklength PDS performance metric
$N_1^{\mathrm{union}} := \sup_{\vec{\alpha} \in \Delta^{K-1}}
G_n^{\mathrm{union}}(\vec{\alpha})$. -/
def pdsFiniteUnionPerf {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) : ℝ :=
  sSup (pdsFiniteUnionObj n R P σSq d '' probSimplex K)

theorem pdsFiniteUnionPerf_def {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) :
    pdsFiniteUnionPerf n R P σSq d =
      sSup (pdsFiniteUnionObj n R P σSq d '' probSimplex K) := by rfl

/-- Asymptotic PDS performance metric
$N_2 := \sup_{\vec{x} \in \mathcal{S}_K} G(\vec{x})$ (Section V). -/
def pdsAsympPerf {K : ℕ} (P R σSq : ℝ) (d : Fin K → ℝ) : ℝ :=
  sSup (pdsTransformedObj (snrRatio R P σSq) d '' pdsTransformedSimplex R K)

theorem pdsAsympPerf_def {K : ℕ} (P R σSq : ℝ) (d : Fin K → ℝ) :
    pdsAsympPerf P R σSq d =
      sSup (pdsTransformedObj (snrRatio R P σSq) d '' pdsTransformedSimplex R K) := by rfl

/-- Finite-blocklength ORA performance metric
$N_3 := \sup_{\vec{w} \in \Delta_n^{K-1}} T_n(\vec{w})$ (Section V). -/
def oraFinitePerf {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) : ℝ :=
  sSup (oraFiniteObj n R P σSq d '' intSimplex n K)

theorem oraFinitePerf_def {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) :
    oraFinitePerf n R P σSq d = sSup (oraFiniteObj n R P σSq d '' intSimplex n K) := by rfl

/-- Asymptotic ORA performance metric
$N_4 := \sup_{\vec{v} \in \Delta^{K-1}} T(\vec{v})$ with $\theta = (2^R - 1)/(P \sigma^2)$
(Section V). -/
def oraAsympPerf {K : ℕ} (R P σSq : ℝ) (d : Fin K → ℝ) : ℝ :=
  sSup (oraAsympObj R (snrRatio R P σSq) d '' probSimplex K)

theorem oraAsympPerf_def {K : ℕ} (R P σSq : ℝ) (d : Fin K → ℝ) :
    oraAsympPerf R P σSq d =
      sSup (oraAsympObj R (snrRatio R P σSq) d '' probSimplex K) := by rfl

/-- Identification of $N_2$ with the supremum of `pdsAsympObj` on $\Delta^{K-1}$ via Lemma 4. -/
theorem pdsAsympPerf_eq_sSup_pdsAsympObj {K : ℕ} (hK : 0 < K) {P R σSq : ℝ} (hP : 0 < P)
    (hR : 0 < R) (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    pdsAsympPerf P R σSq d = sSup (pdsAsympObj P R σSq d '' probSimplex K) := by
  rw [pdsAsympPerf_def, sSup_pdsAsympObj_eq_sSup_pdsTransformedObj hK hP hR hσ hd]

/-- Identification of $N_2$ with the supremum of `pdsAsympPrefixObj` on $\Delta^{K-1}$. -/
theorem pdsAsympPerf_eq_sSup_pdsAsympPrefixObj {K : ℕ} (hK : 0 < K) {P R σSq : ℝ}
    (hP : 0 < P) (hR : 0 < R) (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    pdsAsympPerf P R σSq d = sSup (pdsAsympPrefixObj P R σSq d '' probSimplex K) := by
  rw [pdsAsympPerf_eq_sSup_pdsAsympObj hK hP hR hσ hd,
    sSup_pdsAsympPrefixObj_eq_sSup_pdsAsympObj hK hP hR hσ hd]

/-- Pointwise dominance $N_1^{\mathrm{union}} \le N_1$ for all $n \ge 1$. -/
theorem pdsFiniteUnionPerf_le_pdsFinitePerf {K : ℕ} (hK : 0 < K) {n : ℕ} (hn : 1 ≤ n)
    {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ}
    (hd : ∀ i, 0 ≤ d i) :
    pdsFiniteUnionPerf n R P σSq d ≤ pdsFinitePerf n R P σSq d := by
  rw [pdsFiniteUnionPerf_def, pdsFinitePerf_def]
  refine csSup_le ((probSimplex_nonempty hK).image _) ?_
  rintro _ ⟨α, hα, rfl⟩
  exact (pdsFiniteUnionObj_le_pdsFiniteObj n R P σSq hd α).trans
    (le_csSup (((isCompact_probSimplex K).image_of_continuousOn
      (continuousOn_pdsFiniteObj_probSimplex hn hR hP hσ d)).bddAbove) ⟨α, hα, rfl⟩)

/-- Convergence $N_1 \to N_2$ as $n \to \infty$ (Section V / Theorem 2). -/
theorem tendsto_pdsFinitePerf {K : ℕ} (hK : 0 < K) {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P)
    (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    Tendsto (fun n : ℕ ↦ pdsFinitePerf n R P σSq d) atTop (𝓝 (pdsAsympPerf P R σSq d)) := by
  rw [pdsAsympPerf_eq_sSup_pdsAsympObj hK hP hR hσ hd]
  exact tendsto_sSup_pdsFiniteObj_asympObj hK hR hP hσ hd

/-- Convergence $N_1^{\mathrm{union}} \to N_2$ as $n \to \infty$. -/
theorem tendsto_pdsFiniteUnionPerf {K : ℕ} (hK : 0 < K) {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P)
    (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    Tendsto (fun n : ℕ ↦ pdsFiniteUnionPerf n R P σSq d) atTop (𝓝 (pdsAsympPerf P R σSq d)) := by
  rw [pdsAsympPerf_eq_sSup_pdsAsympObj hK hP hR hσ hd]
  exact tendsto_sSup_pdsFiniteUnionObj_asympObj hK hR hP hσ hd

/-- Convergence $N_3 \to N_4$ as $n \to \infty$ (Section V / Theorem 9). -/
theorem tendsto_oraFinitePerf {K : ℕ} (hK : 0 < K) {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P)
    (hσ : 0 < σSq) (d : Fin K → ℝ) :
    Tendsto (fun n : ℕ ↦ oraFinitePerf n R P σSq d) atTop (𝓝 (oraAsympPerf R P σSq d)) :=
  tendsto_sSup_oraFiniteObj hK hR hP hσ d

end ExactMetrics

/-! ### 2. Finite-Candidate Supremum Convergence Helper -/

section FiniteSupHelper

private lemma tendsto_sSup_image_finite {α : Type*} {S : Set α} (hS : S.Finite)
    (hne : S.Nonempty) {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ x ∈ S, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ sSup (f n '' S)) atTop (𝓝 (sSup (g '' S))) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact absurd hne Set.not_nonempty_empty
  | @insert a s ha hs ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne_s
    · simpa [Set.image_insert_eq, Set.image_empty] using hf a (Set.mem_insert a ∅)
    · have hih := ih hne_s fun x hx ↦ hf x (Set.mem_insert_of_mem a hx)
      have hfa := hf a (Set.mem_insert a s)
      have hmax := hfa.max hih
      have hrhs : max (g a) (sSup (g '' s)) = sSup (g '' insert a s) := by
        rw [Set.image_insert_eq, Set.insert_eq, csSup_union bddAbove_singleton
          (Set.singleton_nonempty _) (hs.image g).bddAbove (hne_s.image g), csSup_singleton]
      rw [hrhs] at hmax
      refine hmax.congr fun n ↦ ?_
      rw [Set.image_insert_eq, Set.insert_eq, csSup_union bddAbove_singleton
        (Set.singleton_nonempty _) (hs.image (f n)).bddAbove (hne_s.image (f n)), csSup_singleton]

end FiniteSupHelper

/-! ### 3. v2 Modified Algorithm 2 ($N_5$), Literal Counterexample,
  and Repaired $N_5^{\mathrm{full}}$ -/

section PDSApprox

/-- Candidate set in $\mathcal{S}_K$ evaluated by literal v2 Modified Algorithm 2
(`main.tex:1617--1641`): for $K = 1$ or $\theta > \theta_{\mathrm{single}}$, it evaluates the
heuristic candidates $\{\vec{x}_i : 1 \le i \le K\}$; otherwise it evaluates
$(\bigcup_{\ell \in \mathcal{L}_p(\theta, R, \vec{d})} \mathcal{C}_\ell) \cup
\{\vec{x}_i : 1 \le i \le K\}$. -/
def pdsModAlg1CandSet {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) : Set (Fin K → ℝ) :=
  if hK2 : 1 < K then
    if pdsSingleLayerThreshold hK2 R d < θ then Set.range (pdsHeuristicInit R d)
    else
      (⋃ ℓ ∈ pdsLocalIndexSet R θ d, pdsGlobalCandSet R θ d ℓ) ∪
        Set.range (pdsHeuristicInit R d)
  else Set.range (pdsHeuristicInit R d)

theorem pdsModAlg1CandSet_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) :
    pdsModAlg1CandSet R θ d =
      if hK2 : 1 < K then
        if pdsSingleLayerThreshold hK2 R d < θ then Set.range (pdsHeuristicInit R d)
        else
          (⋃ ℓ ∈ pdsLocalIndexSet R θ d, pdsGlobalCandSet R θ d ℓ) ∪
            Set.range (pdsHeuristicInit R d)
      else Set.range (pdsHeuristicInit R d) := by rfl

theorem pdsModAlg1CandSet_finite {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    (pdsModAlg1CandSet R θ d).Finite := by
  rw [pdsModAlg1CandSet_def]
  split_ifs
  · exact Set.finite_range _
  · refine ((pdsLocalIndexSet R θ d).finite_toSet.biUnion fun ℓ hℓ ↦ ?_).union
      (Set.finite_range _)
    exact finite_pdsGlobalCandSet_of_le hR hθ hd ((mem_pdsLocalIndexSet_iff R θ d ℓ).mp hℓ).1
  · exact Set.finite_range _

theorem pdsHeuristicInit_mem_pdsModAlg1CandSet {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (i : Fin K) :
    pdsHeuristicInit R d i ∈ pdsModAlg1CandSet R θ d := by
  rw [pdsModAlg1CandSet_def]
  split_ifs
  · exact ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩
  · exact ⟨i, rfl⟩

theorem pdsModAlg1CandSet_nonempty {K : ℕ} (hK : 0 < K) (R θ : ℝ) (d : Fin K → ℝ) :
    (pdsModAlg1CandSet R θ d).Nonempty :=
  ⟨pdsHeuristicInit R d ⟨0, hK⟩, pdsHeuristicInit_mem_pdsModAlg1CandSet R θ d ⟨0, hK⟩⟩

/-- For any importance vector $\vec{d}$, the first heuristic initialization $\vec{x}_1$ equals
the single-layer allocation $(1, 0, \dots, 0)$. -/
theorem pdsHeuristicInit_zero_eq_single {K : ℕ} (hK : 0 < K) (R : ℝ) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) :
    pdsHeuristicInit R d ⟨0, hK⟩ = Pi.single ⟨0, hK⟩ 1 := by
  ext j
  rw [pdsHeuristicInit_def]
  by_cases hj : j = ⟨0, hK⟩
  · subst hj
    have hfilt : (Finset.univ.filter fun n : Fin K ↦ n ≤ ⟨0, hK⟩) = {⟨0, hK⟩} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.le_def]
      omega
    have hd0 : d ⟨0, hK⟩ ≠ 0 := (hd.2 ⟨0, hK⟩).ne'
    simp [hfilt, pow_zero, div_one, Pi.single_eq_same, inv_mul_cancel₀ hd0]
  · have hnotle : ¬ j ≤ ⟨0, hK⟩ := by
      intro hle
      exact hj (Fin.ext (Nat.eq_zero_of_le_zero hle))
    simp [hnotle, Pi.single_eq_of_ne hj]

theorem pdsModAlg1CandSet_subset_pdsTransformedSimplex {K : ℕ} {R θ : ℝ}
    (hR : 0 ≤ R) (hθ : 0 < θ) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    pdsModAlg1CandSet R θ d ⊆ pdsTransformedSimplex R K := by
  intro x hx
  rw [pdsModAlg1CandSet_def] at hx
  split_ifs at hx
  · rcases hx with ⟨i, rfl⟩
    exact pdsHeuristicInit_mem_pdsTransformedSimplex R hd i
  · rcases hx with hxU | ⟨i, rfl⟩
    · rcases Set.mem_iUnion₂.mp hxU with ⟨ℓ, _, hxℓ⟩
      exact pdsGlobalCandSet_subset_pdsTransformedSimplex hR hθ hd ℓ hxℓ
    · exact pdsHeuristicInit_mem_pdsTransformedSimplex R hd i
  · rcases hx with ⟨i, rfl⟩
    exact pdsHeuristicInit_mem_pdsTransformedSimplex R hd i

/-- For every $\ell \in \mathcal{L}_p(\theta, R, \vec{d})$, the per-layer global candidate set
$\mathcal{C}_\ell$ is nonempty. -/
theorem pdsGlobalCandSet_nonempty_of_mem_pdsLocalIndexSet {K : ℕ} {R θ : ℝ}
    (hR : 0 ≤ R) (hθ : 0 < θ) {d : Fin K → ℝ} (hd : IsImportanceVec d) {ℓ : Fin K}
    (hℓ : ℓ ∈ pdsLocalIndexSet R θ d) :
    (pdsGlobalCandSet R θ d ℓ).Nonempty := by
  rw [pdsGlobalCandSet_def]
  split_ifs with h0
  · exact Set.singleton_nonempty _
  · obtain ⟨lam, ⟨hlam, hsum⟩, _⟩ :=
      existsUnique_pdsSumMinus_eq_one_of_mem_pdsLocalIndexSet hR hθ hd hℓ
    obtain ⟨_, hupp, hlow⟩ := (mem_pdsLocalIndexSet_iff R θ d ℓ).mp hℓ
    exact ⟨pdsCandMinus R θ d ℓ lam, Or.inl ⟨lam, ⟨hlam, hupp, hlow, hsum⟩, rfl⟩⟩

/-- Literal v2 Modified Algorithm 2 finite-blocklength performance approximation $N_5$
(`eq. (\ref{n5defo})`, `main.tex:1617--1641`): maximum of $G_n(M_B^{-1}(\vec{x}))$ over
`pdsModAlg1CandSet`. -/
def pdsApproxPerf {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) : ℝ :=
  sSup ((fun x ↦ pdsFiniteObj n R P σSq d (pdsFromTransformed R x)) ''
    pdsModAlg1CandSet R (snrRatio R P σSq) d)

theorem pdsApproxPerf_def {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) :
    pdsApproxPerf n R P σSq d =
      sSup ((fun x ↦ pdsFiniteObj n R P σSq d (pdsFromTransformed R x)) ''
        pdsModAlg1CandSet R (snrRatio R P σSq) d) := by rfl

/-- Union-bound counterpart $N_5^{\mathrm{union}}$ of literal v2 Modified Algorithm 2's
performance approximation. -/
def pdsUnionApproxPerf {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) : ℝ :=
  sSup ((fun x ↦ pdsFiniteUnionObj n R P σSq d (pdsFromTransformed R x)) ''
    pdsModAlg1CandSet R (snrRatio R P σSq) d)

theorem pdsUnionApproxPerf_def {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) :
    pdsUnionApproxPerf n R P σSq d =
      sSup ((fun x ↦ pdsFiniteUnionObj n R P σSq d (pdsFromTransformed R x)) ''
        pdsModAlg1CandSet R (snrRatio R P σSq) d) := by rfl

/-- Attainment of the maximum $N_5$ by a candidate $\vec{x}^{\star, n}$ in v2 Modified
Algorithm 2's candidate set. -/
theorem exists_pdsModAlg1Opt {K : ℕ} (hK : 0 < K) (n : ℕ) {R P σSq : ℝ} (hR : 0 < R)
    (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    ∃ x ∈ pdsModAlg1CandSet R (snrRatio R P σSq) d,
      pdsFiniteObj n R P σSq d (pdsFromTransformed R x) = pdsApproxPerf n R P σSq d ∧
      ∀ y ∈ pdsModAlg1CandSet R (snrRatio R P σSq) d,
        pdsFiniteObj n R P σSq d (pdsFromTransformed R y) ≤
          pdsFiniteObj n R P σSq d (pdsFromTransformed R x) := by
  classical
  have hθ := snrRatio_pos hR hP hσ
  have hfin := pdsModAlg1CandSet_finite hR hθ hd
  have hne := pdsModAlg1CandSet_nonempty hK R (snrRatio R P σSq) d
  obtain ⟨x, hx, hmax⟩ := hfin.toFinset.exists_max_image
    (fun z ↦ pdsFiniteObj n R P σSq d (pdsFromTransformed R z))
    (hfin.toFinset_nonempty.mpr hne)
  have hx' : x ∈ pdsModAlg1CandSet R (snrRatio R P σSq) d := hfin.mem_toFinset.mp hx
  have hmax' : ∀ y ∈ pdsModAlg1CandSet R (snrRatio R P σSq) d,
      pdsFiniteObj n R P σSq d (pdsFromTransformed R y) ≤
        pdsFiniteObj n R P σSq d (pdsFromTransformed R x) :=
    fun y hy ↦ hmax y (hfin.mem_toFinset.mpr hy)
  refine ⟨x, hx', ?_, hmax'⟩
  rw [pdsApproxPerf_def]
  exact le_antisymm (le_csSup (hfin.image _).bddAbove ⟨x, hx', rfl⟩)
    (csSup_le (hne.image _) fun _ ⟨y, hy, hEq⟩ ↦ hEq ▸ hmax' y hy)

/-- Per-layer argmax characterization of v2 Modified Algorithm 2 (`main.tex:1627--1635`): when
$K > 1$ and $\theta \le \theta_{\mathrm{single}}$, taking a finite-blocklength maximizer
$\vec{x}^{(\ell, n)} \in \arg\max_{\vec{x} \in \mathcal{C}_\ell} G_n(M_B^{-1}(\vec{x}))$ for each
$\ell \in \mathcal{L}_p(\theta, R, \vec{d})$ and then maximizing over
$\{\vec{x}^{(\ell, n)} : \ell \in \mathcal{L}_p\} \cup \{\vec{x}_i : 1 \le i \le K\}$ equals
`pdsApproxPerf`. -/
theorem pdsApproxPerf_eq_sSup_layerMax {K : ℕ} (hK2 : 1 < K) (n : ℕ) {R P σSq : ℝ}
    (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : IsImportanceVec d)
    (hle : snrRatio R P σSq ≤ pdsSingleLayerThreshold hK2 R d)
    (xLayer : Fin K → Fin K → ℝ)
    (hxLayer : ∀ ℓ ∈ pdsLocalIndexSet R (snrRatio R P σSq) d,
      xLayer ℓ ∈ pdsGlobalCandSet R (snrRatio R P σSq) d ℓ ∧
        ∀ x ∈ pdsGlobalCandSet R (snrRatio R P σSq) d ℓ,
          pdsFiniteObj n R P σSq d (pdsFromTransformed R x) ≤
            pdsFiniteObj n R P σSq d (pdsFromTransformed R (xLayer ℓ))) :
    pdsApproxPerf n R P σSq d =
      sSup ((fun x ↦ pdsFiniteObj n R P σSq d (pdsFromTransformed R x)) ''
        ((xLayer '' (pdsLocalIndexSet R (snrRatio R P σSq) d : Set (Fin K))) ∪
          Set.range (pdsHeuristicInit R d))) := by
  have hK : 0 < K := by omega
  have hθ := snrRatio_pos hR hP hσ
  let f : (Fin K → ℝ) → ℝ := fun x ↦ pdsFiniteObj n R P σSq d (pdsFromTransformed R x)
  let S₁ : Set (Fin K → ℝ) := pdsModAlg1CandSet R (snrRatio R P σSq) d
  let S₂ : Set (Fin K → ℝ) :=
    (xLayer '' (pdsLocalIndexSet R (snrRatio R P σSq) d : Set (Fin K))) ∪
      Set.range (pdsHeuristicInit R d)
  have hS₁_eq : S₁ = (⋃ ℓ ∈ pdsLocalIndexSet R (snrRatio R P σSq) d,
      pdsGlobalCandSet R (snrRatio R P σSq) d ℓ) ∪ Set.range (pdsHeuristicInit R d) := by
    dsimp only [S₁]
    rw [pdsModAlg1CandSet_def]
    simp only [hK2, ↓reduceDIte, not_lt.mpr hle, ↓reduceIte]
  have hfin₁ : S₁.Finite := pdsModAlg1CandSet_finite hR hθ hd
  have hne₁ : S₁.Nonempty := pdsModAlg1CandSet_nonempty hK _ _ _
  have hfin₂ : S₂.Finite :=
    ((pdsLocalIndexSet R (snrRatio R P σSq) d).finite_toSet.image _).union (Set.finite_range _)
  have hne₂ : S₂.Nonempty := ⟨pdsHeuristicInit R d ⟨0, hK⟩, Or.inr ⟨⟨0, hK⟩, rfl⟩⟩
  have hsub : S₂ ⊆ S₁ := by
    rw [hS₁_eq]
    rintro x (⟨ℓ, hℓ, rfl⟩ | hx)
    · exact Or.inl (Set.mem_biUnion hℓ (hxLayer ℓ hℓ).1)
    · exact Or.inr hx
  rw [pdsApproxPerf_def]
  refine le_antisymm ?_ (csSup_le_csSup (hfin₁.image f).bddAbove (hne₂.image f)
    (Set.image_mono hsub))
  refine csSup_le (hne₁.image f) ?_
  rintro _ ⟨x, hx, rfl⟩
  change x ∈ S₁ at hx
  rw [hS₁_eq] at hx
  rcases hx with hxU | hxH
  · rcases Set.mem_iUnion₂.mp hxU with ⟨ℓ, hℓ, hxℓ⟩
    exact ((hxLayer ℓ hℓ).2 x hxℓ).trans
      (le_csSup (hfin₂.image f).bddAbove ⟨xLayer ℓ, Or.inl ⟨ℓ, hℓ, rfl⟩, rfl⟩)
  · exact le_csSup (hfin₂.image f).bddAbove ⟨x, Or.inr hxH, rfl⟩

/-- Bound $N_5 \le N_1$ (Section V). -/
theorem pdsApproxPerf_le_pdsFinitePerf {K : ℕ} (hK : 0 < K) {n : ℕ} (hn : 1 ≤ n)
    {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) :
    pdsApproxPerf n R P σSq d ≤ pdsFinitePerf n R P σSq d := by
  have hθ : 0 < snrRatio R P σSq := snrRatio_pos hR hP hσ
  have hne := pdsModAlg1CandSet_nonempty hK R (snrRatio R P σSq) d
  rw [pdsApproxPerf_def, pdsFinitePerf_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxS : x ∈ pdsTransformedSimplex R K :=
    pdsModAlg1CandSet_subset_pdsTransformedSimplex hR.le hθ hd hx
  exact le_csSup (((isCompact_probSimplex K).image_of_continuousOn
    (continuousOn_pdsFiniteObj_probSimplex hn hR hP hσ d)).bddAbove)
    ⟨pdsFromTransformed R x, (mapsTo_pdsFromTransformed hR.le hxS).1, rfl⟩

/-- Bound $N_5^{\mathrm{union}} \le N_1^{\mathrm{union}}$. -/
theorem pdsUnionApproxPerf_le_pdsFiniteUnionPerf {K : ℕ} (hK : 0 < K) {n : ℕ} (hn : 1 ≤ n)
    {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) :
    pdsUnionApproxPerf n R P σSq d ≤ pdsFiniteUnionPerf n R P σSq d := by
  have hθ : 0 < snrRatio R P σSq := snrRatio_pos hR hP hσ
  have hne := pdsModAlg1CandSet_nonempty hK R (snrRatio R P σSq) d
  rw [pdsUnionApproxPerf_def, pdsFiniteUnionPerf_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxS : x ∈ pdsTransformedSimplex R K :=
    pdsModAlg1CandSet_subset_pdsTransformedSimplex hR.le hθ hd hx
  exact le_csSup (((isCompact_probSimplex K).image_of_continuousOn
    (continuousOn_pdsFiniteUnionObj_probSimplex hn hR hP hσ d)).bddAbove)
    ⟨pdsFromTransformed R x, (mapsTo_pdsFromTransformed hR.le hxS).1, rfl⟩

/-- Exact asymptotic limit of $N_5$ as $n \to \infty$ over the v2 Modified Algorithm 2
candidate set. -/
theorem tendsto_pdsApproxPerf {K : ℕ} (hK : 0 < K) {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P)
    (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    Tendsto (fun n : ℕ ↦ pdsApproxPerf n R P σSq d) atTop
      (𝓝 (sSup ((fun x ↦ pdsAsympPrefixObj P R σSq d (pdsFromTransformed R x)) ''
        pdsModAlg1CandSet R (snrRatio R P σSq) d))) := by
  have hθ : 0 < snrRatio R P σSq := snrRatio_pos hR hP hσ
  refine tendsto_sSup_image_finite (pdsModAlg1CandSet_finite hR hθ hd)
    (pdsModAlg1CandSet_nonempty hK _ _ _) fun x hx ↦ ?_
  have hα : pdsFromTransformed R x ∈ probSimplex K :=
    (mapsTo_pdsFromTransformed hR.le
      (pdsModAlg1CandSet_subset_pdsTransformedSimplex hR.le hθ hd hx)).1
  exact tendsto_pdsFiniteObj_seq hR hP hσ d hα (fun _ ↦ hα) tendsto_const_nhds

/-- Exact asymptotic limit of $N_5^{\mathrm{union}}$ as $n \to \infty$. -/
theorem tendsto_pdsUnionApproxPerf {K : ℕ} (hK : 0 < K) {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P)
    (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    Tendsto (fun n : ℕ ↦ pdsUnionApproxPerf n R P σSq d) atTop
      (𝓝 (sSup ((fun x ↦ pdsAsympPrefixObj P R σSq d (pdsFromTransformed R x)) ''
        pdsModAlg1CandSet R (snrRatio R P σSq) d))) := by
  have hθ : 0 < snrRatio R P σSq := snrRatio_pos hR hP hσ
  refine tendsto_sSup_image_finite (pdsModAlg1CandSet_finite hR hθ hd)
    (pdsModAlg1CandSet_nonempty hK _ _ _) fun x hx ↦ ?_
  have hα : pdsFromTransformed R x ∈ probSimplex K :=
    (mapsTo_pdsFromTransformed hR.le
      (pdsModAlg1CandSet_subset_pdsTransformedSimplex hR.le hθ hd hx)).1
  exact tendsto_pdsFiniteUnionObj_seq hR hP hσ d hα (fun _ ↦ hα) tendsto_const_nhds

private lemma tendsto_sSup_pdsCandSet_of_mem {K : ℕ} (hK : 0 < K) {R P σSq : ℝ}
    (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : IsImportanceVec d)
    {S : Set (Fin K → ℝ)} (hfin : S.Finite) (hsub : S ⊆ pdsTransformedSimplex R K)
    {xStar : Fin K → ℝ} (hxStar : IsOptPDSTransformed R (snrRatio R P σSq) d xStar)
    (hmem : xStar ∈ S) :
    Tendsto (fun n : ℕ ↦
        sSup ((fun x ↦ pdsFiniteObj n R P σSq d (pdsFromTransformed R x)) '' S))
      atTop (𝓝 (pdsAsympPerf P R σSq d)) ∧
      Tendsto (fun n : ℕ ↦ pdsFinitePerf n R P σSq d -
          sSup ((fun x ↦ pdsFiniteObj n R P σSq d (pdsFromTransformed R x)) '' S))
        atTop (𝓝 0) := by
  have hθ : 0 < snrRatio R P σSq := snrRatio_pos hR hP hσ
  have hne : S.Nonempty := ⟨xStar, hmem⟩
  have hαOpt : IsOptPDSUnmaxedSplit P R σSq d (pdsFromTransformed R xStar) :=
    (isOptPDSTransformed_iff_isOptPDSUnmaxedSplit_pdsFromTransformed
      hP hR hσ hd hxStar.1).mp hxStar
  have hpref_eq :
      pdsAsympPrefixObj P R σSq d (pdsFromTransformed R xStar) = pdsAsympPerf P R σSq d := by
    rw [pdsAsympPrefixObj_eq_pdsAsympObj_of_monotone
      (hαOpt.monotone_pdsThreshold hP hR hσ hd),
      pdsAsympObj_eq_pdsTransformedObj hP hσ,
      pdsToTransformed_pdsFromTransformed, pdsAsympPerf_def]
    exact le_antisymm
      (le_csSup ((isCompact_pdsTransformedSimplex hR.le K).image
        (continuous_pdsTransformedObj hθ d)).bddAbove ⟨xStar, hxStar.1, rfl⟩)
      (csSup_le ((pdsTransformedSimplex_nonempty hK).image _) fun _ ⟨x, hx, hEq⟩ ↦
        hEq ▸ hxStar.2 hx)
  have hsup_eq :
      sSup ((fun x ↦ pdsAsympPrefixObj P R σSq d (pdsFromTransformed R x)) '' S) =
        pdsAsympPerf P R σSq d := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hα := (mapsTo_pdsFromTransformed hR.le (hsub hx)).1
      refine (pdsAsympPrefixObj_le_pdsAsympObj hP hR hσ (fun i ↦ (hd.2 i).le) _).trans ?_
      rw [pdsAsympPerf_eq_sSup_pdsAsympObj hK hP hR hσ hd]
      exact le_csSup ((isCompact_probSimplex K).image (continuous_pdsAsympObj hP hR hσ d)).bddAbove
        ⟨pdsFromTransformed R x, hα, rfl⟩
    · rw [← hpref_eq]
      exact le_csSup (hfin.image _).bddAbove ⟨xStar, hmem, rfl⟩
  have ht : Tendsto (fun n : ℕ ↦
      sSup ((fun x ↦ pdsFiniteObj n R P σSq d (pdsFromTransformed R x)) '' S)) atTop
      (𝓝 (sSup ((fun x ↦ pdsAsympPrefixObj P R σSq d (pdsFromTransformed R x)) '' S))) :=
    tendsto_sSup_image_finite hfin hne fun x hx ↦
      tendsto_pdsFiniteObj_seq hR hP hσ d (mapsTo_pdsFromTransformed hR.le (hsub hx)).1
        (fun _ ↦ (mapsTo_pdsFromTransformed hR.le (hsub hx)).1) tendsto_const_nhds
  rw [hsup_eq] at ht
  refine ⟨ht, ?_⟩
  simpa using (tendsto_pdsFinitePerf hK hR hP hσ hd).sub ht

/-- If an asymptotically optimal transformed PDS split $\vec{x}^\star$ lies in the v2 Modified
Algorithm 2 candidate set, then $N_5 \to N_2$ and $N_1 - N_5 \to 0$ as $n \to \infty$
(Section V). -/
theorem tendsto_pdsApproxPerf_of_mem_cand {K : ℕ} (hK : 0 < K) {R P σSq : ℝ}
    (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : IsImportanceVec d)
    {xStar : Fin K → ℝ} (hxStar : IsOptPDSTransformed R (snrRatio R P σSq) d xStar)
    (hmem : xStar ∈ pdsModAlg1CandSet R (snrRatio R P σSq) d) :
    Tendsto (fun n : ℕ ↦ pdsApproxPerf n R P σSq d) atTop (𝓝 (pdsAsympPerf P R σSq d)) ∧
      Tendsto (fun n : ℕ ↦ pdsFinitePerf n R P σSq d - pdsApproxPerf n R P σSq d) atTop
        (𝓝 0) :=
  tendsto_sSup_pdsCandSet_of_mem hK hR hP hσ hd
    (pdsModAlg1CandSet_finite hR (snrRatio_pos hR hP hσ) hd)
    (pdsModAlg1CandSet_subset_pdsTransformedSimplex hR.le (snrRatio_pos hR hP hσ) hd)
    hxStar hmem

/-- Unconditional convergence $N_5 \to N_2$ and $N_1 - N_5 \to 0$ in the single-layer regime
$\theta \ge 2$ (Theorem 5 + Section V). -/
theorem tendsto_pdsApproxPerf_of_two_le_theta {K : ℕ} (hK : 0 < K) {R P σSq : ℝ}
    (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) (hθ2 : 2 ≤ snrRatio R P σSq)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    Tendsto (fun n : ℕ ↦ pdsApproxPerf n R P σSq d) atTop (𝓝 (pdsAsympPerf P R σSq d)) ∧
      Tendsto (fun n : ℕ ↦ pdsFinitePerf n R P σSq d - pdsApproxPerf n R P σSq d) atTop
        (𝓝 0) := by
  refine tendsto_pdsApproxPerf_of_mem_cand hK hR hP hσ hd
    (isOptPDSTransformed_single_of_two_le hK hR hθ2 hd) ?_
  rw [← pdsHeuristicInit_zero_eq_single hK R hd]
  exact pdsHeuristicInit_mem_pdsModAlg1CandSet R (snrRatio R P σSq) d ⟨0, hK⟩

/-- Unconditional convergence $N_5 \to N_2$ and $N_1 - N_5 \to 0$ in the single-layer threshold
regime $\theta > \theta_{\mathrm{single}}(R, \vec{d})$ (Section V). -/
theorem tendsto_pdsApproxPerf_of_singleLayerThreshold_lt {K : ℕ} (hK2 : 1 < K) {R P σSq : ℝ}
    (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : IsImportanceVec d)
    (hgt : pdsSingleLayerThreshold hK2 R d < snrRatio R P σSq) :
    Tendsto (fun n : ℕ ↦ pdsApproxPerf n R P σSq d) atTop (𝓝 (pdsAsympPerf P R σSq d)) ∧
      Tendsto (fun n : ℕ ↦ pdsFinitePerf n R P σSq d - pdsApproxPerf n R P σSq d) atTop
        (𝓝 0) := by
  have hK : 0 < K := by omega
  have hθ := snrRatio_pos hR hP hσ
  obtain ⟨xStar, hxStar⟩ := exists_isOptPDSTransformed hK hR.le hθ d
  rw [pdsSingleLayerThreshold_def] at hgt
  have hx_eq := (hxStar.eq_single_of_singleLayerThreshold_lt hK2 hR hθ hd hgt).2
  refine tendsto_pdsApproxPerf_of_mem_cand hK hR hP hσ hd hxStar ?_
  rw [hx_eq, ← pdsHeuristicInit_zero_eq_single hK R hd]
  exact pdsHeuristicInit_mem_pdsModAlg1CandSet R (snrRatio R P σSq) d ⟨0, hK⟩

/-- Unconditional convergence $N_5 \to N_2$ and $N_1 - N_5 \to 0$ when $K = 1$. -/
theorem tendsto_pdsApproxPerf_of_K_eq_one {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq)
    {d : Fin 1 → ℝ} (hd : IsImportanceVec d) :
    Tendsto (fun n : ℕ ↦ pdsApproxPerf n R P σSq d) atTop (𝓝 (pdsAsympPerf P R σSq d)) ∧
      Tendsto (fun n : ℕ ↦ pdsFinitePerf n R P σSq d - pdsApproxPerf n R P σSq d) atTop
        (𝓝 0) := by
  have hθ := snrRatio_pos hR hP hσ
  obtain ⟨xStar, hxStar⟩ := exists_isOptPDSTransformed Nat.zero_lt_one hR.le hθ d
  have hx_eq : xStar = Pi.single ⟨0, Nat.zero_lt_one⟩ 1 := by
    ext i
    fin_cases i
    have hsum := hxStar.1.1
    simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul] at hsum
    simpa using hsum
  refine tendsto_pdsApproxPerf_of_mem_cand Nat.zero_lt_one hR hP hσ hd hxStar ?_
  rw [hx_eq, ← pdsHeuristicInit_zero_eq_single Nat.zero_lt_one R hd]
  exact pdsHeuristicInit_mem_pdsModAlg1CandSet R (snrRatio R P σSq) d 0

/-- Literal v2 Modified Algorithm 2 suboptimality counterexample (`main.tex:1633, 1641`): on
$K = 2$, $R = 6$, $P = 2520$, $\sigma^2 = 1$ (so $\theta = 1/40$) and $\vec{d} = (51/100, 49/100)$,
the index $2$ is omitted from $\mathcal{L}_p(\theta, R, \vec{d})$, so the literal candidate set
`pdsModAlg1CandSet` evaluates only $\{(1, 0), \vec{x}_2\}$, whose asymptotic objective supremum is
strictly smaller than $N_2$, and $N_5$ does not converge to $N_2$. -/
theorem pdsApproxPerf_literal_suboptimal_fin2_v2 :
    let d : Fin 2 → ℝ := ![(51 / 100 : ℝ), 49 / 100]
    IsNormalizedImportanceVec d ∧
      snrRatio 6 2520 1 = 1 / 40 ∧
      sSup ((fun x ↦ pdsAsympPrefixObj 2520 6 1 d (pdsFromTransformed 6 x)) ''
        pdsModAlg1CandSet 6 (snrRatio 6 2520 1) d) < pdsAsympPerf 2520 6 1 d ∧
      ¬ Tendsto (fun n : ℕ ↦ pdsApproxPerf n 6 2520 1 d) atTop
          (𝓝 (pdsAsympPerf 2520 6 1 d)) := by
  intro d
  have hnorm : IsNormalizedImportanceVec d := isNormalizedImportanceVec_fin2_v2
  have hd : IsImportanceVec d := hnorm.1
  have h2pow : (2 : ℝ) ^ (6 : ℝ) = 64 := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hθ_eq : snrRatio 6 2520 1 = 1 / 40 := by
    rw [snrRatio_def, h2pow]; norm_num
  have hR : (0 : ℝ) < 6 := by norm_num
  have hP : (0 : ℝ) < 2520 := by norm_num
  have hσ : (0 : ℝ) < 1 := one_pos
  have hθ : (0 : ℝ) < 1 / 40 := by norm_num
  have hcand_sub : pdsModAlg1CandSet 6 (1 / 40) d ⊆
      {Pi.single 0 1, pdsHeuristicInit 6 d 1} := by
    have hle_thr : ¬ pdsSingleLayerThreshold (K := 2) Nat.one_lt_two 6 d < 1 / 40 :=
      not_lt.mpr one_forty_le_pdsSingleLayerThreshold_fin2_v2
    intro x hx
    rw [pdsModAlg1CandSet_def] at hx
    simp only [Nat.one_lt_two, ↓reduceDIte, hle_thr, ↓reduceIte] at hx
    rcases hx with hxU | ⟨i, rfl⟩
    · rcases Set.mem_iUnion₂.mp hxU with ⟨ℓ, hℓ, hxℓ⟩
      fin_cases ℓ
      · rw [pdsGlobalCandSet_def] at hxℓ
        simp only [Fin.zero_eta, ↓reduceIte, Set.mem_singleton_iff] at hxℓ
        exact Or.inl hxℓ
      · exact absurd hℓ one_not_mem_pdsLocalIndexSet_fin2_v2
    · fin_cases i
      · exact Or.inl (pdsHeuristicInit_zero_eq_single Nat.zero_lt_two 6 hd)
      · exact Or.inr rfl
  let w : Fin 2 → ℝ := ![(37 / 125 : ℝ), 11 / 1000]
  obtain ⟨hw_mem, hsingle_lt⟩ := pdsTransformedObj_single_lt_witness_fin2_v2
  have hx2_lt : pdsTransformedObj (1 / 40) d (pdsHeuristicInit 6 d 1) <
      pdsTransformedObj (1 / 40) d w := by
    have hfilt : (Finset.univ.filter fun n : Fin 2 ↦ n ≤ 1) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Fin.le_def.mpr (Nat.le_of_lt_succ i.isLt)
    have hsum_d : ∑ n ∈ Finset.univ.filter (· ≤ (1 : Fin 2)), d n = 1 := by
      rw [hfilt]; exact hnorm.2
    have hx2_0 : pdsHeuristicInit 6 d 1 0 = 51 / 100 := by
      rw [pdsHeuristicInit_def]
      simp only [Fin.zero_le, ↓reduceIte, hsum_d, div_one, Fin.val_zero, pow_zero, one_mul, d,
        Matrix.cons_val_zero]
    have hx2_1 : pdsHeuristicInit 6 d 1 1 = 49 / 6400 := by
      rw [pdsHeuristicInit_def]
      simp only [le_refl, ↓reduceIte, hsum_d, div_one, Fin.val_one, pow_one, h2pow, one_mul, d,
        Matrix.cons_val_one]
      norm_num
    have hx2_eq : pdsTransformedObj (1 / 40) d (pdsHeuristicInit 6 d 1) =
        (51 / 100 : ℝ) * Real.exp (-5 / 102) + (49 / 100 : ℝ) * Real.exp (-160 / 49) := by
      rw [pdsTransformedObj_def, Fin.sum_univ_two, hx2_0, hx2_1,
        pdsLayerGain_of_pos (by norm_num), pdsLayerGain_of_pos (by norm_num)]
      dsimp only [d]; norm_num; ring
    have hw_eq : pdsTransformedObj (1 / 40) d w =
        (51 / 100 : ℝ) * Real.exp (-25 / 296) + (49 / 100 : ℝ) * Real.exp (-25 / 11) := by
      rw [pdsTransformedObj_def, Fin.sum_univ_two]
      simp only [d, w, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [pdsLayerGain_of_pos (by norm_num), pdsLayerGain_of_pos (by norm_num)]
      norm_num; ring
    have hu1 : Real.exp (-5 / 102 : ℝ) ≤ 102 / 107 := by
      have hadd : (102 / 107 : ℝ)⁻¹ ≤ Real.exp (5 / 102) := by
        linarith [Real.add_one_le_exp (5 / 102 : ℝ)]
      rw [show (-5 / 102 : ℝ) = -(5 / 102) by norm_num, Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) hadd
    have hu2 : Real.exp (-160 / 49 : ℝ) < 1 / 25 := by
      have he1 : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he3 : (271 / 100 : ℝ) ^ 3 < Real.exp 3 := by
        calc (271 / 100 : ℝ) ^ 3
            < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
          _ = Real.exp (((3 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 3).symm
          _ = Real.exp 3 := by norm_num
      have he13 : (62 / 49 : ℝ) ≤ Real.exp (13 / 49) := by
        linarith [Real.add_one_le_exp (13 / 49 : ℝ)]
      have h160 : (25 : ℝ) < Real.exp (160 / 49) := by
        have hmul : (271 / 100 : ℝ) ^ 3 * (62 / 49 : ℝ) < Real.exp 3 * Real.exp (13 / 49) := by
          nlinarith [Real.exp_pos 3]
        rw [← Real.exp_add] at hmul
        have hadd : (3 : ℝ) + 13 / 49 = 160 / 49 := by norm_num
        rw [hadd] at hmul
        linarith [show (25 : ℝ) < (271 / 100 : ℝ) ^ 3 * (62 / 49 : ℝ) by norm_num]
      rw [show (-160 / 49 : ℝ) = -(160 / 49) by norm_num, Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr h160
    have hl1 : (271 / 296 : ℝ) ≤ Real.exp (-25 / 296) := by
      linarith [Real.add_one_le_exp (-25 / 296 : ℝ)]
    have hl2 : (1 / 11 : ℝ) < Real.exp (-25 / 11) := by
      have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
      have he2 : Real.exp 2 < (272 / 100 : ℝ) * (272 / 100) := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        exact mul_self_lt_mul_self (Real.exp_pos 1).le he1
      have he3_neg : (11 / 8 : ℝ)⁻¹ ≤ Real.exp (-3 / 11) := by
        linarith [Real.add_one_le_exp (-3 / 11 : ℝ)]
      have he3 : Real.exp (3 / 11) ≤ 11 / 8 := by
        rw [show (3 / 11 : ℝ) = -(-3 / 11) by norm_num, Real.exp_neg]
        exact inv_le_of_inv_le₀ (by norm_num) he3_neg
      have h25 : Real.exp (25 / 11) < 11 := by
        have hmul : Real.exp 2 * Real.exp (3 / 11) < ((272 / 100 : ℝ) * (272 / 100)) * (11 / 8)
          := by
          nlinarith [Real.exp_pos 2, Real.exp_pos (3 / 11 : ℝ)]
        rw [← Real.exp_add] at hmul
        have hadd : (2 : ℝ) + 3 / 11 = 25 / 11 := by norm_num
        rw [hadd] at hmul
        linarith
      rw [show (-25 / 11 : ℝ) = -(25 / 11) by norm_num, Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr h25
    rw [hx2_eq, hw_eq]; linarith
  have hmax_lt :
      max (pdsTransformedObj (1 / 40) d (Pi.single 0 1))
        (pdsTransformedObj (1 / 40) d (pdsHeuristicInit 6 d 1)) <
        pdsTransformedObj (1 / 40) d w := max_lt hsingle_lt hx2_lt
  have hw_le_perf : pdsTransformedObj (1 / 40) d w ≤ pdsAsympPerf 2520 6 1 d := by
    rw [pdsAsympPerf_def, hθ_eq]
    exact le_csSup ((isCompact_pdsTransformedSimplex hR.le 2).image
      (continuous_pdsTransformedObj hθ d)).bddAbove ⟨w, hw_mem, rfl⟩
  have hsup_le :
      sSup ((fun x ↦ pdsAsympPrefixObj 2520 6 1 d (pdsFromTransformed 6 x)) ''
        pdsModAlg1CandSet 6 (snrRatio 6 2520 1) d) ≤
        max (pdsTransformedObj (1 / 40) d (Pi.single 0 1))
          (pdsTransformedObj (1 / 40) d (pdsHeuristicInit 6 d 1)) := by
    refine csSup_le ((pdsModAlg1CandSet_nonempty Nat.zero_lt_two _ _ _).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hθ_eq] at hx
    have hle_G : pdsAsympPrefixObj 2520 6 1 d (pdsFromTransformed 6 x) ≤
        pdsTransformedObj (1 / 40) d x := by
      refine (pdsAsympPrefixObj_le_pdsAsympObj hP hR hσ (fun i ↦ (hd.2 i).le) _).trans_eq ?_
      rw [pdsAsympObj_eq_pdsTransformedObj hP hσ, pdsToTransformed_pdsFromTransformed, hθ_eq]
    rcases hcand_sub hx with rfl | rfl
    · exact hle_G.trans (le_max_left _ _)
    · exact hle_G.trans (le_max_right _ _)
  have hstrict :
      sSup ((fun x ↦ pdsAsympPrefixObj 2520 6 1 d (pdsFromTransformed 6 x)) ''
        pdsModAlg1CandSet 6 (snrRatio 6 2520 1) d) < pdsAsympPerf 2520 6 1 d :=
    (hsup_le.trans_lt hmax_lt).trans_le hw_le_perf
  refine ⟨hnorm, hθ_eq, hstrict, fun ht_perf ↦ ?_⟩
  have ht_lim := tendsto_pdsApproxPerf Nat.zero_lt_two hR hP hσ hd
  exact hstrict.ne (tendsto_nhds_unique ht_lim ht_perf)

/-- Sharp repaired v2 Modified Algorithm 2 candidate set (`main.tex:1633` repair): replaces
$\ell \in \mathcal{L}_p(\theta, R, \vec{d})$ with Algorithm 2's full active-layer range
$1 \le \ell \le \ell_{\mathrm{PDS}}(\theta, R, \vec{d})$. -/
def pdsModAlg1FullCandSet {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) : Set (Fin K → ℝ) :=
  if hK2 : 1 < K then
    if pdsSingleLayerThreshold hK2 R d < θ then Set.range (pdsHeuristicInit R d)
    else
      (⋃ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K ↦ ℓ.1 + 1 ≤ pdsMaxActiveLayers R θ d),
        pdsGlobalCandSet R θ d ℓ) ∪ Set.range (pdsHeuristicInit R d)
  else Set.range (pdsHeuristicInit R d)

theorem pdsModAlg1FullCandSet_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) :
    pdsModAlg1FullCandSet R θ d =
      if hK2 : 1 < K then
        if pdsSingleLayerThreshold hK2 R d < θ then Set.range (pdsHeuristicInit R d)
        else
          (⋃ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K ↦ ℓ.1 + 1 ≤ pdsMaxActiveLayers R θ d),
            pdsGlobalCandSet R θ d ℓ) ∪ Set.range (pdsHeuristicInit R d)
      else Set.range (pdsHeuristicInit R d) := by rfl

theorem pdsModAlg1FullCandSet_finite {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    (pdsModAlg1FullCandSet R θ d).Finite := by
  rw [pdsModAlg1FullCandSet_def]
  split_ifs
  · exact Set.finite_range _
  · refine ((Finset.univ.filter
        (fun ℓ : Fin K ↦ ℓ.1 + 1 ≤ pdsMaxActiveLayers R θ d)).finite_toSet.biUnion
        fun ℓ hℓ ↦ ?_).union (Set.finite_range _)
    exact finite_pdsGlobalCandSet_of_le hR hθ hd (by simpa using hℓ)
  · exact Set.finite_range _

theorem pdsHeuristicInit_mem_pdsModAlg1FullCandSet {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (i : Fin K) :
    pdsHeuristicInit R d i ∈ pdsModAlg1FullCandSet R θ d := by
  rw [pdsModAlg1FullCandSet_def]
  split_ifs
  · exact ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩
  · exact ⟨i, rfl⟩

theorem pdsModAlg1FullCandSet_nonempty {K : ℕ} (hK : 0 < K) (R θ : ℝ) (d : Fin K → ℝ) :
    (pdsModAlg1FullCandSet R θ d).Nonempty :=
  ⟨pdsHeuristicInit R d ⟨0, hK⟩, pdsHeuristicInit_mem_pdsModAlg1FullCandSet R θ d ⟨0, hK⟩⟩

theorem pdsModAlg1FullCandSet_subset_pdsTransformedSimplex {K : ℕ} {R θ : ℝ}
    (hR : 0 ≤ R) (hθ : 0 < θ) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    pdsModAlg1FullCandSet R θ d ⊆ pdsTransformedSimplex R K := by
  intro x hx
  rw [pdsModAlg1FullCandSet_def] at hx
  split_ifs at hx
  · rcases hx with ⟨i, rfl⟩
    exact pdsHeuristicInit_mem_pdsTransformedSimplex R hd i
  · rcases hx with hxU | ⟨i, rfl⟩
    · rcases Set.mem_iUnion₂.mp hxU with ⟨ℓ, _, hxℓ⟩
      exact pdsGlobalCandSet_subset_pdsTransformedSimplex hR hθ hd ℓ hxℓ
    · exact pdsHeuristicInit_mem_pdsTransformedSimplex R hd i
  · rcases hx with ⟨i, rfl⟩
    exact pdsHeuristicInit_mem_pdsTransformedSimplex R hd i

/-- Repaired Modified Algorithm 2 finite-blocklength performance approximation
$N_5^{\mathrm{full}}$ over `pdsModAlg1FullCandSet`. -/
def pdsFullApproxPerf {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) : ℝ :=
  sSup ((fun x ↦ pdsFiniteObj n R P σSq d (pdsFromTransformed R x)) ''
    pdsModAlg1FullCandSet R (snrRatio R P σSq) d)

theorem pdsFullApproxPerf_def {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) :
    pdsFullApproxPerf n R P σSq d =
      sSup ((fun x ↦ pdsFiniteObj n R P σSq d (pdsFromTransformed R x)) ''
        pdsModAlg1FullCandSet R (snrRatio R P σSq) d) := by rfl

/-- Union-bound counterpart $N_5^{\mathrm{full,union}}$ of the repaired Modified Algorithm 2
approximation. -/
def pdsFullUnionApproxPerf {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) : ℝ :=
  sSup ((fun x ↦ pdsFiniteUnionObj n R P σSq d (pdsFromTransformed R x)) ''
    pdsModAlg1FullCandSet R (snrRatio R P σSq) d)

theorem pdsFullUnionApproxPerf_def {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) :
    pdsFullUnionApproxPerf n R P σSq d =
      sSup ((fun x ↦ pdsFiniteUnionObj n R P σSq d (pdsFromTransformed R x)) ''
        pdsModAlg1FullCandSet R (snrRatio R P σSq) d) := by rfl

/-- Bound $N_5^{\mathrm{full}} \le N_1$ for all $n \ge 1$. -/
theorem pdsFullApproxPerf_le_pdsFinitePerf {K : ℕ} (hK : 0 < K) {n : ℕ} (hn : 1 ≤ n)
    {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) :
    pdsFullApproxPerf n R P σSq d ≤ pdsFinitePerf n R P σSq d := by
  have hθ : 0 < snrRatio R P σSq := snrRatio_pos hR hP hσ
  have hne := pdsModAlg1FullCandSet_nonempty hK R (snrRatio R P σSq) d
  rw [pdsFullApproxPerf_def, pdsFinitePerf_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxS : x ∈ pdsTransformedSimplex R K :=
    pdsModAlg1FullCandSet_subset_pdsTransformedSimplex hR.le hθ hd hx
  exact le_csSup (((isCompact_probSimplex K).image_of_continuousOn
    (continuousOn_pdsFiniteObj_probSimplex hn hR hP hσ d)).bddAbove)
    ⟨pdsFromTransformed R x, (mapsTo_pdsFromTransformed hR.le hxS).1, rfl⟩

/-- Bound $N_5^{\mathrm{full,union}} \le N_1^{\mathrm{union}}$ for all $n \ge 1$. -/
theorem pdsFullUnionApproxPerf_le_pdsFiniteUnionPerf {K : ℕ} (hK : 0 < K) {n : ℕ} (hn : 1 ≤ n)
    {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) :
    pdsFullUnionApproxPerf n R P σSq d ≤ pdsFiniteUnionPerf n R P σSq d := by
  have hθ : 0 < snrRatio R P σSq := snrRatio_pos hR hP hσ
  have hne := pdsModAlg1FullCandSet_nonempty hK R (snrRatio R P σSq) d
  rw [pdsFullUnionApproxPerf_def, pdsFiniteUnionPerf_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxS : x ∈ pdsTransformedSimplex R K :=
    pdsModAlg1FullCandSet_subset_pdsTransformedSimplex hR.le hθ hd hx
  exact le_csSup (((isCompact_probSimplex K).image_of_continuousOn
    (continuousOn_pdsFiniteUnionObj_probSimplex hn hR hP hσ d)).bddAbove)
    ⟨pdsFromTransformed R x, (mapsTo_pdsFromTransformed hR.le hxS).1, rfl⟩

/-- Convergence $N_5^{\mathrm{full}} \to N_2$ and $N_1 - N_5^{\mathrm{full}} \to 0$ whenever an
asymptotically optimal split lies in `pdsModAlg1FullCandSet`. -/
theorem tendsto_pdsFullApproxPerf_of_mem_cand {K : ℕ} (hK : 0 < K) {R P σSq : ℝ}
    (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : IsImportanceVec d)
    {xStar : Fin K → ℝ} (hxStar : IsOptPDSTransformed R (snrRatio R P σSq) d xStar)
    (hmem : xStar ∈ pdsModAlg1FullCandSet R (snrRatio R P σSq) d) :
    Tendsto (fun n : ℕ ↦ pdsFullApproxPerf n R P σSq d) atTop (𝓝 (pdsAsympPerf P R σSq d)) ∧
      Tendsto (fun n : ℕ ↦ pdsFinitePerf n R P σSq d - pdsFullApproxPerf n R P σSq d) atTop
        (𝓝 0) :=
  tendsto_sSup_pdsCandSet_of_mem hK hR hP hσ hd
    (pdsModAlg1FullCandSet_finite hR (snrRatio_pos hR hP hσ) hd)
    (pdsModAlg1FullCandSet_subset_pdsTransformedSimplex hR.le (snrRatio_pos hR hP hσ) hd)
    hxStar hmem

/-- Every asymptotically optimal transformed PDS split belongs to the repaired candidate set
`pdsModAlg1FullCandSet`. -/
theorem IsOptPDSTransformed.mem_pdsModAlg1FullCandSet {K : ℕ} (hK : 0 < K) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) {d x : Fin K → ℝ} (hd : IsImportanceVec d)
    (hopt : IsOptPDSTransformed R θ d x) :
    x ∈ pdsModAlg1FullCandSet R θ d := by
  rw [pdsModAlg1FullCandSet_def]
  split_ifs with hK2 hgt
  · rw [pdsSingleLayerThreshold_def] at hgt
    have hx_eq := (hopt.eq_single_of_singleLayerThreshold_lt hK2 hR hθ hd hgt).2
    rw [hx_eq, ← pdsHeuristicInit_zero_eq_single hK R hd]
    exact ⟨⟨0, hK⟩, rfl⟩
  · obtain ⟨hcut_le, hx_mem⟩ := hopt.mem_pdsGlobalCandSet hK hR hθ hd
    exact Or.inl (Set.mem_biUnion (by simpa using hcut_le) hx_mem)
  · have hK1 : K = 1 := by omega
    subst hK1
    have hx_eq : x = Pi.single ⟨0, Nat.zero_lt_one⟩ 1 := by
      ext i
      fin_cases i
      have hsum := hopt.1.1
      simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul] at hsum
      simpa using hsum
    rw [hx_eq, ← pdsHeuristicInit_zero_eq_single Nat.zero_lt_one R hd]
    exact ⟨0, rfl⟩

/-- Unconditional convergence of the repaired Modified Algorithm 2 approximation: for all
$K \ge 1$, $R, P, \sigma^2 > 0$, and every importance vector $\vec{d}$,
$N_5^{\mathrm{full}} \to N_2$ and $N_1 - N_5^{\mathrm{full}} \to 0$ as $n \to \infty$. -/
theorem tendsto_pdsFullApproxPerf {K : ℕ} (hK : 0 < K) {R P σSq : ℝ}
    (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    Tendsto (fun n : ℕ ↦ pdsFullApproxPerf n R P σSq d) atTop (𝓝 (pdsAsympPerf P R σSq d)) ∧
      Tendsto (fun n : ℕ ↦ pdsFinitePerf n R P σSq d - pdsFullApproxPerf n R P σSq d) atTop
        (𝓝 0) := by
  have hθ := snrRatio_pos hR hP hσ
  obtain ⟨xStar, hxStar⟩ := exists_isOptPDSTransformed hK hR.le hθ d
  exact tendsto_pdsFullApproxPerf_of_mem_cand hK hR hP hσ hd hxStar
    (hxStar.mem_pdsModAlg1FullCandSet hK hR hθ hd)

/-- Finite-blocklength PDS performance achieved by evaluating $G_n$ at the global Algorithm 2
output `pdsGlobalAlgOutput` mapped back via $M_B^{-1}$. -/
def pdsGlobalApproxPerf {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) : ℝ :=
  pdsFiniteObj n R P σSq d (pdsFromTransformed R (pdsGlobalAlgOutput R (snrRatio R P σSq) d))

theorem pdsGlobalApproxPerf_def {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) :
    pdsGlobalApproxPerf n R P σSq d =
      pdsFiniteObj n R P σSq d
        (pdsFromTransformed R (pdsGlobalAlgOutput R (snrRatio R P σSq) d)) := by rfl

/-- Unconditional asymptotic exactness of Algorithm 2's output at finite blocklength: for all
$K \ge 1$, $R, P, \sigma^2 > 0$, and every importance vector $\vec{d}$,
$G_n(M_B^{-1}(\vec{x}_{\mathrm{Alg2}})) \to N_2$ as $n \to \infty$. -/
theorem tendsto_pdsGlobalApproxPerf {K : ℕ} (hK : 0 < K) {R P σSq : ℝ} (hR : 0 < R)
    (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    Tendsto (fun n : ℕ ↦ pdsGlobalApproxPerf n R P σSq d) atTop
      (𝓝 (pdsAsympPerf P R σSq d)) := by
  have hθ := snrRatio_pos hR hP hσ
  have hxOpt := isOptPDSTransformed_pdsGlobalAlgOutput hK hR hθ hd
  have hα : pdsFromTransformed R (pdsGlobalAlgOutput R (snrRatio R P σSq) d) ∈ probSimplex K :=
    (mapsTo_pdsFromTransformed hR.le hxOpt.1).1
  have hαOpt : IsOptPDSUnmaxedSplit P R σSq d
      (pdsFromTransformed R (pdsGlobalAlgOutput R (snrRatio R P σSq) d)) :=
    (isOptPDSTransformed_iff_isOptPDSUnmaxedSplit_pdsFromTransformed
      hP hR hσ hd hxOpt.1).mp hxOpt
  have hpref : pdsAsympPrefixObj P R σSq d
      (pdsFromTransformed R (pdsGlobalAlgOutput R (snrRatio R P σSq) d)) =
      pdsAsympPerf P R σSq d := by
    rw [pdsAsympPrefixObj_eq_pdsAsympObj_of_monotone
      (hαOpt.monotone_pdsThreshold hP hR hσ hd),
      pdsAsympObj_eq_pdsTransformedObj hP hσ,
      pdsToTransformed_pdsFromTransformed, pdsAsympPerf_def]
    exact le_antisymm
      (le_csSup ((isCompact_pdsTransformedSimplex hR.le K).image
        (continuous_pdsTransformedObj hθ d)).bddAbove ⟨_, hxOpt.1, rfl⟩)
      (csSup_le ((pdsTransformedSimplex_nonempty hK).image _) fun _ ⟨x, hx, hEq⟩ ↦
        hEq ▸ hxOpt.2 hx)
  rw [← hpref]
  exact tendsto_pdsFiniteObj_seq hR hP hσ d hα (fun _ ↦ hα) tendsto_const_nhds

end PDSApprox

/-! ### 4. Modified Algorithm 5 ($N_6$) and Algorithm 4 Exact Approximation -/

section ORAApprox

/-- Candidate set in $\Delta^{K-1}$ evaluated by Modified Algorithm 5 (Section V):
for $K = 1$ or $\theta \ge \theta_c(R)$ it evaluates the heuristic candidates
$\{\vec{v}_i : 1 \le i \le K\}$; otherwise it evaluates
$\{\vec{v}^{(\ell)} : \ell \in \mathcal{X}_p(\theta, R, \vec{d})\} \cup
\{\vec{v}_i : 1 \le i \le K\}$. -/
def oraModAlg4CandSet {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) : Set (Fin K → ℝ) :=
  if K = 1 ∨ oraCriticalTheta R ≤ θ then
    Set.range (oraHeuristicInit d)
  else
    (oraLocalCand R θ d '' (oraLocalIndexSet R θ d : Set (Fin K))) ∪
      Set.range (oraHeuristicInit d)

theorem oraModAlg4CandSet_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) :
    oraModAlg4CandSet R θ d =
      if K = 1 ∨ oraCriticalTheta R ≤ θ then
        Set.range (oraHeuristicInit d)
      else
        (oraLocalCand R θ d '' (oraLocalIndexSet R θ d : Set (Fin K))) ∪
          Set.range (oraHeuristicInit d) := by rfl

theorem oraModAlg4CandSet_finite {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) :
    (oraModAlg4CandSet R θ d).Finite := by
  rw [oraModAlg4CandSet_def]
  split_ifs
  · exact Set.finite_range _
  · exact ((oraLocalIndexSet R θ d).finite_toSet.image _).union (Set.finite_range _)

theorem oraHeuristicInit_mem_oraModAlg4CandSet {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (i : Fin K) :
    oraHeuristicInit d i ∈ oraModAlg4CandSet R θ d := by
  rw [oraModAlg4CandSet_def]
  split_ifs
  · exact ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

theorem oraModAlg4CandSet_nonempty {K : ℕ} (hK : 0 < K) (R θ : ℝ) (d : Fin K → ℝ) :
    (oraModAlg4CandSet R θ d).Nonempty :=
  ⟨oraHeuristicInit d ⟨0, hK⟩, oraHeuristicInit_mem_oraModAlg4CandSet R θ d ⟨0, hK⟩⟩

/-- The first ORA heuristic initialization $\vec{v}_1$ equals $(1, 0, \dots, 0)$. -/
theorem oraHeuristicInit_zero_eq_single {K : ℕ} (hK : 0 < K) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) :
    oraHeuristicInit d ⟨0, hK⟩ = Pi.single ⟨0, hK⟩ 1 := by
  ext j
  rw [oraHeuristicInit_def]
  by_cases hj : j = ⟨0, hK⟩
  · subst hj
    have hfilt : (Finset.univ.filter fun n : Fin K ↦ n ≤ ⟨0, hK⟩) = {⟨0, hK⟩} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.le_def]
      omega
    have hd0 : d ⟨0, hK⟩ ≠ 0 := (hd.2 ⟨0, hK⟩).ne'
    simp [hfilt, Pi.single_eq_same, div_self hd0]
  · have hnotle : ¬ j ≤ ⟨0, hK⟩ := by
      intro hle
      exact hj (Fin.ext (Nat.eq_zero_of_le_zero hle))
    simp [hnotle, Pi.single_eq_of_ne hj]

theorem oraModAlg4CandSet_subset_probSimplex {K : ℕ} (hK : 0 < K) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    oraModAlg4CandSet R θ d ⊆ probSimplex K := by
  intro v hv
  rw [oraModAlg4CandSet_def] at hv
  split_ifs at hv
  · rcases hv with ⟨i, rfl⟩
    exact oraHeuristicInit_mem_probSimplex hd i
  · rcases hv with ⟨ℓ, hℓ, rfl⟩ | ⟨i, rfl⟩
    · exact (oraLocalCand_properties hK hR hθ hd hℓ).1
    · exact oraHeuristicInit_mem_probSimplex hd i

/-- Modified Algorithm 5 finite-blocklength performance approximation $N_6$ (`eq. (\ref{n6defo})`,
Section V): maximum of $T_n(M_I(\vec{v}))$ over the Modified Algorithm 5 candidate set. -/
def oraApproxPerf {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) : ℝ :=
  sSup ((fun v ↦ oraFiniteObj n R P σSq d (oraRoundSimplex n v)) ''
    oraModAlg4CandSet R (snrRatio R P σSq) d)

theorem oraApproxPerf_def {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) :
    oraApproxPerf n R P σSq d =
      sSup ((fun v ↦ oraFiniteObj n R P σSq d (oraRoundSimplex n v)) ''
        oraModAlg4CandSet R (snrRatio R P σSq) d) := by rfl

/-- Attainment of the maximum $N_6$ by a candidate $\vec{v}^{\star, n}$ in Modified Algorithm 5's
candidate set. -/
theorem exists_oraModAlg4Opt {K : ℕ} (hK : 0 < K) (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) :
    ∃ v ∈ oraModAlg4CandSet R (snrRatio R P σSq) d,
      oraFiniteObj n R P σSq d (oraRoundSimplex n v) = oraApproxPerf n R P σSq d ∧
      ∀ u ∈ oraModAlg4CandSet R (snrRatio R P σSq) d,
        oraFiniteObj n R P σSq d (oraRoundSimplex n u) ≤
          oraFiniteObj n R P σSq d (oraRoundSimplex n v) := by
  classical
  have hfin := oraModAlg4CandSet_finite R (snrRatio R P σSq) d
  have hne := oraModAlg4CandSet_nonempty hK R (snrRatio R P σSq) d
  obtain ⟨v, hv, hmax⟩ := hfin.toFinset.exists_max_image
    (fun z ↦ oraFiniteObj n R P σSq d (oraRoundSimplex n z))
    (hfin.toFinset_nonempty.mpr hne)
  have hv' : v ∈ oraModAlg4CandSet R (snrRatio R P σSq) d := hfin.mem_toFinset.mp hv
  have hmax' : ∀ u ∈ oraModAlg4CandSet R (snrRatio R P σSq) d,
      oraFiniteObj n R P σSq d (oraRoundSimplex n u) ≤
        oraFiniteObj n R P σSq d (oraRoundSimplex n v) :=
    fun u hu ↦ hmax u (hfin.mem_toFinset.mpr hu)
  refine ⟨v, hv', ?_, hmax'⟩
  rw [oraApproxPerf_def]
  exact le_antisymm (le_csSup (hfin.image _).bddAbove ⟨v, hv', rfl⟩)
    (csSup_le (hne.image _) fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ hmax' u hu)

/-- Bound $N_6 \le N_3$ for all $n \ge 1$ (Section V). -/
theorem oraApproxPerf_le_oraFinitePerf {K : ℕ} (hK : 0 < K) {n : ℕ} (hn : 1 ≤ n)
    {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) :
    oraApproxPerf n R P σSq d ≤ oraFinitePerf n R P σSq d := by
  have hθ := snrRatio_pos hR hP hσ
  have hne := oraModAlg4CandSet_nonempty hK R (snrRatio R P σSq) d
  rw [oraApproxPerf_def, oraFinitePerf_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  have hvS : v ∈ probSimplex K :=
    oraModAlg4CandSet_subset_probSimplex hK hR hθ hd hv
  exact le_csSup ((finite_intSimplex hn K).image _).bddAbove
    ⟨oraRoundSimplex n v, oraRoundSimplex_mem_intSimplex hn hvS, rfl⟩

/-- Exact asymptotic limit of $N_6$ as $n \to \infty$ over the Modified Algorithm 5
candidate set. -/
theorem tendsto_oraApproxPerf {K : ℕ} (hK : 0 < K) {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P)
    (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    Tendsto (fun n : ℕ ↦ oraApproxPerf n R P σSq d) atTop
      (𝓝 (sSup (oraAsympObj R (snrRatio R P σSq) d ''
        oraModAlg4CandSet R (snrRatio R P σSq) d))) := by
  have hθ := snrRatio_pos hR hP hσ
  refine tendsto_sSup_image_finite (oraModAlg4CandSet_finite _ _ _)
    (oraModAlg4CandSet_nonempty hK _ _ _) fun v hv ↦ ?_
  have hvS := oraModAlg4CandSet_subset_probSimplex hK hR hθ hd hv
  exact tendsto_oraFiniteObj_seq hR hP hσ d hvS
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ oraRoundSimplex_mem_intSimplex hn hvS⟩)
    (tendsto_oraRoundSimplex hvS)

/-- If an asymptotically optimal ORA split $\vec{v}^\star$ lies in the Modified Algorithm 5
candidate set, then $N_6 \to N_4$ and $N_3 - N_6 \to 0$ as $n \to \infty$ (Section V). -/
theorem tendsto_oraApproxPerf_of_mem_cand {K : ℕ} (hK : 0 < K) {R P σSq : ℝ}
    (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : IsImportanceVec d)
    {vStar : Fin K → ℝ} (hvStar : IsFirstOrderOptORASplit R (snrRatio R P σSq) d vStar)
    (hmem : vStar ∈ oraModAlg4CandSet R (snrRatio R P σSq) d) :
    Tendsto (fun n : ℕ ↦ oraApproxPerf n R P σSq d) atTop (𝓝 (oraAsympPerf R P σSq d)) ∧
      Tendsto (fun n : ℕ ↦ oraFinitePerf n R P σSq d - oraApproxPerf n R P σSq d) atTop
        (𝓝 0) := by
  have hθ := snrRatio_pos hR hP hσ
  have hval : oraAsympObj R (snrRatio R P σSq) d vStar = oraAsympPerf R P σSq d := by
    rw [oraAsympPerf_def]
    exact le_antisymm
      (le_csSup ((isCompact_probSimplex K).image (continuous_oraAsympObj hR hθ d)).bddAbove
        ⟨vStar, hvStar.1, rfl⟩)
      (csSup_le ((probSimplex_nonempty hK).image _) fun _ ⟨v, hv, hEq⟩ ↦ hEq ▸ hvStar.2 hv)
  have hsup_eq :
      sSup (oraAsympObj R (snrRatio R P σSq) d '' oraModAlg4CandSet R (snrRatio R P σSq) d) =
        oraAsympPerf R P σSq d := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ((oraModAlg4CandSet_nonempty hK _ _ _).image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      rw [oraAsympPerf_def]
      exact le_csSup ((isCompact_probSimplex K).image (continuous_oraAsympObj hR hθ d)).bddAbove
        ⟨v, oraModAlg4CandSet_subset_probSimplex hK hR hθ hd hv, rfl⟩
    · rw [← hval]
      exact le_csSup ((oraModAlg4CandSet_finite _ _ _).image _).bddAbove ⟨vStar, hmem, rfl⟩
  have ht := tendsto_oraApproxPerf hK hR hP hσ hd
  rw [hsup_eq] at ht
  refine ⟨ht, ?_⟩
  simpa using (tendsto_oraFinitePerf hK hR hP hσ d).sub ht

/-- Unconditional convergence $N_6 \to N_4$ and $N_3 - N_6 \to 0$ in the single-layer regime
$\theta \ge \theta_c(R)$ (Theorem 11 + Section V). -/
theorem tendsto_oraApproxPerf_of_criticalTheta_le {K : ℕ} (hK : 0 < K) {R P σSq : ℝ}
    (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) (hθc : oraCriticalTheta R ≤ snrRatio R P σSq)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    Tendsto (fun n : ℕ ↦ oraApproxPerf n R P σSq d) atTop (𝓝 (oraAsympPerf R P σSq d)) ∧
      Tendsto (fun n : ℕ ↦ oraFinitePerf n R P σSq d - oraApproxPerf n R P σSq d) atTop
        (𝓝 0) := by
  have hθ := snrRatio_pos hR hP hσ
  obtain ⟨vStar, hvStar⟩ := exists_isFirstOrderOptORASplit hK hR hθ d
  have hv_eq := (hvStar.eq_single_of_oraCriticalTheta_le hK hR hθ hθc hd).2.2
  refine tendsto_oraApproxPerf_of_mem_cand hK hR hP hσ hd hvStar ?_
  rw [hv_eq, ← oraHeuristicInit_zero_eq_single hK hd]
  exact oraHeuristicInit_mem_oraModAlg4CandSet R (snrRatio R P σSq) d ⟨0, hK⟩

/-- Unconditional convergence $N_6 \to N_4$ and $N_3 - N_6 \to 0$ when $K = 1$. -/
theorem tendsto_oraApproxPerf_of_K_eq_one {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq)
    {d : Fin 1 → ℝ} (hd : IsImportanceVec d) :
    Tendsto (fun n : ℕ ↦ oraApproxPerf n R P σSq d) atTop (𝓝 (oraAsympPerf R P σSq d)) ∧
      Tendsto (fun n : ℕ ↦ oraFinitePerf n R P σSq d - oraApproxPerf n R P σSq d) atTop
        (𝓝 0) := by
  have hθ := snrRatio_pos hR hP hσ
  obtain ⟨vStar, hvStar⟩ := exists_isFirstOrderOptORASplit Nat.zero_lt_one hR hθ d
  have hv_eq : vStar = Pi.single ⟨0, Nat.zero_lt_one⟩ 1 := by
    ext i
    fin_cases i
    have hsum := (mem_probSimplex_iff.mp hvStar.1).2
    simp only [Fin.sum_univ_one] at hsum
    simpa using hsum
  refine tendsto_oraApproxPerf_of_mem_cand Nat.zero_lt_one hR hP hσ hd hvStar ?_
  rw [hv_eq, ← oraHeuristicInit_zero_eq_single Nat.zero_lt_one hd]
  exact oraHeuristicInit_mem_oraModAlg4CandSet R (snrRatio R P σSq) d 0

/-- Finite-blocklength ORA performance achieved by evaluating $T_n$ at the rounded global
Algorithm 4 output $M_I(\vec{v}_{\mathrm{Alg4}})$. -/
def oraGlobalApproxPerf {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) : ℝ :=
  oraFiniteObj n R P σSq d (oraRoundSimplex n (oraGlobalAlgOutput R (snrRatio R P σSq) d))

theorem oraGlobalApproxPerf_def {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) :
    oraGlobalApproxPerf n R P σSq d =
      oraFiniteObj n R P σSq d
        (oraRoundSimplex n (oraGlobalAlgOutput R (snrRatio R P σSq) d)) := by rfl

/-- Unconditional asymptotic exactness of Algorithm 4's output at finite blocklength: for all
$K \ge 1$, $R, P, \sigma^2 > 0$, and every importance vector $\vec{d}$,
$T_n(M_I(\vec{v}_{\mathrm{Alg4}})) \to N_4$ as $n \to \infty$. -/
theorem tendsto_oraGlobalApproxPerf {K : ℕ} (hK : 0 < K) {R P σSq : ℝ} (hR : 0 < R)
    (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    Tendsto (fun n : ℕ ↦ oraGlobalApproxPerf n R P σSq d) atTop
      (𝓝 (oraAsympPerf R P σSq d)) := by
  have hθ := snrRatio_pos hR hP hσ
  have hvOpt := isFirstOrderOptORASplit_oraGlobalAlgOutput hK hR hθ hd
  have hval : oraAsympObj R (snrRatio R P σSq) d (oraGlobalAlgOutput R (snrRatio R P σSq) d) =
      oraAsympPerf R P σSq d := by
    rw [oraAsympPerf_def]
    exact le_antisymm
      (le_csSup ((isCompact_probSimplex K).image (continuous_oraAsympObj hR hθ d)).bddAbove
        ⟨_, hvOpt.1, rfl⟩)
      (csSup_le ((probSimplex_nonempty hK).image _) fun _ ⟨v, hv, hEq⟩ ↦ hEq ▸ hvOpt.2 hv)
  rw [← hval]
  exact tendsto_oraFiniteObj_seq hR hP hσ d hvOpt.1
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ oraRoundSimplex_mem_intSimplex hn hvOpt.1⟩)
    (tendsto_oraRoundSimplex hvOpt.1)

/-- Finite-blocklength ORA performance achieved by evaluating $T_n$ at the rounded v2 global
Algorithm 4 output $M_I(\vec{v}_{\mathrm{Alg4,v2}})$ (`oraGlobalAlgOutputV2`). -/
def oraGlobalApproxPerfV2 {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) : ℝ :=
  oraFiniteObj n R P σSq d (oraRoundSimplex n (oraGlobalAlgOutputV2 R (snrRatio R P σSq) d))

theorem oraGlobalApproxPerfV2_def {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d : Fin K → ℝ) :
    oraGlobalApproxPerfV2 n R P σSq d =
      oraFiniteObj n R P σSq d
        (oraRoundSimplex n (oraGlobalAlgOutputV2 R (snrRatio R P σSq) d)) := by rfl

/-- Unconditional asymptotic exactness of v2 Algorithm 4's output at finite blocklength: for all
$K \ge 1$, $R, P, \sigma^2 > 0$, and every importance vector $\vec{d}$,
$T_n(M_I(\vec{v}_{\mathrm{Alg4,v2}})) \to N_4$ as $n \to \infty$. -/
theorem tendsto_oraGlobalApproxPerfV2 {K : ℕ} (hK : 0 < K) {R P σSq : ℝ} (hR : 0 < R)
    (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    Tendsto (fun n : ℕ ↦ oraGlobalApproxPerfV2 n R P σSq d) atTop
      (𝓝 (oraAsympPerf R P σSq d)) := by
  have hθ := snrRatio_pos hR hP hσ
  have hvOpt := isFirstOrderOptORASplit_oraGlobalAlgOutputV2 hK hR hθ hd
  have hval : oraAsympObj R (snrRatio R P σSq) d
      (oraGlobalAlgOutputV2 R (snrRatio R P σSq) d) = oraAsympPerf R P σSq d := by
    rw [oraAsympPerf_def]
    exact le_antisymm
      (le_csSup ((isCompact_probSimplex K).image (continuous_oraAsympObj hR hθ d)).bddAbove
        ⟨_, hvOpt.1, rfl⟩)
      (csSup_le ((probSimplex_nonempty hK).image _) fun _ ⟨v, hv, hEq⟩ ↦ hEq ▸ hvOpt.2 hv)
  rw [← hval]
  exact tendsto_oraFiniteObj_seq hR hP hσ d hvOpt.1
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ oraRoundSimplex_mem_intSimplex hn hvOpt.1⟩)
    (tendsto_oraRoundSimplex hvOpt.1)

end ORAApprox

/-! ### 5. Pairwise Aggregation and Dyadic ORA Partitioning Monotonicity -/

section PairwiseAggregation

/-- Pairwise aggregation of adjacent entries of an even-length importance vector
$\vec{d} \in \mathbb{R}^{2m}$ into $\vec{d}' \in \mathbb{R}^m$ with
$d'_j = d_{2j} + d_{2j+1}$ (Section V). -/
def pairAggregateVec {m : ℕ} (d : Fin (2 * m) → ℝ) : Fin m → ℝ :=
  fun j ↦ d ⟨2 * j.1, by omega⟩ + d ⟨2 * j.1 + 1, by omega⟩

theorem pairAggregateVec_def {m : ℕ} (d : Fin (2 * m) → ℝ) (j : Fin m) :
    pairAggregateVec d j = d ⟨2 * j.1, by omega⟩ + d ⟨2 * j.1 + 1, by omega⟩ := by rfl

theorem pairAggregateVec_isImportanceVec {m : ℕ} {d : Fin (2 * m) → ℝ} (hd : IsImportanceVec d) :
    IsImportanceVec (pairAggregateVec d) := by
  refine ⟨fun i j hij ↦ ?_, fun j ↦ add_pos (hd.2 _) (hd.2 _)⟩
  rw [pairAggregateVec_def, pairAggregateVec_def]
  have hlt1 : (⟨2 * i.1, by omega⟩ : Fin (2 * m)) < ⟨2 * j.1, by omega⟩ := by
    simp only [Fin.lt_def]; omega
  have hlt2 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m)) < ⟨2 * j.1 + 1, by omega⟩ := by
    simp only [Fin.lt_def]; omega
  exact add_lt_add (hd.1 hlt1) (hd.1 hlt2)

theorem sum_pairAggregateVec {m : ℕ} (d : Fin (2 * m) → ℝ) :
    ∑ j : Fin m, pairAggregateVec d j = ∑ k : Fin (2 * m), d k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, pairAggregateVec_def]
    have hsplit : ∑ k : Fin (2 * (m + 1)), d k =
        (∑ k : Fin (2 * m), d ⟨k.1, by omega⟩) +
          (d ⟨2 * m, by omega⟩ + d ⟨2 * m + 1, by omega⟩) := by
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      let d' : Fin ((2 * m + 1) + 1) → ℝ := fun k ↦ d ⟨k.1, by omega⟩
      have hsum1 : ∑ k : Fin (2 * (m + 1)), d k = ∑ k : Fin ((2 * m + 1) + 1), d' k :=
        Finset.sum_equiv (finCongr h1) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
      rw [hsum1, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [d', Fin.val_castSucc, Fin.val_last, add_assoc]
    rw [hsplit, ← ih (fun k : Fin (2 * m) ↦ d ⟨k.1, by omega⟩)]
    rfl

theorem pairAggregateVec_isNormalizedImportanceVec {m : ℕ} {d : Fin (2 * m) → ℝ}
    (hd : IsNormalizedImportanceVec d) :
    IsNormalizedImportanceVec (pairAggregateVec d) :=
  ⟨pairAggregateVec_isImportanceVec hd.1, by rw [sum_pairAggregateVec, hd.2]⟩

/-- Pairwise equal splitting of a resource allocation $\vec{v}' \in \Delta^{m-1}$ into
$\vec{v} \in \Delta^{2m-1}$ with $v_{2j} = v_{2j+1} = v'_j / 2$. -/
def pairSplitAllocation {m : ℕ} (v' : Fin m → ℝ) : Fin (2 * m) → ℝ :=
  fun k ↦ v' ⟨k.1 / 2, by omega⟩ / 2

theorem pairSplitAllocation_def {m : ℕ} (v' : Fin m → ℝ) (k : Fin (2 * m)) :
    pairSplitAllocation v' k = v' ⟨k.1 / 2, by omega⟩ / 2 := by rfl

theorem pairSplitAllocation_mem_probSimplex {m : ℕ} {v' : Fin m → ℝ} (hv' : v' ∈ probSimplex m) :
    pairSplitAllocation v' ∈ probSimplex (2 * m) := by
  rw [mem_probSimplex_iff] at hv' ⊢
  refine ⟨fun k ↦ div_nonneg (hv'.1 _) (by norm_num), ?_⟩
  rw [← sum_pairAggregateVec]
  have hterm : ∀ j : Fin m, pairAggregateVec (pairSplitAllocation v') j = v' j := fun j ↦ by
    rw [pairAggregateVec_def, pairSplitAllocation_def, pairSplitAllocation_def]
    have h1 : (2 * j.1) / 2 = j.1 := by omega
    have h2 : (2 * j.1 + 1) / 2 = j.1 := by omega
    simp only [h1, h2, Fin.eta]
    ring
  simp_rw [hterm]
  exact hv'.2

/-- Exact scaling identity for `oraLayerGain` under halving the rate and halving the resource
share: $\exp\!\bigl(-\frac{2^{R/(v/2)} - 1}{P\sigma^2}\bigr) =
\exp\!\bigl(-\frac{2^{2R/v} - 1}{P\sigma^2}\bigr)$. -/
theorem oraLayerGain_half_eq_double_rate {R P σSq v : ℝ} (hR : 0 < R) (hP : 0 < P)
    (hσ : 0 < σSq) :
    oraLayerGain R (snrRatio R P σSq) (v / 2) =
      oraLayerGain (2 * R) (snrRatio (2 * R) P σSq) v := by
  by_cases hv : 0 < v
  · have hv2 : 0 < v / 2 := half_pos hv
    rw [oraLayerGain_of_pos hv2, oraLayerGain_of_pos hv, snrRatio_def, snrRatio_def]
    have h2R_ne : (2 : ℝ) ^ R - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)).ne'
    have h22R_ne : (2 : ℝ) ^ (2 * R) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by linarith))).ne'
    have hdiv : R / (v / 2) = (2 * R) / v := by field_simp [hv.ne']
    rw [hdiv]
    congr 1
    field_simp [h2R_ne, h22R_ne, hP.ne', hσ.ne']
  · have hv_le : v ≤ 0 := not_lt.mp hv
    rw [oraLayerGain_of_nonpos (by linarith), oraLayerGain_of_nonpos hv_le]

/-- **Dyadic ORA partitioning improvement** (Section V): splitting $m$ packets of rate $2R$ with
pairwise-aggregated weights $\vec{d}'$ into $2m$ packets of rate $R$ with weights $\vec{d}$ never
decreases asymptotic ORA performance,
$$N_4(2R, \vec{d}', P, \sigma^2) \le N_4(R, \vec{d}, P, \sigma^2).$$ -/
theorem oraAsympPerf_pairAggregate_le {m : ℕ} (hm : 0 < m) {R P σSq : ℝ}
    (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) (d : Fin (2 * m) → ℝ) :
    oraAsympPerf (2 * R) P σSq (pairAggregateVec d) ≤ oraAsympPerf R P σSq d := by
  have hθR := snrRatio_pos hR hP hσ
  rw [oraAsympPerf_def, oraAsympPerf_def]
  refine csSup_le ((probSimplex_nonempty hm).image _) ?_
  rintro _ ⟨v', hv', rfl⟩
  have hEq : oraAsympObj (2 * R) (snrRatio (2 * R) P σSq) (pairAggregateVec d) v' =
      oraAsympObj R (snrRatio R P σSq) d (pairSplitAllocation v') := by
    rw [oraAsympObj_def, oraAsympObj_def, ← sum_pairAggregateVec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pairAggregateVec_def, pairAggregateVec_def, pairSplitAllocation_def,
      pairSplitAllocation_def]
    have h1 : (2 * j.1) / 2 = j.1 := by omega
    have h2 : (2 * j.1 + 1) / 2 = j.1 := by omega
    simp only [h1, h2, Fin.eta, oraLayerGain_half_eq_double_rate hR hP hσ]
    ring
  rw [hEq]
  exact le_csSup ((isCompact_probSimplex (2 * m)).image (continuous_oraAsympObj hR hθR d)).bddAbove
    ⟨pairSplitAllocation v', pairSplitAllocation_mem_probSimplex hv', rfl⟩

end PairwiseAggregation

/-! ### 6. Joint Non-Vacuity Verification on Genuine Domain Parameters -/

section NonVacuity

/-- Joint non-vacuity witness on genuine domain parameters ($K = 2$, $R = 1$, $P = 1$,
$\sigma^2 = 1$, $\vec{d} = (3/5, 2/5)$): all standing hypotheses hold simultaneously, both
asymptotic performance metrics are strictly positive, and the approximation bounds
$N_5 \le N_1$, $N_5^{\mathrm{full}} \le N_1$, and $N_6 \le N_3$ hold for every blocklength
$n \ge 1$. -/
theorem sectionV_joint_nonvacuity :
    let d : Fin 2 → ℝ := ![(3 / 5 : ℝ), 2 / 5]
    (0 : ℝ) < 1 ∧ IsNormalizedImportanceVec d ∧
      0 < pdsAsympPerf 1 1 1 d ∧ 0 < oraAsympPerf 1 1 1 d ∧
      ∀ n : ℕ, 1 ≤ n →
        pdsApproxPerf n 1 1 1 d ≤ pdsFinitePerf n 1 1 1 d ∧
          pdsFullApproxPerf n 1 1 1 d ≤ pdsFinitePerf n 1 1 1 d ∧
          oraApproxPerf n 1 1 1 d ≤ oraFinitePerf n 1 1 1 d := by
  intro d
  have hd : IsImportanceVec d := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> norm_num [d]⟩
    fin_cases i <;> fin_cases j <;> simp_all [d]; norm_num
  have hnorm : IsNormalizedImportanceVec d :=
    ⟨hd, by simp [d, Fin.sum_univ_two]; norm_num⟩
  have hθ : 0 < snrRatio 1 1 1 := snrRatio_pos one_pos one_pos one_pos
  let e0 : Fin 2 → ℝ := Pi.single ⟨0, Nat.zero_lt_two⟩ 1
  have hpds_pos : 0 < pdsAsympPerf 1 1 1 d := by
    rw [pdsAsympPerf_def]
    have h0 : e0 ∈ pdsTransformedSimplex 1 2 := by
      dsimp only [e0]
      rw [← pdsHeuristicInit_zero_eq_single Nat.zero_lt_two 1 hd]
      exact pdsHeuristicInit_mem_pdsTransformedSimplex 1 hd 0
    have hval : 0 < pdsTransformedObj (snrRatio 1 1 1) d e0 := by
      rw [pdsTransformedObj_def, Fin.sum_univ_two]
      have h0' : 0 < d 0 * pdsLayerGain (snrRatio 1 1 1) (e0 0) := by
        have he0 : e0 0 = 1 := by simp [e0]
        rw [he0, pdsLayerGain_of_pos one_pos]
        exact mul_pos (hd.2 0) (Real.exp_pos _)
      have h1' : 0 ≤ d 1 * pdsLayerGain (snrRatio 1 1 1) (e0 1) :=
        mul_nonneg (hd.2 1).le (pdsLayerGain_nonneg _ _)
      linarith
    exact hval.trans_le (le_csSup
      ((isCompact_pdsTransformedSimplex zero_le_one 2).image
        (continuous_pdsTransformedObj hθ d)).bddAbove ⟨e0, h0, rfl⟩)
  have hora_pos : 0 < oraAsympPerf 1 1 1 d := by
    rw [oraAsympPerf_def]
    have h0 : e0 ∈ probSimplex 2 := by
      dsimp only [e0]
      rw [← oraHeuristicInit_zero_eq_single Nat.zero_lt_two hd]
      exact oraHeuristicInit_mem_probSimplex hd 0
    have hval : 0 < oraAsympObj 1 (snrRatio 1 1 1) d e0 := by
      rw [oraAsympObj_def, Fin.sum_univ_two]
      have h0' : 0 < d 0 * oraLayerGain 1 (snrRatio 1 1 1) (e0 0) := by
        have he0 : e0 0 = 1 := by simp [e0]
        rw [he0, oraLayerGain_of_pos one_pos]
        exact mul_pos (hd.2 0) (Real.exp_pos _)
      have h1' : 0 ≤ d 1 * oraLayerGain 1 (snrRatio 1 1 1) (e0 1) :=
        mul_nonneg (hd.2 1).le (oraLayerGain_nonneg _ _ _)
      linarith
    exact hval.trans_le (le_csSup
      ((isCompact_probSimplex 2).image (continuous_oraAsympObj one_pos hθ d)).bddAbove
        ⟨e0, h0, rfl⟩)
  refine ⟨one_pos, hnorm, hpds_pos, hora_pos, fun n hn ↦ ⟨?_, ?_, ?_⟩⟩
  · exact pdsApproxPerf_le_pdsFinitePerf Nat.zero_lt_two hn one_pos one_pos one_pos hd
  · exact pdsFullApproxPerf_le_pdsFinitePerf Nat.zero_lt_two hn one_pos one_pos one_pos hd
  · exact oraApproxPerf_le_oraFinitePerf Nat.zero_lt_two hn one_pos one_pos one_pos hd

end NonVacuity

end Papers.arxiv_2602_24225

end

end
