module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Growing Alphabets in
   Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget
   Equivariant Design", arXiv:2603.18080 (v2), https://arxiv.org/abs/2603.18080v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18080.NearVertexCR
public import PaperLib.Statistics.HighDimensional.MetricAssouad
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Universal Lower Bounds on Simplex Estimation Risk

This module completes the formalization of the simplex estimation lower bounds of Alex Shvets,
*"Growing Alphabets in Canonical Shuffle
Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget Equivariant Design"*
(`arXiv:2603.18080v2`):

1. **Near-vertex Cramér–Rao and locally unbiased minimax bounds**: re-exported from
   `Papers.arxiv_2603_18080.NearVertexCR` (`marginalOutputDist`, `iidTupleDist`, `iidHistDist`,
   `histRisk`, `tangentSubspace`, `tangentProj`, `channelFisherMatrix`, `LocallyUnbiasedAt`,
   `nearVertexParam`, `helmertMatrix`, `nearVertex_cramer_rao`, `local_minimax_lower_bound`,
   `local_minimax_lower_bound_sharp`).
2. **Assouad cube lemma**: measure-theoretic and finite-support
   forms (`assouad_cube_lemma_measure`, `assouad_cube_lemma`).
3. **Assouad minimax lower bound for arbitrary estimators**:
   hypercube parameter construction `assouadParam`, marginal chi-square edge bound
   `chiSq_marginalOutputDist_assouadParam_le`, total-variation
   contraction to shuffled histograms `finTvDist_iidHistDist_assouad_le`, threshold-decoder risk
   lower bound `assouad_risk_lower_bound`, minimax lower bound
   `assouad_minimax_lower_bound`, Corollary 8.5 two-regime universal lower bound
   `assouad_two_regime_minimax_lower_bound` and regime-recovery equality
   `assouad_two_regime_min_eq`, and $\varepsilon_0$-LDP specialization
   `assouad_minimax_lower_bound_of_isLDP`.
4. **Intended-domain witnesses**: explicit non-degenerate verification of all theorem hypotheses
   on a binary randomized response channel (`exists_estimation_bounds_witness`).

## Main declarations

- `Papers.arxiv_2603_18080.assouad_cube_lemma`,
  `Papers.arxiv_2603_18080.assouad_cube_lemma_measure`
- `Papers.arxiv_2603_18080.assouadParam`,
  `Papers.arxiv_2603_18080.chiSq_marginalOutputDist_assouadParam_le`,
  `Papers.arxiv_2603_18080.finTvDist_iidHistDist_assouad_le`
- `Papers.arxiv_2603_18080.assouad_risk_lower_bound`,
  `Papers.arxiv_2603_18080.assouad_minimax_lower_bound`,
  `Papers.arxiv_2603_18080.assouad_two_regime_minimax_lower_bound`,
  `Papers.arxiv_2603_18080.assouad_two_regime_min_eq`,
  `Papers.arxiv_2603_18080.assouad_minimax_lower_bound_of_isLDP`
- `Papers.arxiv_2603_18080.exists_estimation_bounds_witness`

## Source correspondence

- `04__.tex` (`arXiv:2603.18080v2`):
  `\label{lem:assouad-cube}`, `\label{cor:assouad-two-regime}`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Finset Filter
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2603_18080

/-! ### Assouad Cube Lemma and Minimax Lower Bound for Arbitrary Estimators -/

section AssouadBounds

variable {X Y : Type*}

private lemma sum_hypercube_pair_real {m : ℕ} (j : Fin m) (f : (Fin m → Bool) → ℝ) :
    (∑ v : Fin m → Bool, f v) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin m → Bool ↦ v j = false),
        (f v + f (hypercubeFlip v j)) := by
  let H₀ := Finset.univ.filter (fun v : Fin m → Bool ↦ v j = false)
  let H₁ := Finset.univ.filter (fun v : Fin m → Bool ↦ ¬ v j = false)
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v : Fin m → Bool ↦ v j = false) f).symm
  have hbij : ∑ w ∈ H₁, f w = ∑ v ∈ H₀, f (hypercubeFlip v j) :=
    (Finset.sum_nbij' (fun v ↦ hypercubeFlip v j) (fun w ↦ hypercubeFlip w j)
      (fun v hv ↦ by
        simp only [H₀, H₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; simp [hv])
      (fun w hw ↦ by
        simp only [H₀, H₁, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rw [Bool.not_eq_false] at hw; simp [hw])
      (fun v _ ↦ hypercubeFlip_hypercubeFlip v j)
      (fun w _ ↦ hypercubeFlip_hypercubeFlip w j)
      (fun _ _ ↦ rfl)).symm
  rw [hsplit, hbij, Finset.sum_add_distrib]

private lemma card_hypercube_filter_false {m : ℕ} (j : Fin m) :
    2 * (Finset.univ.filter (fun v : Fin m → Bool ↦ v j = false)).card = 2 ^ m := by
  have h := sum_hypercube_pair_real j (fun _ ↦ (1 : ℝ))
  have hrhs : ∑ _v ∈ Finset.univ.filter (fun v : Fin m → Bool ↦ v j = false), ((1 : ℝ) + 1) =
      ((2 * (Finset.univ.filter (fun v : Fin m → Bool ↦ v j = false)).card : ℕ) : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
  rw [show (∑ _v : Fin m → Bool, (1 : ℝ)) = ((2 ^ m : ℕ) : ℝ) by simp, hrhs] at h
  exact_mod_cast h.symm

private lemma integrable_sum_fin {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m : ℕ} {f : Fin m → Ω → ℝ} (hf : ∀ j, Integrable (f j) μ) :
    Integrable (fun ω ↦ ∑ j : Fin m, f j ω) μ := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Fin.sum_univ_castSucc]
    exact (ih fun j ↦ hf j.castSucc).add (hf (Fin.last m))

private lemma integral_sum_fin {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m : ℕ} {f : Fin m → Ω → ℝ} (hf : ∀ j, Integrable (f j) μ) :
    ∫ ω, (∑ j : Fin m, f j ω) ∂μ = ∑ j : Fin m, ∫ ω, f j ω ∂μ := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Fin.sum_univ_castSucc]
    rw [integral_add (integrable_sum_fin μ fun j ↦ hf j.castSucc) (hf (Fin.last m)),
      ih fun j ↦ hf j.castSucc]

/-- **Assouad cube lemma (measurable spaces)**: measure-theoretic form using `probTvDist`. -/
theorem assouad_cube_lemma_measure {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : (Fin m → Bool) → Measure Ω) [∀ v, IsProbabilityMeasure (P v)] {η : ℝ}
    (hη : ∀ v j, probTvDist (P v) (P (hypercubeFlip v j)) ≤ η)
    {vhat : Ω → (Fin m → Bool)} (hvhat : Measurable vhat) :
    (m : ℝ) / 2 * (1 - η) ≤ sSup (Set.range fun v : Fin m → Bool ↦
      ∫ ω : Ω, (∑ j : Fin m, if vhat ω j ≠ v j then (1 : ℝ) else 0) ∂(P v)) := by
  let R : (Fin m → Bool) → ℝ := fun v ↦
    ∫ ω : Ω, (∑ j : Fin m, if vhat ω j ≠ v j then (1 : ℝ) else 0) ∂(P v)
  have hbdd : BddAbove (Set.range R) := Set.Finite.bddAbove (Set.finite_range R)
  have hint_j : ∀ v j, Integrable (fun ω : Ω ↦ if vhat ω j ≠ v j then (1 : ℝ) else 0) (P v) :=
    fun v j ↦ by
      have hmeas : MeasurableSet {ω : Ω | vhat ω j ≠ v j} :=
        ((measurable_pi_apply j).comp hvhat) (measurableSet_singleton (v j)).compl
      refine ((integrable_const (1 : ℝ)).indicator hmeas).congr
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [Set.indicator, Set.mem_ofPred_eq]
  have hR_eq : ∀ v : Fin m → Bool, R v = ∑ j : Fin m, (P v).real {ω : Ω | vhat ω j ≠ v j} :=
    fun v ↦ by
      dsimp [R]; rw [integral_sum_fin (P v) (hint_j v)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmeas : MeasurableSet {ω : Ω | vhat ω j ≠ v j} :=
        ((measurable_pi_apply j).comp hvhat) (measurableSet_singleton (v j)).compl
      have hfun : (fun ω : Ω ↦ if vhat ω j ≠ v j then (1 : ℝ) else 0) =
          {ω : Ω | vhat ω j ≠ v j}.indicator (1 : Ω → ℝ) :=
        funext fun ω ↦ by simp only [Set.indicator, Pi.one_apply, Set.mem_ofPred_eq]
      rw [hfun, integral_indicator_one hmeas]
  have hsum_v : ((2 ^ m : ℕ) : ℝ) * (m / 2 * (1 - η)) ≤ ∑ v : Fin m → Bool, R v := by
    have hcoord : ∀ j : Fin m,
        ((2 ^ m : ℕ) : ℝ) / 2 * (1 - η) ≤ ∑ v : Fin m → Bool, (P v).real {ω | vhat ω j ≠ v j} :=
      fun j ↦ by
        rw [sum_hypercube_pair_real j (fun v ↦ (P v).real {ω | vhat ω j ≠ v j})]
        let H₀ := Finset.univ.filter (fun v : Fin m → Bool ↦ v j = false)
        have hpair : ∀ v ∈ H₀, 1 - η ≤
            (P v).real {ω : Ω | vhat ω j ≠ v j} +
              (P (hypercubeFlip v j)).real {ω : Ω | vhat ω j ≠ hypercubeFlip v j j} :=
          fun v hv ↦ by
            have hv0 : v j = false := (Finset.mem_filter.mp hv).2
            have hv1 : hypercubeFlip v j j = true := by simp [hv0]
            let A : Set Ω := {ω : Ω | vhat ω j ≠ false}
            have hA_meas : MeasurableSet A :=
              ((measurable_pi_apply j).comp hvhat) (measurableSet_singleton false).compl
            have hA1 : {ω : Ω | vhat ω j ≠ v j} = A := by ext ω; simp [A, hv0]
            have hA2 : {ω : Ω | vhat ω j ≠ hypercubeFlip v j j} = Aᶜ := by
              ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, A, hv1]
              cases vhat ω j <;> decide
            rw [hA1, hA2, measureReal_compl hA_meas, probReal_univ]
            have htv := abs_measureReal_sub_le_probTvDist (P v) (P (hypercubeFlip v j)) hA_meas
            have hle : (P (hypercubeFlip v j)).real A - (P v).real A ≤ η :=
              ((le_abs_self _).trans (by rw [abs_sub_comm]; exact htv)).trans (hη v j)
            linarith
        have hc : ((2 ^ m : ℕ) : ℝ) = 2 * (H₀.card : ℝ) := by
          exact_mod_cast (card_hypercube_filter_false j).symm
        calc ((2 ^ m : ℕ) : ℝ) / 2 * (1 - η) = ∑ _v ∈ H₀, (1 - η) := by
              rw [hc, Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ v ∈ H₀, _ := Finset.sum_le_sum hpair
    calc ((2 ^ m : ℕ) : ℝ) * (m / 2 * (1 - η))
        = ∑ _j : Fin m, ((2 ^ m : ℕ) : ℝ) / 2 * (1 - η) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ j : Fin m, ∑ v : Fin m → Bool, (P v).real {ω | vhat ω j ≠ v j} :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = ∑ v : Fin m → Bool, R v := by rw [Finset.sum_comm]; simp_rw [← hR_eq]
  have hsum_sup : ∑ v : Fin m → Bool, R v ≤ ((2 ^ m : ℕ) : ℝ) * sSup (Set.range R) :=
    (Finset.sum_le_sum fun v _ ↦ le_csSup hbdd ⟨v, rfl⟩).trans (by simp)
  exact le_of_mul_le_mul_left (hsum_v.trans hsum_sup) (by positivity)

/-- **Assouad cube lemma (finite probability distributions)**: if
$\mathrm{TV}(P_v, P_{v^{(j)}}) \le \eta$ for every coordinate $j$ and hypercube vertex $v$,
then every decoder $\widehat v : \Omega \to \{0, 1\}^m$ satisfies
$\sup_v \mathbb{E}_v \sum_{j=1}^m \mathbf{1}\{\widehat v_j \neq v_j\} \ge \frac{m}{2}(1 - \eta)$.
-/
theorem assouad_cube_lemma {m : ℕ} {Ω : Type*} [Fintype Ω] (P : (Fin m → Bool) → Ω → ℝ)
    (hP : ∀ v, IsProbDist (P v)) {η : ℝ}
    (hη : ∀ v j, finTvDist (P v) (P (hypercubeFlip v j)) ≤ η)
    (vhat : Ω → (Fin m → Bool)) :
    (m : ℝ) / 2 * (1 - η) ≤ sSup (Set.range fun v : Fin m → Bool ↦
      ∑ ω : Ω, P v ω * ∑ j : Fin m, if vhat ω j ≠ v j then (1 : ℝ) else 0) := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  let μ : (Fin m → Bool) → Measure Ω := fun v ↦ (hP v).toPMF.toMeasure
  have : ∀ v, IsProbabilityMeasure (μ v) := fun v ↦ PMF.toMeasure.isProbabilityMeasure _
  have hη' : ∀ v j, probTvDist (μ v) (μ (hypercubeFlip v j)) ≤ η := fun v j ↦ by
    have htv : finTvDist (P v) (P (hypercubeFlip v j)) =
        probTvDist (μ v) (μ (hypercubeFlip v j)) := by
      rw [← (hP v).toProbDist_toPMF, ← (hP (hypercubeFlip v j)).toProbDist_toPMF,
        finTvDist_toProbDist_eq_half_tvDist, probTvDist_def]
    exact htv ▸ hη v j
  have hcube := assouad_cube_lemma_measure μ hη' (vhat := vhat) (fun _ _ ↦ trivial)
  have hint : ∀ v : Fin m → Bool,
      ∫ ω : Ω, (∑ j : Fin m, if vhat ω j ≠ v j then (1 : ℝ) else 0) ∂(μ v) =
        ∑ ω : Ω, P v ω * ∑ j : Fin m, if vhat ω j ≠ v j then (1 : ℝ) else 0 := fun v ↦ by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [smul_eq_mul, μ, (hP v).measureReal_toMeasure_toPMF_singleton]
  simpa only [hint] using hcube

/-- Assouad hypercube parameter $\theta^v \in \Delta_d$ indexed by $v \in \{0, 1\}^{d - 1}$. -/
def assouadParam (d : ℕ) (δ : ℝ) (v : Fin (d - 1) → Bool) (x : Fin d) : ℝ :=
  if h : x.1 = 0 then
    1 - ∑ j : Fin (d - 1), δ * (1 + if v j then (1 : ℝ) else 0)
  else
    δ * (1 + if v ⟨x.1 - 1, by omega⟩ then (1 : ℝ) else 0)

/-- Unfolding formula for `assouadParam`. -/
lemma assouadParam_def (d : ℕ) (δ : ℝ) (v : Fin (d - 1) → Bool) :
    assouadParam d δ v = fun x : Fin d ↦
      if h : x.1 = 0 then
        1 - ∑ j : Fin (d - 1), δ * (1 + if v j then (1 : ℝ) else 0)
      else
        δ * (1 + if v ⟨x.1 - 1, by omega⟩ then (1 : ℝ) else 0) := by rfl

/-- Coordinate evaluation of `assouadParam` at index $0$. -/
@[simp, grind =] lemma assouadParam_zero {d : ℕ} (hd : 1 ≤ d) (δ : ℝ)
    (v : Fin (d - 1) → Bool) :
    assouadParam d δ v ⟨0, hd⟩ =
      1 - ∑ j : Fin (d - 1), δ * (1 + if v j then (1 : ℝ) else 0) := by
  simp [assouadParam_def]

/-- Coordinate evaluation of `assouadParam` at nonzero index $j + 1$. -/
@[simp, grind =] lemma assouadParam_succ {d : ℕ} (δ : ℝ) (v : Fin (d - 1) → Bool)
    (j : Fin (d - 1)) :
    assouadParam d δ v ⟨j.1 + 1, by omega⟩ = δ * (1 + if v j then (1 : ℝ) else 0) := by
  simp [assouadParam_def]

/-- Lower bound $\theta^v_0 \ge 1/2$ for $0 \le \delta \le \frac{1}{4(d - 1)}$. -/
lemma half_le_assouadParam_zero {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / (4 * ((d : ℝ) - 1))) (v : Fin (d - 1) → Bool) :
    (1 / 2 : ℝ) ≤ assouadParam d δ v ⟨0, by omega⟩ := by
  rw [assouadParam_zero (by omega)]
  have hd2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hsum_le : ∑ j : Fin (d - 1), δ * (1 + if v j then (1 : ℝ) else 0) ≤
      2 * ((d : ℝ) - 1) * δ := by
    calc ∑ j : Fin (d - 1), δ * (1 + if v j then (1 : ℝ) else 0)
        ≤ ∑ _j : Fin (d - 1), 2 * δ := Finset.sum_le_sum fun j _ ↦ by
          cases v j <;> simp <;> linarith
      _ = 2 * ((d : ℝ) - 1) * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub (by omega), Nat.cast_one]; ring
  have h2d : 2 * ((d : ℝ) - 1) * δ ≤ 1 / 2 := by
    calc 2 * ((d : ℝ) - 1) * δ ≤ 2 * ((d : ℝ) - 1) * (1 / (4 * ((d : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left hδ1 (by positivity)
      _ = 1 / 2 := by field_simp [hd_pos.ne']; ring
  linarith

/-- Membership of `assouadParam d δ v` in `SimplexSet`. -/
theorem assouadParam_mem_simplexSet {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / (4 * ((d : ℝ) - 1))) (v : Fin (d - 1) → Bool) :
    assouadParam d δ v ∈ SimplexSet := by
  rw [mem_simplexSet_iff, isProbDist_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hx : x.1 = 0
    · rw [show x = ⟨0, by omega⟩ from Fin.ext hx]
      linarith [half_le_assouadParam_zero hd hδ0 hδ1 v]
    · simp only [assouadParam_def, hx, ↓reduceDIte]
      exact mul_nonneg hδ0 (by split_ifs <;> norm_num)
  · have hd1 : 1 ≤ d := by omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hd1⟩), assouadParam_zero hd1]
    have hbij : ∑ x ∈ Finset.univ.erase ⟨0, hd1⟩, assouadParam d δ v x =
        ∑ j : Fin (d - 1), δ * (1 + if v j then (1 : ℝ) else 0) :=
      (Finset.sum_bij (fun j _ ↦ (⟨j.1 + 1, by omega⟩ : Fin d))
        (fun j _ ↦ Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun x hx ↦ ⟨⟨x.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by
          have hne : x.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
          dsimp; omega)⟩)
        (fun j _ ↦ (assouadParam_succ δ v j).symm)).symm
    rw [hbij]; ring

private lemma assouadParam_hypercubeFlip_sub {d : ℕ} (hd : 2 ≤ d) (δ : ℝ)
    (v : Fin (d - 1) → Bool) (j : Fin (d - 1)) (x : Fin d) :
    assouadParam d δ (hypercubeFlip v j) x - assouadParam d δ v x =
      ((if v j then (-1 : ℝ) else 1) * δ) * vertexEdgeVec d ⟨j.1 + 1, by omega⟩ x := by
  have hterm : ∀ i : Fin (d - 1),
      (if hypercubeFlip v j i then (1 : ℝ) else 0) - (if v i then (1 : ℝ) else 0) =
        if i = j then (if v j then (-1 : ℝ) else 1) else 0 := fun i ↦ by
    by_cases hij : i = j
    · subst hij; cases h : v i <;> simp [h]
    · simp [hypercubeFlip_of_ne v hij, hij]
  by_cases hx : x.1 = 0
  · have hx0 : x = ⟨0, by omega⟩ := Fin.ext hx
    rw [hx0, assouadParam_zero (by omega), assouadParam_zero (by omega), vertexEdgeVec_apply]
    have hsum : ∑ i : Fin (d - 1),
        (δ * (1 + if hypercubeFlip v j i then (1 : ℝ) else 0) -
          δ * (1 + if v i then (1 : ℝ) else 0)) =
        (if v j then (-1 : ℝ) else 1) * δ := by
      have hc : ∀ i : Fin (d - 1),
          δ * (1 + if hypercubeFlip v j i then (1 : ℝ) else 0) -
            δ * (1 + if v i then (1 : ℝ) else 0) =
            δ * (if i = j then (if v j then (-1 : ℝ) else 1) else 0) := fun i ↦ by
        have h1 := hterm i; linear_combination δ * h1
      rw [Finset.sum_congr rfl fun i _ ↦ hc i, ← Finset.mul_sum, Finset.sum_ite_eq']
      simp [mul_comm]
    have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨j.1 + 1, by omega⟩ := by simp [Fin.ext_iff]
    simp only [hne, ↓reduceIte, zero_sub, mul_neg]
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, ← neg_inj, ← Finset.sum_neg_distrib,
      neg_neg, mul_one]
    convert hsum using 2 with i _
    ring
  · let i : Fin (d - 1) := ⟨x.1 - 1, by omega⟩
    have hxi : x = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hxi, assouadParam_succ, assouadParam_succ, vertexEdgeVec_apply]
    have hne0 : (⟨i.1 + 1, by omega⟩ : Fin d).1 ≠ 0 := by simp
    have heq_j : ((⟨i.1 + 1, by omega⟩ : Fin d) = ⟨j.1 + 1, by omega⟩) ↔ i = j := by
      simp [Fin.ext_iff]
    simp only [hne0, ↓reduceIte, sub_zero, heq_j]
    have h1 := hterm i
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_one] at h1 ⊢; linear_combination δ * h1
    · simp only [hij, ↓reduceIte, mul_zero] at h1 ⊢; linear_combination δ * h1

/-- Marginal chi-square bound along an Assouad hypercube edge:
$\chi^2(q_{v^{(j)}} \,\|\, q_v) \le 2\delta^2 \chi_\ast(W)$. -/
theorem chiSq_marginalOutputDist_assouadParam_le [Fintype Y] {d : ℕ} (hd : 2 ≤ d)
    {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / (4 * ((d : ℝ) - 1)))
    (v : Fin (d - 1) → Bool) (j : Fin (d - 1)) :
    ∑ y : Y, (marginalOutputDist W (assouadParam d δ (hypercubeFlip v j)) y -
        marginalOutputDist W (assouadParam d δ v) y) ^ 2 /
      marginalOutputDist W (assouadParam d δ v) y ≤
      2 * δ ^ 2 * maxPairwiseChiSq W := by
  have hd1 : 1 ≤ d := by omega
  have hdiff : ∀ y : Y,
      marginalOutputDist W (assouadParam d δ (hypercubeFlip v j)) y -
        marginalOutputDist W (assouadParam d δ v) y =
      ((if v j then (-1 : ℝ) else 1) * δ) *
        (W ⟨j.1 + 1, by omega⟩ y - W ⟨0, hd1⟩ y) := fun y ↦ by
    simp only [marginalOutputDist_apply, ← Finset.sum_sub_distrib]
    have hterm : ∀ x : Fin d,
        assouadParam d δ (hypercubeFlip v j) x * W x y - assouadParam d δ v x * W x y =
        ((if v j then (-1 : ℝ) else 1) * δ) * (vertexEdgeVec d ⟨j.1 + 1, by omega⟩ x * W x y) :=
      fun x ↦ by rw [← sub_mul, assouadParam_hypercubeFlip_sub hd δ v j x]; ring
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.mul_sum,
      sum_vertexEdgeVec_mul hd1 ⟨j.1 + 1, by omega⟩ (fun x ↦ W x y)]
  have hsq : ∀ y : Y,
      (marginalOutputDist W (assouadParam d δ (hypercubeFlip v j)) y -
        marginalOutputDist W (assouadParam d δ v) y) ^ 2 =
      δ ^ 2 * (W ⟨j.1 + 1, by omega⟩ y - W ⟨0, hd1⟩ y) ^ 2 := fun y ↦ by
    rw [hdiff y, mul_pow, mul_pow]
    have hs : (if v j then (-1 : ℝ) else 1) ^ 2 = 1 := by cases v j <;> norm_num
    rw [hs, one_mul]
  have hlow : ∀ y : Y,
      (1 / 2 : ℝ) * W ⟨0, hd1⟩ y ≤ marginalOutputDist W (assouadParam d δ v) y := fun y ↦ by
    rw [marginalOutputDist_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hd1⟩)]
    have hmem := mem_simplexSet_iff.mp (assouadParam_mem_simplexSet hd hδ0 hδ1 v)
    have htail : 0 ≤ ∑ x ∈ Finset.univ.erase ⟨0, hd1⟩, assouadParam d δ v x * W x y :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (hmem.nonneg x) (hW.nonneg x y)
    linarith [mul_le_mul_of_nonneg_right (half_le_assouadParam_zero hd hδ0 hδ1 v)
      (hW.nonneg ⟨0, hd1⟩ y)]
  have hchi : pairwiseChiSq W ⟨0, hd1⟩ ⟨j.1 + 1, by omega⟩ ≤ maxPairwiseChiSq W :=
    pairwiseChiSq_le_maxPairwiseChiSq W (by simp [Fin.ext_iff])
  calc ∑ y : Y, (marginalOutputDist W (assouadParam d δ (hypercubeFlip v j)) y -
        marginalOutputDist W (assouadParam d δ v) y) ^ 2 /
      marginalOutputDist W (assouadParam d δ v) y
      = δ ^ 2 * ∑ y : Y, (W ⟨j.1 + 1, by omega⟩ y - W ⟨0, hd1⟩ y) ^ 2 /
          marginalOutputDist W (assouadParam d δ v) y := by
        simp_rw [hsq, mul_div_assoc, Finset.mul_sum]
    _ ≤ δ ^ 2 * ∑ y : Y, (W ⟨j.1 + 1, by omega⟩ y - W ⟨0, hd1⟩ y) ^ 2 /
          ((1 / 2 : ℝ) * W ⟨0, hd1⟩ y) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦
          div_le_div_of_nonneg_left (sq_nonneg _)
            (mul_pos (by norm_num) (hpos ⟨0, hd1⟩ y)) (hlow y)) (sq_nonneg δ)
    _ = 2 * δ ^ 2 * pairwiseChiSq W ⟨0, hd1⟩ ⟨j.1 + 1, by omega⟩ := by
        rw [pairwiseChiSq_def, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ ≤ 2 * δ ^ 2 * maxPairwiseChiSq W := mul_le_mul_of_nonneg_left hchi (by positivity)

private lemma finTvDist_iidHistDist_le_tuple [Fintype X] [Fintype Y] [DecidableEq Y]
    (W : X → Y → ℝ) (θ₁ θ₂ : X → ℝ) (n : ℕ) :
    finTvDist (iidHistDist W θ₁ n) (iidHistDist W θ₂ n) ≤
      finTvDist (iidTupleDist W θ₁ n) (iidTupleDist W θ₂ n) := by
  rw [finTvDist_apply, finTvDist_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ N : ValidHist (Y := Y) n, |iidHistDist W θ₁ n N - iidHistDist W θ₂ n N|
      = ∑ N : ValidHist (Y := Y) n,
          |∑ y ∈ Finset.univ.filter (fun y : Fin n → Y ↦ tupleToHist y = N),
            (iidTupleDist W θ₁ n y - iidTupleDist W θ₂ n y)| :=
        Finset.sum_congr rfl fun N _ ↦ by
          rw [iidHistDist_apply, iidHistDist_apply, Finset.sum_sub_distrib]
    _ ≤ ∑ N : ValidHist (Y := Y) n,
          ∑ y ∈ Finset.univ.filter (fun y : Fin n → Y ↦ tupleToHist y = N),
            |iidTupleDist W θ₁ n y - iidTupleDist W θ₂ n y| :=
        Finset.sum_le_sum fun N _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : Fin n → Y, |iidTupleDist W θ₁ n y - iidTupleDist W θ₂ n y| :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

private lemma finTvDist_iidTupleDist_le_sqrt_half_chiSq [Fintype Y] {d : ℕ}
    {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W) (n : ℕ)
    {θ₁ θ₂ : Fin d → ℝ} (hθ₁ : θ₁ ∈ SimplexSet) (hθ₂ : θ₂ ∈ SimplexSet) :
    finTvDist (iidTupleDist W θ₁ n) (iidTupleDist W θ₂ n) ≤
      √((n : ℝ) * (∑ y : Y, (marginalOutputDist W θ₁ y - marginalOutputDist W θ₂ y) ^ 2 /
        marginalOutputDist W θ₂ y) / 2) := by
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have hq₁ := isProbDist_marginalOutputDist hW hθ₁
  have hq₂ := isProbDist_marginalOutputDist hW hθ₂
  set μ₁ : Measure Y := hq₁.toPMF.toMeasure
  set μ₂ : Measure Y := hq₂.toPMF.toMeasure
  have : IsProbabilityMeasure μ₁ := PMF.toMeasure.isProbabilityMeasure hq₁.toPMF
  have : IsProbabilityMeasure μ₂ := PMF.toMeasure.isProbabilityMeasure hq₂.toPMF
  have hμ₂_pos : ∀ y : Y, μ₂ {y} ≠ 0 := fun y ↦ by
    simp only [μ₂, hq₂.toMeasure_toPMF_singleton]
    exact (ENNReal.ofReal_pos.mpr (marginalOutputDist_pos hpos hθ₂ y)).ne'
  have hac : μ₁ ≪ μ₂ := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hμ₂_pos
  set χ : ℝ := ∑ y : Y, (marginalOutputDist W θ₁ y - marginalOutputDist W θ₂ y) ^ 2 /
    marginalOutputDist W θ₂ y
  have hchi_nn : 0 ≤ χ := Finset.sum_nonneg fun y _ ↦ div_nonneg (sq_nonneg _) (hq₂.nonneg y)
  have hchi_eq : chiSqDiv μ₁ μ₂ = ENNReal.ofReal χ := by
    rw [chiSqDiv_of_ac hac, lintegral_fintype]
    have hterm : ∀ y : Y, ENNReal.ofReal (((μ₁.rnDeriv μ₂ y).toReal - 1) ^ 2) * μ₂ {y} =
        ENNReal.ofReal ((marginalOutputDist W θ₁ y - marginalOutputDist W θ₂ y) ^ 2 /
          marginalOutputDist W θ₂ y) := fun y ↦ by
      rw [Measure.rnDeriv_eq_measure_singleton_div (hμ₂_pos y) (measure_ne_top μ₂ _),
        ENNReal.toReal_div]
      have h1 : (μ₁ {y}).toReal = marginalOutputDist W θ₁ y := by
        simpa [μ₁, Measure.real] using hq₁.measureReal_toMeasure_toPMF_singleton y
      have h2 : (μ₂ {y}).toReal = marginalOutputDist W θ₂ y := by
        simpa [μ₂, Measure.real] using hq₂.measureReal_toMeasure_toPMF_singleton y
      have h2_pos := marginalOutputDist_pos hpos hθ₂ y
      rw [h1, h2, show μ₂ {y} = ENNReal.ofReal (marginalOutputDist W θ₂ y) from
        hq₂.toMeasure_toPMF_singleton y, ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1; field_simp [h2_pos.ne']
    simp_rw [hterm]
    exact (ENNReal.ofReal_sum_of_nonneg fun y _ ↦
      div_nonneg (sq_nonneg _) (hq₂.nonneg y)).symm
  have hkl_pi : klDiv (Measure.pi fun _ : Fin n ↦ μ₁) (Measure.pi fun _ : Fin n ↦ μ₂) ≤
      ENNReal.ofReal ((n : ℝ) * χ) := by
    rw [InformationTheory.klDiv_pi_fin_const μ₁ μ₂ n,
      ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    exact mul_le_mul_of_nonneg_left
      ((InformationTheory.klDiv_le_chiSqDiv μ₁ μ₂).trans_eq hchi_eq) bot_le
  have hfin : klDiv (Measure.pi fun _ : Fin n ↦ μ₁) (Measure.pi fun _ : Fin n ↦ μ₂) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_pi
  have hto : (klDiv (Measure.pi fun _ : Fin n ↦ μ₁) (Measure.pi fun _ : Fin n ↦ μ₂)).toReal ≤
      (n : ℝ) * χ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_pi
    rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) hchi_nn)] at h
  have htup₁ := isProbDist_iidTupleDist hW hθ₁ n
  have htup₂ := isProbDist_iidTupleDist hW hθ₂ n
  have hpi : ∀ {θ : Fin d → ℝ} {hθ : θ ∈ SimplexSet},
      (isProbDist_iidTupleDist hW hθ n).toPMF.toMeasure =
        Measure.pi fun _ : Fin n ↦ (isProbDist_marginalOutputDist hW hθ).toPMF.toMeasure :=
    fun {θ hθ} ↦ by
      refine Measure.ext_of_singleton fun y ↦ ?_
      rw [(isProbDist_iidTupleDist hW hθ n).toMeasure_toPMF_singleton, iidTupleDist_apply,
        Measure.pi_singleton]
      have hprod : ∏ i : Fin n, (isProbDist_marginalOutputDist hW hθ).toPMF.toMeasure {y i} =
          ∏ i : Fin n, ENNReal.ofReal (marginalOutputDist W θ (y i)) :=
        Finset.prod_congr rfl fun i _ ↦
          (isProbDist_marginalOutputDist hW hθ).toMeasure_toPMF_singleton (y i)
      rw [hprod, ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        (isProbDist_marginalOutputDist hW hθ).nonneg (y i)]
  have htv_eq : finTvDist (iidTupleDist W θ₁ n) (iidTupleDist W θ₂ n) =
      probTvDist (Measure.pi fun _ : Fin n ↦ μ₁) (Measure.pi fun _ : Fin n ↦ μ₂) := by
    rw [← htup₁.toProbDist_toPMF, ← htup₂.toProbDist_toPMF,
      finTvDist_toProbDist_eq_half_tvDist htup₁.toPMF htup₂.toPMF,
      probTvDist_def, hpi (hθ := hθ₁), hpi (hθ := hθ₂)]
  rw [htv_eq]
  exact (InformationTheory.probTvDist_le_sqrt_half_klDiv hfin).trans
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hto zero_le_two))

/-- Data-processed histogram total-variation bound along an Assouad hypercube edge:
$\mathrm{TV}(H_{v^{(j)}}, H_v) \le \delta\sqrt{n\chi_\ast(W)}$. -/
theorem finTvDist_iidHistDist_assouad_le [Fintype Y] [DecidableEq Y] {d : ℕ} (hd : 2 ≤ d)
    {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W) (n : ℕ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / (4 * ((d : ℝ) - 1)))
    (v : Fin (d - 1) → Bool) (j : Fin (d - 1)) :
    finTvDist (iidHistDist W (assouadParam d δ (hypercubeFlip v j)) n)
        (iidHistDist W (assouadParam d δ v) n) ≤
      δ * √((n : ℝ) * maxPairwiseChiSq W) := by
  have hθ₁ := assouadParam_mem_simplexSet hd hδ0 hδ1 (hypercubeFlip v j)
  have hθ₂ := assouadParam_mem_simplexSet hd hδ0 hδ1 v
  have hchi_le := chiSq_marginalOutputDist_assouadParam_le hd hW hpos hδ0 hδ1 v j
  have htup := finTvDist_iidTupleDist_le_sqrt_half_chiSq hW hpos n hθ₁ hθ₂
  have hsq : √((n : ℝ) *
      (∑ y : Y, (marginalOutputDist W (assouadParam d δ (hypercubeFlip v j)) y -
        marginalOutputDist W (assouadParam d δ v) y) ^ 2 /
        marginalOutputDist W (assouadParam d δ v) y) / 2) ≤
      δ * √((n : ℝ) * maxPairwiseChiSq W) := by
    calc √((n : ℝ) * _ / 2)
        ≤ √((n : ℝ) * (2 * δ ^ 2 * maxPairwiseChiSq W) / 2) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hchi_le (Nat.cast_nonneg n)) zero_le_two)
      _ = √(δ ^ 2 * ((n : ℝ) * maxPairwiseChiSq W)) := by congr 1; ring
      _ = δ * √((n : ℝ) * maxPairwiseChiSq W) := by
          rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ0]
  exact (finTvDist_iidHistDist_le_tuple W _ _ n).trans (htup.trans hsq)

/-- **Assouad risk lower bound for arbitrary estimators**: for $0 < \delta \le \frac{1}{4(d-1)}$,
every histogram estimator satisfies
$\sup_{\theta \in \Delta_d} \mathbb{E}_\theta\|\widehat\theta - \theta\|_2^2 \ge
\frac{d - 1}{8} \delta^2 \bigl(1 - \delta\sqrt{n\chi_\ast(W)}\bigr)$. -/
theorem assouad_risk_lower_bound [Fintype Y] [DecidableEq Y] {d : ℕ} (hd : 2 ≤ d)
    {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W) (n : ℕ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / (4 * ((d : ℝ) - 1)))
    (est : ValidHist (Y := Y) n → Fin d → ℝ) :
    ((d : ℝ) - 1) / 8 * δ ^ 2 * (1 - δ * √((n : ℝ) * maxPairwiseChiSq W)) ≤
      sSup {r : ℝ | ∃ θ ∈ SimplexSet, r = histRisk W n θ est} := by
  classical
  let P : (Fin (d - 1) → Bool) → ValidHist (Y := Y) n → ℝ :=
    fun v ↦ iidHistDist W (assouadParam d δ v) n
  have hP : ∀ v, IsProbDist (P v) := fun v ↦
    isProbDist_iidHistDist hW (assouadParam_mem_simplexSet hd hδ0.le hδ1 v) n
  have hη : ∀ v j, finTvDist (P v) (P (hypercubeFlip v j)) ≤
      δ * √((n : ℝ) * maxPairwiseChiSq W) := fun v j ↦ by
    rw [finTvDist_comm]
    exact finTvDist_iidHistDist_assouad_le hd hW hpos n hδ0.le hδ1 v j
  let vhat : ValidHist (Y := Y) n → (Fin (d - 1) → Bool) :=
    fun N j ↦ decide ((3 / 2 : ℝ) * δ ≤ est N ⟨j.1 + 1, by omega⟩)
  have hcube := assouad_cube_lemma P hP hη vhat
  rw [show ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]]
    at hcube
  have hthresh : ∀ v : Fin (d - 1) → Bool, ∀ N : ValidHist (Y := Y) n,
      δ ^ 2 / 4 * (∑ j : Fin (d - 1), if vhat N j ≠ v j then (1 : ℝ) else 0) ≤
        ∑ x : Fin d, (est N x - assouadParam d δ v x) ^ 2 := fun v N ↦ by
    rw [Finset.mul_sum]
    have hsub :
        ∑ j : Fin (d - 1), δ ^ 2 / 4 * (if vhat N j ≠ v j then (1 : ℝ) else 0) ≤
          ∑ j : Fin (d - 1), (est N ⟨j.1 + 1, by omega⟩ -
            assouadParam d δ v ⟨j.1 + 1, by omega⟩) ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with heq
      · rw [mul_one, assouadParam_succ]
        have hdiff : δ / 2 ≤ |est N ⟨j.1 + 1, by omega⟩ -
            δ * (1 + if v j then (1 : ℝ) else 0)| := by
          cases hv : v j
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, mul_one]
            have hvt : vhat N j = true := by revert heq; cases vhat N j <;> simp [hv]
            have hge := of_decide_eq_true hvt
            rw [abs_of_nonneg (by linarith)]; linarith
          · simp only [↓reduceIte]
            have hvf : vhat N j = false := by revert heq; cases vhat N j <;> simp [hv]
            have hnot := decide_eq_false_iff_not.mp hvf
            rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
        rw [← sq_abs (est N ⟨j.1 + 1, by omega⟩ - δ * (1 + if v j then (1 : ℝ) else 0))]
        calc δ ^ 2 / 4 = (δ / 2) ^ 2 := by ring
          _ ≤ |est N ⟨j.1 + 1, by omega⟩ - δ * (1 + if v j then (1 : ℝ) else 0)| ^ 2 :=
              pow_le_pow_left₀ (by linarith) hdiff 2
      · rw [mul_zero]; exact sq_nonneg _
    refine hsub.trans ?_
    have hd1 : 1 ≤ d := by omega
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin d)) _
      (Finset.mem_univ (⟨0, hd1⟩ : Fin d))]
    have hbij : ∑ j : Fin (d - 1),
        (est N ⟨j.1 + 1, by omega⟩ - assouadParam d δ v ⟨j.1 + 1, by omega⟩) ^ 2 =
        ∑ x ∈ (Finset.univ : Finset (Fin d)).erase ⟨0, hd1⟩,
          (est N x - assouadParam d δ v x) ^ 2 :=
      Finset.sum_bij (fun j _ ↦ (⟨j.1 + 1, by omega⟩ : Fin d))
        (fun j _ ↦ Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun x hx ↦ ⟨⟨x.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by
          have hne : x.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
          dsimp; omega)⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]; linarith [sq_nonneg (est N ⟨0, hd1⟩ - assouadParam d δ v ⟨0, hd1⟩)]
  have hSup_le : sSup (Set.range fun v : Fin (d - 1) → Bool ↦
      ∑ N : ValidHist (Y := Y) n,
        P v N * ∑ j : Fin (d - 1), if vhat N j ≠ v j then (1 : ℝ) else 0) ≤
      (4 / δ ^ 2) * sSup {r : ℝ | ∃ θ ∈ SimplexSet, r = histRisk W n θ est} := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨v, rfl⟩
    have hrisk : δ ^ 2 / 4 *
        (∑ N : ValidHist (Y := Y) n,
          P v N * ∑ j : Fin (d - 1), if vhat N j ≠ v j then (1 : ℝ) else 0) ≤
        histRisk W n (assouadParam d δ v) est := by
      rw [Finset.mul_sum, histRisk_def]
      refine Finset.sum_le_sum fun N _ ↦ ?_
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hthresh v N) ((hP v).nonneg N)
    have hbound := le_csSup (bddAbove_histRisk_simplex hW n est)
      ⟨assouadParam d δ v, assouadParam_mem_simplexSet hd hδ0.le hδ1 v, rfl⟩
    rw [← mul_le_mul_iff_right₀ (by positivity : 0 < δ ^ 2 / 4)]
    have hstep := hrisk.trans hbound
    have hmul_rhs : δ ^ 2 / 4 * ((4 / δ ^ 2) *
        sSup {r : ℝ | ∃ θ ∈ SimplexSet, r = histRisk W n θ est}) =
        sSup {r : ℝ | ∃ θ ∈ SimplexSet, r = histRisk W n θ est} := by field_simp [hδ0.ne']
    linarith
  have hmul := mul_le_mul_of_nonneg_left (hcube.trans hSup_le) (by positivity : 0 ≤ δ ^ 2 / 4)
  have heq_lhs : δ ^ 2 / 4 * (((d : ℝ) - 1) / 2 * (1 - δ * √((n : ℝ) * maxPairwiseChiSq W))) =
      ((d : ℝ) - 1) / 8 * δ ^ 2 * (1 - δ * √((n : ℝ) * maxPairwiseChiSq W)) := by ring
  have heq_rhs : δ ^ 2 / 4 *
      ((4 / δ ^ 2) * sSup {r : ℝ | ∃ θ ∈ SimplexSet, r = histRisk W n θ est}) =
      sSup {r : ℝ | ∃ θ ∈ SimplexSet, r = histRisk W n θ est} := by field_simp [hδ0.ne']
  rwa [heq_lhs, heq_rhs] at hmul

/-- **Assouad minimax lower bound**: whenever $n \chi_\ast(W) \ge 4(d - 1)^2$, every
shuffled-histogram estimator satisfies
$\sup_{\theta \in \Delta_d} \mathbb{E}_\theta\|\widehat\theta - \theta\|_2^2 \ge
\frac{d - 1}{64\,n\chi_\ast(W)}$. -/
theorem assouad_minimax_lower_bound [Fintype Y] [DecidableEq Y] {d n : ℕ} (hd : 2 ≤ d)
    {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    (hnchi : 4 * ((d : ℝ) - 1) ^ 2 ≤ (n : ℝ) * maxPairwiseChiSq W) :
    ((d : ℝ) - 1) / (64 * (n : ℝ) * maxPairwiseChiSq W) ≤
      sInf (Set.range fun est : ValidHist (Y := Y) n → Fin d → ℝ ↦
        sSup {r : ℝ | ∃ θ ∈ SimplexSet, r = histRisk W n θ est}) := by
  have hd2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hnchi_pos : 0 < (n : ℝ) * maxPairwiseChiSq W := by nlinarith
  let S : ℝ := √((n : ℝ) * maxPairwiseChiSq W)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hnchi_pos
  have hS_ge : 2 * ((d : ℝ) - 1) ≤ S :=
    (Real.sqrt_sq (by linarith)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  let δ : ℝ := (2 * S)⁻¹
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / (4 * ((d : ℝ) - 1)) := by
    dsimp [δ]; rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]; linarith
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨est, rfl⟩
  have hbound := assouad_risk_lower_bound hd hW hpos n hδ0 hδ1 est
  have heq : ((d : ℝ) - 1) / 8 * δ ^ 2 * (1 - δ * S) =
      ((d : ℝ) - 1) / (64 * (n : ℝ) * maxPairwiseChiSq W) := by
    have hprod : δ * S = 1 / 2 := by dsimp [δ]; field_simp [hS_pos.ne']
    rw [hprod]; dsimp [δ]
    calc ((d : ℝ) - 1) / 8 * (2 * S)⁻¹ ^ 2 * (1 - 1 / 2)
        = ((d : ℝ) - 1) / (64 * S ^ 2) := by field_simp [hS_pos.ne']; ring
      _ = ((d : ℝ) - 1) / (64 * (n : ℝ) * maxPairwiseChiSq W) := by
          rw [Real.sq_sqrt hnchi_pos.le]; ring
  exact heq ▸ hbound

/-- **Two-regime universal minimax lower bound**: whenever $0 < \chi_\ast(W)$, every
shuffled-histogram estimator satisfies
$\inf_{\widehat\theta} \sup_{\theta \in \Delta_d} \mathbb{E}_\theta\|\widehat\theta - \theta\|_2^2
\ge \min\left\{\frac{1}{256(d - 1)}, \frac{d - 1}{64\,n\chi_\ast(W)}\right\}$. -/
theorem assouad_two_regime_minimax_lower_bound [Fintype Y] [DecidableEq Y] {d n : ℕ}
    (hd : 2 ≤ d) (hn : 1 ≤ n) {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    (hchi : 0 < maxPairwiseChiSq W) :
    min (1 / (256 * ((d : ℝ) - 1)))
        (((d : ℝ) - 1) / (64 * (n : ℝ) * maxPairwiseChiSq W)) ≤
      sInf (Set.range fun est : ValidHist (Y := Y) n → Fin d → ℝ ↦
        sSup {r : ℝ | ∃ θ ∈ SimplexSet, r = histRisk W n θ est}) := by
  have hd2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnchi_pos : 0 < (n : ℝ) * maxPairwiseChiSq W := mul_pos hn_pos hchi
  let S : ℝ := √((n : ℝ) * maxPairwiseChiSq W)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hnchi_pos
  let δ : ℝ := min (1 / (4 * ((d : ℝ) - 1))) (1 / (2 * S))
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ 1 / (4 * ((d : ℝ) - 1)) := min_le_left _ _
  have hδ2 : δ ≤ 1 / (2 * S) := min_le_right _ _
  have hδS : δ * S ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hδ2 hS_pos.le).trans_eq (by field_simp [hS_pos.ne'])
  have hmin_le : min (1 / (256 * ((d : ℝ) - 1)))
      (((d : ℝ) - 1) / (64 * (n : ℝ) * maxPairwiseChiSq W)) ≤
      ((d : ℝ) - 1) / 16 * δ ^ 2 := by
    rcases le_total (1 / (4 * ((d : ℝ) - 1))) (1 / (2 * S)) with hle | hle
    · rw [show δ = 1 / (4 * ((d : ℝ) - 1)) from min_eq_left hle]
      have heq : ((d : ℝ) - 1) / 16 * (1 / (4 * ((d : ℝ) - 1))) ^ 2 =
          1 / (256 * ((d : ℝ) - 1)) := by field_simp [hd_pos.ne']; ring
      exact heq ▸ min_le_left _ _
    · rw [show δ = 1 / (2 * S) from min_eq_right hle]
      have heq : ((d : ℝ) - 1) / 16 * (1 / (2 * S)) ^ 2 =
          ((d : ℝ) - 1) / (64 * (n : ℝ) * maxPairwiseChiSq W) := by
        calc ((d : ℝ) - 1) / 16 * (1 / (2 * S)) ^ 2
            = ((d : ℝ) - 1) / (64 * S ^ 2) := by field_simp [hS_pos.ne']; ring
          _ = ((d : ℝ) - 1) / (64 * (n : ℝ) * maxPairwiseChiSq W) := by
              rw [Real.sq_sqrt hnchi_pos.le]; ring
      exact heq ▸ min_le_right _ _
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨est, rfl⟩
  have hbound := assouad_risk_lower_bound hd hW hpos n hδ0 hδ1 est
  have hhalf : ((d : ℝ) - 1) / 16 * δ ^ 2 ≤ ((d : ℝ) - 1) / 8 * δ ^ 2 * (1 - δ * S) := by
    have h1 : (1 : ℝ) / 2 ≤ 1 - δ * S := by linarith
    have h2 : ((d : ℝ) - 1) / 8 * δ ^ 2 * (1 / 2) ≤ ((d : ℝ) - 1) / 8 * δ ^ 2 * (1 - δ * S) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  exact hmin_le.trans (hhalf.trans hbound)

/-- Regime-recovery equality for the two-regime Assouad minimax lower bound: once
$n \chi \ge 4(d - 1)^2$, the minimum equals $\frac{d - 1}{64\,n\chi}$. -/
theorem assouad_two_regime_min_eq {d n : ℕ} (hd : 2 ≤ d) {χ : ℝ}
    (hnchi : 4 * ((d : ℝ) - 1) ^ 2 ≤ (n : ℝ) * χ) :
    min (1 / (256 * ((d : ℝ) - 1))) (((d : ℝ) - 1) / (64 * (n : ℝ) * χ)) =
      ((d : ℝ) - 1) / (64 * (n : ℝ) * χ) := by
  have hd2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hden_pos : 0 < 64 * (n : ℝ) * χ := by nlinarith
  refine min_eq_right ?_
  rw [div_le_div_iff₀ hden_pos (by positivity)]
  nlinarith

/-- Specialization of the Assouad minimax lower bound to $\varepsilon_0$-LDP channels using the
universal chi-square upper bound $\chi_\ast(W) \le (e^{\varepsilon_0} - 1)^2 / e^{\varepsilon_0}$.
-/
theorem assouad_minimax_lower_bound_of_isLDP [Fintype Y] [DecidableEq Y] {d n : ℕ} (hd : 2 ≤ d)
    {W : Fin d → Y → ℝ} {ε₀ : ℝ} (hW : IsLDP W ε₀) (hpos : HasFullSupport W)
    (hnchi : 4 * ((d : ℝ) - 1) ^ 2 ≤ (n : ℝ) * maxPairwiseChiSq W) :
    ((d : ℝ) - 1) / (64 * (n : ℝ) * ((Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀)) ≤
      sInf (Set.range fun est : ValidHist (Y := Y) n → Fin d → ℝ ↦
        sSup {r : ℝ | ∃ θ ∈ SimplexSet, r = histRisk W n θ est}) := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hchi_le := maxPairwiseChiSq_le_of_isLDP hW hpos
  have hd2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hnchi_pos : 0 < (n : ℝ) * maxPairwiseChiSq W := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra! hn0
    rw [le_antisymm hn0 (Nat.cast_nonneg n), zero_mul] at hnchi_pos; exact lt_irrefl 0 hnchi_pos
  have hchi_pos : 0 < maxPairwiseChiSq W := pos_of_mul_pos_right hnchi_pos hn_pos.le
  have hden : 64 * (n : ℝ) * maxPairwiseChiSq W ≤
      64 * (n : ℝ) * ((Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀) := by gcongr
  exact (div_le_div_of_nonneg_left hd_pos.le (by positivity) hden).trans
    (assouad_minimax_lower_bound hd hW.isDiscreteMarkovKernel hpos hnchi)

end AssouadBounds

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

private noncomputable def binaryRR : Fin 2 → Fin 2 → ℝ :=
  fun x y ↦ if x = y then 2 / 3 else 1 / 3

private lemma isDiscreteMarkovKernel_binaryRR : IsDiscreteMarkovKernel binaryRR := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x y ↦ by fin_cases x <;> fin_cases y <;> norm_num [binaryRR], fun x ↦ ?_⟩
  fin_cases x <;> norm_num [Fin.sum_univ_two, binaryRR]

private lemma hasFullSupport_binaryRR : HasFullSupport binaryRR := fun x y ↦ by
  fin_cases x <;> fin_cases y <;> norm_num [binaryRR]

private lemma isChannelInjectiveOnTangent_binaryRR : IsChannelInjectiveOnTangent binaryRR := by
  intro u hu hzero
  have h0 := hzero 0
  have h1 := hzero 1
  simp only [Fin.sum_univ_two, binaryRR, ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff,
    Nat.reduceEqDiff] at h0 h1
  ext x; fin_cases x <;> dsimp <;> linarith

private lemma maxPairwiseChiSq_binaryRR : maxPairwiseChiSq binaryRR = 1 / 2 := by
  have hp01 : pairwiseChiSq binaryRR 0 1 = 1 / 2 := by
    simp [pairwiseChiSq_def, Fin.sum_univ_two, binaryRR]; norm_num
  refine le_antisymm (maxPairwiseChiSq_le_iff.mpr fun a b hab ↦ ?_) ?_
  · fin_cases a <;> fin_cases b <;>
      simp_all [pairwiseChiSq_def, Fin.sum_univ_two, binaryRR]; norm_num
  · exact hp01 ▸ pairwiseChiSq_le_maxPairwiseChiSq binaryRR (by decide)

/-- Non-vacuity witness on `Fin 2`: all hypotheses of `nearVertex_cramer_rao` and
`assouad_minimax_lower_bound` are jointly inhabited by the binary randomized response channel
`binaryRR`. -/
theorem exists_estimation_bounds_witness :
    ∃ (est : ValidHist (Y := Fin 2) 1 → Fin 2 → ℝ) (W : Fin 2 → Fin 2 → ℝ),
      IsDiscreteMarkovKernel W ∧ HasFullSupport W ∧ IsChannelInjectiveOnTangent W ∧
        LocallyUnbiasedAt W 1 (nearVertexParam 2 (1 / 4)) est ∧
        (∀ u ∈ tangentSubspace 2, u ≠ 0 →
          0 < u ⬝ᵥ (channelFisherMatrix W (nearVertexParam 2 (1 / 4)) 1 *ᵥ u)) ∧
        4 * ((2 : ℝ) - 1) ^ 2 ≤ (8 : ℝ) * maxPairwiseChiSq W := by
  obtain ⟨est, hest⟩ := exists_locallyUnbiasedOnInterior_of_isChannelInjectiveOnTangent
    (n := 1) (le_refl 1) isDiscreteMarkovKernel_binaryRR isChannelInjectiveOnTangent_binaryRR
  have hθ := nearVertexParam_mem_simplexSet (d := 2) (by omega) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num)
  have hpos_θ : ∀ x : Fin 2, 0 < nearVertexParam 2 (1 / 4) x :=
    nearVertexParam_pos (by norm_num) (by norm_num)
  have hpd := (posDefOnTangent_iff_isChannelInjectiveOnTangent (n := 1) (le_refl 1)
    (marginalOutputDist_pos hasFullSupport_binaryRR hθ)).mpr isChannelInjectiveOnTangent_binaryRR
  refine ⟨est, binaryRR, isDiscreteMarkovKernel_binaryRR, hasFullSupport_binaryRR,
    isChannelInjectiveOnTangent_binaryRR, hest _ hθ hpos_θ, hpd, ?_⟩
  rw [maxPairwiseChiSq_binaryRR]; norm_num

end NonVacuity

end Papers.arxiv_2603_18080
