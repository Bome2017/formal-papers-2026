module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Catanzaro, Remco van der Hofstad,
   Diego Garlaschelli, "Clustering without geometry in sparse networks with independent edges",
   arXiv:2603.13159, https://arxiv.org/abs/2603.13159v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient
public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Pareto

/-! # Multi-Scale Model (MSM) and Clustering Observables

Formalizes the inhomogeneous random graph model with conditionally independent edges and
infinite-mean Pareto vertex weights from Catanzaro–van der Hofstad–Garlaschelli
(`arXiv:2603.13159`), together with local and annealed clustering observables and the limiting
integral `barC(a)`.

## Main declarations

* `msmScale`, `msmEdgeProb`, `msmConditionalGraphMeasure`: scaling parameter `δ_n = n^{-1/α}`,
  Norros–Reittu connection probabilities `p_{uv} = 1 - exp(-δ_n w_u w_v)`, and conditional
  independent-edge law on `SimpleGraph (Fin n)`.
* `degreeCount`, `empiricalClusteringFn`, `localClusteringCoeffActive`, `isolatedFraction`,
  `degreeOneFraction`, `degenerateFraction`: finite-graph degree and clustering observables.
* `successProb`, `annealedDegreeCount`, `triangleTripleProb`, `annealedClusteringNum`,
  `annealedClusteringFn`: conditional neighbor probability `q_w`, expected degree counts
  `𝔼[N_k]`, and the annealed clustering function `barC_n(k)`.
* `tauConst`, `annealedClusteringLimit`: scaling constant `τ_α = Γ(1 - α)^{-1/α}` and the
  limiting annealed clustering integral `barC(a)`.

## Source correspondence

* Main text equations (1)–(6), (8) and Supplementary Information Section I (`app:firstMoments`),
  equations (S1)–(S13), in `draft_short.tex`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory Real Set Filter SimpleGraph ProbabilityTheory

namespace Papers.arxiv_2603_13159

/-! ### Scaling Parameter and Connection Probabilities -/

/-- Network weight-rescaling factor `δ_n = n ^ (-1 / α)`. -/
noncomputable def msmScale (n : ℕ) (α : ℝ) : ℝ :=
  (n : ℝ) ^ (-(1 / α))

theorem msmScale_def (n : ℕ) (α : ℝ) :
    msmScale n α = (n : ℝ) ^ (-(1 / α)) := rfl

lemma msmScale_pos {n : ℕ} (hn : 0 < n) (α : ℝ) :
    0 < msmScale n α :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

lemma msmScale_nonneg (n : ℕ) (α : ℝ) :
    0 ≤ msmScale n α :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- Conditional connection probability `p_{uv} = 1 - exp(-δ_n u v)` for weights `u, v`. -/
noncomputable def msmEdgeProb (n : ℕ) (α u v : ℝ) : ℝ :=
  1 - Real.exp (-(msmScale n α * u * v))

theorem msmEdgeProb_def (n : ℕ) (α u v : ℝ) :
    msmEdgeProb n α u v = 1 - Real.exp (-(msmScale n α * u * v)) := rfl

lemma msmEdgeProb_symm (n : ℕ) (α u v : ℝ) :
    msmEdgeProb n α u v = msmEdgeProb n α v u := by
  simp only [msmEdgeProb, mul_right_comm]

lemma msmEdgeProb_nonneg {n : ℕ} {α u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ msmEdgeProb n α u v := by
  rw [msmEdgeProb]
  have h : 0 ≤ msmScale n α * u * v :=
    mul_nonneg (mul_nonneg (msmScale_nonneg n α) hu) hv
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)]

lemma msmEdgeProb_lt_one (n : ℕ) (α u v : ℝ) :
    msmEdgeProb n α u v < 1 := by
  rw [msmEdgeProb]
  linarith [Real.exp_pos (-(msmScale n α * u * v))]

lemma msmEdgeProb_le_one (n : ℕ) (α u v : ℝ) :
    msmEdgeProb n α u v ≤ 1 :=
  (msmEdgeProb_lt_one n α u v).le

/-- Clamped `unitInterval` connection probability for weights `u, v`. -/
noncomputable def msmEdgeUnitInterval (n : ℕ) (α u v : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (msmEdgeProb n α u v)

@[simp]
theorem msmEdgeUnitInterval_coe {n : ℕ} {α u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (msmEdgeUnitInterval n α u v : ℝ) = msmEdgeProb n α u v := by
  simp only [msmEdgeUnitInterval, Set.coe_projIcc]
  rw [min_eq_right (msmEdgeProb_le_one n α u v), max_eq_right (msmEdgeProb_nonneg hu hv)]

lemma msmEdgeUnitInterval_symm (n : ℕ) (α u v : ℝ) :
    msmEdgeUnitInterval n α u v = msmEdgeUnitInterval n α v u := by
  ext
  simp [msmEdgeUnitInterval, msmEdgeProb_symm]

/-- Edge probability assigned to a non-diagonal unordered pair
`e : {e : Sym2 (Fin n) // ¬ e.IsDiag}` given vertex weights `w : Fin n → ℝ`. -/
noncomputable def pairEdgeProb (n : ℕ) (α : ℝ) (w : Fin n → ℝ)
    (e : {e : Sym2 (Fin n) // ¬ e.IsDiag}) : unitInterval :=
  Sym2.lift ⟨fun u v ↦ msmEdgeUnitInterval n α (w u) (w v),
    fun u v ↦ msmEdgeUnitInterval_symm n α (w u) (w v)⟩ e.1

@[simp]
theorem pairEdgeProb_mk {n : ℕ} {α : ℝ} {w : Fin n → ℝ} (hw : ∀ x, 0 ≤ w x)
    {u v : Fin n} (huv : u ≠ v) :
    (pairEdgeProb n α w ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ : ℝ) =
      msmEdgeProb n α (w u) (w v) := by
  simp [pairEdgeProb, msmEdgeUnitInterval_coe (hw u) (hw v)]

/-! ### Conditional Inhomogeneous Random Graph Measure -/

/-- Conditional distribution on `SimpleGraph (Fin n)` given vertex weights `w : Fin n → ℝ`,
where distinct vertex pairs `{u, v}` are connected independently with probability
`1 - exp(-δ_n w_u w_v)`. -/
noncomputable def msmConditionalGraphMeasure (n : ℕ) (α : ℝ) (w : Fin n → ℝ) :
    Measure (SimpleGraph (Fin n)) :=
  (bernoulliProdMeasure (pairEdgeProb n α w)).map (edgeBoolMeasurableEquiv (Fin n))

theorem msmConditionalGraphMeasure_def (n : ℕ) (α : ℝ) (w : Fin n → ℝ) :
    msmConditionalGraphMeasure n α w =
      (bernoulliProdMeasure (pairEdgeProb n α w)).map (edgeBoolEquiv (Fin n)) := rfl

instance instIsProbabilityMeasureMsmConditionalGraphMeasure (n : ℕ) (α : ℝ) (w : Fin n → ℝ) :
    IsProbabilityMeasure (msmConditionalGraphMeasure n α w) :=
  ⟨by rw [msmConditionalGraphMeasure,
    Measure.map_apply (edgeBoolMeasurableEquiv (Fin n)).measurable .univ,
    Set.preimage_univ, measure_univ]⟩

private lemma measurableSet_simpleGraph_fin (n : ℕ) (A : Set (SimpleGraph (Fin n))) :
    MeasurableSet A := by
  have htop : (SimpleGraph.instMeasurableSpace : MeasurableSpace (SimpleGraph (Fin n))) = ⊤ :=
    SimpleGraph.measurableSpace_simpleGraph_eq_top (Fin n)
  rw [MeasurableSet, htop]
  trivial

/-- Marginal edge probability `ℙ(G.Adj u v | W = w) = 1 - exp(-δ_n w_u w_v)` for `u ≠ v`. -/
theorem msmConditionalGraphMeasure_real_adj {n : ℕ} {α : ℝ} {w : Fin n → ℝ}
    (hw : ∀ x, 0 ≤ w x) {u v : Fin n} (huv : u ≠ v) :
    (msmConditionalGraphMeasure n α w).real {G : SimpleGraph (Fin n) | G.Adj u v} =
      msmEdgeProb n α (w u) (w v) := by
  let e : {e : Sym2 (Fin n) // ¬ e.IsDiag} := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩
  have hpre : (edgeBoolEquiv (Fin n)) ⁻¹' {G : SimpleGraph (Fin n) | G.Adj u v} =
      {ω | ω e = true} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, edgeBoolEquiv_adj]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨huv, h⟩⟩
  rw [msmConditionalGraphMeasure, measureReal_def,
    Measure.map_apply (edgeBoolMeasurableEquiv (Fin n)).measurable
      (measurableSet_simpleGraph_fin n _),
    ← measureReal_def]
  change (bernoulliProdMeasure (pairEdgeProb n α w)).real
    ((edgeBoolEquiv (Fin n)) ⁻¹' {G : SimpleGraph (Fin n) | G.Adj u v}) = _
  rw [hpre, bernoulliProdMeasure_real_eval_true, pairEdgeProb_mk hw huv]

/-- Marginal non-edge probability `ℙ(¬ G.Adj u v | W = w) = exp(-δ_n w_u w_v)` for `u ≠ v`. -/
theorem msmConditionalGraphMeasure_real_not_adj {n : ℕ} {α : ℝ} {w : Fin n → ℝ}
    (hw : ∀ x, 0 ≤ w x) {u v : Fin n} (huv : u ≠ v) :
    (msmConditionalGraphMeasure n α w).real {G : SimpleGraph (Fin n) | ¬ G.Adj u v} =
      Real.exp (-(msmScale n α * w u * w v)) := by
  have hcompl : {G : SimpleGraph (Fin n) | ¬ G.Adj u v} =
      ({G : SimpleGraph (Fin n) | G.Adj u v})ᶜ := rfl
  rw [hcompl, measureReal_def,
    measure_compl (measurableSet_simpleGraph_fin n _) (measure_ne_top _ _),
    measure_univ, ENNReal.toReal_sub_of_le prob_le_one (by simp),
    ENNReal.toReal_one, ← measureReal_def,
    msmConditionalGraphMeasure_real_adj hw huv, msmEdgeProb]
  ring

/-! ### Finite-Graph Observables and Clustering Functions -/

/-- Number of vertices of degree `k` in `G` (`N_k`). -/
def degreeCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ G.degree v = k).card

theorem degreeCount_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    degreeCount G k = (Finset.univ.filter fun v : Fin n ↦ G.degree v = k).card := rfl

/-- Sum of vertex clustering coefficients over vertices of degree `k`. -/
noncomputable def clusteringSumAtDegree {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  ∑ v : Fin n, if G.degree v = k then G.vertexClusteringCoeff v else 0

/-- Empirical clustering function `C(k) = (1 / N_k) ∑_{v : D_v = k} C_v` (with `0 / 0 = 0`). -/
noncomputable def empiricalClusteringFn {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  clusteringSumAtDegree G k / (degreeCount G k : ℝ)

theorem empiricalClusteringFn_def {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) :
    empiricalClusteringFn G k = clusteringSumAtDegree G k / (degreeCount G k : ℝ) := rfl

/-- Average local clustering coefficient excluding vertices of degree `< 2`
(where `C_v` is left undefined in the alternative convention of equation (8)). -/
noncomputable def localClusteringCoeffActive {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ℝ :=
  (∑ v : Fin n, if 1 < G.degree v then G.vertexClusteringCoeff v else 0) /
    ((Finset.univ.filter fun v : Fin n ↦ 1 < G.degree v).card : ℝ)

theorem localClusteringCoeffActive_def {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    localClusteringCoeffActive G =
      (∑ v : Fin n, if 1 < G.degree v then G.vertexClusteringCoeff v else 0) /
        ((Finset.univ.filter fun v : Fin n ↦ 1 < G.degree v).card : ℝ) := rfl

/-- Fraction `r_0` of isolated vertices (degree `0`) in `G`. -/
noncomputable def isolatedFraction {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  (degreeCount G 0 : ℝ) / (n : ℝ)

theorem isolatedFraction_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    isolatedFraction G = (degreeCount G 0 : ℝ) / (n : ℝ) := rfl

/-- Fraction `r_1` of degree-`1` vertices in `G`. -/
noncomputable def degreeOneFraction {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  (degreeCount G 1 : ℝ) / (n : ℝ)

theorem degreeOneFraction_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    degreeOneFraction G = (degreeCount G 1 : ℝ) / (n : ℝ) := rfl

/-- Fraction `r_{0/1} = r_0 + r_1` of vertices with degree `0` or `1` in `G`. -/
noncomputable def degenerateFraction {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  isolatedFraction G + degreeOneFraction G

theorem degenerateFraction_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    degenerateFraction G = isolatedFraction G + degreeOneFraction G := rfl

/-- When `C_{k < 2} ≡ 0`, the average local clustering coefficient is bounded above by
`1 - r_{0/1}` on every graph `G`. -/
theorem localClusteringCoeff_le_one_sub_degenerateFraction {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    G.localClusteringCoeff ≤ 1 - degenerateFraction G := by
  by_cases hn : n = 0
  · subst hn
    simp only [degenerateFraction, isolatedFraction, degreeOneFraction,
      Nat.cast_zero, div_zero, add_zero, sub_zero]
    exact G.localClusteringCoeff_le_one
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsum : (∑ v : Fin n, G.vertexClusteringCoeff v) ≤
        ((Finset.univ.filter fun v : Fin n ↦ 1 < G.degree v).card : ℝ) := by
      have h1 : (∑ v : Fin n, G.vertexClusteringCoeff v) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ 1 < G.degree v), G.vertexClusteringCoeff v := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs with hv
        · rfl
        · exact G.vertexClusteringCoeff_eq_zero_of_degree_le_one (Nat.not_lt.mp hv)
      rw [h1]
      calc ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ 1 < G.degree v), G.vertexClusteringCoeff v
          ≤ ∑ _v ∈ Finset.univ.filter (fun v : Fin n ↦ 1 < G.degree v), (1 : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ G.vertexClusteringCoeff_le_one v
        _ = ((Finset.univ.filter fun v : Fin n ↦ 1 < G.degree v).card : ℝ) := by simp
    have hpart : (Finset.univ.filter fun v : Fin n ↦ 1 < G.degree v).card +
        degreeCount G 0 + degreeCount G 1 = n := by
      have hdisj01 : Disjoint (Finset.univ.filter fun v : Fin n ↦ G.degree v = 0)
          (Finset.univ.filter fun v : Fin n ↦ G.degree v = 1) := by
        rw [Finset.disjoint_filter]
        intro v _ h0 h1
        omega
      have hunion01 : (Finset.univ.filter fun v : Fin n ↦ G.degree v = 0) ∪
          (Finset.univ.filter fun v : Fin n ↦ G.degree v = 1) =
          Finset.univ.filter (fun v : Fin n ↦ ¬ 1 < G.degree v) := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun v ↦ 1 < G.degree v)
      rw [Finset.card_univ, Fintype.card_fin] at htot
      rw [degreeCount_def, degreeCount_def]
      convert htot using 1
      rw [add_assoc, ← Finset.card_union_of_disjoint hdisj01, hunion01]
    rw [localClusteringCoeff_def, Fintype.card_fin, degenerateFraction, isolatedFraction,
      degreeOneFraction]
    have hpartR : (((Finset.univ.filter fun v : Fin n ↦ 1 < G.degree v).card : ℝ) +
        (degreeCount G 0 : ℝ) + (degreeCount G 1 : ℝ)) = (n : ℝ) := by
      exact_mod_cast hpart
    rw [div_le_iff₀ hn_pos]
    nlinarith [div_mul_cancel₀ (degreeCount G 0 : ℝ) hn_pos.ne',
      div_mul_cancel₀ (degreeCount G 1 : ℝ) hn_pos.ne']

/-! ### Annealed Quantities and Limiting Clustering Function -/

/-- Integrability of the Pareto density `paretoPDFReal 1 α` on `(1, ∞)`. -/
lemma integrableOn_paretoPDFReal_Ioi {α : ℝ} (hα : 0 < α) :
    IntegrableOn (paretoPDFReal 1 α) (Ioi (1 : ℝ)) := by
  have heq : EqOn (paretoPDFReal 1 α) (fun s ↦ α * s ^ (-(α + 1))) (Ioi (1 : ℝ)) := by
    intro s hs
    rw [paretoPDFReal, ite_eq_left hs.le, one_rpow, mul_one]
  exact IntegrableOn.congr_fun
    ((integrableOn_Ioi_rpow_of_lt (a := -(α + 1)) (by linarith) zero_lt_one).const_mul α)
    heq.symm measurableSet_Ioi

/-- Integral of `paretoPDFReal 1 α` over `(1, ∞)` equals `1`. -/
lemma integral_paretoPDFReal_Ioi {α : ℝ} (hα : 0 < α) :
    ∫ s in Ioi (1 : ℝ), paretoPDFReal 1 α s = 1 := by
  have h1 : ∫ s in Ioi (1 : ℝ), paretoPDFReal 1 α s =
      ∫ s in Ioi (1 : ℝ), α * s ^ (-(α + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [paretoPDFReal, ite_eq_left hs.le, one_rpow, mul_one]
  rw [h1, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
  have hne : -α ≠ 0 := neg_ne_zero.mpr hα.ne'
  simp only [one_rpow]
  field_simp [hne]
  ring

/-- Conditional neighbor connection probability
`q_w = ∫_1^∞ (1 - exp(-w s n^{-1/α})) α s^{-(α+1)} ds` given vertex weight `w`. -/
noncomputable def successProb (n : ℕ) (α w : ℝ) : ℝ :=
  ∫ s in Ioi (1 : ℝ), (1 - Real.exp (-(w * s * msmScale n α))) * paretoPDFReal 1 α s

theorem successProb_def (n : ℕ) (α w : ℝ) :
    successProb n α w =
      ∫ s in Ioi (1 : ℝ), (1 - Real.exp (-(w * s * msmScale n α))) * paretoPDFReal 1 α s := rfl

/-- Integrability of `(1 - exp(-w s δ_n)) paretoPDFReal 1 α s` on `(1, ∞)` for `w ≥ 0`. -/
lemma integrableOn_successProb_integrand {n : ℕ} {α w : ℝ} (hα : 0 < α) (hw : 0 ≤ w) :
    IntegrableOn (fun s ↦ (1 - Real.exp (-(w * s * msmScale n α))) * paretoPDFReal 1 α s)
      (Ioi (1 : ℝ)) := by
  refine (integrableOn_paretoPDFReal_Ioi hα).bdd_mul (c := 1) (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦ ?_)
  have hs0 : 0 ≤ s := zero_le_one.trans hs.le
  have h : 0 ≤ w * s * msmScale n α :=
    mul_nonneg (mul_nonneg hw hs0) (msmScale_nonneg n α)
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · linarith [Real.exp_pos (-(w * s * msmScale n α))]
  · linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)]

lemma successProb_nonneg {n : ℕ} {α w : ℝ} (hα : 0 < α) (hw : 0 ≤ w) :
    0 ≤ successProb n α w := by
  rw [successProb]
  refine setIntegral_nonneg measurableSet_Ioi fun s hs ↦ ?_
  have hs0 : 0 ≤ s := zero_le_one.trans hs.le
  refine mul_nonneg ?_ (paretoPDFReal_nonneg zero_le_one hα.le s)
  have h : 0 ≤ w * s * msmScale n α :=
    mul_nonneg (mul_nonneg hw hs0) (msmScale_nonneg n α)
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)]

lemma successProb_lt_one {n : ℕ} {α w : ℝ} (hα : 0 < α) (hw : 0 ≤ w) :
    successProb n α w < 1 := by
  have hrem_int : IntegrableOn
      (fun s ↦ Real.exp (-(w * s * msmScale n α)) * paretoPDFReal 1 α s) (Ioi (1 : ℝ)) := by
    have heq : EqOn
        (fun s ↦ Real.exp (-(w * s * msmScale n α)) * paretoPDFReal 1 α s)
        (fun s ↦ paretoPDFReal 1 α s -
          (1 - Real.exp (-(w * s * msmScale n α))) * paretoPDFReal 1 α s)
        (Ioi (1 : ℝ)) := fun s _ ↦ by ring
    exact ((integrableOn_paretoPDFReal_Ioi hα).sub
      (integrableOn_successProb_integrand hα hw)).congr_fun heq.symm measurableSet_Ioi
  have hpos : 0 < ∫ s in Ioi (1 : ℝ),
      Real.exp (-(w * s * msmScale n α)) * paretoPDFReal 1 α s := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioi (1 : ℝ) ⊆ Function.support
          (fun s ↦ Real.exp (-(w * s * msmScale n α)) * paretoPDFReal 1 α s) := by
        intro s hs
        rw [Function.mem_support]
        exact mul_ne_zero (Real.exp_pos _).ne'
          (paretoPDFReal_pos zero_lt_one hα hs.out.le).ne'
      calc (0 : ℝ≥0∞) < volume (Ioi (1 : ℝ)) := by simp
        _ ≤ volume (Function.support _ ∩ Ioi (1 : ℝ)) :=
          measure_mono (Set.subset_inter hsub Subset.rfl)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s _ ↦ ?_)
      exact mul_nonneg (Real.exp_pos _).le (paretoPDFReal_nonneg zero_le_one hα.le s)
    · exact hrem_int
  have hsplit : successProb n α w +
      (∫ s in Ioi (1 : ℝ), Real.exp (-(w * s * msmScale n α)) * paretoPDFReal 1 α s) =
      ∫ s in Ioi (1 : ℝ), paretoPDFReal 1 α s := by
    rw [successProb, ← integral_add (integrableOn_successProb_integrand hα hw) hrem_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  linarith [integral_paretoPDFReal_Ioi hα]

lemma successProb_le_one {n : ℕ} {α w : ℝ} (hα : 0 < α) (hw : 0 ≤ w) :
    successProb n α w ≤ 1 :=
  (successProb_lt_one hα hw).le

/-- Expected number of vertices of degree `k` in the annealed MSM (`𝔼[N_k]`, eq. (S8)):
`n ∫_1^∞ C(n - 1, k) q_w^k (1 - q_w)^{n - 1 - k} ρ_α(w) dw`. -/
noncomputable def annealedDegreeCount (n : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  (n : ℝ) * ∫ w in Ioi (1 : ℝ),
    ((Nat.choose (n - 1) k : ℝ) * successProb n α w ^ k *
      (1 - successProb n α w) ^ (n - 1 - k)) * paretoPDFReal 1 α w

theorem annealedDegreeCount_def (n : ℕ) (α : ℝ) (k : ℕ) :
    annealedDegreeCount n α k = (n : ℝ) * ∫ w in Ioi (1 : ℝ),
      ((Nat.choose (n - 1) k : ℝ) * successProb n α w ^ k *
        (1 - successProb n α w) ^ (n - 1 - k)) * paretoPDFReal 1 α w := rfl

/-- Conditional probability `ℙ(I_{1,2} I_{1,3} I_{2,3} = 1 | W_1 = w)` that two given
other vertices form a closed triangle with vertex `1` of weight `w`. -/
noncomputable def triangleTripleProb (n : ℕ) (α w : ℝ) : ℝ :=
  ∫ x in Ioi (1 : ℝ), ∫ y in Ioi (1 : ℝ),
    (1 - Real.exp (-(x * w * msmScale n α))) *
      (1 - Real.exp (-(y * w * msmScale n α))) *
      (1 - Real.exp (-(x * y * msmScale n α))) *
      paretoPDFReal 1 α x * paretoPDFReal 1 α y

theorem triangleTripleProb_def (n : ℕ) (α w : ℝ) :
    triangleTripleProb n α w = ∫ x in Ioi (1 : ℝ), ∫ y in Ioi (1 : ℝ),
      (1 - Real.exp (-(x * w * msmScale n α))) *
        (1 - Real.exp (-(y * w * msmScale n α))) *
        (1 - Real.exp (-(x * y * msmScale n α))) *
        paretoPDFReal 1 α x * paretoPDFReal 1 α y := rfl

/-- Annealed numerator `𝔼[∑_{v : D_v = k} Δ_v / C(k, 2)]` (eq. (S10) divided by `C(k, 2)`):
`n (C(n - 1, 2) / C(k, 2)) ∫_1^∞ C(n - 3, k - 2) q_w^{k - 2} (1 - q_w)^{n - 1 - k}
  ℙ(I_{1,2} I_{1,3} I_{2,3} = 1 | W_1 = w) ρ_α(w) dw`. -/
noncomputable def annealedClusteringNum (n : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  (n : ℝ) * ((Nat.choose (n - 1) 2 : ℝ) / (Nat.choose k 2 : ℝ)) *
    ∫ w in Ioi (1 : ℝ),
      ((Nat.choose (n - 3) (k - 2) : ℝ) * successProb n α w ^ (k - 2) *
        (1 - successProb n α w) ^ (n - 1 - k)) *
      triangleTripleProb n α w * paretoPDFReal 1 α w

theorem annealedClusteringNum_def (n : ℕ) (α : ℝ) (k : ℕ) :
    annealedClusteringNum n α k =
      (n : ℝ) * ((Nat.choose (n - 1) 2 : ℝ) / (Nat.choose k 2 : ℝ)) *
        ∫ w in Ioi (1 : ℝ),
          ((Nat.choose (n - 3) (k - 2) : ℝ) * successProb n α w ^ (k - 2) *
            (1 - successProb n α w) ^ (n - 1 - k)) *
          triangleTripleProb n α w * paretoPDFReal 1 α w := rfl

/-- Annealed clustering function `barC_n(k) = annealedClusteringNum / annealedDegreeCount`
(eq. (5) / eq. `eq:CC_annealed_app`). -/
noncomputable def annealedClusteringFn (n : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  annealedClusteringNum n α k / annealedDegreeCount n α k

theorem annealedClusteringFn_def (n : ℕ) (α : ℝ) (k : ℕ) :
    annealedClusteringFn n α k = annealedClusteringNum n α k / annealedDegreeCount n α k := rfl

/-- Scaling constant `τ_α = Γ(1 - α) ^ (-1 / α)`. -/
noncomputable def tauConst (α : ℝ) : ℝ :=
  (Real.Gamma (1 - α)) ^ (-(1 / α))

theorem tauConst_def (α : ℝ) :
    tauConst α = (Real.Gamma (1 - α)) ^ (-(1 / α)) := rfl

lemma tauConst_pos {α : ℝ} (hα1 : α < 1) :
    0 < tauConst α :=
  Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by linarith)) _

lemma tauConst_rpow_alpha {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    tauConst α ^ α = (Real.Gamma (1 - α))⁻¹ := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  rw [tauConst, ← Real.rpow_mul hG.le]
  have hmul : -(1 / α) * α = -1 := by field_simp [hα0.ne']
  rw [hmul, Real.rpow_neg_one]

/-- Limiting annealed clustering function `barC(a)` as `n → ∞` for reduced degree `a = k / √n`
(eq. (6) / eq. `eq:analytical_clustering_app`):
`(α^2 / a^2) ∫_0^∞ ∫_0^∞ (1 - exp(-x a^{1/α} τ_α))(1 - exp(-y a^{1/α} τ_α))(1 - exp(-x y))
  (x y)^{-(α + 1)} dx dy`. -/
noncomputable def annealedClusteringLimit (α a : ℝ) : ℝ :=
  (α ^ 2 / a ^ 2) *
    ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
      (1 - Real.exp (-(x * a ^ (1 / α) * tauConst α))) *
        (1 - Real.exp (-(y * a ^ (1 / α) * tauConst α))) *
        (1 - Real.exp (-(x * y))) *
        (x * y) ^ (-(α + 1))

theorem annealedClusteringLimit_def (α a : ℝ) :
    annealedClusteringLimit α a =
      (α ^ 2 / a ^ 2) *
        ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
          (1 - Real.exp (-(x * a ^ (1 / α) * tauConst α))) *
            (1 - Real.exp (-(y * a ^ (1 / α) * tauConst α))) *
            (1 - Real.exp (-(x * y))) *
            (x * y) ^ (-(α + 1)) := rfl

end Papers.arxiv_2603_13159
