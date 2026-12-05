module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishakh Bhattacharya, Arijit Chakrabarty,
   Rajat Subhra Hazra, "The Generalized Friendship Paradox for Eigenvectors", arXiv:2607.19549,
   https://arxiv.org/abs/2607.19549. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_19549/README.md.
-/

public import Papers.arxiv_2607_19549.Basic

import PaperLib.Probability.Concentration.MatrixBernstein.Classic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.StrongLaw
import Papers.arxiv_2607_19549.SpectralTools
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Edge-Indicator Concentration, Lemma 3.1 (Model A), and Uniform SLLN

This module formalizes the scalar degree concentration, deterministic uniform Riemann-sum
approximation, Model A maximum degree deviation (Lemma 3.1), and uniform strong law of large
numbers of *The Generalized Friendship Paradox for Eigenvectors* (`arXiv:2607.19549v1`,
Section 3) on canonical `SimpleGraph`, `TauCeti.DenseGraphLimits.Graphon`, and `Measure.compProd`
carriers:

1. **Edge indicators and scalar Bernstein concentration**:
   `pairOfNe`, `edgeIndicator`, `degree_eq_sum_edgeIndicator`, and `degree_sub_expected_tail`
   (deduced from `Matrix.matrix_bernstein_norm` on $1 \times 1$ matrices).
2. **Uniform Riemann-sum convergence and Lemma 3.1, Model A**:
   `riemannSum_sub_integral_le`, `sup_riemannSum_sub_degreeFun_tendsto`, and `degMaxDev_modelA`
   establishing $\max_{1 \le i \le n} |d_i / n - K(i/n)| \to 0$ in probability.
3. **Uniform SLLN and shared `Measure.compProd` tail helpers**:
   `uniform_slln_graphon_degreeFun` proving
   $\sup_{x \in [0, 1]} |n^{-1} \sum_{j=1}^n W(x, X_{(j)}) - K(x)| \to 0$ in probability, together
   with `tendsto_nat_mul_exp_neg_sparse`, `compProd_real_le_of_forall_kernel_real_le`, and
   `measurableSet_prod_simpleGraph`.

## Source correspondence

- `EFP_Arxiv1.tex` (`arXiv:2607.19549v1`), Section 3:
  - Lemma 3.1, Model A and uniform Riemann-sum approximation:
    `sup_riemannSum_sub_degreeFun_tendsto`, `degMaxDev_modelA`, `uniform_slln_graphon_degreeFun`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator NNReal Topology
  unitInterval

namespace Papers.arxiv_2607_19549

open TauCeti.DenseGraphLimits

/-! ### 1. Edge Indicators, Vertex Degrees, and Scalar Bernstein Concentration -/

section EdgeIndicatorsAndDegrees

/-- Canonical non-diagonal unordered pair `s(u, v)` from `u ≠ v` in `Fin n`. -/
@[expose] def pairOfNe {n : ℕ} {u v : Fin n} (huv : u ≠ v) : NonDiagPair n :=
  ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩

@[simp]
theorem pairOfNe_val {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    (pairOfNe huv).1 = s(u, v) := by
  simp only [pairOfNe]

theorem pairOfNe_swap {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    pairOfNe huv.symm = pairOfNe huv :=
  Subtype.ext Sym2.eq_swap

/-- Real-valued `{0, 1}` indicator of edge `e` in `G : SimpleGraph (Fin n)`. -/
@[expose] def edgeIndicator {n : ℕ} (e : NonDiagPair n) (G : SimpleGraph (Fin n)) : ℝ :=
  ({G' : SimpleGraph (Fin n) | e.1 ∈ G'.edgeSet}.indicator (fun _ ↦ (1 : ℝ)) G)

theorem edgeIndicator_def {n : ℕ} (e : NonDiagPair n) (G : SimpleGraph (Fin n)) :
    edgeIndicator e G =
      ({G' : SimpleGraph (Fin n) | e.1 ∈ G'.edgeSet}.indicator (fun _ ↦ (1 : ℝ)) G) := by
  simp only [edgeIndicator]

@[fun_prop]
theorem measurable_edgeIndicator {n : ℕ} (e : NonDiagPair n) :
    Measurable (edgeIndicator e) :=
  measurable_const.indicator (measurableSet_mem_edgeSet e)

theorem edgeIndicator_nonneg {n : ℕ} (e : NonDiagPair n) (G : SimpleGraph (Fin n)) :
    0 ≤ edgeIndicator e G :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) G

theorem edgeIndicator_le_one {n : ℕ} (e : NonDiagPair n) (G : SimpleGraph (Fin n)) :
    edgeIndicator e G ≤ 1 := by
  by_cases h : e.1 ∈ G.edgeSet <;> simp [edgeIndicator_def, h]

theorem edgeIndicator_sq {n : ℕ} (e : NonDiagPair n) (G : SimpleGraph (Fin n)) :
    edgeIndicator e G ^ 2 = edgeIndicator e G := by
  by_cases h : e.1 ∈ G.edgeSet <;> simp [edgeIndicator_def, h]

theorem edgeIndicator_pairOfNe_eq_ite {n : ℕ} {u v : Fin n} (huv : u ≠ v)
    (G : SimpleGraph (Fin n)) :
    edgeIndicator (pairOfNe huv) G = by classical exact if G.Adj u v then 1 else 0 := by
  classical
  by_cases h : G.Adj u v <;> simp [edgeIndicator_def, SimpleGraph.mem_edgeSet, h]

theorem integral_edgeIndicator {n : ℕ} (p : NonDiagPair n → I) (e : NonDiagPair n) :
    ∫ G, edgeIndicator e G ∂inhomogeneousGraphMeasure p = (p e : ℝ) := by
  simp_rw [edgeIndicator_def]
  rw [integral_indicator_const (1 : ℝ) (measurableSet_mem_edgeSet e),
    inhomogeneousGraphMeasure_real_edge, smul_eq_mul, mul_one]

theorem integral_edgeIndicator_sub_sq {n : ℕ} (p : NonDiagPair n → I) (e : NonDiagPair n) :
    ∫ G, (edgeIndicator e G - (p e : ℝ)) ^ 2 ∂inhomogeneousGraphMeasure p =
      (p e : ℝ) * (1 - (p e : ℝ)) := by
  set μ := inhomogeneousGraphMeasure p
  set q : ℝ := (p e : ℝ)
  have hpt : ∀ G : SimpleGraph (Fin n),
      (edgeIndicator e G - q) ^ 2 = (1 - 2 * q) * edgeIndicator e G + q ^ 2 := by
    intro G
    calc (edgeIndicator e G - q) ^ 2
        = edgeIndicator e G ^ 2 - 2 * q * edgeIndicator e G + q ^ 2 := by ring
      _ = edgeIndicator e G - 2 * q * edgeIndicator e G + q ^ 2 := by rw [edgeIndicator_sq]
      _ = (1 - 2 * q) * edgeIndicator e G + q ^ 2 := by ring
  have hint : Integrable (edgeIndicator e) μ :=
    Integrable.of_bound (measurable_edgeIndicator e).aestronglyMeasurable 1
      (ae_of_all _ fun G ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (edgeIndicator_nonneg e G)]
        exact edgeIndicator_le_one e G)
  simp_rw [hpt]
  rw [integral_add (hint.const_mul (1 - 2 * q)) (integrable_const (q ^ 2)),
    integral_const_mul, integral_edgeIndicator, integral_const, probReal_univ, one_smul]
  ring

theorem integral_edgeIndicator_sub_sq_le {n : ℕ} (p : NonDiagPair n → I) (e : NonDiagPair n) :
    ∫ G, (edgeIndicator e G - (p e : ℝ)) ^ 2 ∂inhomogeneousGraphMeasure p ≤ (p e : ℝ) := by
  rw [integral_edgeIndicator_sub_sq]
  nlinarith [(p e).2.1, (p e).2.2]

/-- Vertex degree in `G : SimpleGraph (Fin n)` expressed as the sum of off-diagonal edge
indicators incident to `i`. -/
theorem degree_eq_sum_edgeIndicator {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) :
    (G.degree i : ℝ) =
      ∑ j : Fin n, if hij : i ≠ j then edgeIndicator (pairOfNe hij) G else 0 := by
  classical
  have hnf : G.neighborFinset i = Finset.univ.filter (G.Adj i) := by
    ext j
    simp
  have hdeg : (G.degree i : ℝ) = ∑ j : Fin n, if G.Adj i j then (1 : ℝ) else 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : G.Adj i j <;> simp [h]
  rw [hdeg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, edgeIndicator_pairOfNe_eq_ite hij]

private lemma sum_ne_subtype {n : ℕ} (i : Fin n) (g : ∀ j : Fin n, i ≠ j → ℝ) :
    (∑ j : {j : Fin n // i ≠ j}, g j.1 j.2) =
      ∑ j : Fin n, if hij : i ≠ j then g j hij else 0 := by
  let f : Fin n → ℝ := fun j ↦ if hij : i ≠ j then g j hij else 0
  have h1 : (∑ j : {j : Fin n // i ≠ j}, g j.1 j.2) =
      ∑ j : {j : Fin n // j ∈ Finset.univ.filter (fun k : Fin n ↦ i ≠ k)}, f j.1 := by
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun k ↦ by simp) _ _ fun j ↦ ?_
    simp [f, j.2]
  rw [h1, ← Finset.sum_subtype (Finset.univ.filter fun k : Fin n ↦ i ≠ k) (fun _ ↦ by simp) f,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i ≠ j <;> simp [f, hij]

private lemma l2_opNorm_smul_one_unit (c : ℝ) :
    ‖c • (1 : Matrix Unit Unit ℝ)‖ = |c| := by
  apply le_antisymm
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg c) Matrix.l2_opNorm_one_le
  · calc |c| = ‖(c • (1 : Matrix Unit Unit ℝ)) () ()‖ := by
          simp [Matrix.smul_apply, Matrix.one_apply_eq, Real.norm_eq_abs]
      _ ≤ ‖c • (1 : Matrix Unit Unit ℝ)‖ :=
          Matrix.norm_apply_le_l2_opNorm (c • (1 : Matrix Unit Unit ℝ)) () ()

private lemma smul_one_unit_le_smul_one_unit {a b : ℝ} (hab : a ≤ b) :
    a • (1 : Matrix Unit Unit ℝ) ≤ b • (1 : Matrix Unit Unit ℝ) := by
  rw [Matrix.le_iff]
  have hsub : b • (1 : Matrix Unit Unit ℝ) - a • (1 : Matrix Unit Unit ℝ) =
      (b - a) • (1 : Matrix Unit Unit ℝ) := by
    rw [sub_smul]
  rw [hsub]
  exact Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr hab)

/-- Scalar Bernstein concentration for a single vertex degree `G.degree i` under
`inhomogeneousGraphMeasure p`, obtained from `Matrix.matrix_bernstein_norm` on `1 × 1` matrices. -/
theorem degree_sub_expected_tail {n : ℕ} (p : NonDiagPair n → I) (i : Fin n)
    {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hv_bound : (∑ j : Fin n, if hij : i ≠ j then (p (pairOfNe hij) : ℝ) else 0) ≤ v) :
    (inhomogeneousGraphMeasure p).real
      {G : SimpleGraph (Fin n) | by
        classical
        exact t ≤ |(G.degree i : ℝ) -
          ∑ j : Fin n, if hij : i ≠ j then (p (pairOfNe hij) : ℝ) else 0|} ≤
      2 * Real.exp (-(t ^ 2 / 2) / (v + t / 3)) := by
  classical
  set μ := inhomogeneousGraphMeasure p
  let J := {j : Fin n // i ≠ j}
  let emb : J → NonDiagPair n := fun j ↦ pairOfNe j.2
  have hemb_inj : Function.Injective emb := by
    rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h
    have heq : s(i, j₁) = s(i, j₂) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hji₂, _⟩
    · rfl
    · exact absurd hji₂ hj₂
  let Z : J → SimpleGraph (Fin n) → Matrix Unit Unit ℝ :=
    fun j G ↦ (edgeIndicator (emb j) G - (p (emb j) : ℝ)) • (1 : Matrix Unit Unit ℝ)
  have hZ_ind : iIndepFun Z μ := by
    have hbase := (iIndepFun_edge_inhomogeneousGraphMeasure p).precomp hemb_inj
    exact hbase.comp (fun j r ↦ (r - (p (emb j) : ℝ)) • (1 : Matrix Unit Unit ℝ))
      (fun j ↦ ((continuous_id.sub continuous_const).smul continuous_const).measurable)
  have hZ_meas : ∀ j : J, AEMeasurable (Z j) μ := fun j ↦
    (((measurable_edgeIndicator (emb j)).sub measurable_const).smul measurable_const).aemeasurable
  have hZ_symm : ∀ j ∈ (Finset.univ : Finset J), ∀ᵐ G ∂μ, (Z j G).IsSymm := fun _ _ ↦
    ae_of_all _ fun _ ↦ by ext ⟨⟩ ⟨⟩; rfl
  have hZ_mean : ∀ j ∈ (Finset.univ : Finset J), ∫ G, Z j G ∂μ = 0 := by
    intro j _
    dsimp only [Z]
    rw [integral_smul_const]
    have hint_e : Integrable (edgeIndicator (emb j)) μ :=
      Integrable.of_bound (measurable_edgeIndicator (emb j)).aestronglyMeasurable 1
        (ae_of_all _ fun G ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (edgeIndicator_nonneg _ G)]
          exact edgeIndicator_le_one _ G)
    rw [integral_sub hint_e (integrable_const _), integral_edgeIndicator, integral_const,
      probReal_univ, one_smul, sub_self, zero_smul]
  have hZ_bdd : ∀ j ∈ (Finset.univ : Finset J), ∀ᵐ G ∂μ, ‖Z j G‖ ≤ (1 : ℝ) := by
    intro j _
    refine ae_of_all _ fun G ↦ ?_
    dsimp only [Z]
    rw [l2_opNorm_smul_one_unit, abs_le]
    have h0 := edgeIndicator_nonneg (emb j) G
    have h1 := edgeIndicator_le_one (emb j) G
    have hp0 := (p (emb j)).2.1
    have hp1 := (p (emb j)).2.2
    constructor <;> linarith
  have hZ_sq_sum : ∑ j ∈ (Finset.univ : Finset J), ∫ G, (Z j G) ^ 2 ∂μ ≤
      v • (1 : Matrix Unit Unit ℝ) := by
    have hterm (j : J) : ∫ G, (Z j G) ^ 2 ∂μ =
        (∫ G, (edgeIndicator (emb j) G - (p (emb j) : ℝ)) ^ 2 ∂μ) •
          (1 : Matrix Unit Unit ℝ) := by
      have hsq : ∀ G, (Z j G) ^ 2 =
          ((edgeIndicator (emb j) G - (p (emb j) : ℝ)) ^ 2) • (1 : Matrix Unit Unit ℝ) := by
        intro G
        dsimp only [Z]
        rw [smul_pow, one_pow]
      simp_rw [hsq]
      exact integral_smul_const _ _
    simp_rw [hterm, ← Finset.sum_smul]
    refine smul_one_unit_le_smul_one_unit ?_
    calc ∑ j : J, ∫ G, (edgeIndicator (emb j) G - (p (emb j) : ℝ)) ^ 2 ∂μ
        ≤ ∑ j : J, (p (emb j) : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ integral_edgeIndicator_sub_sq_le p (emb j)
      _ = ∑ j : Fin n, if hij : i ≠ j then (p (pairOfNe hij) : ℝ) else 0 :=
          sum_ne_subtype i fun _ hij ↦ (p (pairOfNe hij) : ℝ)
      _ ≤ v := hv_bound
  have hbern := Matrix.matrix_bernstein_norm (d := Unit) hZ_ind hZ_meas
    (s := Finset.univ) zero_le_one hZ_symm hZ_mean hZ_bdd hZ_sq_sum ht
  have hsum_eq : ∀ G : SimpleGraph (Fin n),
      ‖∑ j ∈ (Finset.univ : Finset J), Z j G‖ =
        |(G.degree i : ℝ) -
          ∑ j : Fin n, if hij : i ≠ j then (p (pairOfNe hij) : ℝ) else 0| := by
    intro G
    have hlin : ∑ j ∈ (Finset.univ : Finset J), Z j G =
        (∑ j : J, (edgeIndicator (emb j) G - (p (emb j) : ℝ))) • (1 : Matrix Unit Unit ℝ) := by
      dsimp only [Z]
      rw [← Finset.sum_smul]
    rw [hlin, l2_opNorm_smul_one_unit, Finset.sum_sub_distrib]
    have h1 : ∑ j : J, edgeIndicator (emb j) G = (G.degree i : ℝ) := by
      rw [degree_eq_sum_edgeIndicator]
      exact sum_ne_subtype i fun _ hij ↦ edgeIndicator (pairOfNe hij) G
    have h2 : ∑ j : J, (p (emb j) : ℝ) =
        ∑ j : Fin n, if hij : i ≠ j then (p (pairOfNe hij) : ℝ) else 0 :=
      sum_ne_subtype i fun _ hij ↦ (p (pairOfNe hij) : ℝ)
    rw [h1, h2]
  simp_rw [hsum_eq] at hbern
  have hv_norm : ‖v • (1 : Matrix Unit Unit ℝ)‖ = v := by
    rw [l2_opNorm_smul_one_unit, abs_of_nonneg hv]
  rwa [hv_norm, Fintype.card_unit, Nat.cast_one, mul_one, one_mul] at hbern

/-- Exponential-polynomial decay `2 n exp(-c n) → 0` for `c > 0`. -/
theorem tendsto_nat_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
  have hlim0 : Tendsto (fun n : ℕ ↦ (4 / c ^ 2) * ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa [one_div] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4 / c ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn : (0 : ℝ) < n := by positivity
  have hcn : 0 ≤ c * (n : ℝ) := by positivity
  have hexp_ge : (c * (n : ℝ)) ^ 2 / 2 ≤ Real.exp (c * (n : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg hcn 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have hexp_pos : 0 < Real.exp (c * (n : ℝ)) := Real.exp_pos _
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
  calc 2 * (n : ℝ)
      = (4 / c ^ 2 * (n : ℝ)⁻¹) * ((c * (n : ℝ)) ^ 2 / 2) := by
          field_simp [hc.ne', hn.ne']
          ring
    _ ≤ (4 / c ^ 2 * (n : ℝ)⁻¹) * Real.exp (c * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)

end EdgeIndicatorsAndDegrees

/-! ### 2. Uniform Riemann Sums and Lemma 3.1 (Model A) -/

section ModelADegreeConcentration

private def subintervalLeft (n : ℕ) [NeZero n] (j : Fin n) : I :=
  ⟨(j : ℝ) / n, by
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hn]
    exact_mod_cast j.isLt.le⟩

private lemma coe_subintervalLeft (n : ℕ) [NeZero n] (j : Fin n) :
    (subintervalLeft n j : ℝ) = (j : ℝ) / n := rfl

private lemma volume_Icc_subinterval (n : ℕ) [NeZero n] (j : Fin n) :
    (volume : Measure I) (Set.Icc (subintervalLeft n j) (gridPoint n j)) =
      ENNReal.ofReal (1 / (n : ℝ)) := by
  rw [unitInterval.volume_Icc, coe_gridPoint, coe_subintervalLeft]
  congr 1
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  field_simp [hn.ne']
  ring

private lemma iUnion_Icc_subinterval (n : ℕ) [NeZero n] :
    (⋃ j : Fin n, Set.Icc (subintervalLeft n j) (gridPoint n j)) = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
  refine ⟨gridIdx n y, ?_, Subtype.coe_le_coe.mp (sub_nonneg.mp (sub_le_inv_of_gridIdx y).1)⟩
  change ((gridIdx n y : ℕ) : ℝ) / n ≤ (y : ℝ)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [div_le_iff₀ hn]
  exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg y.2.1 hn.le))

private lemma aedisjoint_Icc_subinterval (n : ℕ) [NeZero n] :
    Pairwise (AEDisjoint (volume : Measure I) on
      fun j : Fin n ↦ Set.Icc (subintervalLeft n j) (gridPoint n j)) := by
  intro j k hjk
  dsimp only [AEDisjoint, Function.onFun]
  have hsub : Set.Icc (subintervalLeft n j) (gridPoint n j) ∩
      Set.Icc (subintervalLeft n k) (gridPoint n k) ⊆ {gridPoint n j, subintervalLeft n j} := by
    intro y ⟨hyj, hyk⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have hjk' : (j : ℕ) < (k : ℕ) ∨ (k : ℕ) < (j : ℕ) :=
      Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjk)
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    rcases hjk' with hlt | hgt
    · left
      ext
      have hj_le : (y : ℝ) ≤ ((j : ℝ) + 1) / n := hyj.2
      have hk_ge : (k : ℝ) / n ≤ (y : ℝ) := hyk.1
      have hjk1 : ((j : ℝ) + 1) / n ≤ (k : ℝ) / n := by
        apply div_le_div_of_nonneg_right _ hn.le
        exact_mod_cast Nat.succ_le_of_lt hlt
      exact le_antisymm hj_le (hjk1.trans hk_ge)
    · right
      ext
      have hj_ge : (j : ℝ) / n ≤ (y : ℝ) := hyj.1
      have hk_le : (y : ℝ) ≤ ((k : ℝ) + 1) / n := hyk.2
      have hkj1 : ((k : ℝ) + 1) / n ≤ (j : ℝ) / n := by
        apply div_le_div_of_nonneg_right _ hn.le
        exact_mod_cast Nat.succ_le_of_lt hgt
      exact le_antisymm (hk_le.trans hkj1) hj_ge
  exact measure_mono_null hsub ((Set.toFinite _).measure_zero volume)

private lemma integral_eq_sum_Icc_subinterval (n : ℕ) [NeZero n] {f : I → ℝ}
    (hf : Integrable f volume) :
    ∫ y : I, f y = ∑ j : Fin n, ∫ y in Set.Icc (subintervalLeft n j) (gridPoint n j), f y := by
  classical
  let s : Fin n → Set I := fun j ↦ Set.Icc (subintervalLeft n j) (gridPoint n j)
  have haux : ∀ t : Finset (Fin n),
      ∫ y in ⋃ j ∈ t, s j, f y = ∑ j ∈ t, ∫ y in s j, f y := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t hat IH =>
      simp only [Finset.set_biUnion_insert, Finset.sum_insert hat]
      have hdisj : AEDisjoint volume (s a) (⋃ j ∈ t, s j) := by
        rw [AEDisjoint, Set.inter_iUnion₂]
        exact (measure_biUnion_null_iff t.countable_toSet).mpr fun j hj ↦
          aedisjoint_Icc_subinterval n (ne_of_mem_of_not_mem hj hat).symm
      rw [setIntegral_union₀ hdisj
        (Finset.measurableSet_biUnion t fun _ _ ↦ measurableSet_Icc).nullMeasurableSet
        hf.integrableOn hf.integrableOn, IH]
  have huniv : ∫ y : I, f y = ∫ y in (Set.univ : Set I), f y := setIntegral_univ.symm
  rw [huniv, ← iUnion_Icc_subinterval n]
  simpa [s] using haux Finset.univ

/-- Uniform Riemann-sum approximation bound on `[0, 1]` by partitioning into `[j/n, (j+1)/n]`. -/
theorem riemannSum_sub_integral_le {f : I → ℝ} (hf : Continuous f) {ε : ℝ} (_hε : 0 ≤ ε)
    (n : ℕ) [NeZero n]
    (hosc : ∀ y z : I, |(y : ℝ) - (z : ℝ)| ≤ 1 / (n : ℝ) → |f y - f z| ≤ ε) :
    |(1 / (n : ℝ)) * ∑ j : Fin n, f (gridPoint n j) - ∫ y : I, f y| ≤ ε := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hint : Integrable f volume :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  rw [integral_eq_sum_Icc_subinterval n hint, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (j : Fin n) :
      |(1 / (n : ℝ)) * f (gridPoint n j) -
        ∫ y in Set.Icc (subintervalLeft n j) (gridPoint n j), f y| ≤ ε * (1 / (n : ℝ)) := by
    let S := Set.Icc (subintervalLeft n j) (gridPoint n j)
    have hvol : (volume.restrict S).real Set.univ = 1 / (n : ℝ) := by
      rw [Measure.real_def, Measure.restrict_apply_univ, volume_Icc_subinterval,
        ENNReal.toReal_ofReal (by positivity), one_div]
    have hconst : (1 / (n : ℝ)) * f (gridPoint n j) = ∫ _y in S, f (gridPoint n j) := by
      rw [integral_const, hvol, smul_eq_mul]
    rw [hconst, ← integral_sub (integrable_const _) hint.integrableOn, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∫ y in S, ‖f (gridPoint n j) - f y‖ ≤ ∫ _y in S, ε := by
      refine setIntegral_mono_on
        ((integrable_const (f (gridPoint n j))).sub hint).norm.integrableOn
        (integrable_const _).integrableOn measurableSet_Icc fun y hy ↦ ?_
      rw [Real.norm_eq_abs]
      refine hosc (gridPoint n j) y ?_
      have hy1 : (j : ℝ) / n ≤ (y : ℝ) := hy.1
      have hy2 : (y : ℝ) ≤ ((j : ℝ) + 1) / n := hy.2
      rw [coe_gridPoint, abs_of_nonneg (sub_nonneg.mpr hy2)]
      have hdiff : ((j : ℝ) + 1) / n - (j : ℝ) / n = 1 / (n : ℝ) := by
        rw [add_div, add_sub_cancel_left]
      linarith
    exact hle.trans_eq (by rw [integral_const, hvol, smul_eq_mul, mul_comm])
  calc ∑ j : Fin n, |(1 / (n : ℝ)) * f (gridPoint n j) -
        ∫ y in Set.Icc (subintervalLeft n j) (gridPoint n j), f y|
      ≤ ∑ _j : Fin n, ε * (1 / (n : ℝ)) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (n : ℝ) * (ε * (1 / (n : ℝ))) := by simp
    _ = ε := by field_simp [hn.ne']

/-- Uniform Riemann-sum convergence for a jointly continuous graphon `W` on `I × I`. -/
theorem eventually_forall_riemannSum_sub_degreeFun_lt
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : n ≠ 0),
      have : NeZero n := ⟨hn⟩
      ∀ x : I, |(1 / (n : ℝ)) * ∑ j : Fin n, W x (gridPoint n j) - degreeFun W x| < η := by
  have huc : UniformContinuous (Function.uncurry (W : I → I → ℝ)) :=
    CompactSpace.uniformContinuous_of_continuous hW
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (η / 2) (half_pos hη)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn_ge hn _ x
  have : NeZero n := ⟨hn⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hinv_lt : 1 / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hn_pos, mul_comm]
    exact (div_lt_iff₀ hδ_pos).mp
      (hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hn_ge)))
  have hcont_x : Continuous (fun y : I ↦ W x y) :=
    hW.comp (continuous_const.prodMk continuous_id)
  have hle := riemannSum_sub_integral_le hcont_x (half_pos hη).le n fun y z hyz ↦ by
    have hdist : dist (x, y) (x, z) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa using hδ_pos, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq]
      exact hyz.trans_lt hinv_lt
    have hw := hδ hdist
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq] at hw
    exact hw.le
  exact hle.trans_lt (half_lt_self hη)

/-- **Deterministic uniform Riemann-sum convergence** for Lemma 3.1:
$\sup_{x \in [0,1]} |n^{-1} \sum_{j=1}^n W(x, j/n) - K(x)| \to 0$ as $n \to \infty$. -/
theorem sup_riemannSum_sub_degreeFun_tendsto
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ))) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then (0 : ℝ) else
        have : NeZero n := ⟨hn⟩
        sSup (Set.range fun x : I ↦
          |(1 / (n : ℝ)) * ∑ j : Fin n, W x (gridPoint n j) - degreeFun W x|))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_forall_riemannSum_sub_degreeFun_lt hW (half_pos hε))
  refine ⟨N, fun n hn_ge ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  by_cases hn : n = 0
  · simp [hn, hε]
  · simp only [hn, ↓reduceDIte]
    have : NeZero n := ⟨hn⟩
    have hnonneg : 0 ≤ sSup (Set.range fun x : I ↦
        |(1 / (n : ℝ)) * ∑ j : Fin n, W x (gridPoint n j) - degreeFun W x|) :=
      Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg _)
    rw [abs_of_nonneg hnonneg]
    have hsup_le : sSup (Set.range fun x : I ↦
        |(1 / (n : ℝ)) * ∑ j : Fin n, W x (gridPoint n j) - degreeFun W x|) ≤ ε / 2 := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      exact (hN n hn_ge hn x).le
    exact hsup_le.trans_lt (half_lt_self hε)

/-- **Lemma 3.1, Model A**: For a continuous graphon `W`, the maximum
normalized degree deviation $\max_{1 \le i \le n} |d_i / n - K(i/n)|$ converges to $0$ in
probability as $n \to \infty$. -/
theorem degMaxDev_modelA {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ))) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        (modelACanonicalMeasure W n).real
          {G : SimpleGraph (Fin n) | by
            classical
            exact η ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
              |(G.degree i : ℝ) / (n : ℝ) - degreeFun W (gridPoint n i)|})
      atTop (𝓝 0) := by
  classical
  have hriem := eventually_forall_riemannSum_sub_degreeFun_lt hW (by positivity : 0 < η / 3)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hriem
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (3 / η)
  set c : ℝ := (η / 3) ^ 2 / 2 / (1 + (η / 3) / 3)
  have hc : 0 < c := by positivity
  have hbound : ∀ᶠ n : ℕ in atTop,
      (if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        (modelACanonicalMeasure W n).real
          {G : SimpleGraph (Fin n) |
            η ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
              |(G.degree i : ℝ) / (n : ℝ) - degreeFun W (gridPoint n i)|}) ≤
      2 * (n : ℝ) * Real.exp (-c * (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max (max N₁ N₂) 1)] with n hn_ge
    have hn : n ≠ 0 := by omega
    simp only [hn, ↓reduceDIte]
    have : NeZero n := ⟨hn⟩
    have : IsProbabilityMeasure (modelACanonicalMeasure W n) := inferInstance
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have h1n : 1 / (n : ℝ) < η / 3 := by
      rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 3), one_mul]
      have hlt : 3 / η < (n : ℝ) := hN₂.trans_le
        (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hn_ge)))
      have hmul := (div_lt_iff₀ hη).mp hlt
      linarith
    have hr_n : ∀ x : I,
        |(1 / (n : ℝ)) * ∑ j : Fin n, W x (gridPoint n j) - degreeFun W x| < η / 3 :=
      hN₁ n ((le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hn_ge)) hn
    let E (i : Fin n) : Set (SimpleGraph (Fin n)) :=
      {G : SimpleGraph (Fin n) | (n : ℝ) * (η / 3) ≤
        |(G.degree i : ℝ) -
          ∑ j : Fin n, if hij : i ≠ j then (modelAProb W n (pairOfNe hij) : ℝ) else 0|}
    have hsub : {G : SimpleGraph (Fin n) |
        η ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
          |(G.degree i : ℝ) / (n : ℝ) - degreeFun W (gridPoint n i)|} ⊆
        ⋃ i : Fin n, E i := by
      intro G hG
      simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_univ, true_and] at hG
      obtain ⟨i, hi⟩ := hG
      simp only [Set.mem_iUnion, E, Set.mem_ofPred_eq]
      refine ⟨i, ?_⟩
      have hexp_eq :
          (∑ j : Fin n, if hij : i ≠ j then (modelAProb W n (pairOfNe hij) : ℝ) else 0) =
          (∑ j : Fin n, W (gridPoint n i) (gridPoint n j)) -
            W (gridPoint n i) (gridPoint n i) := by
        have hpt (j : Fin n) :
            (if hij : i ≠ j then (modelAProb W n (pairOfNe hij) : ℝ) else 0) =
              W (gridPoint n i) (gridPoint n j) -
                if j = i then W (gridPoint n i) (gridPoint n i) else 0 := by
          by_cases hij : i = j
          · subst hij; simp
          · have hji : j ≠ i := Ne.symm hij
            simp [hij, hji, pairOfNe, coe_modelAProb_mk]
        simp [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      have htri : |(G.degree i : ℝ) / (n : ℝ) - degreeFun W (gridPoint n i)| ≤
          |(G.degree i : ℝ) -
            ∑ j : Fin n, if hij : i ≠ j then (modelAProb W n (pairOfNe hij) : ℝ) else 0| /
            (n : ℝ) +
            1 / (n : ℝ) +
            |(1 / (n : ℝ)) * ∑ j : Fin n, W (gridPoint n i) (gridPoint n j) -
              degreeFun W (gridPoint n i)| := by
        rw [hexp_eq]
        have hdiag : |W (gridPoint n i) (gridPoint n i) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
          rw [abs_of_nonneg (div_nonneg (W.nonneg _ _) hn_pos.le)]
          exact div_le_div_of_nonneg_right (W.le_one _ _) hn_pos.le
        have hrew : (G.degree i : ℝ) / (n : ℝ) - degreeFun W (gridPoint n i) =
            ((G.degree i : ℝ) - ((∑ j : Fin n, W (gridPoint n i) (gridPoint n j)) -
              W (gridPoint n i) (gridPoint n i))) / (n : ℝ) -
              W (gridPoint n i) (gridPoint n i) / (n : ℝ) +
              ((1 / (n : ℝ)) * ∑ j : Fin n, W (gridPoint n i) (gridPoint n j) -
                degreeFun W (gridPoint n i)) := by
          field_simp [hn_pos.ne']
          ring
        calc |(G.degree i : ℝ) / (n : ℝ) - degreeFun W (gridPoint n i)|
            ≤ |((G.degree i : ℝ) - ((∑ j : Fin n, W (gridPoint n i) (gridPoint n j)) -
                  W (gridPoint n i) (gridPoint n i))) / (n : ℝ) -
                W (gridPoint n i) (gridPoint n i) / (n : ℝ)| +
                |(1 / (n : ℝ)) * ∑ j : Fin n, W (gridPoint n i) (gridPoint n j) -
                  degreeFun W (gridPoint n i)| := by
                rw [hrew]; exact abs_add_le _ _
          _ ≤ |((G.degree i : ℝ) - ((∑ j : Fin n, W (gridPoint n i) (gridPoint n j)) -
                  W (gridPoint n i) (gridPoint n i))) / (n : ℝ)| +
                |W (gridPoint n i) (gridPoint n i) / (n : ℝ)| +
                |(1 / (n : ℝ)) * ∑ j : Fin n, W (gridPoint n i) (gridPoint n j) -
                  degreeFun W (gridPoint n i)| := by
                gcongr; exact abs_sub _ _
          _ ≤ |(G.degree i : ℝ) - ((∑ j : Fin n, W (gridPoint n i) (gridPoint n j)) -
                  W (gridPoint n i) (gridPoint n i))| / (n : ℝ) +
                1 / (n : ℝ) +
                |(1 / (n : ℝ)) * ∑ j : Fin n, W (gridPoint n i) (gridPoint n j) -
                  degreeFun W (gridPoint n i)| := by
                rw [abs_div, abs_of_pos hn_pos]; gcongr
      have hr_i := hr_n (gridPoint n i)
      have hdiv_ge : η / 3 ≤ |(G.degree i : ℝ) -
          ∑ j : Fin n, if hij : i ≠ j then (modelAProb W n (pairOfNe hij) : ℝ) else 0| /
          (n : ℝ) := by
        linarith
      have hmul := (le_div_iff₀ hn_pos).mp hdiv_ge
      linarith
    have hprob_i (i : Fin n) : (modelACanonicalMeasure W n).real (E i) ≤
        2 * Real.exp (-c * (n : ℝ)) := by
      have hv_bound :
          (∑ j : Fin n, if hij : i ≠ j then (modelAProb W n (pairOfNe hij) : ℝ) else 0) ≤
          (n : ℝ) := by
        calc (∑ j : Fin n, if hij : i ≠ j then (modelAProb W n (pairOfNe hij) : ℝ) else 0)
            ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              by_cases hij : i ≠ j
              · simp [hij, (modelAProb W n (pairOfNe hij)).2.2]
              · simp [hij]
          _ = (n : ℝ) := by simp
      have htail := degree_sub_expected_tail (modelAProb W n) i hn_pos.le
        (by positivity : 0 ≤ (n : ℝ) * (η / 3)) hv_bound
      refine htail.trans_eq ?_
      congr 2
      dsimp only [c]
      field_simp [hn_pos.ne']
    calc (modelACanonicalMeasure W n).real
          {G : SimpleGraph (Fin n) | η ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
            |(G.degree i : ℝ) / (n : ℝ) - degreeFun W (gridPoint n i)|}
        ≤ (modelACanonicalMeasure W n).real (⋃ i : Fin n, E i) :=
          measureReal_mono hsub
      _ ≤ ∑ i : Fin n, (modelACanonicalMeasure W n).real (E i) :=
          measureReal_iUnion_fintype_le E
      _ ≤ ∑ _i : Fin n, 2 * Real.exp (-c * (n : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hprob_i i
      _ = 2 * (n : ℝ) * Real.exp (-c * (n : ℝ)) := by
          simp [mul_assoc, mul_left_comm]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_nat_mul_exp_neg hc)
    (Eventually.of_forall fun n ↦ by split_ifs <;> positivity) hbound

end ModelADegreeConcentration

/-! ### 3. Uniform SLLN and Shared Product-Measure Helpers -/

section UniformSLLNAndMeasureHelpers

/-- Projecting `Measure.infinitePi (fun _ : ℕ ↦ volume)` onto the first `n` coordinates gives
`Measure.pi (fun _ : Fin n ↦ volume)`. -/
theorem infinitePi_map_projFin (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure I))).map
      (fun (ω : ℕ → I) (i : Fin n) ↦ ω i.1) =
    Measure.pi (fun _ : Fin n ↦ (volume : Measure I)) := by
  let P_inf := Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure I))
  let s : Finset ℕ := Finset.range n
  let e : Fin n ≃ s :=
    { toFun := fun i ↦ ⟨i.1, Finset.mem_range.mpr i.2⟩
      invFun := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hres : P_inf.map s.restrict = Measure.pi (fun _ : s ↦ (volume : Measure I)) :=
    Measure.infinitePi_map_restrict (fun _ : ℕ ↦ (volume : Measure I))
  have hcongr := Measure.pi_map_piCongrLeft e.symm (fun _ : Fin n ↦ (volume : Measure I))
  have hcomp : ((MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ I) e.symm) ∘ s.restrict) =
      fun (ω : ℕ → I) (i : Fin n) ↦ ω i.1 := by
    ext ω i
    simp [e, s, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [← hcomp, ← Measure.map_map (MeasurableEquiv.piCongrLeft _ e.symm).measurable
    (Finset.measurable_restrict s), hres, hcongr]

/-- Almost-sure eventual strict upper bound `f n ω < η` implies `P.real {ω | η ≤ f n ω} → 0`. -/
theorem tendsto_measureReal_nhds_zero_of_ae_eventually {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    (hf_meas : ∀ n, Measurable (f n)) {η : ℝ}
    (hae : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, f n ω < η) :
    Tendsto (fun n : ℕ ↦ P.real {ω | η ≤ f n ω}) atTop (𝓝 0) := by
  let A : ℕ → Set Ω := fun m ↦ ⋃ n ≥ m, {ω | η ≤ f n ω}
  have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦
    MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_Ici.preimage (hf_meas n)
  have hA_anti : Antitone A := by
    intro m₁ m₂ hm ω hω
    simp only [A, Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    obtain ⟨n, hn, hfn⟩ := hω
    exact ⟨n, hm.trans hn, hfn⟩
  have hA_inter : P (⋂ m : ℕ, A m) = 0 := by
    rw [ae_iff] at hae
    refine measure_mono_null (fun ω hω ↦ ?_) hae
    simp only [Set.mem_iInter, A, Set.mem_iUnion, Set.mem_ofPred_eq, eventually_atTop, not_forall,
      not_exists, not_lt] at hω ⊢
    exact hω
  have htend : Tendsto (fun m : ℕ ↦ P.real (A m)) atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_measure_iInter_atTop (fun m ↦ (hA_meas m).nullMeasurableSet)
      hA_anti ⟨0, measure_ne_top P _⟩
    rw [hA_inter] at h
    have hr := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
    exact hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_)
  intro ω hω
  simp only [A, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨n, le_rfl, hω⟩

/-- Measurability of the event `∃ z : I, η ≤ |n⁻¹ ∑_j W(z, X_{(j)}) - K(z)|`. -/
theorem measurableSet_sup_riemann_orderStat {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ))) (n : ℕ) (η : ℝ) :
    MeasurableSet {x : Fin n → I | ∃ z : I,
      η ≤ |(1 / (n : ℝ)) * ∑ j : Fin n, W z (orderStat x j) - degreeFun W z|} := by
  let g : (Fin n → I) → I → ℝ := fun x z ↦
    |(1 / (n : ℝ)) * ∑ j : Fin n, W z (orderStat x j) - degreeFun W z|
  have hg_cont (x : Fin n → I) : Continuous (g x) := by
    have hsum_cont : Continuous (fun z : I ↦ ∑ j : Fin n, W z (orderStat x j)) := by
      have hterm (j : Fin n) : Continuous (fun z : I ↦ W z (orderStat x j)) :=
        hW.comp (continuous_id.prodMk continuous_const)
      fun_prop
    exact Continuous.abs (Continuous.sub (continuous_const.mul hsum_cont) (continuous_degreeFun hW))
  have hg_meas (z : I) : Measurable (fun x : Fin n → I ↦ g x z) := by
    refine Continuous.measurable (f := fun r : ℝ ↦ |r|) continuous_abs |>.comp ?_
    refine (Measurable.const_mul ?_ _).sub measurable_const
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hw_z : Continuous (fun y : I ↦ W z y) := hW.comp (continuous_const.prodMk continuous_id)
    exact hw_z.measurable.comp (measurable_orderStat j)
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense I
  have heq : {x : Fin n → I | ∃ z : I, η ≤ g x z} =
      ⋂ m : ℕ, ⋃ z ∈ D, {x : Fin n → I | η - 1 / ((m : ℝ) + 1) < g x z} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨z, hz⟩ m
      have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hopen : IsOpen {y : I | η - 1 / ((m : ℝ) + 1) < g x y} :=
        isOpen_lt continuous_const (hg_cont x)
      obtain ⟨w, hw_lt, hw_D⟩ :=
        hD_dense.inter_open_nonempty _ hopen ⟨z, by dsimp; linarith⟩
      exact ⟨w, hw_D, hw_lt⟩
    · intro hall
      obtain ⟨z₀, _, hz₀⟩ :=
        isCompact_univ.exists_isMaxOn Set.univ_nonempty (hg_cont x).continuousOn
      refine ⟨z₀, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
      obtain ⟨w, _, hw⟩ := hall m
      have hwm : 1 / ((m : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < ε * (m : ℝ) := by
          have := (div_lt_iff₀ hε).mp hm
          linarith
        nlinarith
      have hw_le : g x w ≤ g x z₀ := hz₀ (Set.mem_univ w)
      linarith
  rw [heq]
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.biUnion hD_count fun z _ ↦
    measurableSet_Ioi.preimage (hg_meas z)

private lemma riemann_orderStat_bddAbove {W : Graphon I (volume : Measure I)} (n : ℕ) [NeZero n]
    (x : Fin n → I) :
    BddAbove (Set.range fun y : I ↦
      |(1 / (n : ℝ)) * ∑ j : Fin n, W y (x j) - degreeFun W y|) := by
  refine ⟨(1 : ℝ) + 1, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum_nn : 0 ≤ (1 / (n : ℝ)) * ∑ j : Fin n, W y (x j) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ W.nonneg _ _)
  have h1 : |(1 / (n : ℝ)) * ∑ j : Fin n, W y (x j)| ≤ 1 := by
    rw [abs_of_nonneg hsum_nn]
    calc (1 / (n : ℝ)) * ∑ j : Fin n, W y (x j)
        ≤ (1 / (n : ℝ)) * ∑ _j : Fin n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ W.le_one _ _) (by positivity)
      _ = 1 := by simp [hn_pos.ne']
  have h2 : |degreeFun W y| ≤ 1 := by
    rw [abs_of_nonneg (degreeFun_nonneg W y)]
    exact degreeFun_le_one W y
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- **Uniform SLLN on `[0, 1]`**:
$\sup_{x \in [0, 1]} |n^{-1} \sum_{j=1}^n W(x, X_{(j)}) - K(x)| \to 0$ in probability under i.i.d.
$U(0, 1)$ vertex locations. -/
theorem uniform_slln_graphon_degreeFun
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ))) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        (Measure.pi (fun _ : Fin n ↦ (volume : Measure I))).real
          {x : Fin n → I | ∃ z : I,
            η ≤ |(1 / (n : ℝ)) * ∑ j : Fin n, W z (orderStat x j) - degreeFun W z|})
      atTop (𝓝 0) := by
  let P_inf : Measure (ℕ → I) := Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure I))
  have huc : UniformContinuous (Function.uncurry (W : I → I → ℝ)) :=
    CompactSpace.uniformContinuous_of_continuous hW
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (η / 4) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  have hM_ne : M ≠ 0 := by
    rintro rfl
    have : (0 : ℝ) < 1 / δ := by positivity
    linarith
  have : NeZero M := ⟨hM_ne⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hinvM : 1 / (M : ℝ) < δ := by
    rw [div_lt_iff₀ hM_pos, mul_comm]
    exact (div_lt_iff₀ hδ_pos).mp hM
  have hslln_k (k : Fin M) : ∀ᵐ ω ∂P_inf,
      Tendsto (fun n : ℕ ↦ (∑ m ∈ Finset.range n, W (gridPoint M k) (ω m)) / (n : ℝ))
        atTop (𝓝 (degreeFun W (gridPoint M k))) := by
    let fk : I → ℝ := fun y ↦ W (gridPoint M k) y
    have hfk_cont : Continuous fk := hW.comp (continuous_const.prodMk continuous_id)
    let Y : ℕ → (ℕ → I) → ℝ := fun m ω ↦ fk (ω m)
    have hint0 : Integrable (Y 0) P_inf :=
      Integrable.of_bound (hfk_cont.measurable.comp (measurable_pi_apply 0)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (W.nonneg _ _)]
          exact W.le_one _ _)
    have hindep : Pairwise ((· ⟂ᵢ[P_inf] ·) on Y) := fun i j hij ↦
      (isIIDUniform_infinitePi.2.1.indepFun hij).comp hfk_cont.measurable hfk_cont.measurable
    have hident : ∀ m : ℕ, IdentDistrib (Y m) (Y 0) P_inf P_inf := fun m ↦
      { aemeasurable_fst := (hfk_cont.measurable.comp (measurable_pi_apply m)).aemeasurable
        aemeasurable_snd := (hfk_cont.measurable.comp (measurable_pi_apply 0)).aemeasurable
        map_eq := by
          change P_inf.map (fk ∘ fun ω : ℕ → I ↦ ω m) = P_inf.map (fk ∘ fun ω : ℕ → I ↦ ω 0)
          rw [← Measure.map_map hfk_cont.measurable (measurable_pi_apply m),
            ← Measure.map_map hfk_cont.measurable (measurable_pi_apply 0),
            isIIDUniform_infinitePi.2.2 m, isIIDUniform_infinitePi.2.2 0] }
    have hexp : ∫ ω, Y 0 ω ∂P_inf = degreeFun W (gridPoint M k) := by
      change ∫ ω, fk (ω 0) ∂P_inf = ∫ y : I, fk y ∂volume
      rw [← integral_map (measurable_pi_apply 0).aemeasurable hfk_cont.aestronglyMeasurable,
        isIIDUniform_infinitePi.2.2 0]
    simpa [Y, fk, hexp] using ProbabilityTheory.strong_law_ae_real Y hint0 hindep hident
  have hae_all : ∀ᵐ ω ∂P_inf, ∀ k : Fin M,
      Tendsto (fun n : ℕ ↦ (∑ m ∈ Finset.range n, W (gridPoint M k) (ω m)) / (n : ℝ))
        atTop (𝓝 (degreeFun W (gridPoint M k))) :=
    ae_all_iff.mpr hslln_k
  let supDev : ℕ → (ℕ → I) → ℝ := fun n ω ↦
    if hn : n = 0 then 0 else
      have : NeZero n := ⟨hn⟩
      sSup (Set.range fun z : I ↦
        |(1 / (n : ℝ)) * ∑ j : Fin n, W z (ω j.1) - degreeFun W z|)
  have hmeas_sup (n : ℕ) : Measurable (supDev n) := by
    by_cases hn : n = 0
    · simp [supDev, hn]
    · simp only [supDev, hn, ↓reduceDIte]
      have : NeZero n := ⟨hn⟩
      obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense I
      have _ : Countable D := hD_count.to_subtype
      have _ : Nonempty D := hD_dense.nonempty.to_subtype
      let g : (ℕ → I) → I → ℝ := fun ω z ↦
        |(1 / (n : ℝ)) * ∑ j : Fin n, W z (ω j.1) - degreeFun W z|
      have hg_cont (ω : ℕ → I) : Continuous (g ω) := by
        have hsum_cont : Continuous (fun z : I ↦ ∑ j : Fin n, W z (ω j.1)) := by
          have hterm (j : Fin n) : Continuous (fun z : I ↦ W z (ω j.1)) :=
            hW.comp (continuous_id.prodMk continuous_const)
          fun_prop
        exact Continuous.abs (Continuous.sub (continuous_const.mul hsum_cont)
          (continuous_degreeFun hW))
      have hg_meas (z : I) : Measurable (fun ω : ℕ → I ↦ g ω z) := by
        refine Continuous.measurable (f := fun r : ℝ ↦ |r|) continuous_abs |>.comp ?_
        refine (Measurable.const_mul ?_ _).sub measurable_const
        refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
        have hw_z : Continuous (fun y : I ↦ W z y) :=
          hW.comp (continuous_const.prodMk continuous_id)
        exact hw_z.measurable.comp (measurable_pi_apply j.1)
      have heq_sup : (fun ω : ℕ → I ↦ sSup (Set.range (g ω))) =
          fun ω : ℕ → I ↦ ⨆ z : D, g ω z.1 := by
        ext ω
        apply le_antisymm
        · refine csSup_le (Set.range_nonempty _) ?_
          rintro _ ⟨z, rfl⟩
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          have hopen : IsOpen {y : I | g ω z - ε < g ω y} :=
            isOpen_lt continuous_const (hg_cont ω)
          obtain ⟨w, hw_gt, hw_D⟩ :=
            hD_dense.inter_open_nonempty _ hopen ⟨z, by dsimp; linarith⟩
          have hbdd : BddAbove (Set.range fun d : D ↦ g ω d.1) :=
            (riemann_orderStat_bddAbove n (fun j : Fin n ↦ ω j.1)).mono
              (by rintro _ ⟨d, rfl⟩; exact ⟨d.1, rfl⟩)
          have hle_iSup : g ω w ≤ ⨆ d : D, g ω d.1 := le_ciSup hbdd ⟨w, hw_D⟩
          dsimp only [Set.mem_ofPred_eq] at hw_gt
          linarith
        · exact ciSup_le fun d ↦ le_csSup
            (riemann_orderStat_bddAbove n (fun j : Fin n ↦ ω j.1)) ⟨d.1, rfl⟩
      change Measurable (fun ω : ℕ → I ↦ sSup (Set.range (g ω)))
      rw [heq_sup]
      exact Measurable.iSup fun d ↦ hg_meas d.1
  have hae_sup : ∀ᵐ ω ∂P_inf, ∀ᶠ n : ℕ in atTop, supDev n ω < 7 * η / 8 := by
    filter_upwards [hae_all] with ω hω
    have hfin : ∀ᶠ n : ℕ in atTop, ∀ k : Fin M,
        |(∑ m ∈ Finset.range n, W (gridPoint M k) (ω m)) / (n : ℝ) -
          degreeFun W (gridPoint M k)| < η / 4 := by
      rw [eventually_all]
      intro k
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hω k) (η / 4) (by positivity)
      exact eventually_atTop.mpr ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩
    filter_upwards [hfin, eventually_ge_atTop 1] with n hn_k hn1
    have hn : n ≠ 0 := by omega
    simp only [supDev, hn, ↓reduceDIte]
    have : NeZero n := ⟨hn⟩
    have hsup_le : sSup (Set.range fun z : I ↦
        |(1 / (n : ℝ)) * ∑ j : Fin n, W z (ω j.1) - degreeFun W z|) ≤ 3 * (η / 4) := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨z, rfl⟩
      let k := gridIdx M z
      have hzk : dist z (gridPoint M k) < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_le_inv_of_gridIdx z).1]
        exact (sub_le_inv_of_gridIdx z).2.trans_lt (by simpa only [one_div] using hinvM)
      have hW_diff (y : I) : |W z y - W (gridPoint M k) y| ≤ η / 4 := by
        have hdist : dist (z, y) (gridPoint M k, y) < δ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨hzk, by simpa using hδ_pos⟩
        have hw := hδ hdist
        rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq] at hw
        exact hw.le
      have hK_diff : |degreeFun W (gridPoint M k) - degreeFun W z| ≤ η / 4 := by
        have hint_z : Integrable (fun y : I ↦ W z y) volume :=
          (hW.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint_k : Integrable (fun y : I ↦ W (gridPoint M k) y) volume :=
          (hW.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [degreeFun_def, degreeFun_def, ← integral_sub hint_k hint_z, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        calc ∫ y : I, ‖W (gridPoint M k) y - W z y‖
            ≤ ∫ _y : I, (η / 4) := integral_mono (hint_k.sub hint_z).norm
              (integrable_const _) fun y ↦ by
                rw [Real.norm_eq_abs, abs_sub_comm]
                exact hW_diff y
          _ = η / 4 := by simp
      have hsum_diff :
          |(1 / (n : ℝ)) * ∑ j : Fin n, W z (ω j.1) -
            (1 / (n : ℝ)) * ∑ j : Fin n, W (gridPoint M k) (ω j.1)| ≤ η / 4 := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
        calc (1 / (n : ℝ)) * |∑ j : Fin n, (W z (ω j.1) - W (gridPoint M k) (ω j.1))|
            ≤ (1 / (n : ℝ)) * ∑ j : Fin n, |W z (ω j.1) - W (gridPoint M k) (ω j.1)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (1 / (n : ℝ)) * ∑ _j : Fin n, (η / 4) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hW_diff _) (by positivity)
          _ = η / 4 := by simp [hn_pos.ne']
      have hk_range : (1 / (n : ℝ)) * ∑ j : Fin n, W (gridPoint M k) (ω j.1) =
          (∑ m ∈ Finset.range n, W (gridPoint M k) (ω m)) / (n : ℝ) := by
        rw [← Fin.sum_univ_eq_sum_range, one_div_mul_eq_div]
      have htri1 := abs_sub_le ((1 / (n : ℝ)) * ∑ j : Fin n, W z (ω j.1))
        ((1 / (n : ℝ)) * ∑ j : Fin n, W (gridPoint M k) (ω j.1)) (degreeFun W z)
      have htri2 := abs_sub_le ((1 / (n : ℝ)) * ∑ j : Fin n, W (gridPoint M k) (ω j.1))
        (degreeFun W (gridPoint M k)) (degreeFun W z)
      have hk_lt := hk_range ▸ (hn_k k)
      linarith
    exact hsup_le.trans_lt (by linarith)
  have hlim_inf := tendsto_measureReal_nhds_zero_of_ae_eventually hmeas_sup hae_sup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_inf
    (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceDIte]
    have : NeZero n := ⟨hn⟩
    let proj : (ℕ → I) → (Fin n → I) := fun ω i ↦ ω i.1
    have hproj_meas : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
    have hmap : P_inf.map proj = Measure.pi (fun _ : Fin n ↦ (volume : Measure I)) :=
      infinitePi_map_projFin n
    let E : Set (Fin n → I) := {x : Fin n → I | ∃ z : I,
      η ≤ |(1 / (n : ℝ)) * ∑ j : Fin n, W z (orderStat x j) - degreeFun W z|}
    have hE_meas : MeasurableSet E := measurableSet_sup_riemann_orderStat hW n η
    rw [← hmap, Measure.real_def, Measure.map_apply hproj_meas hE_meas, ← Measure.real_def]
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_preimage, E, Set.mem_ofPred_eq] at hω
    obtain ⟨z, hz⟩ := hω
    simp only [supDev, hn, ↓reduceDIte, Set.mem_ofPred_eq]
    have hrew : ∑ j : Fin n, W z (orderStat (proj ω) j) = ∑ j : Fin n, W z (ω j.1) :=
      sum_comp_orderStat (proj ω) (W z)
    rw [hrew] at hz
    have hle_sup : |(1 / (n : ℝ)) * ∑ j : Fin n, W z (ω j.1) - degreeFun W z| ≤
        sSup (Set.range fun y : I ↦
          |(1 / (n : ℝ)) * ∑ j : Fin n, W y (ω j.1) - degreeFun W y|) :=
      le_csSup (riemann_orderStat_bddAbove n (fun j : Fin n ↦ ω j.1)) ⟨z, rfl⟩
    linarith

/-- Sparse tail decay `2 n exp(-c n ε_n) → 0` when `IsSparseSequence ε ξ` (`4 < ξ`). -/
theorem tendsto_nat_mul_exp_neg_sparse {ε : ℕ → I} {ξ : ℝ}
    (hε : IsSparseSequence ε ξ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * Real.exp (-c * ((n : ℝ) * (ε n : ℝ)))) atTop (𝓝 0) := by
  rcases hε with ⟨hξ, hpos, hlim⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hpos
  have hle1 : ∀ᶠ n : ℕ in atTop, (Real.log n) ^ ξ / ((n : ℝ) * (ε n : ℝ)) ≤ 1 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero, abs_lt] at hd
    exact hd.2.le
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hle1
  have hbound : ∀ᶠ n : ℕ in atTop,
      2 * (n : ℝ) * Real.exp (-c * ((n : ℝ) * (ε n : ℝ))) ≤
        2 * (n : ℝ) * Real.exp (-c * (Real.log n) ^ (2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max (max N₁ N₂) 3)] with n hn
    have hn3 : 3 ≤ n := (le_max_right _ 3).trans hn
    have hlog1 : 1 ≤ Real.log n := by
      have hexp3 : Real.exp 1 ≤ (n : ℝ) := by
        have hlt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        linarith
      exact (Real.le_log_iff_exp_le (by positivity)).mpr hexp3
    have hlog_pow : (Real.log n) ^ (2 : ℝ) ≤ (Real.log n) ^ ξ :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    have hε_pos : 0 < (ε n : ℝ) :=
      hN₁ n ((le_max_left N₁ N₂).trans ((le_max_left _ 3).trans hn))
    have hratio : (Real.log n) ^ ξ / ((n : ℝ) * (ε n : ℝ)) ≤ 1 :=
      hN₂ n ((le_max_right N₁ N₂).trans ((le_max_left _ 3).trans hn))
    have hn_pos : (0 : ℝ) < n := by positivity
    have hne_ge : (Real.log n) ^ (2 : ℝ) ≤ (n : ℝ) * (ε n : ℝ) :=
      hlog_pow.trans ((div_le_one (mul_pos hn_pos hε_pos)).mp hratio)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    exact mul_le_mul_of_nonpos_left hne_ge (neg_nonpos.mpr hc.le)
  have hlim2 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * Real.exp (-c * (Real.log n) ^ (2 : ℝ)))
      atTop (𝓝 0) := by
    have hreal : Tendsto (fun x : ℝ ↦ 2 * Real.exp (x - c * x ^ (2 : ℝ))) atTop (𝓝 0) := by
      have hquad : Tendsto (fun x : ℝ ↦ x * (c * x - 1)) atTop atTop :=
        tendsto_id.atTop_mul_atTop₀
          ((tendsto_id.const_mul_atTop hc).atTop_add tendsto_const_nhds)
      have hfun : (fun x : ℝ ↦ 2 * Real.exp (x - c * x ^ (2 : ℝ))) =
          fun x : ℝ ↦ 2 * Real.exp (-(x * (c * x - 1))) := by
        ext x
        congr 2
        rw [Real.rpow_two]
        ring
      rw [hfun]
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hquad)).const_mul 2
    have hcomp := hreal.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := by positivity
    dsimp only [Function.comp_apply]
    rw [Real.exp_sub, Real.exp_log hn_pos, mul_div_assoc', div_eq_mul_inv, ← Real.exp_neg,
      neg_mul, mul_assoc]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2
    (Eventually.of_forall fun _ ↦ by positivity) hbound

/-- Uniform fiberwise bound on a Markov kernel `κ` transfers to the `Measure.compProd`
`μ ⊗ₘ κ`. -/
theorem compProd_real_le_of_forall_kernel_real_le
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ]
    {S : Set (α × β)} (hS : MeasurableSet S)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x : α, (κ x).real (Prod.mk x ⁻¹' S) ≤ B) :
    (μ ⊗ₘ κ).real S ≤ B := by
  rw [Measure.real_def, Measure.compProd_apply hS]
  have hle : (∫⁻ x, κ x (Prod.mk x ⁻¹' S) ∂μ) ≤ ∫⁻ _x, ENNReal.ofReal B ∂μ := by
    refine lintegral_mono fun x ↦ ?_
    have hx := hbound x
    rw [Measure.real_def] at hx
    have hne : κ x (Prod.mk x ⁻¹' S) ≠ ∞ := measure_ne_top (κ x) _
    rw [← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_le_ofReal hx
  calc (∫⁻ x, κ x (Prod.mk x ⁻¹' S) ∂μ).toReal
      ≤ (∫⁻ _x, ENNReal.ofReal B ∂μ).toReal :=
        ENNReal.toReal_mono (by simp) hle
    _ = B := by
        simp [ENNReal.toReal_ofReal hB]

/-- Measurability of a predicate on `(Fin n → I) × SimpleGraph (Fin n)` via the finite slice
decomposition over `SimpleGraph (Fin n)`. -/
theorem measurableSet_prod_simpleGraph {n : ℕ}
    {P : (Fin n → I) → SimpleGraph (Fin n) → Prop}
    (hP : ∀ G : SimpleGraph (Fin n), MeasurableSet {x : Fin n → I | P x G}) :
    MeasurableSet {p : (Fin n → I) × SimpleGraph (Fin n) | P p.1 p.2} := by
  have _ : Finite (SimpleGraph (Fin n)) :=
    Finite.of_equiv (NonDiagPair n → Bool) (edgeGraphEquiv n).toEquiv
  have heq : {p : (Fin n → I) × SimpleGraph (Fin n) | P p.1 p.2} =
      ⋃ G : SimpleGraph (Fin n),
        {x : Fin n → I | P x G} ×ˢ ({G} : Set (SimpleGraph (Fin n))) := by
    ext ⟨x, G⟩
    simp
  rw [heq]
  refine MeasurableSet.iUnion fun G ↦ (hP G).prod ?_
  have hsing : ({G} : Set (SimpleGraph (Fin n))) =
      (edgeGraphEquiv n).symm ⁻¹' {edgeBoolOfGraph n G} := by
    ext H
    simp [← (edgeGraphEquiv n).symm.injective.eq_iff]
  rw [hsing]
  exact (measurableSet_singleton _).preimage (edgeGraphEquiv n).symm.measurable

end UniformSLLNAndMeasureHelpers

end Papers.arxiv_2607_19549
