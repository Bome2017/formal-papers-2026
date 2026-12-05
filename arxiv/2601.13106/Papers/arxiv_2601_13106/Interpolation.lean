module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo Lipardi, David Mestel, Georgios
   Stamoulis, "Product-State Approximation Algorithms for the Transverse Field Ising Model",
   arXiv:2601.13106, https://arxiv.org/abs/2601.13106. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2601_13106.Model
public import Papers.arxiv_2601_13106.NumericalBounds
public import Papers.arxiv_2601_13106.RoundingAB
public import Papers.arxiv_2601_13106.SocSdp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6: Improved `0.8156` Approximation via Interpolation (Algorithm C)

This module formalizes Section 6 (`main.tex:769-884`) of *Product-State Approximation Algorithms
for the Transverse Field Ising Model* (`arXiv:2601.13106`):

* **Algorithm C (`algCState`)**: interpolates between Algorithm A (`q = 0`) and Algorithm B
  (`q = 1`) by scaling the SOC-SDP field marginals to `q x_i` and using the remaining budget
  `α_i(q) = √(1 - (q x_i)²)` for hyperplane-rounded `Z`-marginals.
* **Field and Ising guarantees (Lemmas 10–11)**: `algC_field_contribution`
  (`≥ ((1 + q) / 2) · SDP_X`) and `algC_edge_contribution` (`≥ β(q) · SDP_E`).
* **Unique optimal scaling parameter `qStar`**: proves monotonicity and Lipschitz continuity of
  `β(q)` on `[0, 1]`, existence and uniqueness of `q* ∈ [0, 1]` solving `β(q*) = (1 + q*) / 2`,
  and certified bounds `0.6312 < q* < 0.6313` and `0.8156 < β(q*) < 0.81565`.
* **Theorem 5 (`interp_opt_expected_approx`, `interp_opt_approx`)**: Algorithm C at `q*` achieves
  approximation ratio `β(q*) > 0.8156` against `OPT`.
* **Minimax optimality (`minimax_no_advantage`, `minimax_delta_eq`)**: choosing `q` adaptively
  as a function of the edge fraction `p = SDP_E / SDP` gives no worst-case advantage over fixed
  `q*`, i.e., `min_{p ∈ [0, 1]} max_{q ∈ [0, 1]} Q(p, q) = β(q*)`.

## Main definitions

* `algCState`: product state produced by Algorithm 3 with scaling parameter `q ∈ [0, 1]`.
* `qStar`: the unique root `q* ∈ [0, 1]` of `β(q) = (1 + q) / 2`.
* `interpQ`: the balancing objective `Q(p, q) = p · β(q) + (1 - p) · (1 + q) / 2`.

## Main results

* `algC_field_contribution`, `algC_edge_contribution`, `algC_approx`.
* `antitoneOn_betaParam`, `continuousOn_betaParam`, `existsUnique_interpRoot`.
* `qStar_bounds`, `betaParam_qStar_bounds`.
* `interp_opt_expected_sdp`, `interp_opt_expected_approx`, `interp_opt_approx`: Theorem 5.
* `minimax_no_advantage`, `minimax_delta_eq`: minimax optimality of fixed `q*`.
-/

public section

namespace Papers.arxiv_2601_13106

open Matrix Finset MeasureTheory ProbabilityTheory Real Set Cslib.Quantum
open scoped RealInnerProductSpace

section AlgCSection

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### Algorithm 3 (`alg:C`) and Basic Properties -/

/-- **Algorithm 3 (`alg:C`, `main.tex:774-786`)**: interpolated `X`/`Z` pure product state with
parameter `q ∈ [0, 1]`, having Bloch vector `(q x_i, 0, √(1 - (q x_i)²) s_i)` on qubit `i`. -/
noncomputable def algCState {inst : TFIMInstance V} (sol : SocSdpSolution inst F) (q : ℝ)
    (g : F) : Matrix (V → Bool) (V → Bool) ℂ :=
  productState (fun i ↦
    blochState (q * sol.x i) 0
      (Real.sqrt (1 - (q * sol.x i) ^ 2) * hyperplaneSign sol.u g i))

/-- For `q ∈ [0, 1]`, each single-qubit Bloch vector in Algorithm C has unit norm (pure state). -/
theorem algCState_bloch_norm_sq {inst : TFIMInstance V} (sol : SocSdpSolution inst F)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (g : F) (i : V) :
    (q * sol.x i) ^ 2 + 0 ^ 2 +
      (Real.sqrt (1 - (q * sol.x i) ^ 2) * hyperplaneSign sol.u g i) ^ 2 = 1 := by
  have hx : sol.x i ^ 2 ≤ 1 := by have h := sol.x_mem i; nlinarith [h.1, h.2]
  have hq2 : q ^ 2 ≤ 1 := by nlinarith [hq.1, hq.2]
  have hnn : 0 ≤ 1 - (q * sol.x i) ^ 2 := by
    rw [mul_pow]; nlinarith [sq_nonneg q, sq_nonneg (sol.x i)]
  rw [mul_pow (Real.sqrt _), Real.sq_sqrt hnn, hyperplaneSign_sq]
  ring

/-- Every single-qubit factor in Algorithm C is a valid density matrix for `q ∈ [0, 1]`. -/
theorem isDensityMatrix_algCState_factor {inst : TFIMInstance V} (sol : SocSdpSolution inst F)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (g : F) (i : V) :
    IsDensityMatrix
      (blochState (q * sol.x i) 0
        (Real.sqrt (1 - (q * sol.x i) ^ 2) * hyperplaneSign sol.u g i)) :=
  (isDensityMatrix_blochState_iff _ _ _).mpr (algCState_bloch_norm_sq sol hq g i).le

/-- `algCState sol q g` is a valid product state whenever `q ∈ [0, 1]`. -/
theorem isProductState_algCState {inst : TFIMInstance V} (sol : SocSdpSolution inst F)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (g : F) :
    IsProductState (algCState sol q g) :=
  isProductState_productState (isDensityMatrix_algCState_factor sol hq g)

/-- Algorithm C at `q = 0` coincides with Algorithm A (`main.tex:788, 849-852`). -/
theorem algCState_zero {inst : TFIMInstance V} (sol : SocSdpSolution inst F) (g : F) :
    algCState sol 0 g = algAState sol.u g := by
  rw [algCState, algAState_eq]
  congr 1; funext i
  simp

/-- Algorithm C at `q = 1` coincides with Algorithm B (`main.tex:788, 853-857`). -/
theorem algCState_one {inst : TFIMInstance V} (sol : SocSdpSolution inst F) (g : F) :
    algCState sol 1 g = algBState sol g := by
  rw [algCState, algBState_eq]
  congr 1; funext i
  simp

/-! ### Section 6, Lemma 10 (Field Lemma, `main.tex:792-808`) -/

/-- **Section 6, Lemma 10 (per-vertex)**: for every `q ∈ [0, 1]` and vertex `i`,
`Tr(Π_i^X ρ(q)) = (1 + q x_i) / 2` and `h_i Tr(Π_i^X ρ(q)) ≥ ((1 + q) / 2) · SDP_X[i]`. -/
theorem algC_projX (inst : TFIMInstance V) (sol : SocSdpSolution inst F)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (g : F) (i : V) :
    expectVal (algCState sol q g) (projX i) = (1 + q * sol.x i) / 2 ∧
      ((1 + q) / 2) * sdpFieldTerm inst sol i ≤
        inst.h i * expectVal (algCState sol q g) (projX i) := by
  have h1 : expectVal (algCState sol q g) (projX i) = (1 + q * sol.x i) / 2 := by
    rw [expectVal_projX (isProductState_algCState sol hq g).isDensityMatrix, algCState,
      expectVal_productState_pauliXAt (isDensityMatrix_algCState_factor sol hq g) i,
      expectVal_blochState_pauliX]
  refine ⟨h1, ?_⟩
  rw [h1, sdpFieldTerm_eq]
  have hx := (sol.x_mem i).2
  have hh := inst.h_nonneg i
  have hpoly : 0 ≤ (1 - q) * (1 - sol.x i) := mul_nonneg (by linarith [hq.2]) (by linarith)
  have hbase : ((1 + q) / 2) * ((1 + sol.x i) / 2) ≤ (1 + q * sol.x i) / 2 := by linarith
  nlinarith

/-- **Section 6, Lemma 10 (summed)**: the total field contribution of Algorithm C is at least
`((1 + q) / 2) · SDP_X` deterministically for every Gaussian sample `g`. -/
theorem algC_field_contribution (inst : TFIMInstance V) (sol : SocSdpSolution inst F)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (g : F) :
    ((1 + q) / 2) * sdpFieldObj inst sol ≤ expectVal (algCState sol q g) (hamiltonianX inst) := by
  rw [expectVal_hamiltonianX, sdpFieldObj_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ (algC_projX inst sol hq g i).2

/-! ### Section 6, Lemma 11 (Ising Lemma, `main.tex:812-847`) -/

/-- Pointwise formula for `Tr(Π_{ij}^Z ρ(q)(g))` on an edge `{i, j}`. -/
theorem algC_projZ_eq (inst : TFIMInstance V) (sol : SocSdpSolution inst F)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (g : F) {i j : V} (hij : s(i, j) ∈ inst.edges) :
    expectVal (algCState sol q g) (projZ (inst.J s(i, j)) s(i, j)) =
      (1 - inst.J s(i, j) *
        (Real.sqrt (1 - (q * sol.x i) ^ 2) * Real.sqrt (1 - (q * sol.x j) ^ 2) *
          (hyperplaneSign sol.u g i * hyperplaneSign sol.u g j))) / 2 := by
  have hne : i ≠ j := by simpa using inst.loopless _ hij
  rw [expectVal_projZ (isProductState_algCState sol hq g).isDensityMatrix, pauliZZ_mk, algCState,
    expectVal_productState_pauliZAt_mul (isDensityMatrix_algCState_factor sol hq g) hne,
    expectVal_blochState_pauliZ, expectVal_blochState_pauliZ]
  ring

/-- Integrability of `g ↦ Tr(Π_e^Z ρ(q)(g))` under any finite measure. -/
theorem integrable_algC_projZ [MeasurableSpace F] [BorelSpace F]
    (inst : TFIMInstance V) (sol : SocSdpSolution inst F) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {e : Sym2 V} (he : e ∈ inst.edges) (μ : Measure F) [IsFiniteMeasure μ] :
    Integrable (fun g ↦ expectVal (algCState sol q g) (projZ (inst.J e) e)) μ := by
  induction e using Sym2.ind with
  | _ i j =>
    simp_rw [algC_projZ_eq inst sol hq _ he]
    exact ((integrable_const (1 : ℝ)).sub
      (((integrable_hyperplaneSign_mul sol.u i j μ).const_mul _).const_mul _)).div_const 2

/-- Integrability of `g ↦ ⟨H_Z⟩_{ρ(q)(g)}` under any finite measure. -/
theorem integrable_expectVal_algCState_hamiltonianZ [MeasurableSpace F] [BorelSpace F]
    (inst : TFIMInstance V) (sol : SocSdpSolution inst F) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (μ : Measure F) [IsFiniteMeasure μ] :
    Integrable (fun g ↦ expectVal (algCState sol q g) (hamiltonianZ inst)) μ := by
  simp_rw [expectVal_hamiltonianZ]
  exact integrable_finsetSum inst.edges fun e he ↦
    (integrable_algC_projZ inst sol hq he μ).const_mul (inst.w e)

/-- Integrability of `g ↦ ⟨H_TFIM'⟩_{ρ(q)(g)}` under any finite measure. -/
theorem integrable_expectVal_algCState [MeasurableSpace F] [BorelSpace F]
    (inst : TFIMInstance V) (sol : SocSdpSolution inst F) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (μ : Measure F) [IsFiniteMeasure μ] :
    Integrable (fun g ↦ expectVal (algCState sol q g) (hamiltonianTFIM' inst)) μ := by
  have hXconst : ∀ g, expectVal (algCState sol q g) (hamiltonianX inst) =
      ∑ i, inst.h i * ((1 + q * sol.x i) / 2) := fun g ↦ by
    rw [expectVal_hamiltonianX]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(algC_projX inst sol hq g i).1]
  simp_rw [expectVal_hamiltonianTFIM', hXconst]
  exact (integrable_expectVal_algCState_hamiltonianZ inst sol hq μ).add (integrable_const _)

/-- Expected Ising projector value for Algorithm C (`main.tex:832`):
`E[Tr(Π_{ij}^Z ρ(q))] = (1 + α_i(q) α_j(q) K(t_{ij})) / 2`. -/
theorem algC_edge_expectation [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (inst : TFIMInstance V) (sol : SocSdpSolution inst F) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {i j : V} (hij : s(i, j) ∈ inst.edges) :
    ∫ g, expectVal (algCState sol q g) (projZ (inst.J s(i, j)) s(i, j)) ∂stdGaussian F =
      (1 + Real.sqrt (1 - (q * sol.x i) ^ 2) * Real.sqrt (1 - (q * sol.x j) ^ 2) *
        grothendieckK (sdpEdgeT inst sol s(i, j))) / 2 := by
  simp_rw [algC_projZ_eq inst sol hq _ hij]
  rw [integral_div, integral_sub (integrable_const 1)
    (((integrable_hyperplaneSign_mul sol.u i j (stdGaussian F)).const_mul _).const_mul _),
    integral_const_mul, integral_const_mul, grothendieck_identity sol.norm_u i j]
  simp only [integral_const, probReal_univ, one_smul]
  have hK : -inst.J s(i, j) * grothendieckK ⟪sol.u i, sol.u j⟫ =
      grothendieckK (sdpEdgeT inst sol s(i, j)) := by
    rw [sdpEdgeT_mk]
    rcases inst.J_sign _ hij with hJ | hJ <;> simp [hJ, grothendieckK_neg]
  have hmul : -inst.J s(i, j) *
      (Real.sqrt (1 - (q * sol.x i) ^ 2) * Real.sqrt (1 - (q * sol.x j) ^ 2) *
        grothendieckK ⟪sol.u i, sol.u j⟫) =
      Real.sqrt (1 - (q * sol.x i) ^ 2) * Real.sqrt (1 - (q * sol.x j) ^ 2) *
        grothendieckK (sdpEdgeT inst sol s(i, j)) := by
    calc -inst.J s(i, j) *
          (Real.sqrt (1 - (q * sol.x i) ^ 2) * Real.sqrt (1 - (q * sol.x j) ^ 2) *
            grothendieckK ⟪sol.u i, sol.u j⟫)
        = Real.sqrt (1 - (q * sol.x i) ^ 2) * Real.sqrt (1 - (q * sol.x j) ^ 2) *
            (-inst.J s(i, j) * grothendieckK ⟪sol.u i, sol.u j⟫) := by ring
      _ = _ := by rw [hK]
  linarith

/-- Lower bound on `α_i(q) α_j(q)` from the SOC anticommutation constraint (`main.tex:836-840`):
`(1 - q²) + q² t_{ij}² ≤ α_i(q) α_j(q)`. -/
theorem alphaC_mul_ge (inst : TFIMInstance V) (sol : SocSdpSolution inst F)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) {i j : V} (hij : s(i, j) ∈ inst.edges) :
    (1 - q ^ 2) + q ^ 2 * sdpEdgeT inst sol s(i, j) ^ 2 ≤
      Real.sqrt (1 - (q * sol.x i) ^ 2) * Real.sqrt (1 - (q * sol.x j) ^ 2) := by
  have hji : s(j, i) ∈ inst.edges := by simpa [Sym2.eq_swap] using hij
  have hsi : sol.x i ^ 2 + ⟪sol.u i, sol.u j⟫ ^ 2 ≤ 1 := sol.soc hij
  have hsj : sol.x j ^ 2 + ⟪sol.u j, sol.u i⟫ ^ 2 ≤ 1 := sol.soc hji
  rw [real_inner_comm] at hsj
  have ht_sq : sdpEdgeT inst sol s(i, j) ^ 2 = ⟪sol.u i, sol.u j⟫ ^ 2 := by
    rw [sdpEdgeT_mk, mul_pow, neg_sq, inst.J_sq hij, one_mul]
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
  have h1q2 : 0 ≤ 1 - q ^ 2 := by nlinarith [hq.1, hq.2]
  have hrad_nn : 0 ≤ (1 - q ^ 2) + q ^ 2 * sdpEdgeT inst sol s(i, j) ^ 2 := by positivity
  have hi : (1 - q ^ 2) + q ^ 2 * sdpEdgeT inst sol s(i, j) ^ 2 ≤ 1 - (q * sol.x i) ^ 2 := by
    rw [ht_sq, mul_pow]; nlinarith
  have hj : (1 - q ^ 2) + q ^ 2 * sdpEdgeT inst sol s(i, j) ^ 2 ≤ 1 - (q * sol.x j) ^ 2 := by
    rw [ht_sq, mul_pow]; nlinarith
  have hprod := mul_le_mul (Real.sqrt_le_sqrt hi) (Real.sqrt_le_sqrt hj)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rwa [Real.mul_self_sqrt hrad_nn] at hprod

/-- **Section 6, Lemma 11 (per-edge, `main.tex:812-847`)**: for every `q ∈ [0, 1]` and edge
`e ∈ E`, `E[w_e Tr(Π_e^Z ρ(q))] ≥ β(q) · SDP_E[e]`. -/
theorem algC_edge_contribution [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (inst : TFIMInstance V) (sol : SocSdpSolution inst F) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {e : Sym2 V} (he : e ∈ inst.edges) :
    betaParam q * sdpEdgeTerm inst sol e ≤
      ∫ g, inst.w e * expectVal (algCState sol q g) (projZ (inst.J e) e) ∂stdGaussian F := by
  rw [integral_const_mul, sdpEdgeTerm_eq]
  have hw := inst.w_nonneg e he
  suffices hunw : betaParam q * ((1 + sdpEdgeT inst sol e) / 2) ≤
      ∫ g, expectVal (algCState sol q g) (projZ (inst.J e) e) ∂stdGaussian F by
    nlinarith
  induction e using Sym2.ind with
  | _ i j =>
    rw [algC_edge_expectation inst sol hq he]
    set t : ℝ := sdpEdgeT inst sol s(i, j)
    have ht := sdpEdgeT_mem_Icc inst sol he
    rcases le_or_gt 0 t with ht0 | ht0
    · have hK0 : 0 ≤ grothendieckK t := grothendieckK_nonneg ht0
      have hα := alphaC_mul_ge inst sol hq he
      have hβ := betaParam_le_ratioC hq ⟨ht0, ht.2⟩
      rw [ratioC_eq, le_div_iff₀ (by linarith)] at hβ
      have hmul := mul_le_mul_of_nonneg_right hα hK0
      linarith
    · have hK0 : grothendieckK t ≤ 0 := grothendieckK_nonpos ht0.le
      have hself : t ≤ grothendieckK t := self_le_grothendieckK ht.1 ht0.le
      have hαi : Real.sqrt (1 - (q * sol.x i) ^ 2) ≤ 1 :=
        Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (q * sol.x i)])
      have hαj : Real.sqrt (1 - (q * sol.x j) ^ 2) ≤ 1 :=
        Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (q * sol.x j)])
      have hα1 : Real.sqrt (1 - (q * sol.x i) ^ 2) * Real.sqrt (1 - (q * sol.x j) ^ 2) ≤ 1 := by
        have := mul_le_mul hαi hαj (Real.sqrt_nonneg _) zero_le_one
        linarith
      have hmul : grothendieckK t ≤
          Real.sqrt (1 - (q * sol.x i) ^ 2) * Real.sqrt (1 - (q * sol.x j) ^ 2) *
            grothendieckK t := by
        nlinarith
      have hβ1 : betaParam q ≤ 1 := betaParam_le_one hq
      have hpos : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
      nlinarith

/-- **Section 6, Lemma 11 (summed)**: the total expected Ising contribution of Algorithm C
is at least `β(q) · SDP_E`. -/
theorem algC_total_edge_contribution [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (inst : TFIMInstance V) (sol : SocSdpSolution inst F) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    betaParam q * sdpEdgeObj inst sol ≤
      ∫ g, expectVal (algCState sol q g) (hamiltonianZ inst) ∂stdGaussian F := by
  simp_rw [expectVal_hamiltonianZ]
  rw [integral_finsetSum inst.edges fun e he ↦
    (integrable_algC_projZ inst sol hq he (stdGaussian F)).const_mul (inst.w e),
    sdpEdgeObj_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun e he ↦ algC_edge_contribution inst sol hq he

/-- Combined expected guarantee for Algorithm C at any parameter `q ∈ [0, 1]`:
`E[Tr(H_TFIM' ρ(q))] ≥ β(q) · SDP_E + ((1 + q) / 2) · SDP_X`. -/
theorem algC_approx [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (inst : TFIMInstance V) (sol : SocSdpSolution inst F) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    betaParam q * sdpEdgeObj inst sol + ((1 + q) / 2) * sdpFieldObj inst sol ≤
      ∫ g, expectVal (algCState sol q g) (hamiltonianTFIM' inst) ∂stdGaussian F := by
  have hXconst : ∀ g, expectVal (algCState sol q g) (hamiltonianX inst) =
      ∑ i, inst.h i * ((1 + q * sol.x i) / 2) := fun g ↦ by
    rw [expectVal_hamiltonianX]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(algC_projX inst sol hq g i).1]
  simp_rw [expectVal_hamiltonianTFIM', hXconst]
  rw [integral_add
    (integrable_expectVal_algCState_hamiltonianZ inst sol hq (stdGaussian F))
    (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  have hE := algC_total_edge_contribution inst sol hq
  have hF := algC_field_contribution inst sol hq 0
  rw [hXconst 0] at hF
  linarith

end AlgCSection

/-! ### Monotonicity, Continuity, and Unique Optimal Root `q*` of `β(q) = (1 + q) / 2` -/

/-- `q ↦ β(q)` is antitone (non-increasing) on `[0, 1]`. -/
theorem antitoneOn_betaParam : AntitoneOn betaParam (Set.Icc (0 : ℝ) 1) := by
  intro q₁ hq₁ q₂ hq₂ hle
  obtain ⟨t₁, ht₁, _, hEq₁⟩ := exists_isMinOn_ratioC hq₁
  rw [← hEq₁]
  refine (betaParam_le_ratioC hq₂ ht₁).trans ?_
  rw [ratioC_eq, ratioC_eq]
  refine div_le_div_of_nonneg_right ?_ (by linarith [ht₁.1])
  have hK : 0 ≤ grothendieckK t₁ := grothendieckK_nonneg ht₁.1
  have ht2 : 0 ≤ 1 - t₁ ^ 2 := by nlinarith [ht₁.1, ht₁.2]
  have hq2 : q₁ ^ 2 ≤ q₂ ^ 2 := by nlinarith [hq₁.1]
  have hcoeff : (1 - q₂ ^ 2) + q₂ ^ 2 * t₁ ^ 2 ≤ (1 - q₁ ^ 2) + q₁ ^ 2 * t₁ ^ 2 := by nlinarith
  nlinarith

/-- Uniform `2`-Lipschitz bound `|β(q₁) - β(q₂)| ≤ 2 |q₁ - q₂|` on `[0, 1]`. -/
theorem abs_betaParam_sub_le {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1)
    (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1) :
    |betaParam q₁ - betaParam q₂| ≤ 2 * |q₁ - q₂| := by
  have hdiff_ratio : ∀ a b t, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      t ∈ Set.Icc (0 : ℝ) 1 → ratioC a t - ratioC b t ≤ 2 * |a - b| := by
    intro a b t ha hb ht
    rw [ratioC_eq, ratioC_eq]
    have hfac : (1 + ((1 - a ^ 2) + a ^ 2 * t ^ 2) * grothendieckK t) / (1 + t) -
        (1 + ((1 - b ^ 2) + b ^ 2 * t ^ 2) * grothendieckK t) / (1 + t) =
        (b ^ 2 - a ^ 2) * ((1 - t ^ 2) * grothendieckK t / (1 + t)) := by
      field_simp; ring
    rw [hfac]
    have hK0 : 0 ≤ grothendieckK t := grothendieckK_nonneg ht.1
    have hK1 : grothendieckK t ≤ 1 := (grothendieckK_le_self ht.1 ht.2).trans ht.2
    have ht1 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have ht2 : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
    have hfrac0 : 0 ≤ (1 - t ^ 2) * grothendieckK t / (1 + t) :=
      div_nonneg (mul_nonneg ht1 hK0) (by linarith [ht.1])
    have hfrac1 : (1 - t ^ 2) * grothendieckK t / (1 + t) ≤ 1 := by
      rw [div_le_one (by linarith [ht.1])]
      have hprod : (1 - t ^ 2) * grothendieckK t ≤ 1 := by nlinarith
      linarith [ht.1]
    have hab : |b ^ 2 - a ^ 2| ≤ 2 * |a - b| := by
      have hsq : b ^ 2 - a ^ 2 = -(a - b) * (a + b) := by ring
      have hab_nn : 0 ≤ a + b := by linarith [ha.1, hb.1]
      rw [hsq, abs_mul, abs_neg, abs_of_nonneg hab_nn]
      have hab_le : a + b ≤ 2 := by linarith [ha.2, hb.2]
      nlinarith [abs_nonneg (a - b)]
    calc (b ^ 2 - a ^ 2) * ((1 - t ^ 2) * grothendieckK t / (1 + t))
        ≤ |b ^ 2 - a ^ 2| * ((1 - t ^ 2) * grothendieckK t / (1 + t)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hfrac0
      _ ≤ |b ^ 2 - a ^ 2| * 1 := mul_le_mul_of_nonneg_left hfrac1 (abs_nonneg _)
      _ = |b ^ 2 - a ^ 2| := mul_one _
      _ ≤ 2 * |a - b| := hab
  obtain ⟨t₁, ht₁, _, hEq₁⟩ := exists_isMinOn_ratioC hq₁
  obtain ⟨t₂, ht₂, _, hEq₂⟩ := exists_isMinOn_ratioC hq₂
  rw [abs_le]
  constructor
  · have h := hdiff_ratio q₂ q₁ t₁ hq₂ hq₁ ht₁
    have hle := betaParam_le_ratioC hq₂ ht₁
    rw [abs_sub_comm] at h
    linarith
  · have h := hdiff_ratio q₁ q₂ t₂ hq₁ hq₂ ht₂
    have hle := betaParam_le_ratioC hq₁ ht₂
    linarith

/-- `q ↦ β(q)` is continuous on `[0, 1]`. -/
theorem continuousOn_betaParam : ContinuousOn betaParam (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro q hq ε hε
  refine ⟨ε / 2, by linarith, fun q' hq' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |betaParam q' - betaParam q| ≤ 2 * |q' - q| := abs_betaParam_sub_le hq' hq
    _ < 2 * (ε / 2) := by linarith
    _ = ε := by ring

/-- There exists a unique `q ∈ [0, 1]` solving `β(q) = (1 + q) / 2`. -/
theorem existsUnique_interpRoot :
    ∃! q ∈ Set.Icc (0 : ℝ) 1, betaParam q = (1 + q) / 2 := by
  let D : ℝ → ℝ := fun q ↦ betaParam q - (1 + q) / 2
  have hD_cont : ContinuousOn D (Set.Icc (0 : ℝ) 1) :=
    continuousOn_betaParam.sub (by fun_prop)
  have hD0 : 0 < D 0 := by
    simp only [D, betaParam_zero]; linarith [lt_alphaGW]
  have hD1 : D 1 < 0 := by
    simp only [D, betaParam_one]; linarith [betaConst_lt]
  have hmem : (0 : ℝ) ∈ Set.Icc (D 1) (D 0) := ⟨hD1.le, hD0.le⟩
  obtain ⟨q, hq, hDq⟩ := intermediate_value_Icc' zero_le_one hD_cont hmem
  have hDq' : betaParam q = (1 + q) / 2 := by dsimp only [D] at hDq; linarith
  refine ⟨q, ⟨hq, hDq'⟩, ?_⟩
  rintro q' ⟨hq', hEq'⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti := antitoneOn_betaParam hq' hq hlt.le
    linarith
  · have hanti := antitoneOn_betaParam hq hq' hgt.le
    linarith

/-- The unique root `q* ∈ [0, 1]` of `β(q) = (1 + q) / 2` (`main.tex:867`). -/
noncomputable def qStar : ℝ :=
  Classical.choose existsUnique_interpRoot

/-- `q* ∈ [0, 1]`. -/
theorem qStar_mem_Icc : qStar ∈ Set.Icc (0 : ℝ) 1 :=
  (Classical.choose_spec existsUnique_interpRoot).1.1

/-- `β(q*) = (1 + q*) / 2`. -/
theorem betaParam_qStar_eq : betaParam qStar = (1 + qStar) / 2 :=
  (Classical.choose_spec existsUnique_interpRoot).1.2

/-- Uniqueness characterization of `q*`. -/
theorem eq_qStar_of_betaParam_eq {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hEq : betaParam q = (1 + q) / 2) : q = qStar :=
  (Classical.choose_spec existsUnique_interpRoot).2 q ⟨hq, hEq⟩

/-- Certified bounds `0.6312 < q* < 0.6313` (`main.tex:788, 867`). -/
theorem qStar_bounds : (0.6312 : ℝ) < qStar ∧ qStar < 0.6313 := by
  have hlo : (6312 / 10000 : ℝ) < qStar := by
    by_contra hle
    push Not at hle
    have hanti := antitoneOn_betaParam qStar_mem_Icc ⟨by norm_num, by norm_num⟩ hle
    have h6312 := lt_betaParam_6312
    have hEq := betaParam_qStar_eq
    linarith
  have hhi : qStar < 6313 / 10000 := by
    by_contra hge
    push Not at hge
    have hanti := antitoneOn_betaParam ⟨by norm_num, by norm_num⟩ qStar_mem_Icc hge
    have h6313 := betaParam_6313_lt
    have hEq := betaParam_qStar_eq
    linarith
  constructor <;> norm_num at hlo hhi ⊢ <;> linarith

/-- Certified bounds `0.8156 < β(q*) < 0.81565` (`main.tex:788, 867`). -/
theorem betaParam_qStar_bounds : (0.8156 : ℝ) < betaParam qStar ∧ betaParam qStar < 0.81565 := by
  rw [betaParam_qStar_eq]
  have ⟨h1, h2⟩ := qStar_bounds
  constructor <;> linarith

/-! ### Theorem 5 (`interp-opt`, `main.tex:866-868`) -/

section Theorem5

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Theorem 5 (`interp-opt`, SDP form)**: Algorithm C with `q = q*` achieves expected energy
at least `β(q*) · SDP` for any feasible SOC-SDP solution `sol`. -/
theorem interp_opt_expected_sdp [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (inst : TFIMInstance V) (sol : SocSdpSolution inst F) :
    betaParam qStar * sdpObj inst sol ≤
      ∫ g, expectVal (algCState sol qStar g) (hamiltonianTFIM' inst) ∂stdGaussian F := by
  have h := algC_approx inst sol qStar_mem_Icc
  rw [← betaParam_qStar_eq, ← mul_add, ← sdpObj_eq] at h
  exact h

/-- **Theorem 5 (`interp-opt`, `main.tex:866-868`, expected guarantee against `OPT`)**: running
Algorithm C at `q*` on an optimal SOC-SDP solution achieves expected energy at least
`β(q*) · OPT` (with `β(q*) ∈ (0.8156, 0.81565)`). -/
theorem interp_opt_expected_approx (inst : TFIMInstance V) :
    ∃ sol : SocSdpSolution inst (EuclideanSpace ℝ V),
      betaParam qStar * tfimOpt inst ≤
        ∫ g, expectVal (algCState sol qStar g) (hamiltonianTFIM' inst)
          ∂stdGaussian (EuclideanSpace ℝ V) := by
  obtain ⟨sol, hsol⟩ := exists_optimal_socSdpSolution inst
  refine ⟨sol, ?_⟩
  have hβ0 : 0 ≤ betaParam qStar := le_trans (by norm_num) betaParam_qStar_bounds.1.le
  calc betaParam qStar * tfimOpt inst
      ≤ betaParam qStar * sdpOpt inst := mul_le_mul_of_nonneg_left (tfimOpt_le_sdpOpt inst) hβ0
    _ = betaParam qStar * sdpObj inst sol := by rw [hsol]
    _ ≤ _ := interp_opt_expected_sdp inst sol

/-- **Theorem 5 (`interp-opt`, deterministic product-state guarantee)**: for every TFIM instance
there exists a product state achieving energy at least `β(q*) · OPT` (`β(q*) > 0.8156`). -/
theorem interp_opt_approx (inst : TFIMInstance V) :
    ∃ ρ : Matrix (V → Bool) (V → Bool) ℂ,
      IsProductState ρ ∧ betaParam qStar * tfimOpt inst ≤ expectVal ρ (hamiltonianTFIM' inst) := by
  obtain ⟨sol, hsol⟩ := interp_opt_expected_approx inst
  obtain ⟨g, hg⟩ := exists_integral_le
    (integrable_expectVal_algCState inst sol qStar_mem_Icc (stdGaussian (EuclideanSpace ℝ V)))
  exact ⟨algCState sol qStar g, isProductState_algCState sol qStar_mem_Icc g, hsol.trans hg⟩

end Theorem5

/-! ### Minimax Optimality of Fixed `q*` (`main.tex:870-876`) -/

/-- Balancing objective `Q(p, q) = p · β(q) + (1 - p) · (1 + q) / 2` (`main.tex:861`). -/
noncomputable def interpQ (p q : ℝ) : ℝ :=
  p * betaParam q + (1 - p) * ((1 + q) / 2)

/-- Formula for `interpQ p q`. -/
theorem interpQ_eq (p q : ℝ) : interpQ p q = p * betaParam q + (1 - p) * ((1 + q) / 2) := by rfl

/-- **Minimax optimality (`main.tex:870-876`, saddle-point form)**: there exists an edge fraction
`p* ∈ [0, 1]` such that `Q(p*, q) ≤ β(q*)` for all `q ∈ [0, 1]`, while `Q(p, q*) = β(q*)` for
all `p ∈ [0, 1]`. Hence choosing `q` adaptively based on `p` gives no worst-case advantage. -/
theorem minimax_no_advantage :
    ∃ pStar ∈ Set.Icc (0 : ℝ) 1,
      (∀ q ∈ Set.Icc (0 : ℝ) 1, interpQ pStar q ≤ betaParam qStar) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1, interpQ p qStar = betaParam qStar) := by
  obtain ⟨tStar, htStar, _, hEq⟩ := exists_isMinOn_ratioC qStar_mem_Icc
  set B : ℝ := (1 - tStar ^ 2) * grothendieckK tStar / (1 + tStar)
  have hB0 : 0 ≤ B := div_nonneg
    (mul_nonneg (by nlinarith [htStar.1, htStar.2]) (grothendieckK_nonneg htStar.1))
    (by linarith [htStar.1])
  have hq0 : 0 ≤ qStar := qStar_mem_Icc.1
  have hden : 0 < 1 / 2 + 2 * qStar * B := by nlinarith
  set pStar : ℝ := (1 / 2) / (1 / 2 + 2 * qStar * B)
  have hp0 : 0 ≤ pStar := div_nonneg (by norm_num) hden.le
  have hp1 : pStar ≤ 1 := by
    rw [div_le_one hden]; nlinarith
  have hbalance : (1 - pStar) * (1 / 2) = pStar * (2 * qStar * B) := by
    have h1 : (1 - pStar) * (1 / 2 + 2 * qStar * B) = 2 * qStar * B := by
      simp only [pStar]; rw [sub_mul, one_mul, div_mul_cancel₀ _ hden.ne']; ring
    have h2 : pStar * (1 / 2 + 2 * qStar * B) = 1 / 2 := by
      simp only [pStar]; exact div_mul_cancel₀ _ hden.ne'
    apply mul_right_cancel₀ hden.ne'
    calc (1 - pStar) * (1 / 2) * (1 / 2 + 2 * qStar * B)
        = ((1 - pStar) * (1 / 2 + 2 * qStar * B)) * (1 / 2) := by ring
      _ = (2 * qStar * B) * (1 / 2) := by rw [h1]
      _ = (1 / 2) * (2 * qStar * B) := by ring
      _ = (pStar * (1 / 2 + 2 * qStar * B)) * (2 * qStar * B) := by rw [h2]
      _ = pStar * (2 * qStar * B) * (1 / 2 + 2 * qStar * B) := by ring
  refine ⟨pStar, ⟨hp0, hp1⟩, ?_, ?_⟩
  · intro q hq
    have hβ_le : betaParam q ≤ ratioC q tStar := betaParam_le_ratioC hq htStar
    have hquad : ratioC q tStar =
        ratioC qStar tStar - 2 * qStar * B * (q - qStar) - B * (q - qStar) ^ 2 := by
      simp only [ratioC_eq, B]
      have htpos : (1 + tStar : ℝ) ≠ 0 := by linarith [htStar.1]
      field_simp
      ring
    have hlin : betaParam q ≤ betaParam qStar - 2 * qStar * B * (q - qStar) := by
      have hsq : 0 ≤ B * (q - qStar) ^ 2 := mul_nonneg hB0 (sq_nonneg _)
      linarith
    rw [interpQ_eq]
    have hq_id : (1 + q) / 2 = betaParam qStar + (1 / 2) * (q - qStar) := by
      rw [betaParam_qStar_eq]; ring
    rw [hq_id]
    have h1 : pStar * betaParam q ≤
        pStar * (betaParam qStar - 2 * qStar * B * (q - qStar)) :=
      mul_le_mul_of_nonneg_left hlin hp0
    have h2 : pStar * (betaParam qStar - 2 * qStar * B * (q - qStar)) +
        (1 - pStar) * (betaParam qStar + (1 / 2) * (q - qStar)) = betaParam qStar := by
      calc _ = betaParam qStar +
            ((1 - pStar) * (1 / 2) - pStar * (2 * qStar * B)) * (q - qStar) := by ring
        _ = betaParam qStar := by rw [hbalance]; ring
    linarith
  · intro p _
    rw [interpQ_eq, betaParam_qStar_eq]
    ring

/-- **Minimax optimality (`main.tex:871-875`, explicit `inf-sup` value)**:
`δ = inf_{p ∈ [0, 1]} sup_{q ∈ [0, 1]} Q(p, q) = β(q*)`. -/
theorem minimax_delta_eq :
    sInf ((fun p ↦ sSup (interpQ p '' Set.Icc (0 : ℝ) 1)) '' Set.Icc (0 : ℝ) 1) =
      betaParam qStar := by
  obtain ⟨pStar, hpStar, hmax, hflat⟩ := minimax_no_advantage
  have hQ_bdd : ∀ p ∈ Set.Icc (0 : ℝ) 1, BddAbove (interpQ p '' Set.Icc (0 : ℝ) 1) := by
    intro p hp
    refine ⟨1, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    rw [interpQ_eq]
    have hβ1 : betaParam q ≤ 1 := betaParam_le_one hq
    have hq1 : (1 + q) / 2 ≤ 1 := by linarith [hq.2]
    nlinarith [hp.1, hp.2]
  have hsup_ge : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      betaParam qStar ≤ sSup (interpQ p '' Set.Icc (0 : ℝ) 1) := fun p hp ↦ by
    rw [← hflat p hp]
    exact le_csSup (hQ_bdd p hp) ⟨qStar, qStar_mem_Icc, rfl⟩
  have hsup_pStar : sSup (interpQ pStar '' Set.Icc (0 : ℝ) 1) ≤ betaParam qStar := by
    refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hmax q hq
  apply le_antisymm
  · have hbdd : BddBelow
        ((fun p ↦ sSup (interpQ p '' Set.Icc (0 : ℝ) 1)) '' Set.Icc (0 : ℝ) 1) := by
      refine ⟨betaParam qStar, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact hsup_ge p hp
    have hmem : sSup (interpQ pStar '' Set.Icc (0 : ℝ) 1) ∈
        (fun p ↦ sSup (interpQ p '' Set.Icc (0 : ℝ) 1)) '' Set.Icc (0 : ℝ) 1 :=
      ⟨pStar, hpStar, rfl⟩
    exact (csInf_le hbdd hmem).trans hsup_pStar
  · refine le_csInf ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hsup_ge p hp

end Papers.arxiv_2601_13106
