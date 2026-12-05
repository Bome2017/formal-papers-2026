module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yue, "Linear hereditary
   quasirandomness", arXiv:2610.39317, https://arxiv.org/abs/2610.39317. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39317.Polarization
public import Papers.arxiv_2610_39317.PatternConditioning
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Degree Variance, Selected-Edge Maps, and Marginal Bounds

Spanning subgraphs `F_J`, the degree-variance estimate (`lem:generaldegree`), the selected-edge
map `\mathcal{B}_{F;b,c;e}^U`, and cut-norm / two-root representability bounds for
`\mathcal{B}_{F;b,c;e}^U`, `\mathcal{R}_x`, `\mathcal{R}_y`, and `\mathcal{J}` (`lem:mapbounds`)
from Section 3 of Jun Yue's *"Linear hereditary quasirandomness"* (`arXiv:2610.39317`).

## Main declarations

* `Papers.«arxiv-2610.39317».spanningSubgraph`: Spanning subgraph `F_J = (V, J)` of `J`.
* `Papers.«arxiv-2610.39317».degreeDeviation`, `Papers.«arxiv-2610.39317».degreeVariance`,
  `Papers.«arxiv-2610.39317».generalDegreeConst`, `Papers.«arxiv-2610.39317».lemma_generaldegree`:
  Degree deviation `a = T_U 1`, variance `A_2 = \int a^2 d\mu`, and `lem:generaldegree`.
* `Papers.«arxiv-2610.39317».selectedEdgeMap`, `Papers.«arxiv-2610.39317».lemma_mapbounds`:
  Selected-edge map `\mathcal{B}_{F;b,c;e}^U X` and cut-norm / two-root bounds (`lem:mapbounds`).

## Source correspondence

Section 3.1 (`lem:generaldegree`) and Section 3.2 (`lem:mapbounds`) of
`linear_quasirandomness_clean.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2610_39317

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits

/-- Spanning subgraph `F_J = (V, J)` determined by an edge finset `J : Finset (Sym2 V)`. -/
def spanningSubgraph {V : Type*} (J : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (J : Set (Sym2 V))

theorem spanningSubgraph_def {V : Type*} (J : Finset (Sym2 V)) :
    spanningSubgraph J = SimpleGraph.fromEdgeSet (J : Set (Sym2 V)) := rfl

@[simp] theorem spanningSubgraph_adj {V : Type*} (J : Finset (Sym2 V)) (u v : V) :
    (spanningSubgraph J).Adj u v ↔ s(u, v) ∈ J ∧ u ≠ v := by
  rw [spanningSubgraph_def, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]

@[simp] theorem spanningSubgraph_empty {V : Type*} :
    spanningSubgraph (∅ : Finset (Sym2 V)) = ⊥ := by ext u v; simp

/-- If `J ⊆ H.edgeFinset`, then `spanningSubgraph J ≤ H`. -/
theorem spanningSubgraph_le_of_subset {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset) :
    spanningSubgraph J ≤ H := fun _ _ h ↦
  H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp (hJ ((spanningSubgraph_adj J _ _).mp h).1))

/-- If no element of `J` is diagonal, `(spanningSubgraph J).edgeFinset = J`. -/
theorem edgeFinset_spanningSubgraph_of_not_isDiag {V : Type*} [Fintype V] {J : Finset (Sym2 V)}
    (hJ : ∀ e ∈ J, ¬ e.IsDiag) [DecidableRel (spanningSubgraph J).Adj] :
    (spanningSubgraph J).edgeFinset = J := by
  ext e; rw [SimpleGraph.mem_edgeFinset, spanningSubgraph_def, SimpleGraph.edgeSet_fromEdgeSet,
    Set.mem_sdiff, Finset.mem_coe]
  exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, hJ e he⟩⟩

/-- For `J ⊆ H.edgeFinset`, `(spanningSubgraph J).edgeFinset = J`. -/
theorem edgeFinset_spanningSubgraph {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset)
    [DecidableRel (spanningSubgraph J).Adj] : (spanningSubgraph J).edgeFinset = J :=
  edgeFinset_spanningSubgraph_of_not_isDiag fun _e he ↦
    SimpleGraph.not_isDiag_of_mem_edgeSet H (SimpleGraph.mem_edgeFinset.mp (hJ he))

/-- Degree deviation `a = T_U \mathbf{1}` of a real kernel `U` on `(Ω, μ)`. -/
noncomputable def degreeDeviation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → Ω → ℝ) (x : Ω) : ℝ := kernelOp μ U (fun _ ↦ 1) x

theorem degreeDeviation_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → Ω → ℝ) (x : Ω) : degreeDeviation μ U x = kernelOp μ U (fun _ ↦ 1) x := rfl

/-- Explicit integral formula `(T_U \mathbf{1})(x) = \int U(x, y)\,d\mu(y)`. -/
theorem degreeDeviation_eq_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → Ω → ℝ) (x : Ω) : degreeDeviation μ U x = ∫ y, U x y ∂μ := by
  simp [degreeDeviation_def, kernelOp_def]

/-- Squared `L^2` norm `A_2 = \int a^2\,d\mu` of the degree deviation `a = T_U \mathbf{1}`. -/
noncomputable def degreeVariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → Ω → ℝ) : ℝ := ∫ x, (degreeDeviation μ U x) ^ 2 ∂μ

theorem degreeVariance_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → Ω → ℝ) : degreeVariance μ U = ∫ x, (degreeDeviation μ U x) ^ 2 ∂μ := rfl

/-- `degreeVariance` is always nonnegative. -/
theorem degreeVariance_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → Ω → ℝ) : 0 ≤ degreeVariance μ U := integral_nonneg fun _ ↦ sq_nonneg _

/-- If `|U| ≤ 1` pointwise on a finite probability space, then `|a(x)| ≤ 1`. -/
theorem abs_degreeDeviation_le_one {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {U : Ω → Ω → ℝ} (hUbdd : ∀ x y, |U x y| ≤ 1) (x : Ω) : |degreeDeviation μ U x| ≤ 1 :=
  (abs_kernelOp_le_integral_abs μ hUbdd (fun _ ↦ 1) x).trans <| by
    simp only [abs_one, integral_const, probReal_univ, smul_eq_mul, mul_one, le_rfl]

/-- For `W : Ω^2 → [0, 1]` and `U = W - p`, `degreeDeviation μ U x ≥ -p`. -/
theorem degreeDeviation_sub_const_ge {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Ω → Ω → ℝ} (hWbdd : ∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) (p : ℝ) (x : Ω) :
    -p ≤ degreeDeviation μ (fun u v ↦ W u v - p) x := by
  rw [degreeDeviation_eq_integral, integral_sub Integrable.of_finite Integrable.of_finite]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h0 : 0 ≤ ∫ y, W x y ∂μ := integral_nonneg fun y ↦ (hWbdd x y).1
  linarith

/-- Explicit degree-variance constant `C_H > 0` for a finite graph `H`. -/
noncomputable def generalDegreeConst {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : ℝ :=
  2 * (Fintype.card V : ℝ) * polarizationB (Fintype.card V) +
    (4 * ((Fintype.card V : ℝ) * (2 : ℝ) ^ H.edgeFinset.card)) ^ 2 / 4 + 1

theorem generalDegreeConst_def {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    generalDegreeConst H = 2 * (Fintype.card V : ℝ) * polarizationB (Fintype.card V) +
      (4 * ((Fintype.card V : ℝ) * (2 : ℝ) ^ H.edgeFinset.card)) ^ 2 / 4 + 1 := rfl

/-- `generalDegreeConst H` is strictly positive for every finite graph `H`. -/
theorem generalDegreeConst_pos {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    0 < generalDegreeConst H := by
  rw [generalDegreeConst_def]; have := polarizationB_nonneg (Fintype.card V); positivity

private lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 :=
  (abs_mul a b).trans_le ((mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))

private lemma abs_prod_le_one {ι : Type*} (s : Finset ι) (g : ι → ℝ) (hg : ∀ i ∈ s, |g i| ≤ 1) :
    |∏ i ∈ s, g i| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact abs_mul_le_one (hg i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma abs_kernelEdgeFactor_le {Ω V : Type*} {U : Ω → Ω → ℝ} (hUbdd : ∀ x y, |U x y| ≤ 1)
    (fn : V → Ω) (e : Sym2 V) : |kernelEdgeFactor U fn e| ≤ 1 := by
  rcases e with ⟨u, v⟩; rw [kernelEdgeFactor_mk, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [(abs_add_le (U (fn u) (fn v)) (U (fn v) (fn u))).trans
    (add_le_add (hUbdd _ _) (hUbdd _ _))]

private lemma kernelEdgeFactor_congr {Ω V : Type*} (U : Ω → Ω → ℝ) {x y : V → Ω} {e : Sym2 V}
    (h : ∀ v ∈ e, x v = y v) : kernelEdgeFactor U x e = kernelEdgeFactor U y e := by
  rcases e with ⟨a, b⟩; simp only [kernelEdgeFactor_mk, h a (by simp), h b (by simp)]

private lemma edgeFinset_map_eq {V W : Type*} [Fintype V] [Fintype W] (F : SimpleGraph V)
    [DecidableRel F.Adj] (ι : V ↪ W) [DecidableRel (F.map ι).Adj] :
    (F.map ι).edgeFinset = F.edgeFinset.map ι.sym2Map := by
  ext e; simp [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_map]

private lemma integral_fintype_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) :
    ∫ x, f x ∂μ = ∑ x : Ω, μ.real {x} * f x := by
  rw [integral_fintype Integrable.of_finite]; simp [smul_eq_mul]

private lemma integral_prod_fintype_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω × Ω → ℝ) :
    ∫ p, F p ∂(μ.prod μ) = ∑ x : Ω, ∑ y : Ω, μ.real {x} * μ.real {y} * F (x, y) := by
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_fintype_eq_sum, Finset.mul_sum, mul_assoc]

private lemma integral_pi_fintype_eq_sum {Ω ι : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : (ι → Ω) → ℝ) :
    ∫ x : ι → Ω, F x ∂(Measure.pi fun _ : ι ↦ μ) =
      ∑ x : ι → Ω, (∏ i : ι, μ.real {x i}) * F x := by
  rw [integral_fintype Integrable.of_finite]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-- Fubini factorization of a product of single-variable functions over `ι → Ω`. -/
theorem integral_pi_prod_eq_prod_integral {Ω ι : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : ι → Ω → ℝ) : ∫ x : ι → Ω, (∏ i : ι, h i (x i)) ∂(Measure.pi fun _ : ι ↦ μ) =
      ∏ i : ι, ∫ z : Ω, h i z ∂μ := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [integral_pi_fintype_eq_sum μ]; simp_rw [integral_fintype_eq_sum μ, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i z ↦ μ.real {z} * h i z).symm

private def splitTwoEquiv {Ω V : Type*} [DecidableEq V] {b c : V} (hbc : b ≠ c) :
    (Ω × Ω) × ({u : V // u ≠ b ∧ u ≠ c} → Ω) ≃ (V → Ω) where
  toFun q u := if hb : u = b then q.1.1 else if hc : u = c then q.1.2 else q.2 ⟨u, hb, hc⟩
  invFun x := ((x b, x c), fun u ↦ x u.1)
  left_inv := fun ⟨_, _⟩ ↦ by
    ext; · simp
    · simp [hbc.symm]
    · rename_i u; simp [u.2.1, u.2.2]
  right_inv x := by
    ext u; dsimp only
    by_cases hb : u = b; · subst hb; simp
    by_cases hc : u = c; · subst hc; simp [hb]
    simp [hb, hc]

private lemma prod_measureReal_splitTwoEquiv {Ω V : Type*} [MeasurableSpace Ω]
    [Fintype V] [DecidableEq V] (μ : Measure Ω) {b c : V} (hbc : b ≠ c)
    (x₀ y₀ : Ω) (z : {u : V // u ≠ b ∧ u ≠ c} → Ω) :
    (∏ u : V, μ.real {splitTwoEquiv hbc ((x₀, y₀), z) u}) =
      μ.real {x₀} * μ.real {y₀} * ∏ u : {u : V // u ≠ b ∧ u ≠ c}, μ.real {z u} := by
  set fn := splitTwoEquiv hbc ((x₀, y₀), z)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
    ← Finset.mul_prod_erase (Finset.univ.erase b) _
      (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_univ c⟩)]
  have hb : fn b = x₀ := by simp [fn, splitTwoEquiv]
  have hc : fn c = y₀ := by simp [fn, splitTwoEquiv, hbc.symm]
  rw [hb, hc, mul_assoc]; congr 2
  exact Finset.prod_bij (fun u hu ↦ ⟨u, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1,
    (Finset.mem_erase.mp hu).1⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun u _ ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2.2, Finset.mem_erase.mpr ⟨u.2.1,
      Finset.mem_univ _⟩⟩, Subtype.ext rfl⟩) fun u hu ↦ by
    simp [fn, splitTwoEquiv, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1,
      (Finset.mem_erase.mp hu).1]

/-- Testing `rootedTwoDensity μ F K b c` against `f` and `g` equals `weightedHomDensity` with
`f` at `b`, `g` at `c`, and `1` elsewhere. -/
theorem kernelTestIntegral_rootedTwoDensity {Ω V : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] [DecidableEq V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : SimpleGraph V) [DecidableRel F.Adj]
    (K : Ω → Ω → ℝ) {b c : V} (hbc : b ≠ c) (f g : Ω → ℝ) :
    kernelTestIntegral μ (rootedTwoDensity μ F K b c) f g =
      weightedHomDensity μ F K (Function.update (Function.update (fun _ ↦ 1) b f) c g) := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [kernelTestIntegral_def, integral_prod_fintype_eq_sum μ, weightedHomDensity_def,
    integral_pi_fintype_eq_sum μ, ← (splitTwoEquiv (Ω := Ω) hbc).sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun y₀ _ ↦ ?_
  rw [rootedTwoDensity_def, integral_pi_fintype_eq_sum μ, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  let fn := splitTwoEquiv (Ω := Ω) hbc ((x₀, y₀), z)
  have hprod : (∏ u : V, Function.update (Function.update (fun _ ↦ (1 : Ω → ℝ)) b f) c g u (fn u)) =
      f x₀ * g y₀ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b), Function.update_of_ne hbc,
      Function.update_self, ← Finset.mul_prod_erase (Finset.univ.erase b) _
        (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_univ c⟩), Function.update_self,
      Finset.prod_eq_one fun u hu ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hu),
          Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)),
          Pi.one_apply]]
    have hb : fn b = x₀ := by simp [fn, splitTwoEquiv]
    have hc : fn c = y₀ := by simp [fn, splitTwoEquiv, hbc.symm]
    rw [mul_one, hb, hc]
  have hfn_eq : (fun u ↦ if hv : u = b then x₀ else if hw : u = c then y₀ else z ⟨u, hv, hw⟩) =
      fn := rfl
  rw [hfn_eq, prod_measureReal_splitTwoEquiv μ hbc, hprod]; ring

/-- Rectangular integral of `rootedTwoDensity μ F K b c` over `A × B`. -/
theorem kernelRectIntegral_rootedTwoDensity {Ω V : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype V] [DecidableEq V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : SimpleGraph V) [DecidableRel F.Adj]
    (K : Ω → Ω → ℝ) {b c : V} (hbc : b ≠ c) (A B : Set Ω) :
    kernelRectIntegral μ (rootedTwoDensity μ F K b c) A B =
      weightedHomDensity μ F K
        (Function.update (Function.update (fun _ ↦ 1) b (A.indicator 1)) c (B.indicator 1)) := by
  rw [← kernelTestIntegral_indicator_one, kernelTestIntegral_rootedTwoDensity μ F K hbc]

section GeneralDegreeProof

variable {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

private lemma rootedOneDensity_add_const_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W U : Ω → Ω → ℝ) (p : ℝ)
    (hWU : ∀ x y, W x y = p + U x y) (v : V)
    [∀ J : Finset (Sym2 V), DecidableRel (spanningSubgraph J).Adj] (x₀ : Ω) :
    rootedOneDensity μ H W v x₀ = ∑ J ∈ H.edgeFinset.powerset,
      p ^ (H.edgeFinset.card - J.card) * rootedOneDensity μ (spanningSubgraph J) U v x₀ := by
  rw [rootedOneDensity_def]
  have hpoint : ∀ y : {u : V // u ≠ v} → Ω,
      (∏ e ∈ H.edgeFinset, kernelEdgeFactor W (fun u ↦ if h : u = v then x₀ else y ⟨u, h⟩) e) =
      ∑ J ∈ H.edgeFinset.powerset, p ^ (H.edgeFinset.card - J.card) *
        ∏ e ∈ J, kernelEdgeFactor U (fun u ↦ if h : u = v then x₀ else y ⟨u, h⟩) e := fun y ↦ by
    have hcongr : (∏ e ∈ H.edgeFinset,
        kernelEdgeFactor W (fun u ↦ if h : u = v then x₀ else y ⟨u, h⟩) e) =
        ∏ e ∈ H.edgeFinset,
          (kernelEdgeFactor U (fun u ↦ if h : u = v then x₀ else y ⟨u, h⟩) e + p) :=
      Finset.prod_congr rfl fun e _ ↦ by
        rcases e with ⟨a, b⟩; simp only [kernelEdgeFactor_mk, hWU]; ring
    rw [hcongr, Finset.prod_add]
    exact Finset.sum_congr rfl fun J hJ ↦ by
      rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hJ), mul_comm]
  simp_rw [hpoint]; rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_; rw [integral_const_mul, rootedOneDensity_def]; congr 1
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [edgeFinset_spanningSubgraph (Finset.mem_powerset.mp hJ)])

private lemma rootedOneDensity_spanningSubgraph_incident {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset)
    (v : V) (hv : ∀ e ∈ J, v ∈ e) [DecidableRel (spanningSubgraph J).Adj]
    {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x) (x₀ : Ω) :
    rootedOneDensity μ (spanningSubgraph J) U v x₀ = (degreeDeviation μ U x₀) ^ J.card := by
  let R := {u : V // u ≠ v}
  let S : Finset R := Finset.univ.filter (fun u : R ↦ s(v, u.1) ∈ J)
  have himg : S.image (fun u : R ↦ s(v, u.1)) = J := by
    ext e; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
    refine ⟨by rintro ⟨u, hu, rfl⟩; exact hu, fun he ↦ ?_⟩
    have hndiag := SimpleGraph.not_isDiag_of_mem_edgeSet H (SimpleGraph.mem_edgeFinset.mp (hJ he))
    rcases e with ⟨a, b⟩; have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hndiag
    rcases Sym2.mem_iff.mp (hv s(a, b) he) with rfl | rfl
    · exact ⟨⟨b, hab.symm⟩, he, rfl⟩
    · exact ⟨⟨a, hab⟩, by rwa [Sym2.eq_swap], Sym2.eq_swap⟩
  have hinj : Set.InjOn (fun u : R ↦ s(v, u.1)) S := fun u₁ _ u₂ _ heq ↦ by
    rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Subtype.ext h2
    · exact absurd h1.symm u₂.2
  have hedge_prod : ∀ y : R → Ω, (∏ e ∈ (spanningSubgraph J).edgeFinset,
        kernelEdgeFactor U (fun u ↦ if h : u = v then x₀ else y ⟨u, h⟩) e) =
      ∏ u : R, (if s(v, u.1) ∈ J then U x₀ (y u) else 1) := fun y ↦ by
    calc _ = ∏ e ∈ S.image (fun u : R ↦ s(v, u.1)),
            kernelEdgeFactor U (fun u ↦ if h : u = v then x₀ else y ⟨u, h⟩) e := by
          rw [edgeFinset_spanningSubgraph hJ, himg]
      _ = ∏ u ∈ S, U x₀ (y u) := (Finset.prod_image fun a ha b hb h ↦ hinj ha hb h).trans
          (Finset.prod_congr rfl fun u _ ↦ by rw [kernelEdgeFactor_mk_of_symm hUsymm]; simp [u.2])
      _ = _ := by rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  rw [rootedOneDensity_def]; simp_rw [hedge_prod]
  rw [integral_pi_prod_eq_prod_integral μ (fun (u : R) z ↦ if s(v, u.1) ∈ J then U x₀ z else 1)]
  have hterm : ∀ u : R, (∫ z : Ω, (if s(v, u.1) ∈ J then U x₀ z else 1) ∂μ) =
      if s(v, u.1) ∈ J then degreeDeviation μ U x₀ else 1 := fun u ↦ by
    by_cases hu : s(v, u.1) ∈ J <;> simp [hu, degreeDeviation_eq_integral]
  simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  exact congrArg ((degreeDeviation μ U x₀) ^ ·)
    (show S.card = J.card by rw [← himg, Finset.card_image_of_injOn hinj])

private lemma coercivity_term_ge {k : ℕ} (hk : 1 ≤ k) {p t : ℝ} (hp : 0 < p) (ht : -p ≤ t) :
    p ^ (k - 1) * t ^ 2 ≤ t * ((p + t) ^ k - p ^ k) := by
  have hgeom : ∀ n : ℕ, (p + t) ^ n - p ^ n =
      t * ∑ j ∈ Finset.range n, (p + t) ^ (n - 1 - j) * p ^ j := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      have hsum_step : (∑ x ∈ Finset.range m, (p + t) ^ (m + 1 - 1 - (x + 1)) * p ^ (x + 1)) =
          ∑ x ∈ Finset.range m, p * ((p + t) ^ (m - 1 - x) * p ^ x) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [show m + 1 - 1 - (x + 1) = m - 1 - x by omega, pow_succ]; ring
      rw [Finset.sum_range_succ', Nat.sub_zero, hsum_step, ← Finset.mul_sum, mul_add,
        show t * (p * ∑ x ∈ Finset.range m, (p + t) ^ (m - 1 - x) * p ^ x) =
          p * (t * ∑ x ∈ Finset.range m, (p + t) ^ (m - 1 - x) * p ^ x) by ring,
        ← ih, pow_zero, mul_one, Nat.add_sub_cancel]
      ring
  rw [hgeom k, ← mul_assoc, ← sq, mul_comm (p ^ (k - 1)) (t ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
  rw [show p ^ (k - 1) = (p + t) ^ (k - 1 - (k - 1)) * p ^ (k - 1) by
    rw [Nat.sub_self, pow_zero, one_mul]]
  exact Finset.single_le_sum (f := fun j ↦ (p + t) ^ (k - 1 - j) * p ^ j)
    (fun _ _ ↦ mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hp.le _))
    (Finset.mem_range.mpr (by omega))

private def doubleAtRootEmb {V : Type*} [DecidableEq V] (v : V) : V ↪ V ⊕ {u : V // u ≠ v} :=
  ⟨fun w ↦ if h : w = v then Sum.inl v else Sum.inr ⟨w, h⟩, fun a b hab ↦ by
    dsimp only at hab; by_cases ha : a = v <;> by_cases hb : b = v
    · exact ha.trans hb.symm
    · simp only [ha, hb, ↓reduceDIte] at hab; cases hab
    · simp only [ha, hb, ↓reduceDIte] at hab; cases hab
    · simp only [ha, hb, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq] at hab; exact hab⟩

@[simp] private lemma doubleAtRootEmb_apply {V : Type*} [DecidableEq V] (v w : V) :
    doubleAtRootEmb v w = if h : w = v then Sum.inl v else Sum.inr ⟨w, h⟩ := rfl

private lemma abs_integral_mul_rootedOneDensity_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {J : Finset (Sym2 V)} (hJ : J ⊆ H.edgeFinset)
    (v : V) (hnot : ¬ ∀ e ∈ J, v ∈ e) [DecidableRel (spanningSubgraph J).Adj]
    {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x) (hUbdd : ∀ x y, |U x y| ≤ 1) :
    |∫ x, degreeDeviation μ U x * rootedOneDensity μ (spanningSubgraph J) U v x ∂μ| ≤
      4 * kernelCutNorm μ U * Real.sqrt (degreeVariance μ U) := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let R := {u : V // u ≠ v}
  let ι₁ : V ↪ V ⊕ R := Function.Embedding.inl
  let ι₂ := doubleAtRootEmb v
  let D : SimpleGraph (V ⊕ R) := ((spanningSubgraph J).map ι₁) ⊔ ((spanningSubgraph J).map ι₂)
  have hno_cross : ∀ {x : V}, x ≠ v → ∀ z : R, ¬ D.Adj (Sum.inl x) (Sum.inr z) := by
    intro x hx z hadj; rw [SimpleGraph.sup_adj] at hadj; rcases hadj with h1 | h2
    · rw [SimpleGraph.map_adj] at h1; rcases h1 with ⟨_, _, _, _, hb⟩; cases hb
    · rw [SimpleGraph.map_adj] at h2; rcases h2 with ⟨a, _, _, ha, _⟩
      dsimp only [ι₂] at ha; rw [doubleAtRootEmb_apply] at ha
      by_cases hav : a = v
      · subst hav; simp only [↓reduceDIte, Sum.inl.injEq] at ha; exact hx ha.symm
      · simp only [hav, ↓reduceDIte] at ha; cases ha
  have htwoK2 : HasInducedTwoK2 D := by
    push Not at hnot; rcases hnot with ⟨⟨a, b⟩, heJ, hve⟩
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using
      SimpleGraph.not_isDiag_of_mem_edgeSet H (SimpleGraph.mem_edgeFinset.mp (hJ heJ))
    have ha : a ≠ v := fun h ↦ hve (h ▸ by simp)
    have hb : b ≠ v := fun h ↦ hve (h ▸ by simp)
    have hadj : (spanningSubgraph J).Adj a b := (spanningSubgraph_adj J a b).mpr ⟨heJ, hab⟩
    have hιa : ι₂ a = Sum.inr ⟨a, ha⟩ := by dsimp only [ι₂]; rw [doubleAtRootEmb_apply]; simp [ha]
    have hιb : ι₂ b = Sum.inr ⟨b, hb⟩ := by dsimp only [ι₂]; rw [doubleAtRootEmb_apply]; simp [hb]
    exact ⟨Sum.inl a, Sum.inl b, Sum.inr ⟨a, ha⟩, Sum.inr ⟨b, hb⟩, by simp [hab], by simp,
      by simp, by simp, by simp, fun h ↦ hab (congrArg Subtype.val (Sum.inr.inj h)),
      (SimpleGraph.sup_adj _ _ _ _).2
        (Or.inl ((SimpleGraph.map_adj _ _ _ _).2 ⟨a, b, hadj, rfl, rfl⟩)),
      (SimpleGraph.sup_adj _ _ _ _).2
        (Or.inr ((SimpleGraph.map_adj _ _ _ _).2 ⟨a, b, hadj, hιa, hιb⟩)),
      hno_cross ha ⟨a, ha⟩, hno_cross ha ⟨b, hb⟩, hno_cross hb ⟨a, ha⟩, hno_cross hb ⟨b, hb⟩⟩
  have hpat := (lemma_patterns μ D U hUsymm hUbdd (fun _ _ ↦ 1) (fun _ _ ↦ by norm_num)).1
    (Or.inr htwoK2)
  have hdisj : Disjoint ((spanningSubgraph J).map ι₁).edgeFinset
      ((spanningSubgraph J).map ι₂).edgeFinset := by
    rw [Finset.disjoint_left]; intro e he₁ he₂
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_map] at he₁ he₂
    rcases he₁ with ⟨⟨a₁, b₁⟩, _, rfl⟩; rcases he₂ with ⟨⟨a₂, b₂⟩, he₂_mem, he₂_eq⟩
    change s(ι₂ a₂, ι₂ b₂) = s(Sum.inl a₁, Sum.inl b₁) at he₂_eq
    have hmem_inl : ∀ w, ι₂ w ∈ s(Sum.inl a₁, Sum.inl b₁) → w = v := fun w hw ↦ by
      have hsub : ∀ y : V, ι₂ w = Sum.inl y → w = v := fun y h ↦ by
        dsimp only [ι₂] at h; rw [doubleAtRootEmb_apply] at h
        by_cases hwv : w = v; · exact hwv
        simp only [hwv, ↓reduceDIte] at h; cases h
      rcases Sym2.mem_iff.mp hw with h | h; · exact hsub a₁ h
      exact hsub b₁ h
    exact (spanningSubgraph J).ne_of_adj he₂_mem
      ((hmem_inl a₂ (by rw [← he₂_eq]; simp)).trans (hmem_inl b₂ (by rw [← he₂_eq]; simp)).symm)
  let eFun : Ω × (R → Ω) × (R → Ω) ≃ (V ⊕ R → Ω) :=
    { toFun := fun ⟨x₀, y₁, y₂⟩ q ↦ match q with
        | Sum.inl w => if hw : w = v then x₀ else y₁ ⟨w, hw⟩ | Sum.inr u => y₂ u
      invFun := fun fn ↦ (fn (Sum.inl v), fun u ↦ fn (Sum.inl u.1), fun u ↦ fn (Sum.inr u))
      left_inv := fun ⟨_, _, _⟩ ↦ by
        ext; · simp
        · rename_i u; simp [u.2]
        · rfl
      right_inv := fun fn ↦ by
        ext (w | _); · dsimp only; by_cases hw : w = v <;> simp [hw]
        rfl }
  have hsq_eq : ∫ x, (rootedOneDensity μ (spanningSubgraph J) U v x) ^ 2 ∂μ =
      weightedHomDensity μ D U (fun _ ↦ 1) := by
    rw [integral_fintype_eq_sum μ, weightedHomDensity_def, integral_pi_fintype_eq_sum μ,
      ← eFun.sum_comp]
    simp only [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    rw [rootedOneDensity_def, integral_pi_fintype_eq_sum μ, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun (y₁ : R → Ω) _ ↦ ?_
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun (y₂ : R → Ω) _ ↦ ?_
    let fn := eFun (x₀, y₁, y₂)
    have hμ : (∏ q : V ⊕ R, μ.real {fn q}) =
        μ.real {x₀} * (∏ u : R, μ.real {y₁ u}) * (∏ u : R, μ.real {y₂ u}) := by
      rw [Fintype.prod_sum_type, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
      have hv0 : fn (Sum.inl v) = x₀ := by simp [fn, eFun]
      rw [hv0]; congr 2
      exact Finset.prod_bij (fun w hw ↦ ⟨w, Finset.ne_of_mem_erase hw⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun u _ ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
        fun w hw ↦ by simp [fn, eFun, Finset.ne_of_mem_erase hw]
    have hD_edges : @SimpleGraph.edgeFinset _ D D.fintypeEdgeSet =
        ((spanningSubgraph J).map ι₁).edgeFinset ∪ ((spanningSubgraph J).map ι₂).edgeFinset := by
      ext e; simp [D, SimpleGraph.mem_edgeFinset]
    have hE : (∏ e ∈ @SimpleGraph.edgeFinset _ D D.fintypeEdgeSet, kernelEdgeFactor U fn e) =
        (∏ e ∈ (spanningSubgraph J).edgeFinset,
          kernelEdgeFactor U (fun u ↦ if h : u = v then x₀ else y₁ ⟨u, h⟩) e) *
        (∏ e ∈ (spanningSubgraph J).edgeFinset,
          kernelEdgeFactor U (fun u ↦ if h : u = v then x₀ else y₂ ⟨u, h⟩) e) := by
      rw [hD_edges, Finset.prod_union hdisj, SimpleGraph.edgeFinset_map,
        SimpleGraph.edgeFinset_map, Finset.prod_map, Finset.prod_map]
      congr 1 <;> refine Finset.prod_congr rfl fun e _ ↦ ?_ <;> rcases e with ⟨a, b⟩
      · exact kernelEdgeFactor_congr U fun _ _ ↦ rfl
      · have hpt : ∀ w : V, fn (ι₂ w) = if h : w = v then x₀ else y₂ ⟨w, h⟩ := fun w ↦ by
          by_cases hw : w = v <;> simp [fn, eFun, ι₂, hw]
        change kernelEdgeFactor U fn s(ι₂ a, ι₂ b) = _
        simp only [kernelEdgeFactor_mk, hpt a, hpt b]
    have hone : (∏ u : V ⊕ R, (1 : Ω → ℝ) (fn u)) = 1 := Finset.prod_eq_one fun _ _ ↦ rfl
    change _ = (∏ q : V ⊕ R, μ.real {fn q}) *
      ((∏ e ∈ @SimpleGraph.edgeFinset _ D D.fintypeEdgeSet, kernelEdgeFactor U fn e) *
        ∏ u : V ⊕ R, (1 : Ω → ℝ) (fn u))
    rw [hone, mul_one, hμ, hE]; ring
  have hsq_le : ∫ x, (rootedOneDensity μ (spanningSubgraph J) U v x) ^ 2 ∂μ ≤
      16 * (kernelCutNorm μ U) ^ 2 := hsq_eq ▸ (le_abs_self _).trans hpat
  have hcs : (∫ x, degreeDeviation μ U x * rootedOneDensity μ (spanningSubgraph J) U v x ∂μ) ^ 2 ≤
      degreeVariance μ U * ∫ x, (rootedOneDensity μ (spanningSubgraph J) U v x) ^ 2 ∂μ := by
    rw [integral_fintype_eq_sum μ, degreeVariance_def, integral_fintype_eq_sum μ,
      integral_fintype_eq_sum μ]
    have hsum_eq : (∑ x : Ω, μ.real {x} *
        (degreeDeviation μ U x * rootedOneDensity μ (spanningSubgraph J) U v x)) =
        ∑ x : Ω, (Real.sqrt (μ.real {x}) * degreeDeviation μ U x) *
          (Real.sqrt (μ.real {x}) * rootedOneDensity μ (spanningSubgraph J) U v x) :=
      Finset.sum_congr rfl fun x _ ↦ by
        have hsq := Real.mul_self_sqrt (measureReal_nonneg (μ := μ) (s := {x}))
        calc μ.real {x} * (degreeDeviation μ U x * rootedOneDensity μ (spanningSubgraph J) U v x)
            = (Real.sqrt (μ.real {x}) * Real.sqrt (μ.real {x})) *
                (degreeDeviation μ U x * rootedOneDensity μ (spanningSubgraph J) U v x) := by
              rw [hsq]
          _ = _ := by ring
    rw [hsum_eq]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq ?_
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
      rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
  have hA2 : 0 ≤ degreeVariance μ U := degreeVariance_nonneg μ U
  have hrhs0 : 0 ≤ 4 * kernelCutNorm μ U * Real.sqrt (degreeVariance μ U) :=
    mul_nonneg (mul_nonneg (by norm_num) (kernelCutNorm_nonneg μ U)) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs0]
  exact Real.sqrt_le_sqrt (hcs.trans ((mul_le_mul_of_nonneg_left hsq_le hA2).trans_eq (by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA2]; ring)))

/-- Explicit general degree-variance estimate with `generalDegreeConst H`. -/
theorem degreeVariance_le_generalDegreeConst {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    (W : Ω → Ω → ℝ) (hWsymm : ∀ x y, W x y = W y x)
    (hWbdd : ∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    degreeVariance μ (fun x y ↦ W x y - p) ≤
      generalDegreeConst H * p ^ (-(2 * ((H.edgeFinset.card : ℤ) - 1))) *
        (hereditaryDefect μ H W p + (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ 2) := by
  classical
  set U : Ω → Ω → ℝ := fun x y ↦ W x y - p; set a : Ω → ℝ := degreeDeviation μ U
  set A₂ : ℝ := degreeVariance μ U; set d : ℝ := kernelCutNorm μ U
  set ξ : ℝ := hereditaryDefect μ H W p; set r : ℕ := Fintype.card V; set m : ℕ := H.edgeFinset.card
  have hm1 : 1 ≤ m := Finset.card_pos.mpr hH; have hp0 : 0 < p := hp.1; have hp1 : p < 1 := hp.2
  have hUsymm : ∀ x y, U x y = U y x := fun x y ↦ by simp only [U, hWsymm x y]
  have hUbdd : ∀ x y, |U x y| ≤ 1 := fun x y ↦ abs_le.mpr
    ⟨by linarith [(hWbdd x y).1, hp1], by linarith [(hWbdd x y).2, hp0]⟩
  let Φ : ℝ → ℝ := fun t ↦ ∑ v : V,
    if 0 < H.degree v then p ^ (m - H.degree v) * ((p + t) ^ H.degree v - p ^ H.degree v) else 0
  let incEdges : V → Finset (Sym2 V) := fun v ↦ H.edgeFinset.filter (fun e ↦ v ∈ e)
  have hdeg_card : ∀ v : V, (incEdges v).card = H.degree v := fun v ↦ by
    rw [← SimpleGraph.card_incidenceFinset_eq_degree]
    exact Finset.card_bij (fun e _ ↦ e) (fun e he ↦ SimpleGraph.mem_incidenceFinset.mpr
      ⟨SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ _ _ h ↦ h) (fun e he ↦ ⟨e, Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.mem_incidenceFinset.mp he).1,
          (SimpleGraph.mem_incidenceFinset.mp he).2⟩, rfl⟩)
  let badJ (v : V) := H.edgeFinset.powerset.filter (fun J ↦ J.Nonempty ∧ ¬ ∀ e ∈ J, v ∈ e)
  have hexpand : ∀ x : Ω, (r : ℝ) * avgRootedOneDensity μ H W p x = Φ (a x) +
      ∑ v : V, ∑ J ∈ badJ v, p ^ (m - J.card) * rootedOneDensity μ (spanningSubgraph J) U v x := by
    intro x
    have hr_ne : (r : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := two_le_card_of_edgeFinset_nonempty hH; omega)
    rw [avgRootedOneDensity_def, mul_sub, ← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul,
      show (r : ℝ) * p ^ m = ∑ _v : V, p ^ m by simp [r, Finset.sum_const, nsmul_eq_mul],
      ← Finset.sum_sub_distrib]
    have hsplit_v : ∀ v : V, rootedOneDensity μ H W v x - p ^ m =
        (if 0 < H.degree v then p ^ (m - H.degree v) * ((p + a x) ^ H.degree v - p ^ H.degree v)
          else 0) + ∑ J ∈ badJ v,
            p ^ (m - J.card) * rootedOneDensity μ (spanningSubgraph J) U v x := fun v ↦ by
      have h0 : rootedOneDensity μ (spanningSubgraph (∅ : Finset (Sym2 V))) U v x = 1 := by
        rw [rootedOneDensity_def, edgeFinset_spanningSubgraph_of_not_isDiag fun _ h ↦
          False.elim (Finset.notMem_empty _ h)]; simp
      rw [rootedOneDensity_add_const_eq_sum μ H W U p (fun _ _ ↦ by simp [U]) v x,
        ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _), Finset.card_empty, Nat.sub_zero,
        h0, mul_one, add_sub_cancel_left,
        ← Finset.sum_filter_add_sum_filter_not (H.edgeFinset.powerset.erase ∅)
          (fun J ↦ ∀ e ∈ J, v ∈ e)]
      congr 1
      · have hfilt_eq : (H.edgeFinset.powerset.erase ∅).filter (fun J ↦ ∀ e ∈ J, v ∈ e) =
            (incEdges v).powerset.erase ∅ := by
          ext J; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset, incEdges,
            Finset.subset_iff]
          exact ⟨fun ⟨⟨hne, h1⟩, h2⟩ ↦ ⟨hne, fun e he ↦ ⟨h1 he, h2 e he⟩⟩,
            fun ⟨hne, h⟩ ↦ ⟨⟨hne, fun e he ↦ (h he).1⟩, fun e he ↦ (h he).2⟩⟩
        rw [hfilt_eq, Finset.sum_congr rfl fun J hJ ↦ by
          have hJ' := Finset.mem_powerset.mp (Finset.mem_erase.mp hJ).2
          exact congrArg (p ^ (m - J.card) * ·) (rootedOneDensity_spanningSubgraph_incident μ
            (hJ'.trans (Finset.filter_subset _ _)) v
            (fun e he ↦ (Finset.mem_filter.mp (hJ' he)).2) hUsymm x)]
        by_cases hdeg : 0 < H.degree v
        · simp only [hdeg, ↓reduceIte]
          have hbin : (p + a x) ^ H.degree v =
              ∑ J ∈ (incEdges v).powerset, p ^ (H.degree v - J.card) * a x ^ J.card := by
            have hadd := Finset.prod_add (fun _ ↦ a x) (fun _ ↦ p) (incEdges v)
            rw [Finset.prod_const, hdeg_card, add_comm] at hadd; rw [hadd]
            exact Finset.sum_congr rfl fun J hJ ↦ by
              rw [Finset.prod_const, Finset.prod_const,
                Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hJ), hdeg_card, mul_comm]
          rw [hbin, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _), Finset.card_empty,
            Nat.sub_zero, pow_zero, mul_one, add_sub_cancel_left, Finset.mul_sum]
          refine Finset.sum_congr rfl fun J hJ ↦ ?_
          have hJ_le : J.card ≤ H.degree v := hdeg_card v ▸
            Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_erase.mp hJ).2)
          have hdeg_le : H.degree v ≤ m :=
            hdeg_card v ▸ Finset.card_le_card (Finset.filter_subset _ _)
          rw [← mul_assoc, ← pow_add,
            show m - H.degree v + (H.degree v - J.card) = m - J.card by omega]
        · simp [hdeg, show incEdges v = ∅ by rw [← Finset.card_eq_zero, hdeg_card]; omega]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext J; simp only [badJ, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset,
          Finset.nonempty_iff_ne_empty]; tauto
    simp_rw [hsplit_v, Finset.sum_add_distrib]; rfl
  have hcoercive : 2 * p ^ (m - 1) * A₂ ≤ ∫ x, a x * Φ (a x) ∂μ := by
    obtain ⟨⟨u₀, v₀⟩, he₀_mem⟩ := hH
    have he₀ : H.Adj u₀ v₀ := SimpleGraph.mem_edgeFinset.mp he₀_mem
    have hrplus : 2 ≤ (Finset.univ.filter (fun v : V ↦ 0 < H.degree v)).card := by
      refine (Finset.card_pair (H.ne_of_adj he₀)).symm.trans_le (Finset.card_le_card fun w hw ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [Finset.mem_filter, ← hdeg_card]; refine ⟨Finset.mem_univ _, Finset.card_pos.mpr ?_⟩
      rcases hw with rfl | rfl
      · exact ⟨s(w, v₀), Finset.mem_filter.mpr ⟨he₀_mem, by simp⟩⟩
      · exact ⟨s(u₀, w), Finset.mem_filter.mpr ⟨he₀_mem, by simp⟩⟩
    dsimp only [A₂, a]; rw [degreeVariance_def, ← integral_const_mul]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun x ↦ ?_
    have hsum_pt : ((Finset.univ.filter (fun v : V ↦ 0 < H.degree v)).card : ℝ) *
        (p ^ (m - 1) * (a x) ^ 2) ≤ a x * Φ (a x) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, show a x * Φ (a x) =
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ 0 < H.degree v),
          a x * (p ^ (m - H.degree v) * ((p + a x) ^ H.degree v - p ^ H.degree v)) by
        dsimp only [Φ]; rw [Finset.mul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hdv : 0 < H.degree v := (Finset.mem_filter.mp hv).2
      have hdv_le : H.degree v ≤ m := hdeg_card v ▸ Finset.card_le_card (Finset.filter_subset _ _)
      calc p ^ (m - 1) * (a x) ^ 2 = p ^ (m - H.degree v) * (p ^ (H.degree v - 1) * (a x) ^ 2) := by
            rw [← mul_assoc, ← pow_add]; congr 2; omega
        _ ≤ p ^ (m - H.degree v) * (a x * ((p + a x) ^ H.degree v - p ^ H.degree v)) :=
            mul_le_mul_of_nonneg_left
              (coercivity_term_ge hdv hp0 (degreeDeviation_sub_const_ge μ hWbdd p x))
              (pow_nonneg hp0.le _)
        _ = _ := by ring
    have h2le : (2 : ℝ) ≤ (Finset.univ.filter (fun v : V ↦ 0 < H.degree v)).card :=
      Nat.ofNat_le_cast.mpr hrplus
    nlinarith [mul_le_mul_of_nonneg_right h2le
      (mul_nonneg (pow_nonneg hp0.le (m - 1)) (sq_nonneg (a x)))]
  set C₁ : ℝ := 4 * ((r : ℝ) * (2 : ℝ) ^ m)
  have hQ_int : |∫ x, a x * (∑ v : V, ∑ J ∈ badJ v,
      p ^ (m - J.card) * rootedOneDensity μ (spanningSubgraph J) U v x) ∂μ| ≤
        C₁ * d * Real.sqrt A₂ := by
    have hsplit_int : (∫ x, a x * (∑ v : V, ∑ J ∈ badJ v,
        p ^ (m - J.card) * rootedOneDensity μ (spanningSubgraph J) U v x) ∂μ) =
        ∑ v : V, ∑ J ∈ badJ v,
          p ^ (m - J.card) * ∫ x, a x * rootedOneDensity μ (spanningSubgraph J) U v x ∂μ := by
      simp_rw [Finset.mul_sum]; rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      exact Finset.sum_congr rfl fun J _ ↦ by
        rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    rw [hsplit_int]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hdA0 : 0 ≤ 4 * d * Real.sqrt A₂ :=
      mul_nonneg (mul_nonneg (by norm_num) (kernelCutNorm_nonneg μ U)) (Real.sqrt_nonneg _)
    calc ∑ v : V, |∑ J ∈ badJ v,
          p ^ (m - J.card) * ∫ x, a x * rootedOneDensity μ (spanningSubgraph J) U v x ∂μ|
        ≤ ∑ _v : V, ∑ _J ∈ H.edgeFinset.powerset, 4 * d * Real.sqrt A₂ := by
          refine Finset.sum_le_sum fun v _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (le_trans (Finset.sum_le_sum fun J hJ ↦ ?_)
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ hdA0))
          have hJmem := Finset.mem_filter.mp hJ
          have hp_pow : |p ^ (m - J.card)| ≤ 1 :=
            (abs_of_nonneg (pow_nonneg hp0.le _)).symm ▸ pow_le_one₀ hp0.le hp1.le
          rw [abs_mul]; exact (mul_le_mul hp_pow (abs_integral_mul_rootedOneDensity_le μ
            (Finset.mem_powerset.mp hJmem.1) v hJmem.2.2 hUsymm hUbdd)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = C₁ * d * Real.sqrt A₂ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_const,
            Finset.card_powerset, nsmul_eq_mul]; push_cast; dsimp only [C₁, r, m]; ring
  have hR_int : |(r : ℝ) * ∫ x, a x * avgRootedOneDensity μ H W p x ∂μ| ≤
      2 * (r : ℝ) * polarizationB r * ξ := by
    have hle1 : |∫ x, a x * avgRootedOneDensity μ H W p x ∂μ| ≤
        ∫ x, |avgRootedOneDensity μ H W p x| ∂μ :=
      abs_integral_le_integral_abs.trans (integral_mono Integrable.of_finite.abs
        Integrable.of_finite.abs fun x ↦ by
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (abs_degreeDeviation_le_one μ hUbdd x)
            (abs_nonneg _)).trans_eq (one_mul _))
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
    exact (mul_le_mul_of_nonneg_left (hle1.trans (corollary_rooted μ H hH W p ξ le_rfl).1)
      (Nat.cast_nonneg r)).trans_eq (by ring)
  have hmain_int : (∫ x, a x * Φ (a x) ∂μ) =
      (r : ℝ) * (∫ x, a x * avgRootedOneDensity μ H W p x ∂μ) -
      ∫ x, a x * (∑ v : V, ∑ J ∈ badJ v,
        p ^ (m - J.card) * rootedOneDensity μ (spanningSubgraph J) U v x) ∂μ := by
    simp_rw [show ∀ x, a x * Φ (a x) = a x * ((r : ℝ) * avgRootedOneDensity μ H W p x) -
      a x * (∑ v : V, ∑ J ∈ badJ v,
        p ^ (m - J.card) * rootedOneDensity μ (spanningSubgraph J) U v x)
      from fun x ↦ by rw [hexpand x]; ring]
    rw [integral_sub Integrable.of_finite Integrable.of_finite, ← integral_const_mul]
    congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have hstep1 : 2 * p ^ (m - 1) * A₂ ≤
      2 * (r : ℝ) * polarizationB r * ξ + C₁ * d * Real.sqrt A₂ :=
    hcoercive.trans
      (hmain_int ▸ ((le_abs_self _).trans (abs_sub _ _)).trans (add_le_add hR_int hQ_int))
  have hmul_p := mul_le_mul_of_nonneg_left hstep1 (pow_nonneg hp0.le (m - 1))
  have hyoung :
      p ^ (m - 1) * (C₁ * d * Real.sqrt A₂) ≤ (p ^ (m - 1)) ^ 2 * A₂ + C₁ ^ 2 / 4 * d ^ 2 := by
    nlinarith [sq_nonneg (p ^ (m - 1) * Real.sqrt A₂ - C₁ * d / 2),
      Real.sq_sqrt (degreeVariance_nonneg μ U)]
  have hξ0 : 0 ≤ ξ := by
    nlinarith [(corollary_rooted μ H hH W p ξ le_rfl).2,
      kernelCutNorm_nonneg μ (avgRootedTwoDensity μ H W p),
      polarizationB_pos (by have := two_le_card_of_edgeFinset_nonempty hH; omega : 0 < r)]
  have hstep3 : (p ^ (m - 1)) ^ 2 * A₂ ≤ generalDegreeConst H * (ξ + d ^ 2) := by
    have hrb : 0 ≤ 2 * (r : ℝ) * polarizationB r :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg r)) (polarizationB_nonneg r)
    have h2 : p ^ (m - 1) * (2 * (r : ℝ) * polarizationB r * ξ) ≤
        2 * (r : ℝ) * polarizationB r * ξ :=
      (mul_le_mul_of_nonneg_right (pow_le_one₀ hp0.le hp1.le)
        (mul_nonneg hrb hξ0)).trans_eq (one_mul _)
    rw [generalDegreeConst_def]; have : 0 ≤ C₁ ^ 2 / 4 := by positivity
    nlinarith [hmul_p, hyoung, h2, sq_nonneg d]
  rw [show p ^ (-(2 * ((m : ℤ) - 1))) = ((p ^ (m - 1)) ^ 2)⁻¹ by
    rw [show -(2 * ((m : ℤ) - 1)) = -((2 * (m - 1) : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, pow_mul', sq]]
  have hp_sq_pos : 0 < (p ^ (m - 1)) ^ 2 := pow_pos (pow_pos hp0 _) 2
  calc A₂ = ((p ^ (m - 1)) ^ 2)⁻¹ * ((p ^ (m - 1)) ^ 2 * A₂) := by
        rw [← mul_assoc, inv_mul_cancel₀ hp_sq_pos.ne', one_mul]
    _ ≤ ((p ^ (m - 1)) ^ 2)⁻¹ * (generalDegreeConst H * (ξ + d ^ 2)) :=
        mul_le_mul_of_nonneg_left hstep3 (inv_nonneg.mpr hp_sq_pos.le)
    _ = generalDegreeConst H * ((p ^ (m - 1)) ^ 2)⁻¹ * (ξ + d ^ 2) := by ring

/-- Degree-variance bound: there exists `C_H > 0` depending only on `H` such that
`A_2 ≤ C_H p^{-2(m-1)}(\xi + d^2)`. -/
theorem lemma_generaldegree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → Ω → ℝ)
      (_hWsymm : ∀ x y, W x y = W y x) (_hWbdd : ∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1)
      (p : ℝ) (_hp : p ∈ Set.Ioo (0 : ℝ) 1),
      degreeVariance μ (fun x y ↦ W x y - p) ≤
        C * p ^ (-(2 * ((H.edgeFinset.card : ℤ) - 1))) *
          (hereditaryDefect μ H W p + (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ 2) :=
  ⟨generalDegreeConst H, generalDegreeConst_pos H,
    fun μ _ W hWsymm hWbdd p hp ↦ degreeVariance_le_generalDegreeConst μ H hH W hWsymm hWbdd p hp⟩

end GeneralDegreeProof

section SelectedEdgeAndMarginals

/-- Selected-edge linear map `\mathcal{B}_{F;b,c;(i,j)}^U X`, retaining roots `b` and `c` and
placing `X(x_i, x_j)` on the oriented edge `(i, j)` while keeping `U` on all other edges. -/
noncomputable def selectedEdgeMap {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
    (μ : Measure Ω) (F : SimpleGraph V) [DecidableRel F.Adj]
    (b c i j : V) (U X : Ω → Ω → ℝ) (x y : Ω) : ℝ :=
  ∫ z : {u : V // u ≠ b ∧ u ≠ c} → Ω,
    X (if hb : i = b then x else if hc : i = c then y else z ⟨i, hb, hc⟩)
      (if hb : j = b then x else if hc : j = c then y else z ⟨j, hb, hc⟩) *
      ∏ e ∈ F.edgeFinset.erase s(i, j),
        kernelEdgeFactor U (fun u ↦ if hb : u = b then x else if hc : u = c then y else
          z ⟨u, hb, hc⟩) e
    ∂(Measure.pi fun _ : {u : V // u ≠ b ∧ u ≠ c} ↦ μ)

theorem selectedEdgeMap_def {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
    (μ : Measure Ω) (F : SimpleGraph V) [DecidableRel F.Adj]
    (b c i j : V) (U X : Ω → Ω → ℝ) (x y : Ω) :
    selectedEdgeMap μ F b c i j U X x y =
      ∫ z : {u : V // u ≠ b ∧ u ≠ c} → Ω,
        X (if hb : i = b then x else if hc : i = c then y else z ⟨i, hb, hc⟩)
          (if hb : j = b then x else if hc : j = c then y else z ⟨j, hb, hc⟩) *
          ∏ e ∈ F.edgeFinset.erase s(i, j),
            kernelEdgeFactor U (fun u ↦ if hb : u = b then x else if hc : u = c then y else
              z ⟨u, hb, hc⟩) e
        ∂(Measure.pi fun _ : {u : V // u ≠ b ∧ u ≠ c} ↦ μ) := rfl

/-- Scalar homogeneity of `selectedEdgeMap` in the selected-edge kernel `X`. -/
theorem selectedEdgeMap_smul {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
    (μ : Measure Ω) (F : SimpleGraph V) [DecidableRel F.Adj] (b c i j : V) (U : Ω → Ω → ℝ)
    (α : ℝ) (X : Ω → Ω → ℝ) (x y : Ω) :
    selectedEdgeMap μ F b c i j U (fun u v ↦ α * X u v) x y =
      α * selectedEdgeMap μ F b c i j U X x y := by
  simp only [selectedEdgeMap_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)

/-- `selectedEdgeMap` vanishes on the zero kernel. -/
theorem selectedEdgeMap_zero {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
    (μ : Measure Ω) (F : SimpleGraph V) [DecidableRel F.Adj] (b c i j : V) (U : Ω → Ω → ℝ)
    (x y : Ω) : selectedEdgeMap μ F b c i j U 0 x y = 0 := by simp [selectedEdgeMap_def]

/-- Evaluating `selectedEdgeMap` on the symmetric background kernel `U` recovers the two-root
density `rootedTwoDensity μ F U b c`. -/
theorem selectedEdgeMap_self_eq_rootedTwoDensity {Ω V : Type*} [MeasurableSpace Ω]
    [Fintype V] [DecidableEq V] (μ : Measure Ω) (F : SimpleGraph V) [DecidableRel F.Adj]
    (b c i j : V) (hij : F.Adj i j)
    {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x) (x y : Ω) :
    selectedEdgeMap μ F b c i j U U x y = rootedTwoDensity μ F U b c x y := by
  rw [selectedEdgeMap_def, rootedTwoDensity_def]
  refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_); dsimp only
  rw [← Finset.mul_prod_erase F.edgeFinset _
    (SimpleGraph.mem_edgeFinset.mpr (F.mem_edgeSet.mpr hij)),
    kernelEdgeFactor_mk_of_symm hUsymm]

variable {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Additivity of `selectedEdgeMap` in the selected-edge kernel `X`. -/
theorem selectedEdgeMap_add {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (b c i j : V) (U X Y : Ω → Ω → ℝ) (x y : Ω) :
    selectedEdgeMap μ F b c i j U (fun u v ↦ X u v + Y u v) x y =
      selectedEdgeMap μ F b c i j U X x y + selectedEdgeMap μ F b c i j U Y x y := by
  simp only [selectedEdgeMap_def]
  rw [← integral_add Integrable.of_finite Integrable.of_finite]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)

/-- Cut-norm bound for the selected-edge map: `‖\mathcal{B}_{F;b,c;e}^U X‖_□ ≤ 4 ‖X‖_□`. -/
theorem kernelCutNorm_selectedEdgeMap_le {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {b c i j : V} (hbc : b ≠ c) (hij : F.Adj i j)
    {U : Ω → Ω → ℝ} (hUbdd : ∀ x y, |U x y| ≤ 1) (X : Ω → Ω → ℝ) :
    kernelCutNorm μ (selectedEdgeMap μ F b c i j U X) ≤ 4 * kernelCutNorm μ X := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hijn : i ≠ j := F.ne_of_adj hij
  refine kernelCutNorm_le μ fun A B ↦ ?_
  have hrect_full : kernelRectIntegral μ (selectedEdgeMap μ F b c i j U X) A B =
      ∫ fn : V → Ω, A.indicator (1 : Ω → ℝ) (fn b) * B.indicator (1 : Ω → ℝ) (fn c) *
        X (fn i) (fn j) * ∏ e ∈ F.edgeFinset.erase s(i, j), kernelEdgeFactor U fn e
        ∂(Measure.pi fun _ : V ↦ μ) := by
    rw [← kernelTestIntegral_indicator_one, kernelTestIntegral_def,
      integral_prod_fintype_eq_sum μ, integral_pi_fintype_eq_sum μ,
      ← (splitTwoEquiv (Ω := Ω) hbc).sum_comp]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun y₀ _ ↦ ?_
    rw [selectedEdgeMap_def, integral_pi_fintype_eq_sum μ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun (z : {u : V // u ≠ b ∧ u ≠ c} → Ω) _ ↦ ?_
    let fn := splitTwoEquiv hbc ((x₀, y₀), z)
    have hb : fn b = x₀ := by simp [fn, splitTwoEquiv]
    have hc : fn c = y₀ := by simp [fn, splitTwoEquiv, hbc.symm]
    change μ.real {x₀} * μ.real {y₀} * (A.indicator 1 x₀ * B.indicator 1 y₀ *
        ((∏ u, μ.real {z u}) * (X (fn i) (fn j) *
          ∏ e ∈ F.edgeFinset.erase s(i, j), kernelEdgeFactor U fn e))) =
      (∏ u : V, μ.real {fn u}) * (A.indicator 1 (fn b) * B.indicator 1 (fn c) *
        X (fn i) (fn j) * ∏ e ∈ F.edgeFinset.erase s(i, j), kernelEdgeFactor U fn e)
    rw [prod_measureReal_splitTwoEquiv μ hbc, hb, hc]; ring
  rw [hrect_full, TauCeti.integral_pi_eq_integral_integral_update (fun _ : V ↦ μ) hijn
    Integrable.of_finite]
  let E' := F.edgeFinset.erase s(i, j)
  let Ei := E'.filter (fun e ↦ i ∈ e)
  let Ej := (E'.filter (fun e ↦ ¬ i ∈ e)).filter (fun e ↦ j ∈ e)
  let E0 := (E'.filter (fun e ↦ ¬ i ∈ e)).filter (fun e ↦ ¬ j ∈ e)
  have hE_disj_ij : ∀ e ∈ Ei, j ∉ e := fun e he hj ↦ by
    have he' := Finset.mem_filter.mp he; rcases e with ⟨u, v⟩; simp only [Sym2.mem_iff] at *
    refine (Finset.mem_erase.mp he'.1).1 ?_
    rcases he'.2 with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hijn
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hijn
  have hbound : ∀ z : V → Ω, ‖∫ w : Ω × Ω,
      (let fn := Function.update (Function.update z i w.1) j w.2
      A.indicator (1 : Ω → ℝ) (fn b) * B.indicator (1 : Ω → ℝ) (fn c) *
        X (fn i) (fn j) * ∏ e ∈ E', kernelEdgeFactor U fn e) ∂(μ.prod μ)‖ ≤
      4 * kernelCutNorm μ X := fun z ↦ by
    let fz (x : Ω) := (if b = i then A.indicator (1 : Ω → ℝ) x else 1) *
      (if c = i then B.indicator 1 x else 1) *
      ∏ e ∈ Ei, kernelEdgeFactor U (Function.update z i x) e
    let gz (y : Ω) := (if b = j then A.indicator (1 : Ω → ℝ) y else 1) *
      (if c = j then B.indicator 1 y else 1) *
      ∏ e ∈ Ej, kernelEdgeFactor U (Function.update z j y) e
    let cz : ℝ := (if b = i ∨ b = j then 1 else A.indicator (1 : Ω → ℝ) (z b)) *
      (if c = i ∨ c = j then 1 else B.indicator 1 (z c)) * ∏ e ∈ E0, kernelEdgeFactor U z e
    have hind (S : Set Ω) (q : Prop) [Decidable q] (x : Ω) :
        |if q then S.indicator (1 : Ω → ℝ) x else 1| ≤ 1 := by
      by_cases hq : q <;> by_cases hx : x ∈ S <;> simp [hq, hx]
    have hind' (S : Set Ω) (q : Prop) [Decidable q] (x : Ω) :
        |if q then 1 else S.indicator (1 : Ω → ℝ) x| ≤ 1 := by
      by_cases hq : q <;> by_cases hx : x ∈ S <;> simp [hq, hx]
    have hf_abs : ∀ x, |fz x| ≤ 1 := fun x ↦ abs_mul_le_one
      (abs_mul_le_one (hind A (b = i) x) (hind B (c = i) x))
      (abs_prod_le_one Ei _ fun e _ ↦ abs_kernelEdgeFactor_le hUbdd _ e)
    have hg_abs : ∀ y, |gz y| ≤ 1 := fun y ↦ abs_mul_le_one
      (abs_mul_le_one (hind A (b = j) y) (hind B (c = j) y))
      (abs_prod_le_one Ej _ fun e _ ↦ abs_kernelEdgeFactor_le hUbdd _ e)
    have hc_abs : |cz| ≤ 1 := abs_mul_le_one
      (abs_mul_le_one (hind' A _ (z b)) (hind' B _ (z c)))
      (abs_prod_le_one E0 _ fun e _ ↦ abs_kernelEdgeFactor_le hUbdd _ e)
    have hinner : (∫ w : Ω × Ω, (let fn := Function.update (Function.update z i w.1) j w.2
        A.indicator (1 : Ω → ℝ) (fn b) * B.indicator (1 : Ω → ℝ) (fn c) *
          X (fn i) (fn j) * ∏ e ∈ E', kernelEdgeFactor U fn e) ∂(μ.prod μ)) =
        cz * kernelTestIntegral μ X fz gz := by
      rw [kernelTestIntegral_def, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only; let fn := Function.update (Function.update z i w.1) j w.2
      have hEi : (∏ e ∈ Ei, kernelEdgeFactor U fn e) =
          ∏ e ∈ Ei, kernelEdgeFactor U (Function.update z i w.1) e :=
        Finset.prod_congr rfl fun e he ↦ kernelEdgeFactor_congr U fun u hu ↦ by
          simp [fn, Function.update_of_ne (fun h : u = j ↦ hE_disj_ij e he (h ▸ hu))]
      have hEj : (∏ e ∈ Ej, kernelEdgeFactor U fn e) =
          ∏ e ∈ Ej, kernelEdgeFactor U (Function.update z j w.2) e :=
        Finset.prod_congr rfl fun e he ↦ kernelEdgeFactor_congr U fun u hu ↦ by
          have hui : u ≠ i := fun h ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 (h ▸ hu)
          by_cases huj : u = j <;> simp [fn, hui, huj]
      have hE0 : (∏ e ∈ E0, kernelEdgeFactor U fn e) = ∏ e ∈ E0, kernelEdgeFactor U z e :=
        Finset.prod_congr rfl fun e he ↦ kernelEdgeFactor_congr U fun u hu ↦ by
          have hui : u ≠ i := fun h ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 (h ▸ hu)
          have huj : u ≠ j := fun h ↦ (Finset.mem_filter.mp he).2 (h ▸ hu)
          simp [fn, hui, huj]
      have hE_split : (∏ e ∈ E', kernelEdgeFactor U fn e) =
          (∏ e ∈ Ei, kernelEdgeFactor U (Function.update z i w.1) e) *
          (∏ e ∈ Ej, kernelEdgeFactor U (Function.update z j w.2) e) *
          (∏ e ∈ E0, kernelEdgeFactor U z e) := by
        rw [← Finset.prod_filter_mul_prod_filter_not E' (fun e ↦ i ∈ e),
          ← Finset.prod_filter_mul_prod_filter_not (E'.filter (fun e ↦ ¬ i ∈ e)) (fun e ↦ j ∈ e)]
        dsimp only [Ei, Ej, E0] at hEi hEj hE0 ⊢; rw [hEi, hEj, hE0]; ring
      have hpt_ind (S : Set Ω) (u : V) : S.indicator (1 : Ω → ℝ) (fn u) =
          (if u = i then S.indicator 1 w.1 else 1) * (if u = j then S.indicator 1 w.2 else 1) *
          (if u = i ∨ u = j then 1 else S.indicator 1 (z u)) := by
        by_cases hui : u = i; · subst hui; simp [fn, hijn]
        by_cases huj : u = j; · subst huj; simp [fn, hui]
        simp [fn, hui, huj]
      have hfn_i : fn i = w.1 := by
        dsimp only [fn]; rw [Function.update_of_ne hijn, Function.update_self]
      have hfn_j : fn j = w.2 := by dsimp only [fn]; rw [Function.update_self]
      change A.indicator 1 (fn b) * B.indicator 1 (fn c) * X (fn i) (fn j) *
          ∏ e ∈ E', kernelEdgeFactor U fn e = _
      rw [hfn_i, hfn_j, hE_split, hpt_ind A b, hpt_ind B c]; dsimp only [fz, gz, cz]; ring
    rw [Real.norm_eq_abs, hinner, abs_mul]
    exact (mul_le_mul hc_abs (abs_kernelTestIntegral_le_four_mul_kernelCutNorm μ X hf_abs hg_abs)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  simpa [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : V ↦ μ) (ae_of_all _ hbound)

/-- Cut-norm contractivity of `marginX`: `‖\mathcal{R}_x K‖_□ ≤ ‖K‖_□`. -/
theorem kernelCutNorm_marginX_le (K : Ω → Ω → ℝ) :
    kernelCutNorm μ (marginX μ K) ≤ kernelCutNorm μ K := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  refine kernelCutNorm_le μ fun A B ↦ ?_
  have heq : kernelRectIntegral μ (marginX μ K) A B =
      μ.real B * kernelRectIntegral μ K A Set.univ := by
    rw [← kernelTestIntegral_indicator_one, ← kernelTestIntegral_indicator_one,
      kernelTestIntegral_def, kernelTestIntegral_def, integral_prod_fintype_eq_sum μ,
      integral_prod_fintype_eq_sum μ,
      show μ.real B = ∑ y : Ω, μ.real {y} * B.indicator (1 : Ω → ℝ) y by
        rw [← integral_fintype_eq_sum μ, integral_indicator_one (Set.toFinite B).measurableSet],
      Finset.sum_mul]
    simp_rw [marginX_apply, integral_fintype_eq_sum μ, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun z _ ↦ by
        rw [Set.indicator_of_mem (Set.mem_univ z), Pi.one_apply]; ring
  rw [heq, abs_mul, abs_of_nonneg measureReal_nonneg]
  exact (mul_le_mul ((measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ)
    (abs_kernelRectIntegral_le_kernelCutNorm μ K A Set.univ) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

/-- Cut-norm contractivity of `marginY`: `‖\mathcal{R}_y K‖_□ ≤ ‖K‖_□`. -/
theorem kernelCutNorm_marginY_le (K : Ω → Ω → ℝ) :
    kernelCutNorm μ (marginY μ K) ≤ kernelCutNorm μ K := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  refine kernelCutNorm_le μ fun A B ↦ ?_
  have heq : kernelRectIntegral μ (marginY μ K) A B =
      μ.real A * kernelRectIntegral μ K Set.univ B := by
    rw [← kernelTestIntegral_indicator_one, ← kernelTestIntegral_indicator_one,
      kernelTestIntegral_def, kernelTestIntegral_def, integral_prod_fintype_eq_sum μ,
      integral_prod_fintype_eq_sum μ,
      show μ.real A = ∑ x : Ω, μ.real {x} * A.indicator (1 : Ω → ℝ) x by
        rw [← integral_fintype_eq_sum μ, integral_indicator_one (Set.toFinite A).measurableSet],
      Finset.sum_mul]
    simp_rw [marginY_apply, integral_fintype_eq_sum μ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      rw [Set.indicator_of_mem (Set.mem_univ z), Pi.one_apply]; ring
  rw [heq, abs_mul, abs_of_nonneg measureReal_nonneg]
  exact (mul_le_mul ((measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ)
    (abs_kernelRectIntegral_le_kernelCutNorm μ K Set.univ B) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

/-- Cut-norm contractivity of `avgKernel`: `‖\mathcal{J} K‖_□ ≤ ‖K‖_□`. -/
theorem kernelCutNorm_avgKernel_le (K : Ω → Ω → ℝ) :
    kernelCutNorm μ (avgKernel μ K) ≤ kernelCutNorm μ K := by
  refine kernelCutNorm_le μ fun A B ↦ ?_
  have heq : kernelRectIntegral μ (avgKernel μ K) A B =
      μ.real A * μ.real B * kernelRectIntegral μ K Set.univ Set.univ := by
    rw [← kernelTestIntegral_indicator_one, ← kernelTestIntegral_indicator_one,
      kernelTestIntegral_def, kernelTestIntegral_def]
    simp_rw [avgKernel_apply, Set.indicator_univ, Pi.one_apply, mul_one, one_mul,
      integral_mul_const, integral_prod_mul, integral_indicator_one (Set.toFinite A).measurableSet,
      integral_indicator_one (Set.toFinite B).measurableSet]
  rw [heq, abs_mul, abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
  exact (mul_le_mul ((mul_le_mul ((measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ)
      ((measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ) measureReal_nonneg
      zero_le_one).trans_eq (one_mul 1))
    (abs_kernelRectIntegral_le_kernelCutNorm μ K Set.univ Set.univ) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul _)

private def optionProdEquiv {Ω R R' : Type*} (eV : Option R ≃ R') : Ω × (R → Ω) ≃ (R' → Ω) where
  toFun p u := Option.elim (eV.symm u) p.1 p.2
  invFun fn := (fn (eV none), fun r ↦ fn (eV (some r)))
  left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
  right_inv fn := by ext u; cases h : eV.symm u <;> simp [eV.symm_apply_eq.mp h]

private lemma option_rootedTwoDensity_eq {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (U : Ω → Ω → ℝ) {b c : V} {b' c' : Option V}
    (eV : Option {u : V // u ≠ b ∧ u ≠ c} ≃ {u : Option V // u ≠ b' ∧ u ≠ c'})
    [DecidableRel (F.map Function.Embedding.some).Adj] (g₁ g₂ : Ω → Ω → Ω → Ω)
    (hf : ∀ x y z₀ (z : {u : V // u ≠ b ∧ u ≠ c} → Ω) (w : V),
      (if hv : w = b then g₁ x y z₀ else if hw : w = c then g₂ x y z₀ else z ⟨w, hv, hw⟩) =
        if hv : some w = b' then x else if hw : some w = c' then y else
          optionProdEquiv eV (z₀, z) ⟨some w, hv, hw⟩) (x y : Ω) :
    (∫ z₀ : Ω, rootedTwoDensity μ F U b c (g₁ x y z₀) (g₂ x y z₀) ∂μ) =
      rootedTwoDensity μ (F.map Function.Embedding.some) U b' c' x y := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let eR := optionProdEquiv (Ω := Ω) eV
  rw [integral_fintype_eq_sum μ, rootedTwoDensity_def, integral_pi_fintype_eq_sum μ, ← eR.sum_comp]
  simp only [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
  rw [rootedTwoDensity_def, integral_pi_fintype_eq_sum μ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hμ : (∏ u : {u : Option V // u ≠ b' ∧ u ≠ c'}, μ.real {eR (z₀, z) u}) =
      μ.real {z₀} * ∏ u : {u : V // u ≠ b ∧ u ≠ c}, μ.real {z u} := by
    rw [← eV.prod_comp, Fintype.prod_option]; simp [eR, optionProdEquiv]
  rw [hμ, mul_assoc]; congr 2; rw [edgeFinset_map_eq, Finset.prod_map]
  refine Finset.prod_congr rfl fun edge _ ↦ ?_; rcases edge with ⟨u, v⟩
  simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Function.Embedding.some_apply,
    kernelEdgeFactor_mk]
  dsimp only [eR]
  rw [hf x y z₀ z u, hf x y z₀ z v]

/-- Applying `marginX` to a two-root density adds an isolated second root `none`. -/
theorem marginX_rootedTwoDensity {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (U : Ω → Ω → ℝ) {b c : V} (hbc : b ≠ c)
    [DecidableRel (F.map Function.Embedding.some).Adj] :
    marginX μ (rootedTwoDensity μ F U b c) =
      rootedTwoDensity μ (F.map Function.Embedding.some) U (some b) none := by
  let eV : Option {u : V // u ≠ b ∧ u ≠ c} ≃ {u : Option V // u ≠ some b ∧ u ≠ none} :=
    { toFun := fun | none => ⟨some c, by simp [hbc.symm], by simp⟩
                   | some u => ⟨some u.1, by simp [u.2.1], by simp⟩
      invFun := fun | ⟨some v, hv, _⟩ =>
                        if hvc : v = c then none else some ⟨v, fun h ↦ hv (congrArg some h), hvc⟩
                    | ⟨none, _, hn⟩ => False.elim (hn rfl)
      left_inv := fun | none => by simp | some u => by simp [u.2.2]
      right_inv := fun | ⟨none, _, hw2⟩ => False.elim (hw2 rfl)
                       | ⟨some v, _, _⟩ => by dsimp only; by_cases hvc : v = c <;> simp [hvc] }
  ext x y; rw [marginX_apply]
  refine option_rootedTwoDensity_eq μ F U eV (fun x _ _ ↦ x) (fun _ _ z₀ ↦ z₀)
    (fun x y z₀ z w ↦ ?_) x y
  by_cases hwb : w = b; · subst hwb; simp
  by_cases hwc : w = c
  · subst hwc; simp [hwb, optionProdEquiv,
      show eV.symm ⟨some w, by simp [hbc.symm], by simp⟩ = none from eV.symm_apply_eq.mpr rfl]
  · simp [hwb, hwc, optionProdEquiv, show eV.symm ⟨some w, by simp [hwb], by simp⟩ =
      some ⟨w, hwb, hwc⟩ from eV.symm_apply_eq.mpr rfl]

/-- Applying `marginY` to a two-root density adds an isolated first root `none`. -/
theorem marginY_rootedTwoDensity {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (U : Ω → Ω → ℝ) {b c : V} (hbc : b ≠ c)
    [DecidableRel (F.map Function.Embedding.some).Adj] :
    marginY μ (rootedTwoDensity μ F U b c) =
      rootedTwoDensity μ (F.map Function.Embedding.some) U none (some c) := by
  let eV : Option {u : V // u ≠ b ∧ u ≠ c} ≃ {u : Option V // u ≠ none ∧ u ≠ some c} :=
    { toFun := fun | none => ⟨some b, by simp, by simp [hbc]⟩
                   | some u => ⟨some u.1, by simp, by simp [u.2.2]⟩
      invFun := fun | ⟨some v, _, hv⟩ =>
                        if hvb : v = b then none else some ⟨v, hvb, fun h ↦ hv (congrArg some h)⟩
                    | ⟨none, hn, _⟩ => False.elim (hn rfl)
      left_inv := fun | none => by simp | some u => by simp [u.2.1]
      right_inv := fun | ⟨none, hw1, _⟩ => False.elim (hw1 rfl)
                       | ⟨some v, _, _⟩ => by dsimp only; by_cases hvb : v = b <;> simp [hvb] }
  ext x y; rw [marginY_apply]
  refine option_rootedTwoDensity_eq μ F U eV (fun _ _ z₀ ↦ z₀) (fun _ y _ ↦ y)
    (fun x y z₀ z w ↦ ?_) x y
  by_cases hwb : w = b
  · subst hwb; simp [hbc, optionProdEquiv,
      show eV.symm ⟨some w, by simp, by simp [hbc]⟩ = none from eV.symm_apply_eq.mpr rfl]
  · by_cases hwc : w = c; · subst hwc; simp [hwb]
    simp [hwb, hwc, optionProdEquiv, show eV.symm ⟨some w, by simp, by simp [hwc]⟩ =
      some ⟨w, hwb, hwc⟩ from eV.symm_apply_eq.mpr rfl]

/-- Applying `avgKernel` to a two-root density adds two isolated roots `Sum.inr false` and
`Sum.inr true`. -/
theorem avgKernel_rootedTwoDensity {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (U : Ω → Ω → ℝ) {b c : V} (hbc : b ≠ c)
    [DecidableRel (F.map (Function.Embedding.inl : V ↪ V ⊕ Bool)).Adj] :
    avgKernel μ (rootedTwoDensity μ F U b c) =
      rootedTwoDensity μ (F.map (Function.Embedding.inl : V ↪ V ⊕ Bool))
        U (Sum.inr false) (Sum.inr true) := by
  let _ : Fintype Ω := Fintype.ofFinite Ω; ext x y
  let R' := {u : V ⊕ Bool // u ≠ Sum.inr false ∧ u ≠ Sum.inr true}
  let eV : V ≃ R' :=
    { toFun := fun v ↦ ⟨Sum.inl v, by simp, by simp⟩
      invFun := fun | ⟨Sum.inl v, _, _⟩ => v | ⟨Sum.inr false, h, _⟩ => False.elim (h rfl)
                    | ⟨Sum.inr true, _, h⟩ => False.elim (h rfl)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨q, h1, h2⟩ ↦ by
        rcases q with _ | (_ | _)
        · rfl
        · exact False.elim (h1 rfl)
        · exact False.elim (h2 rfl) }
  let eFun := (splitTwoEquiv (Ω := Ω) hbc).trans (Equiv.arrowCongr eV (Equiv.refl Ω))
  rw [avgKernel_apply, integral_prod_fintype_eq_sum μ, rootedTwoDensity_def,
    integral_pi_fintype_eq_sum μ, ← eFun.sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z₁ _ ↦ Finset.sum_congr rfl fun z₂ _ ↦ ?_
  rw [rootedTwoDensity_def, integral_pi_fintype_eq_sum μ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hμ : (∏ u : R', μ.real {eFun ((z₁, z₂), z) u}) =
      μ.real {z₁} * μ.real {z₂} * ∏ u : {u : V // u ≠ b ∧ u ≠ c}, μ.real {z u} := by
    rw [← eV.prod_comp]
    simpa [eFun, Equiv.arrowCongr] using prod_measureReal_splitTwoEquiv μ hbc z₁ z₂ z
  have hedge_eq : (∏ e ∈ F.edgeFinset, kernelEdgeFactor U
      (fun u ↦ if hv : u = b then z₁ else if hw : u = c then z₂ else z ⟨u, hv, hw⟩) e) =
      ∏ e ∈ (F.map (Function.Embedding.inl : V ↪ V ⊕ Bool)).edgeFinset, kernelEdgeFactor U
        (fun u ↦ if hv : u = Sum.inr false then x else if hw : u = Sum.inr true then y else
          eFun ((z₁, z₂), z) ⟨u, hv, hw⟩) e := by
    rw [edgeFinset_map_eq, Finset.prod_map]; refine Finset.prod_congr rfl fun edge _ ↦ ?_
    rcases edge with ⟨u, v⟩
    simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Function.Embedding.inl_apply,
      kernelEdgeFactor_mk]
    have hpt (w : V) : (if hv : w = b then z₁ else if hw : w = c then z₂ else z ⟨w, hv, hw⟩) =
        (if hv : (Sum.inl w : V ⊕ Bool) = Sum.inr false then x else
          if hw : (Sum.inl w : V ⊕ Bool) = Sum.inr true then y else
            eFun ((z₁, z₂), z) ⟨Sum.inl w, hv, hw⟩) := by
      by_cases hwb : w = b <;> by_cases hwc : w = c <;>
        simp [hwb, hwc, eFun, eV, splitTwoEquiv, Equiv.arrowCongr]
    rw [hpt u, hpt v]
  rw [hμ, hedge_eq]; ring

/-- Combined map bounds: cut-norm bounds for `selectedEdgeMap`, `marginX`, `marginY`, and
`avgKernel`, plus the isolated-root two-root density representations. -/
theorem lemma_mapbounds {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {b c i j : V} (hbc : b ≠ c) (hij : F.Adj i j)
    {U : Ω → Ω → ℝ} (hUbdd : ∀ x y, |U x y| ≤ 1)
    [DecidableRel (F.map Function.Embedding.some).Adj]
    [DecidableRel (F.map (Function.Embedding.inl : V ↪ V ⊕ Bool)).Adj] :
    (∀ X : Ω → Ω → ℝ, kernelCutNorm μ (selectedEdgeMap μ F b c i j U X) ≤ 4 * kernelCutNorm μ X) ∧
      (∀ K : Ω → Ω → ℝ, kernelCutNorm μ (marginX μ K) ≤ kernelCutNorm μ K) ∧
      (∀ K : Ω → Ω → ℝ, kernelCutNorm μ (marginY μ K) ≤ kernelCutNorm μ K) ∧
      (∀ K : Ω → Ω → ℝ, kernelCutNorm μ (avgKernel μ K) ≤ kernelCutNorm μ K) ∧
      (marginX μ (rootedTwoDensity μ F U b c) =
        rootedTwoDensity μ (F.map Function.Embedding.some) U (some b) none) ∧
      (marginY μ (rootedTwoDensity μ F U b c) =
        rootedTwoDensity μ (F.map Function.Embedding.some) U none (some c)) ∧
      (avgKernel μ (rootedTwoDensity μ F U b c) =
        rootedTwoDensity μ (F.map (Function.Embedding.inl : V ↪ V ⊕ Bool))
          U (Sum.inr false) (Sum.inr true)) :=
  ⟨fun X ↦ kernelCutNorm_selectedEdgeMap_le μ F hbc hij hUbdd X,
    fun K ↦ kernelCutNorm_marginX_le μ K, fun K ↦ kernelCutNorm_marginY_le μ K,
    fun K ↦ kernelCutNorm_avgKernel_le μ K, marginX_rootedTwoDensity μ F U hbc,
    marginY_rootedTwoDensity μ F U hbc, avgKernel_rootedTwoDensity μ F U hbc⟩

end SelectedEdgeAndMarginals

end Papers.arxiv_2610_39317

end
