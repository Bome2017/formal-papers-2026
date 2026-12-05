module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn E. Hare, Franklin Mendivil, "The
   attainable almost sure large dimensions", arXiv:2604.09899, https://arxiv.org/abs/2604.09899.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.IntermediateValue

/-!
# Random Moran Sets and Measures

This file formalizes the random Moran iterated function system (IFS) model, random Moran sets
$F_{\boldsymbol{\lambda}}$, random probability measures $\mu_{\boldsymbol{\lambda}}$, and the
almost sure Hausdorff dimension parameter $D$ of $F_{\boldsymbol{\lambda}}$.

## Main declarations

- `UnitSimilarity`: affine contracting similarity mapping $[0, 1]$ into $[0, 1]$.
- `MoranIFSFamily`: strongly separated family of $K$-map IFSs on $[0, 1]$ with
  uniform contraction bounds $0 < K \cdot A \le B < 1$, separation $\tau \le (1 - B) / K$,
  and probability distribution $Q$.
- `RandomMoranModel`: random Moran model extending `MoranIFSFamily` with probability
  weights, joint law $P$ with marginal $Q$, and negative moment condition.
- `ProbSimplex`, `ValidProbVec`: closed probability simplex and subtype of
  strictly positive probability vectors on `Fin K`.
- `MoranIFSFamily.singleWeightModel`, `MoranIFSFamily.dependentWeightModel`:
  single-probability (independent) and dependent random Moran models on a fixed IFS family.
- `moranComp`, `moranInterval`, `moranSet`,
  `moranCode`, `moranMeasure`: level-$n$ Moran compositions and intervals,
  random Moran attractor $F_{\boldsymbol{\lambda}}$, symbolic coding map, and random probability
  measure $\mu_{\boldsymbol{\lambda}}$ with measure-of-cylinder, support, and doubling theorems.
- `hausdorffPressure`, `hausdorffDimParam`: pressure function
  $x \mapsto \mathbb{E}[\log \sum_i a(i, u)^x]$ and the unique nonnegative solution $D \in (0, 1)$.
- `sampleNonEquiFamily`, `sampleRandomMoranModel`: concrete non-degenerate
  non-equicontractive intended-domain witnesses.

## Source correspondence

Formalizes Section 2 (`\label{sec:construction}`, `\label{eq:scaling_constraints}`,
`\label{eq:probability_constraints}`) and the almost sure Hausdorff dimension equation
(`\label{eq:ASHausdorff}`) of `RangeLargeDimFunc_arxiv.tex`
(`arXiv:2604.09899v1`).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Metric Set

namespace Papers.arxiv_2604_09899

/-! ### Affine similarities on the unit interval -/

/-- An affine similarity on `ℝ` mapping `[0, 1]` into `[0, 1]` with positive contraction ratio
and orientation `sign ∈ {1, -1}`. -/
@[ext]
structure UnitSimilarity where
  /-- Scaling ratio `a > 0`. -/
  ratio : ℝ
  /-- Translation offset `b`. -/
  offset : ℝ
  /-- Orientation sign (`1` for increasing, `-1` for decreasing). -/
  sign : ℝ
  /-- The scaling ratio is strictly positive. -/
  ratio_pos : 0 < ratio
  /-- The sign is `1` or `-1`. -/
  sign_eq : sign = 1 ∨ sign = -1
  /-- The similarity maps `[0, 1]` into `[0, 1]`. -/
  mapsTo_unit : Set.MapsTo (fun x ↦ sign * ratio * x + offset) (Icc 0 1) (Icc 0 1)

namespace UnitSimilarity

/-- Evaluation of a `UnitSimilarity` as a map `ℝ → ℝ`. -/
def toFun (S : UnitSimilarity) (x : ℝ) : ℝ :=
  S.sign * S.ratio * x + S.offset

/-- Coercion of a `UnitSimilarity` to its underlying affine map `ℝ → ℝ`. -/
instance instCoeFun : CoeFun UnitSimilarity (fun _ ↦ ℝ → ℝ) := ⟨UnitSimilarity.toFun⟩

lemma toFun_def (S : UnitSimilarity) (x : ℝ) : S x = S.sign * S.ratio * x + S.offset := rfl

@[grind =]
lemma apply_eq (S : UnitSimilarity) (x : ℝ) : S.toFun x = S.sign * S.ratio * x + S.offset := rfl

@[simp]
lemma abs_sign (S : UnitSimilarity) : |S.sign| = 1 := by rcases S.sign_eq with h | h <;> simp [h]

@[simp]
lemma sign_sq (S : UnitSimilarity) : S.sign ^ 2 = 1 := by rcases S.sign_eq with h | h <;> simp [h]

@[simp]
lemma sign_ne_zero (S : UnitSimilarity) : S.sign ≠ 0 := by rcases S.sign_eq with h | h <;> simp [h]

/-- A `UnitSimilarity` scales distances by `S.ratio`. -/
@[simp, grind =]
lemma dist_apply (S : UnitSimilarity) (x y : ℝ) : dist (S x) (S y) = S.ratio * dist x y := by
  simp only [Real.dist_eq, toFun_def]
  have h : S.sign * S.ratio * x + S.offset - (S.sign * S.ratio * y + S.offset) =
      S.sign * S.ratio * (x - y) := by ring
  rw [h, abs_mul, abs_mul, S.abs_sign, one_mul, abs_of_pos S.ratio_pos]

lemma mapsTo_Icc (S : UnitSimilarity) : Set.MapsTo S (Icc 0 1) (Icc 0 1) := S.mapsTo_unit

lemma apply_mem_Icc (S : UnitSimilarity) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    S x ∈ Icc (0 : ℝ) 1 := S.mapsTo_unit hx

lemma continuous (S : UnitSimilarity) : Continuous S := by
  change Continuous (fun x ↦ S.sign * S.ratio * x + S.offset); fun_prop

lemma injective (S : UnitSimilarity) : Function.Injective S := by
  intro x y hxy
  have h0 : dist (S x) (S y) = 0 := by rw [hxy, dist_self]
  rw [S.dist_apply] at h0
  exact dist_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left S.ratio_pos.ne')

lemma ratio_le_one (S : UnitSimilarity) : S.ratio ≤ 1 := by
  have h0 := S.apply_mem_Icc (by simp : (0 : ℝ) ∈ Icc 0 1)
  have h1 := S.apply_mem_Icc (by simp : (1 : ℝ) ∈ Icc 0 1)
  have hd : dist (S 0) (S 1) = S.ratio := by rw [S.dist_apply, Real.dist_eq]; norm_num
  rw [← hd, Real.dist_eq, abs_sub_le_iff]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

/-- The image of `[0, 1]` under `S` is the closed interval between `S 0` and `S 1`. -/
lemma image_Icc (S : UnitSimilarity) :
    S '' Icc 0 1 = Icc (min (S 0) (S 1)) (max (S 0) (S 1)) := by
  rcases S.sign_eq with hpos | hneg
  · have hS0 : S 0 = S.offset := by simp [toFun_def]
    have hS1 : S 1 = S.ratio + S.offset := by simp [toFun_def, hpos]
    have hle : S 0 ≤ S 1 := by linarith [S.ratio_pos]
    rw [min_eq_left hle, max_eq_right hle]
    ext y; constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      simp only [toFun_def, hpos, one_mul, mem_Icc]
      constructor <;> nlinarith [S.ratio_pos]
    · rintro ⟨hy0, hy1⟩
      refine ⟨(y - S.offset) / S.ratio, ⟨div_nonneg (by linarith) S.ratio_pos.le,
        (div_le_one S.ratio_pos).mpr (by linarith)⟩, ?_⟩
      simp only [toFun_def, hpos, one_mul]; field_simp [S.ratio_pos.ne']; ring
  · have hS0 : S 0 = S.offset := by simp [toFun_def]
    have hS1 : S 1 = -S.ratio + S.offset := by simp [toFun_def, hneg]
    have hle : S 1 ≤ S 0 := by linarith [S.ratio_pos]
    rw [min_eq_right hle, max_eq_left hle]
    ext y; constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      simp only [toFun_def, hneg, neg_mul, one_mul, mem_Icc]
      constructor <;> nlinarith [S.ratio_pos]
    · rintro ⟨hy0, hy1⟩
      refine ⟨(S.offset - y) / S.ratio, ⟨div_nonneg (by linarith) S.ratio_pos.le,
        (div_le_one S.ratio_pos).mpr (by linarith)⟩, ?_⟩
      simp only [toFun_def, hneg, neg_mul, one_mul]; field_simp [S.ratio_pos.ne']; ring

/-- The diameter of `S '' [0, 1]` equals `S.ratio`. -/
@[simp]
lemma diam_image_Icc (S : UnitSimilarity) : Metric.diam (S '' Icc 0 1) = S.ratio := by
  rw [S.image_Icc, Real.diam_Icc min_le_max]
  have hmax : max (S 0) (S 1) - min (S 0) (S 1) = dist (S 0) (S 1) := by
    rw [Real.dist_eq]
    rcases le_total (S 0) (S 1) with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
  rw [hmax, S.dist_apply, Real.dist_eq]; norm_num

/-- Identity similarity on `[0, 1]`. -/
def id : UnitSimilarity where
  ratio := 1
  offset := 0
  sign := 1
  ratio_pos := zero_lt_one
  sign_eq := Or.inl rfl
  mapsTo_unit := by intro x hx; simpa using hx

@[simp, grind =] lemma id_ratio : UnitSimilarity.id.ratio = 1 := rfl
@[simp, grind =] lemma id_offset : UnitSimilarity.id.offset = 0 := rfl
@[simp, grind =] lemma id_sign : UnitSimilarity.id.sign = 1 := rfl
@[simp, grind =] lemma id_apply (x : ℝ) : UnitSimilarity.id x = x := by simp [toFun_def]

/-- Composition of two `UnitSimilarity` maps. -/
def comp (S T : UnitSimilarity) : UnitSimilarity where
  ratio := S.ratio * T.ratio
  offset := S.sign * S.ratio * T.offset + S.offset
  sign := S.sign * T.sign
  ratio_pos := mul_pos S.ratio_pos T.ratio_pos
  sign_eq := by rcases S.sign_eq with hs | hs <;> rcases T.sign_eq with ht | ht <;> simp [hs, ht]
  mapsTo_unit := by
    intro x hx
    convert S.apply_mem_Icc (T.apply_mem_Icc hx) using 1
    simp only [toFun_def]; ring

@[simp, grind =]
lemma comp_ratio (S T : UnitSimilarity) : (S.comp T).ratio = S.ratio * T.ratio := rfl

@[simp, grind =]
lemma comp_sign (S T : UnitSimilarity) : (S.comp T).sign = S.sign * T.sign := rfl

@[simp, grind =]
lemma comp_apply (S T : UnitSimilarity) (x : ℝ) : (S.comp T) x = S (T x) := by
  simp only [comp, toFun_def]; ring

@[simp] lemma id_comp (S : UnitSimilarity) : UnitSimilarity.id.comp S = S := by ext <;> simp [comp]
@[simp] lemma comp_id (S : UnitSimilarity) : S.comp UnitSimilarity.id = S := by ext <;> simp [comp]
lemma comp_assoc (S T U : UnitSimilarity) : (S.comp T).comp U = S.comp (T.comp U) := by
  ext <;> simp [comp] <;> ring

end UnitSimilarity

/-! ### Strongly separated random Moran IFS families -/

/-- A measurable family of $K$-map strongly separated contracting IFSs on $[0, 1]$ together with
a probability measure $Q$ on the index space `𝒜`, satisfying $0 < K \cdot A \le B < 1$,
$0 < \tau \le (1 - B) / K$, $A \le a(i, u)$, $\sum_{i=1}^K a(i, u) \le B$, and
$\mathrm{dist}(S_i(u)[0,1], S_j(u)[0,1]) \ge \tau$. -/
structure MoranIFSFamily (𝒜 : Type*) [MeasurableSpace 𝒜] where
  /-- Number of similarities in each IFS. -/
  K : ℕ
  /-- At least two maps per IFS. -/
  two_le_K : 2 ≤ K
  /-- Uniform lower bound on contraction ratios. -/
  A : ℝ
  /-- Uniform upper bound on the sum of contraction ratios. -/
  B : ℝ
  /-- Uniform strong separation parameter. -/
  τ : ℝ
  /-- Positivity of `A`. -/
  A_pos : 0 < A
  /-- Compatibility constraint `K * A ≤ B`. -/
  K_mul_A_le_B : (K : ℝ) * A ≤ B
  /-- Strict contraction `B < 1`. -/
  B_lt_one : B < 1
  /-- Positivity of `τ`. -/
  τ_pos : 0 < τ
  /-- Compatibility constraint `τ ≤ (1 - B) / K`. -/
  τ_le : τ ≤ (1 - B) / K
  /-- Family of $K$ affine similarities on $[0, 1]$ indexed by `u : 𝒜`. -/
  ifs : 𝒜 → Fin K → UnitSimilarity
  /-- Measurability of each contraction ratio. -/
  measurable_ratio : ∀ i : Fin K, Measurable (fun u ↦ (ifs u i).ratio)
  /-- Measurability of each translation offset. -/
  measurable_offset : ∀ i : Fin K, Measurable (fun u ↦ (ifs u i).offset)
  /-- Measurability of each sign. -/
  measurable_sign : ∀ i : Fin K, Measurable (fun u ↦ (ifs u i).sign)
  /-- Uniform lower bound `A ≤ a(i, u)`. -/
  A_le_ratio : ∀ u (i : Fin K), A ≤ (ifs u i).ratio
  /-- Uniform upper bound `∑ i, a(i, u) ≤ B`. -/
  sum_ratio_le_B : ∀ u, ∑ i : Fin K, (ifs u i).ratio ≤ B
  /-- Uniform strong separation between distinct child images of `[0, 1]`. -/
  separated : ∀ u {i j : Fin K}, i ≠ j →
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, τ ≤ dist (ifs u i x) (ifs u j y)
  /-- Probability law on the IFS index space `𝒜`. -/
  Q : Measure 𝒜
  /-- `Q` is a probability measure. -/
  isProb_Q : IsProbabilityMeasure Q

attribute [instance] MoranIFSFamily.isProb_Q

namespace MoranIFSFamily

variable {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)

/-- Contraction ratio `a(i, u)` of the `i`-th similarity in IFS `u`. -/
def ratio (u : 𝒜) (i : Fin F.K) : ℝ := (F.ifs u i).ratio

lemma ratio_def (u : 𝒜) (i : Fin F.K) : F.ratio u i = (F.ifs u i).ratio := rfl
lemma K_pos : 0 < F.K := lt_of_lt_of_le (by norm_num) F.two_le_K
lemma nonempty_finK : Nonempty (Fin F.K) := ⟨⟨0, F.K_pos⟩⟩
lemma ratio_pos (u : 𝒜) (i : Fin F.K) : 0 < F.ratio u i := lt_of_lt_of_le F.A_pos (F.A_le_ratio u i)

lemma ratio_le_sum (u : 𝒜) (i : Fin F.K) : F.ratio u i ≤ ∑ j : Fin F.K, F.ratio u j :=
  Finset.single_le_sum (fun j _ ↦ (F.ratio_pos u j).le) (Finset.mem_univ i)

lemma ratio_le_B (u : 𝒜) (i : Fin F.K) : F.ratio u i ≤ F.B :=
  le_trans (F.ratio_le_sum u i) (F.sum_ratio_le_B u)

lemma ratio_lt_one (u : 𝒜) (i : Fin F.K) : F.ratio u i < 1 :=
  lt_of_le_of_lt (F.ratio_le_B u i) F.B_lt_one

lemma B_pos : 0 < F.B :=
  lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr F.K_pos) F.A_pos) F.K_mul_A_le_B

lemma A_lt_B : F.A < F.B := by
  have hK : (2 : ℝ) ≤ (F.K : ℝ) := by exact_mod_cast F.two_le_K
  nlinarith [F.A_pos, F.K_mul_A_le_B]

lemma A_lt_one : F.A < 1 := lt_trans F.A_lt_B F.B_lt_one

private lemma exists_ne_finK (i : Fin F.K) : ∃ j : Fin F.K, j ≠ i := by
  by_cases h0 : i = ⟨0, F.K_pos⟩
  · refine ⟨⟨1, lt_of_lt_of_le (by norm_num) F.two_le_K⟩, ?_⟩
    rw [h0]; simp [Fin.ext_iff]
  · exact ⟨⟨0, F.K_pos⟩, Ne.symm h0⟩

lemma ratio_le_B_sub_A (u : 𝒜) (i : Fin F.K) : F.ratio u i ≤ F.B - F.A := by
  rcases F.exists_ne_finK i with ⟨j, hji⟩
  have hsum : F.ratio u i + F.ratio u j ≤ ∑ k : Fin F.K, F.ratio u k := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, j} : Finset (Fin F.K))) (fun k _ _ ↦ (F.ratio_pos u k).le)
    rwa [Finset.sum_pair (Ne.symm hji)] at hle
  linarith [show F.A ≤ F.ratio u j from F.A_le_ratio u j,
    show ∑ k : Fin F.K, F.ratio u k ≤ F.B from F.sum_ratio_le_B u]

lemma ratio_le_one_sub_A (u : 𝒜) (i : Fin F.K) : F.ratio u i ≤ 1 - F.A :=
  le_trans (F.ratio_le_B_sub_A u i) (by linarith [F.B_lt_one])

lemma min_ratio_lt_sum_ratio (u : 𝒜) (i : Fin F.K) :
    F.ratio u i < ∑ j : Fin F.K, F.ratio u j := by
  rcases F.exists_ne_finK i with ⟨j, hji⟩
  have hsum : F.ratio u i + F.ratio u j ≤ ∑ k : Fin F.K, F.ratio u k := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, j} : Finset (Fin F.K))) (fun k _ _ ↦ (F.ratio_pos u k).le)
    rwa [Finset.sum_pair (Ne.symm hji)] at hle
  linarith [F.ratio_pos u j]

lemma log_B_neg : Real.log F.B < 0 := Real.log_neg F.B_pos F.B_lt_one
lemma log_A_neg : Real.log F.A < 0 := Real.log_neg F.A_pos F.A_lt_one

lemma log_ratio_neg (u : 𝒜) (i : Fin F.K) : Real.log (F.ratio u i) < 0 :=
  Real.log_neg (F.ratio_pos u i) (F.ratio_lt_one u i)

lemma log_A_le_log_ratio (u : 𝒜) (i : Fin F.K) : Real.log F.A ≤ Real.log (F.ratio u i) :=
  Real.log_le_log F.A_pos (F.A_le_ratio u i)

lemma log_ratio_le_log_B (u : 𝒜) (i : Fin F.K) : Real.log (F.ratio u i) ≤ Real.log F.B :=
  Real.log_le_log (F.ratio_pos u i) (F.ratio_le_B u i)

/-- Uniform two-sided bounds `|log B| ≤ |log a(i, u)| ≤ |log A|` on log contraction ratios. -/
lemma abs_log_ratio_bounds (u : 𝒜) (i : Fin F.K) :
    |Real.log F.B| ≤ |Real.log (F.ratio u i)| ∧ |Real.log (F.ratio u i)| ≤ |Real.log F.A| := by
  rw [abs_of_neg F.log_B_neg, abs_of_neg (F.log_ratio_neg u i), abs_of_neg F.log_A_neg]
  exact ⟨neg_le_neg (F.log_ratio_le_log_B u i), neg_le_neg (F.log_A_le_log_ratio u i)⟩

end MoranIFSFamily

/-! ### Random Moran model with probability weights -/

/-- A random Moran model extending a `MoranIFSFamily 𝒜` with measurable probability weights on
`𝒲`, a joint probability measure `P` on `𝒜 × 𝒲` with first marginal `Q`, and a uniform negative
moment bound `∃ t > 0, ∀ i, ∫⁻ p, (ENNReal.ofReal (weight p.2 i)) ^ (-t) ∂P < ⊤`. -/
structure RandomMoranModel (𝒜 𝒲 : Type*) [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
    extends MoranIFSFamily 𝒜 where
  /-- Probability weight `p(i, v)` associated with child `i` and parameter `v : 𝒲`. -/
  weight : 𝒲 → Fin K → ℝ
  /-- Measurability of each probability weight component. -/
  measurable_weight : ∀ i : Fin K, Measurable (fun v ↦ weight v i)
  /-- Nonnegativity of probability weights. -/
  weight_nonneg : ∀ v (i : Fin K), 0 ≤ weight v i
  /-- Probability weights sum to `1`. -/
  sum_weight_eq_one : ∀ v, ∑ i : Fin K, weight v i = 1
  /-- Joint probability measure `P` on `Λ = 𝒜 × 𝒲`. -/
  P : Measure (𝒜 × 𝒲)
  /-- `P` is a probability measure. -/
  isProb_P : IsProbabilityMeasure P
  /-- The first marginal of `P` equals `Q`. -/
  map_fst_P : P.map Prod.fst = Q
  /-- Negative moment finiteness guaranteeing `p(i, λ) ∈ (0, 1)` almost surely. -/
  neg_moment : ∃ t : ℝ, 0 < t ∧
    ∀ i : Fin K, ∫⁻ p, (ENNReal.ofReal (weight p.2 i)) ^ (-t) ∂P < ⊤

attribute [instance] RandomMoranModel.isProb_P

namespace RandomMoranModel

variable {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒲] (M : RandomMoranModel 𝒜 𝒲)

lemma weight_le_one (v : 𝒲) (i : Fin M.K) : M.weight v i ≤ 1 := by
  calc M.weight v i ≤ ∑ j : Fin M.K, M.weight v j :=
        Finset.single_le_sum (fun j _ ↦ M.weight_nonneg v j) (Finset.mem_univ i)
    _ = 1 := M.sum_weight_eq_one v

/-- The infinite product probability measure `P^ℕ` on `ℕ → 𝒜 × 𝒲`. -/
noncomputable def prodMeasure : Measure (ℕ → 𝒜 × 𝒲) :=
  Measure.infinitePi (fun _ : ℕ ↦ M.P)

lemma prodMeasure_def : M.prodMeasure = Measure.infinitePi (fun _ : ℕ ↦ M.P) := rfl

/-- `M.prodMeasure` is a probability measure on `ℕ → 𝒜 × 𝒲`. -/
instance isProbabilityMeasure_prodMeasure : IsProbabilityMeasure M.prodMeasure := by
  rw [prodMeasure_def]; infer_instance

/-- Independence of the IFS scaling factors and the probability weights with respect to a
measure `R` on `𝒲`. -/
def IsIndependent (R : Measure 𝒲) : Prop :=
  M.P = M.Q.prod R

@[simp, grind =]
lemma isIndependent_def (R : Measure 𝒲) :
    M.IsIndependent R ↔ M.P = M.Q.prod R := Iff.rfl

/-- Almost surely under `M.P`, every probability weight `weight p.2 i` is strictly positive. -/
lemma ae_weight_pos (i : Fin M.K) : ∀ᵐ p ∂M.P, 0 < M.weight p.2 i := by
  rcases M.neg_moment with ⟨t, ht, hfin⟩
  have hae_fin : ∀ᵐ p ∂M.P, (ENNReal.ofReal (M.weight p.2 i)) ^ (-t) ≠ ⊤ :=
    ae_lt_top' ((ENNReal.measurable_ofReal.comp
      ((M.measurable_weight i).comp measurable_snd)).pow_const (-t)).aemeasurable
      (hfin i).ne |>.mono fun _ h ↦ h.ne
  filter_upwards [hae_fin] with p hp
  by_contra hle
  push Not at hle
  have h0 : M.weight p.2 i = 0 := le_antisymm hle (M.weight_nonneg p.2 i)
  rw [h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr ht)] at hp
  exact hp rfl

/-- Almost surely under `M.P`, all probability weights are simultaneously strictly positive. -/
lemma ae_forall_weight_pos : ∀ᵐ p ∂M.P, ∀ i : Fin M.K, 0 < M.weight p.2 i :=
  ae_all_iff.mpr M.ae_weight_pos

/-- Almost surely under `M.P`, every probability weight `weight p.2 i` is strictly less than `1`. -/
lemma ae_weight_lt_one (i : Fin M.K) : ∀ᵐ p ∂M.P, M.weight p.2 i < 1 := by
  filter_upwards [M.ae_forall_weight_pos] with p hp
  rcases M.toMoranIFSFamily.exists_ne_finK i with ⟨j, hji⟩
  have hsum : M.weight p.2 i + M.weight p.2 j ≤ ∑ k : Fin M.K, M.weight p.2 k := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, j} : Finset (Fin M.K))) (fun k _ _ ↦ M.weight_nonneg p.2 k)
    rwa [Finset.sum_pair (Ne.symm hji)] at hle
  linarith [hp j, M.sum_weight_eq_one p.2]

/-- Almost surely under `M.P`, all probability weights are simultaneously strictly less than `1`. -/
lemma ae_forall_weight_lt_one : ∀ᵐ p ∂M.P, ∀ i : Fin M.K, M.weight p.2 i < 1 :=
  ae_all_iff.mpr M.ae_weight_lt_one

/-- Almost surely under `M.prodMeasure`, all weights at all levels are strictly positive. -/
lemma ae_prodMeasure_weight_pos :
    ∀ᵐ ω ∂M.prodMeasure, ∀ n (i : Fin M.K), 0 < M.weight (ω n).2 i :=
  ae_all_iff.mpr fun n ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ M.P) n).quasiMeasurePreserving.ae
      M.ae_forall_weight_pos

end RandomMoranModel

/-! ### Probability simplex, valid probability vectors, and canonical models -/

/-- The closed probability simplex on `Fin K`, inheriting the subtype metric, topology, and
measurable space from `Fin K → ℝ`. -/
abbrev ProbSimplex (K : ℕ) :=
  { p : Fin K → ℝ // (∀ i : Fin K, 0 ≤ p i) ∧ ∑ i : Fin K, p i = 1 }

/-- The space of strictly positive probability weight vectors on `Fin K`, carrying the subtype
topology and metric inherited from `Fin K → ℝ`. -/
abbrev ValidProbVec (K : ℕ) :=
  { p : Fin K → ℝ // (∀ i : Fin K, 0 < p i) ∧ ∑ i : Fin K, p i = 1 }

namespace MoranIFSFamily

variable {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)

/-- Single-probability random Moran model on a fixed IFS family `F` and a fixed strictly positive
probability vector `p : ValidProbVec F.K`. -/
noncomputable def singleWeightModel (p : ValidProbVec F.K) : RandomMoranModel 𝒜 Unit where
  toMoranIFSFamily := F
  weight := fun _ i ↦ p.1 i
  measurable_weight := fun _ ↦ measurable_const
  weight_nonneg := fun _ i ↦ (p.2.1 i).le
  sum_weight_eq_one := fun _ ↦ p.2.2
  P := F.Q.prod (Measure.dirac ())
  isProb_P := inferInstance
  map_fst_P := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  neg_moment := by
    refine ⟨1, zero_lt_one, fun i ↦ ?_⟩
    rw [lintegral_const, measure_univ, mul_one, ENNReal.rpow_neg_one]
    exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (p.2.1 i))

lemma singleWeightModel_isIndependent (p : ValidProbVec F.K) :
    (F.singleWeightModel p).IsIndependent (Measure.dirac ()) := rfl

@[simp]
lemma singleWeightModel_weight (p : ValidProbVec F.K) (v : Unit) (i : Fin F.K) :
    (F.singleWeightModel p).weight v i = p.1 i := rfl

/-- Dependent-probability random Moran model constructed from a measurable family of probability
vectors `p : 𝒜 → Fin F.K → ℝ` satisfying a negative moment condition under `F.Q`. -/
noncomputable def dependentWeightModel (p : 𝒜 → Fin F.K → ℝ)
    (hp_meas : ∀ i, Measurable (fun u ↦ p u i))
    (hp_nonneg : ∀ u i, 0 ≤ p u i)
    (hp_sum : ∀ u, ∑ i : Fin F.K, p u i = 1)
    (hp_neg : ∃ t : ℝ, 0 < t ∧
      ∀ i : Fin F.K, ∫⁻ u, (ENNReal.ofReal (p u i)) ^ (-t) ∂F.Q < ⊤) :
    RandomMoranModel 𝒜 (ProbSimplex F.K) where
  toMoranIFSFamily := F
  weight := fun v i ↦ v.1 i
  measurable_weight := fun i ↦ (measurable_pi_apply i).comp measurable_subtype_coe
  weight_nonneg := fun v i ↦ v.2.1 i
  sum_weight_eq_one := fun v ↦ v.2.2
  P := F.Q.map (fun u ↦ (u, (⟨p u, hp_nonneg u, hp_sum u⟩ : ProbSimplex F.K)))
  isProb_P := inferInstance
  map_fst_P := by
    have hφ : Measurable (fun u ↦ (u, (⟨p u, hp_nonneg u, hp_sum u⟩ : ProbSimplex F.K))) :=
      measurable_id.prodMk (Measurable.subtype_mk (measurable_pi_iff.mpr hp_meas))
    rw [Measure.map_map measurable_fst hφ]
    exact Measure.map_id
  neg_moment := by
    have hφ : Measurable (fun u ↦ (u, (⟨p u, hp_nonneg u, hp_sum u⟩ : ProbSimplex F.K))) :=
      measurable_id.prodMk (Measurable.subtype_mk (measurable_pi_iff.mpr hp_meas))
    rcases hp_neg with ⟨t, ht, hfin⟩
    refine ⟨t, ht, fun i ↦ ?_⟩
    have hm : Measurable (fun q : 𝒜 × ProbSimplex F.K ↦ (ENNReal.ofReal (q.2.1 i)) ^ (-t)) :=
      (ENNReal.measurable_ofReal.comp
        (((measurable_pi_apply i).comp measurable_subtype_coe).comp measurable_snd)).pow_const (-t)
    rw [lintegral_map hm hφ]
    exact hfin i

@[simp]
lemma dependentWeightModel_weight (p : 𝒜 → Fin F.K → ℝ)
    (hp_meas : ∀ i, Measurable (fun u ↦ p u i)) (hp_nonneg : ∀ u i, 0 ≤ p u i)
    (hp_sum : ∀ u, ∑ i : Fin F.K, p u i = 1)
    (hp_neg : ∃ t : ℝ, 0 < t ∧ ∀ i : Fin F.K, ∫⁻ u, (ENNReal.ofReal (p u i)) ^ (-t) ∂F.Q < ⊤)
    (v : ProbSimplex F.K) (i : Fin F.K) :
    (F.dependentWeightModel p hp_meas hp_nonneg hp_sum hp_neg).weight v i = v.1 i := rfl

lemma dependentWeightModel_P_def (p : 𝒜 → Fin F.K → ℝ)
    (hp_meas : ∀ i, Measurable (fun u ↦ p u i)) (hp_nonneg : ∀ u i, 0 ≤ p u i)
    (hp_sum : ∀ u, ∑ i : Fin F.K, p u i = 1)
    (hp_neg : ∃ t : ℝ, 0 < t ∧ ∀ i : Fin F.K, ∫⁻ u, (ENNReal.ofReal (p u i)) ^ (-t) ∂F.Q < ⊤) :
    (F.dependentWeightModel p hp_meas hp_nonneg hp_sum hp_neg).P =
      F.Q.map (fun u ↦ (u, (⟨p u, hp_nonneg u, hp_sum u⟩ : ProbSimplex F.K))) := rfl

end MoranIFSFamily

/-! ### Moran intervals, random Moran attractor, coding map, and random measure -/

section MoranGeometry

variable {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)

/-- Prefix of a word `w : Fin (n + 1) → α` of length `n`. -/
def initWord {α : Type*} {n : ℕ} (w : Fin (n + 1) → α) : Fin n → α := fun k ↦ w k.castSucc

/-- Append a letter `j` to the end of a finite word `w : Fin n → α`. -/
def snocWord {α : Type*} {n : ℕ} (w : Fin n → α) (j : α) : Fin (n + 1) → α := Fin.snoc w j

@[simp]
lemma initWord_snocWord {α : Type*} {n : ℕ} (w : Fin n → α) (j : α) :
    initWord (snocWord w j) = w := by funext k; simp [initWord, snocWord]

@[simp]
lemma snocWord_last {α : Type*} {n : ℕ} (w : Fin n → α) (j : α) :
    snocWord w j (Fin.last n) = j := by simp [snocWord]

/-- Level-`n` Moran similarity `S_{w 0}(u 0) ∘ ... ∘ S_{w (n-1)}(u (n-1))`. -/
def moranComp (u : ℕ → 𝒜) : ∀ n : ℕ, (Fin n → Fin F.K) → UnitSimilarity
  | 0, _ => UnitSimilarity.id
  | n + 1, w => (moranComp u n (initWord w)).comp (F.ifs (u n) (w (Fin.last n)))

lemma moranComp_zero (u : ℕ → 𝒜) (w : Fin 0 → Fin F.K) :
    moranComp F u 0 w = UnitSimilarity.id := rfl

lemma moranComp_succ (u : ℕ → 𝒜) (n : ℕ) (w : Fin (n + 1) → Fin F.K) :
    moranComp F u (n + 1) w =
      (moranComp F u n (initWord w)).comp (F.ifs (u n) (w (Fin.last n))) := rfl

@[simp]
lemma moranComp_snoc (u : ℕ → 𝒜) (n : ℕ) (w : Fin n → Fin F.K) (j : Fin F.K) :
    moranComp F u (n + 1) (snocWord w j) = (moranComp F u n w).comp (F.ifs (u n) j) := by
  simp [moranComp_succ]

/-- The scaling ratio of `moranComp F u n w` is the product of the first `n` contraction ratios. -/
lemma moranComp_ratio (u : ℕ → 𝒜) :
    ∀ (n : ℕ) (w : Fin n → Fin F.K),
      (moranComp F u n w).ratio = ∏ k : Fin n, F.ratio (u k) (w k)
  | 0, _ => by simp [moranComp_zero]
  | n + 1, w => by
    rw [moranComp_succ, UnitSimilarity.comp_ratio, moranComp_ratio u n (initWord w),
      Fin.prod_univ_castSucc]; rfl

lemma moranComp_ratio_le_pow_B (u : ℕ → 𝒜) (n : ℕ) (w : Fin n → Fin F.K) :
    (moranComp F u n w).ratio ≤ F.B ^ n := by
  rw [moranComp_ratio]
  exact (Finset.prod_le_prod₀ (fun k _ ↦ (F.ratio_pos _ _).le)
    (fun k _ ↦ F.ratio_le_B _ _)).trans_eq (by simp)

lemma pow_A_le_moranComp_ratio (u : ℕ → 𝒜) (n : ℕ) (w : Fin n → Fin F.K) :
    F.A ^ n ≤ (moranComp F u n w).ratio := by
  rw [moranComp_ratio]
  exact (by simp : F.A ^ n = ∏ _k : Fin n, F.A).trans_le
    (Finset.prod_le_prod₀ (fun _ _ ↦ F.A_pos.le) (fun k _ ↦ F.A_le_ratio _ _))

/-- The level-`n` Moran interval `I_{w 0, ..., w (n-1)}(u) = moranComp F u n w '' [0, 1]`. -/
def moranInterval (u : ℕ → 𝒜) (n : ℕ) (w : Fin n → Fin F.K) : Set ℝ :=
  moranComp F u n w '' Icc 0 1

lemma moranInterval_def (u : ℕ → 𝒜) (n : ℕ) (w : Fin n → Fin F.K) :
    moranInterval F u n w = moranComp F u n w '' Icc 0 1 := rfl

lemma moranInterval_zero (u : ℕ → 𝒜) (w : Fin 0 → Fin F.K) :
    moranInterval F u 0 w = Icc 0 1 := by ext x; simp [moranInterval_def, moranComp_zero]

lemma moranInterval_compact (u : ℕ → 𝒜) (n : ℕ) (w : Fin n → Fin F.K) :
    IsCompact (moranInterval F u n w) := isCompact_Icc.image (moranComp F u n w).continuous

lemma moranInterval_closed (u : ℕ → 𝒜) (n : ℕ) (w : Fin n → Fin F.K) :
    IsClosed (moranInterval F u n w) := (moranInterval_compact F u n w).isClosed

lemma moranInterval_measurableSet (u : ℕ → 𝒜) (n : ℕ) (w : Fin n → Fin F.K) :
    MeasurableSet (moranInterval F u n w) := (moranInterval_closed F u n w).measurableSet

lemma moranInterval_nonempty (u : ℕ → 𝒜) (n : ℕ) (w : Fin n → Fin F.K) :
    (moranInterval F u n w).Nonempty := ⟨moranComp F u n w 0, 0, by simp, rfl⟩

lemma moranInterval_subset_Icc (u : ℕ → 𝒜) (n : ℕ) (w : Fin n → Fin F.K) :
    moranInterval F u n w ⊆ Icc 0 1 := by
  rintro _ ⟨x, hx, rfl⟩; exact (moranComp F u n w).apply_mem_Icc hx

/-- The diameter of a level-`n` Moran interval equals `∏ k : Fin n, F.ratio (u k) (w k)`. -/
lemma moranInterval_diam_eq (u : ℕ → 𝒜) (n : ℕ) (w : Fin n → Fin F.K) :
    Metric.diam (moranInterval F u n w) = ∏ k : Fin n, F.ratio (u k) (w k) := by
  rw [moranInterval_def, UnitSimilarity.diam_image_Icc, moranComp_ratio]

/-- Every child Moran interval is contained in its parent Moran interval. -/
lemma moranInterval_child_subset (u : ℕ → 𝒜) (n : ℕ) (w : Fin n → Fin F.K) (j : Fin F.K) :
    moranInterval F u (n + 1) (snocWord w j) ⊆ moranInterval F u n w := by
  rintro _ ⟨x, hx, rfl⟩
  rw [moranComp_snoc, UnitSimilarity.comp_apply]
  exact ⟨F.ifs (u n) j x, (F.ifs (u n) j).apply_mem_Icc hx, rfl⟩

lemma moranInterval_prefix_subset (u : ℕ → 𝒜) {m n : ℕ} (hmn : m ≤ n) (w : Fin n → Fin F.K) :
    moranInterval F u n w ⊆ moranInterval F u m (fun k ↦ w (Fin.castLE hmn k)) := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
    intro x hx; simpa [Fin.castLE_rfl] using hx
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · intro x hx; simpa [Fin.castLE_rfl] using hx
    · have h1 : moranInterval F u (n + 1) w ⊆ moranInterval F u n (initWord w) := by
        have hw : w = snocWord (initWord w) (w (Fin.last n)) := by
          funext k; refine Fin.lastCases ?_ ?_ k <;> simp [snocWord, initWord]
        conv_lhs => rw [hw]
        exact moranInterval_child_subset F u n (initWord w) (w (Fin.last n))
      exact h1.trans (ih (Nat.lt_succ_iff.mp hlt) (initWord w))

/-- Distinct children of a level-`n` Moran interval are separated by at least
`F.τ * diam (moranInterval F u n w)`. -/
lemma moranInterval_sibling_sep (u : ℕ → 𝒜) (n : ℕ) (w : Fin n → Fin F.K)
    {i j : Fin F.K} (hij : i ≠ j) {x y : ℝ}
    (hx : x ∈ moranInterval F u (n + 1) (snocWord w i))
    (hy : y ∈ moranInterval F u (n + 1) (snocWord w j)) :
    F.τ * Metric.diam (moranInterval F u n w) ≤ dist x y := by
  rcases hx with ⟨x₀, hx₀, rfl⟩; rcases hy with ⟨y₀, hy₀, rfl⟩
  rw [moranComp_snoc, moranComp_snoc, UnitSimilarity.comp_apply, UnitSimilarity.comp_apply,
    UnitSimilarity.dist_apply, moranInterval_diam_eq, ← moranComp_ratio]
  nlinarith [F.separated (u n) hij x₀ hx₀ y₀ hy₀, (moranComp F u n w).ratio_pos.le]

/-- Extract the first differing index and common prefix of two distinct finite words. -/
private lemma first_diff_moranInterval (u : ℕ → 𝒜) {n : ℕ} {w₁ w₂ : Fin n → Fin F.K}
    (hne : w₁ ≠ w₂) :
    ∃ (m : ℕ) (hm : m < n) (p : Fin m → Fin F.K),
      (∀ k : Fin m, p k = w₁ ⟨k.1, lt_trans k.2 hm⟩) ∧ w₁ ⟨m, hm⟩ ≠ w₂ ⟨m, hm⟩ ∧
      moranInterval F u n w₁ ⊆ moranInterval F u (m + 1) (snocWord p (w₁ ⟨m, hm⟩)) ∧
      moranInterval F u n w₂ ⊆ moranInterval F u (m + 1) (snocWord p (w₂ ⟨m, hm⟩)) := by
  have hex : ∃ k : ℕ, ∃ hk : k < n, w₁ ⟨k, hk⟩ ≠ w₂ ⟨k, hk⟩ := by
    by_contra h; push Not at h; exact hne (funext fun k ↦ h k.1 k.2)
  classical
  let m : ℕ := Nat.find hex
  rcases Nat.find_spec hex with ⟨hm_lt, hm_ne⟩
  have hm_min : ∀ j (hj : j < m), w₁ ⟨j, lt_trans hj hm_lt⟩ = w₂ ⟨j, lt_trans hj hm_lt⟩ := by
    intro j hj; by_contra hne'; exact Nat.find_min hex hj ⟨lt_trans hj hm_lt, hne'⟩
  let p : Fin m → Fin F.K := fun j ↦ w₁ ⟨j.1, lt_trans j.2 hm_lt⟩
  refine ⟨m, hm_lt, p, fun _ ↦ rfl, hm_ne, ?_, ?_⟩
  · have hpre := moranInterval_prefix_subset F u (Nat.succ_le_of_lt hm_lt) w₁
    have hfun : (fun k : Fin (m + 1) ↦ w₁ (Fin.castLE (Nat.succ_le_of_lt hm_lt) k)) =
        snocWord p (w₁ ⟨m, hm_lt⟩) := by
      funext k; refine Fin.lastCases ?_ ?_ k <;> simp [snocWord, p, Fin.castLE]
    rwa [hfun] at hpre
  · have hpre := moranInterval_prefix_subset F u (Nat.succ_le_of_lt hm_lt) w₂
    have hfun : (fun k : Fin (m + 1) ↦ w₂ (Fin.castLE (Nat.succ_le_of_lt hm_lt) k)) =
        snocWord p (w₂ ⟨m, hm_lt⟩) := by
      funext k; refine Fin.lastCases ?_ ?_ k
      · simp [snocWord, Fin.castLE]
      · intro j; simp only [snocWord, Fin.snoc_castSucc, p, Fin.castLE]; exact (hm_min j.1 j.2).symm
    rwa [hfun] at hpre

/-- Distinct level-`n` Moran intervals are disjoint. -/
lemma moranInterval_disjoint_of_ne (u : ℕ → 𝒜) (n : ℕ) {w₁ w₂ : Fin n → Fin F.K}
    (hne : w₁ ≠ w₂) : Disjoint (moranInterval F u n w₁) (moranInterval F u n w₂) := by
  rcases first_diff_moranInterval F u hne with ⟨m, _, p, _, hne_m, hsub₁, hsub₂⟩
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  have hsep := moranInterval_sibling_sep F u m p hne_m (hsub₁ hx₁) (hsub₂ hx₂)
  rw [dist_self, moranInterval_diam_eq, ← moranComp_ratio] at hsep
  linarith [mul_pos F.τ_pos (moranComp F u m p).ratio_pos]

/-- The random Moran set (attractor) `F_u = ⋂ n, ⋃ w, I_w(u)`. -/
def moranSet (u : ℕ → 𝒜) : Set ℝ :=
  ⋂ n : ℕ, ⋃ w : Fin n → Fin F.K, moranInterval F u n w

lemma moranSet_def (u : ℕ → 𝒜) :
    moranSet F u = ⋂ n : ℕ, ⋃ w : Fin n → Fin F.K, moranInterval F u n w := rfl

lemma moranSet_subset_Icc (u : ℕ → 𝒜) : moranSet F u ⊆ Icc 0 1 := by
  intro x hx; rw [moranSet_def, mem_iInter] at hx
  rcases mem_iUnion.mp (hx 0) with ⟨w, hw⟩; rwa [moranInterval_zero] at hw

lemma moranSet_closed (u : ℕ → 𝒜) : IsClosed (moranSet F u) :=
  isClosed_iInter fun n ↦ isClosed_iUnion_of_finite fun w ↦ moranInterval_closed F u n w

lemma moranSet_compact (u : ℕ → 𝒜) : IsCompact (moranSet F u) :=
  isCompact_Icc.of_isClosed_subset (moranSet_closed F u) (moranSet_subset_Icc F u)

/-- Finite prefix of an infinite code `σ : ℕ → Fin F.K`. -/
def takeWord {α : Type*} (σ : ℕ → α) (n : ℕ) : Fin n → α := fun k ↦ σ k.1

@[simp]
lemma takeWord_succ_init {α : Type*} (σ : ℕ → α) (n : ℕ) :
    initWord (takeWord σ (n + 1)) = takeWord σ n := rfl

@[simp]
lemma takeWord_snoc {α : Type*} (σ : ℕ → α) (n : ℕ) :
    snocWord (takeWord σ n) (σ n) = takeWord σ (n + 1) := by
  funext k; refine Fin.lastCases ?_ ?_ k <;> simp [snocWord, takeWord]

/-- Level-`n` approximation point `moranComp F u n (takeWord σ n) 0`. -/
def moranApprox (u : ℕ → 𝒜) (σ : ℕ → Fin F.K) (n : ℕ) : ℝ :=
  moranComp F u n (takeWord σ n) 0

private lemma moranApprox_mem_moranInterval (u : ℕ → 𝒜) (σ : ℕ → Fin F.K) {m n : ℕ}
    (hmn : m ≤ n) : moranApprox F u σ n ∈ moranInterval F u m (takeWord σ m) :=
  moranInterval_prefix_subset F u hmn (takeWord σ n) ⟨0, by simp, rfl⟩

private lemma cauchySeq_moranApprox (u : ℕ → 𝒜) (σ : ℕ → Fin F.K) :
    CauchySeq (moranApprox F u σ) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  rcases (Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one F.B_pos.le F.B_lt_one)) ε hε with ⟨N, hN⟩
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hd := Metric.dist_le_diam_of_mem (moranInterval_compact F u N (takeWord σ N)).isBounded
    (moranApprox_mem_moranInterval F u σ hm) (moranApprox_mem_moranInterval F u σ hn)
  have hBN : Metric.diam (moranInterval F u N (takeWord σ N)) ≤ F.B ^ N := by
    rw [moranInterval_diam_eq, ← moranComp_ratio]
    exact moranComp_ratio_le_pow_B F u N (takeWord σ N)
  have hNε := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg F.B_pos.le N)] at hNε
  exact lt_of_le_of_lt (le_trans hd hBN) hNε

/-- Symbolic coding map `moranCode F u : (ℕ → Fin F.K) → ℝ`, sending an infinite address `σ`
to the unique point in `⋂ n, moranInterval F u n (takeWord σ n)`. -/
noncomputable def moranCode (u : ℕ → 𝒜) (σ : ℕ → Fin F.K) : ℝ :=
  limUnder atTop (moranApprox F u σ)

lemma tendsto_moranApprox_moranCode (u : ℕ → 𝒜) (σ : ℕ → Fin F.K) :
    Tendsto (fun n ↦ moranComp F u n (takeWord σ n) 0) atTop (𝓝 (moranCode F u σ)) :=
  (cauchySeq_moranApprox F u σ).tendsto_limUnder

/-- `moranCode F u σ` belongs to the level-`n` Moran interval indexed by the prefix of `σ`. -/
lemma moranCode_mem_moranInterval (u : ℕ → 𝒜) (σ : ℕ → Fin F.K) (n : ℕ) :
    moranCode F u σ ∈ moranInterval F u n (takeWord σ n) := by
  apply (moranInterval_closed F u n (takeWord σ n)).mem_of_tendsto
    (tendsto_moranApprox_moranCode F u σ)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact moranApprox_mem_moranInterval F u σ hm

lemma moranCode_mem_moranSet (u : ℕ → 𝒜) (σ : ℕ → Fin F.K) :
    moranCode F u σ ∈ moranSet F u :=
  mem_iInter.mpr fun n ↦ mem_iUnion.mpr ⟨takeWord σ n, moranCode_mem_moranInterval F u σ n⟩

lemma moranSet_nonempty (u : ℕ → 𝒜) : (moranSet F u).Nonempty :=
  ⟨moranCode F u (fun _ ↦ ⟨0, F.K_pos⟩), moranCode_mem_moranSet F u _⟩

/-- The coding map `moranCode F u` is continuous from the Cantor space `ℕ → Fin F.K` to `ℝ`. -/
lemma moranCode_continuous (u : ℕ → 𝒜) : Continuous (moranCode F u) := by
  rw [continuous_iff_continuousAt]; intro σ; rw [Metric.continuousAt_iff']; intro ε hε
  rcases (Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one F.B_pos.le F.B_lt_one)) ε hε with ⟨N, hN⟩
  have hNε : F.B ^ N < ε := by
    have h := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg F.B_pos.le N)] at h
  have hopen : IsOpen { τ : ℕ → Fin F.K | ∀ k : Fin N, τ k.1 = σ k.1 } := by
    have hfin : { τ : ℕ → Fin F.K | ∀ k : Fin N, τ k.1 = σ k.1 } =
        ⋂ k : Fin N, (fun τ : ℕ → Fin F.K ↦ τ k.1) ⁻¹' {σ k.1} := by ext τ; simp
    rw [hfin]
    exact isOpen_iInter_of_finite fun _ ↦ (isOpen_discrete _).preimage (continuous_apply _)
  refine Filter.mem_of_superset (hopen.mem_nhds (fun _ ↦ rfl)) fun τ hτ ↦ ?_
  have hmemτ := moranCode_mem_moranInterval F u τ N
  rw [show takeWord τ N = takeWord σ N from funext hτ] at hmemτ
  have hd := Metric.dist_le_diam_of_mem (moranInterval_compact F u N (takeWord σ N)).isBounded
    hmemτ (moranCode_mem_moranInterval F u σ N)
  have hBN : Metric.diam (moranInterval F u N (takeWord σ N)) ≤ F.B ^ N := by
    rw [moranInterval_diam_eq, ← moranComp_ratio]; exact moranComp_ratio_le_pow_B F u N _
  exact lt_of_le_of_lt (le_trans hd hBN) hNε

lemma moranCode_measurable (u : ℕ → 𝒜) : Measurable (moranCode F u) :=
  (moranCode_continuous F u).measurable

/-- The coding map `moranCode F u` is injective. -/
lemma moranCode_injective (u : ℕ → 𝒜) : Function.Injective (moranCode F u) := by
  intro σ τ h; funext n
  have hmemσ := moranCode_mem_moranInterval F u σ (n + 1); rw [h] at hmemσ
  have heq : takeWord σ (n + 1) = takeWord τ (n + 1) := by
    by_contra hne
    exact Set.disjoint_left.mp (moranInterval_disjoint_of_ne F u (n + 1) hne)
      hmemσ (moranCode_mem_moranInterval F u τ (n + 1))
  exact congrFun heq ⟨n, Nat.lt_succ_self n⟩

/-- `moranCode F u σ` lies in `moranInterval F u n w` iff the prefix of `σ` equals `w`. -/
lemma moranCode_mem_moranInterval_iff (u : ℕ → 𝒜) (σ : ℕ → Fin F.K) (n : ℕ)
    (w : Fin n → Fin F.K) :
    moranCode F u σ ∈ moranInterval F u n w ↔ takeWord σ n = w := by
  constructor
  · intro hmem; by_contra hne
    exact Set.disjoint_left.mp (moranInterval_disjoint_of_ne F u n hne)
      (moranCode_mem_moranInterval F u σ n) hmem
  · rintro rfl; exact moranCode_mem_moranInterval F u σ n

/-- The range of `moranCode F u` equals `moranSet F u`. -/
lemma range_moranCode_eq_moranSet (u : ℕ → 𝒜) :
    Set.range (moranCode F u) = moranSet F u := by
  ext x; constructor
  · rintro ⟨σ, rfl⟩; exact moranCode_mem_moranSet F u σ
  · intro hx; rw [moranSet_def, mem_iInter] at hx
    have huniq : ∀ n : ℕ, ∃! w : Fin n → Fin F.K, x ∈ moranInterval F u n w := fun n ↦ by
      rcases mem_iUnion.mp (hx n) with ⟨w, hw⟩
      refine ⟨w, hw, fun w' hw' ↦ ?_⟩
      by_contra hne; exact Set.disjoint_left.mp (moranInterval_disjoint_of_ne F u n hne) hw' hw
    choose w hw_mem hw_uniq using huniq
    let σ : ℕ → Fin F.K := fun n ↦ w (n + 1) (Fin.last n)
    have htake : ∀ n : ℕ, takeWord σ n = w n := fun n ↦ funext fun k ↦ by
      have h := congrFun (hw_uniq (k.1 + 1) _
        (moranInterval_prefix_subset F u (Nat.succ_le_of_lt k.2) (w n) (hw_mem n))) (Fin.last k.1)
      have hfin : Fin.castLE (Nat.succ_le_of_lt k.2) (Fin.last k.1) = k := by ext; simp
      rw [hfin] at h; exact h.symm
    refine ⟨σ, dist_eq_zero.mp (le_antisymm
      (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one F.B_pos.le F.B_lt_one) fun n ↦ ?_)
      dist_nonneg)⟩
    have h1 := moranCode_mem_moranInterval F u σ n; rw [htake n] at h1
    have hBN : Metric.diam (moranInterval F u n (w n)) ≤ F.B ^ n := by
      rw [moranInterval_diam_eq, ← moranComp_ratio]; exact moranComp_ratio_le_pow_B F u n (w n)
    exact le_trans (Metric.dist_le_diam_of_mem
      (moranInterval_compact F u n (w n)).isBounded h1 (hw_mem n)) hBN

/-- The preimage of a level-`n` Moran interval under `moranCode F u` is the cylinder of `w`. -/
lemma moranCode_preimage_moranInterval (u : ℕ → 𝒜) (n : ℕ) (w : Fin n → Fin F.K) :
    moranCode F u ⁻¹' moranInterval F u n w = { σ : ℕ → Fin F.K | takeWord σ n = w } := by
  ext σ; exact moranCode_mem_moranInterval_iff F u σ n w

/-- The intersection of a level-`n` Moran interval with `moranSet F u` is the cylinder image. -/
lemma moranInterval_inter_moranSet (u : ℕ → 𝒜) (n : ℕ) (w : Fin n → Fin F.K) :
    moranInterval F u n w ∩ moranSet F u =
      moranCode F u '' { σ : ℕ → Fin F.K | takeWord σ n = w } := by
  ext x; constructor
  · rintro ⟨hxI, hxF⟩; rw [← range_moranCode_eq_moranSet] at hxF; rcases hxF with ⟨σ, rfl⟩
    exact ⟨σ, (moranCode_mem_moranInterval_iff F u σ n w).mp hxI, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨(moranCode_mem_moranInterval_iff F u σ n w).mpr hσ, moranCode_mem_moranSet F u σ⟩

/-- Every point `x ∈ moranSet F u` lies in a unique level-`n` Moran interval. -/
lemma existsUnique_moranInterval_of_mem_moranSet (u : ℕ → 𝒜) {x : ℝ} (hx : x ∈ moranSet F u)
    (n : ℕ) : ∃! w : Fin n → Fin F.K, x ∈ moranInterval F u n w := by
  rw [← range_moranCode_eq_moranSet] at hx; rcases hx with ⟨σ, rfl⟩
  exact ⟨takeWord σ n, moranCode_mem_moranInterval F u σ n, fun w hw ↦
    ((moranCode_mem_moranInterval_iff F u σ n w).mp hw).symm⟩

end MoranGeometry

/-! ### Random probability measure `μ_ω` -/

section MoranMeasure

variable {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒲] (M : RandomMoranModel 𝒜 𝒲)

/-- Discrete probability measure on `Fin M.K` with weights `M.weight v`. -/
noncomputable def stepMeasure (v : 𝒲) : Measure (Fin M.K) :=
  ∑ i : Fin M.K, ENNReal.ofReal (M.weight v i) • Measure.dirac i

lemma stepMeasure_def (v : 𝒲) :
    stepMeasure M v = ∑ i : Fin M.K, ENNReal.ofReal (M.weight v i) • Measure.dirac i := rfl

lemma stepMeasure_singleton (v : 𝒲) (i : Fin M.K) :
    stepMeasure M v {i} = ENNReal.ofReal (M.weight v i) := by
  rw [stepMeasure_def, sum_apply]
  simp [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply]

/-- `stepMeasure M v` is a probability measure on `Fin M.K`. -/
instance isProbabilityMeasure_stepMeasure (v : 𝒲) :
    IsProbabilityMeasure (stepMeasure M v) := by
  constructor
  rw [stepMeasure_def, sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ M.weight_nonneg v i), M.sum_weight_eq_one v,
    ENNReal.ofReal_one]

/-- Symbolic Bernoulli-type product measure on `ℕ → Fin M.K` associated to a realization `ω`. -/
noncomputable def symbolicMeasure (ω : ℕ → 𝒜 × 𝒲) : Measure (ℕ → Fin M.K) :=
  Measure.infinitePi (fun n ↦ stepMeasure M (ω n).2)

lemma symbolicMeasure_def (ω : ℕ → 𝒜 × 𝒲) :
    symbolicMeasure M ω = Measure.infinitePi (fun n ↦ stepMeasure M (ω n).2) := rfl

/-- `symbolicMeasure M ω` is a probability measure on `ℕ → Fin M.K`. -/
instance isProbabilityMeasure_symbolicMeasure (ω : ℕ → 𝒜 × 𝒲) :
    IsProbabilityMeasure (symbolicMeasure M ω) := by rw [symbolicMeasure_def]; infer_instance

lemma symbolicMeasure_cylinder (ω : ℕ → 𝒜 × 𝒲) (n : ℕ) (w : Fin n → Fin M.K) :
    symbolicMeasure M ω { σ : ℕ → Fin M.K | takeWord σ n = w } =
      ∏ k : Fin n, ENNReal.ofReal (M.weight (ω k).2 (w k)) := by
  classical
  have hcyl : { σ : ℕ → Fin M.K | takeWord σ n = w } =
      Set.pi (Finset.range n : Set ℕ) (fun k ↦ if hk : k < n then {w ⟨k, hk⟩} else Set.univ) := by
    ext σ; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · intro h k hk; simp only [dite_eq_left hk, Set.mem_singleton_iff]; exact congrFun h ⟨k, hk⟩
    · intro h; funext k; simpa [dite_eq_left k.2, takeWord] using h k.1 k.2
  rw [hcyl, symbolicMeasure_def, Measure.infinitePi_pi]
  · rw [← Fin.prod_univ_eq_prod_range (fun k ↦ stepMeasure M (ω k).2
        (if hk : k < n then {w ⟨k, hk⟩} else Set.univ)) n]
    exact Finset.prod_congr rfl fun k _ ↦ by simp [k.2, stepMeasure_singleton]
  · intro k _; split_ifs <;> measurability

/-- The random probability measure `μ_ω` on `ℝ`, defined as the pushforward of the symbolic
product measure along `moranCode`. -/
noncomputable def moranMeasure (ω : ℕ → 𝒜 × 𝒲) : Measure ℝ :=
  (symbolicMeasure M ω).map (moranCode M.toMoranIFSFamily (Prod.fst ∘ ω))

lemma moranMeasure_def (ω : ℕ → 𝒜 × 𝒲) :
    moranMeasure M ω =
      (symbolicMeasure M ω).map (moranCode M.toMoranIFSFamily (Prod.fst ∘ ω)) := rfl

/-- `moranMeasure M ω` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_moranMeasure (ω : ℕ → 𝒜 × 𝒲) :
    IsProbabilityMeasure (moranMeasure M ω) := by rw [moranMeasure_def]; infer_instance

/-- The random measure assigns full probability `1` to `[0, 1]`. -/
lemma moranMeasure_Icc_zero_one (ω : ℕ → 𝒜 × 𝒲) : moranMeasure M ω (Icc 0 1) = 1 := by
  rw [moranMeasure_def, Measure.map_apply
    (moranCode_measurable M.toMoranIFSFamily (Prod.fst ∘ ω)) measurableSet_Icc]
  have hpre : moranCode M.toMoranIFSFamily (Prod.fst ∘ ω) ⁻¹' Icc 0 1 = Set.univ := by
    ext σ; simp only [mem_preimage, mem_univ, iff_true]
    exact moranSet_subset_Icc M.toMoranIFSFamily _ (moranCode_mem_moranSet M.toMoranIFSFamily _ σ)
  rw [hpre, measure_univ]

/-- Measure of a level-`n` Moran interval equals the product of the corresponding weights. -/
lemma moranMeasure_moranInterval (ω : ℕ → 𝒜 × 𝒲) (n : ℕ) (w : Fin n → Fin M.K) :
    moranMeasure M ω (moranInterval M.toMoranIFSFamily (Prod.fst ∘ ω) n w) =
      ∏ k : Fin n, ENNReal.ofReal (M.weight (ω k).2 (w k)) := by
  rw [moranMeasure_def, Measure.map_apply
    (moranCode_measurable M.toMoranIFSFamily (Prod.fst ∘ ω))
    (moranInterval_measurableSet M.toMoranIFSFamily (Prod.fst ∘ ω) n w),
    moranCode_preimage_moranInterval, symbolicMeasure_cylinder]

lemma moranMeasure_compl_moranSet (ω : ℕ → 𝒜 × 𝒲) :
    moranMeasure M ω (moranSet M.toMoranIFSFamily (Prod.fst ∘ ω))ᶜ = 0 := by
  rw [moranMeasure_def, Measure.map_apply
    (moranCode_measurable M.toMoranIFSFamily (Prod.fst ∘ ω))
    (moranSet_closed M.toMoranIFSFamily (Prod.fst ∘ ω)).measurableSet.compl]
  have hpre : moranCode M.toMoranIFSFamily (Prod.fst ∘ ω) ⁻¹'
      (moranSet M.toMoranIFSFamily (Prod.fst ∘ ω))ᶜ = ∅ := by
    ext σ; simp [moranCode_mem_moranSet]
  rw [hpre, measure_empty]

/-- When all probability weights along `ω` are strictly positive, the topological support of
`moranMeasure M ω` equals `moranSet`. -/
lemma support_moranMeasure_eq_moranSet (ω : ℕ → 𝒜 × 𝒲)
    (hpos : ∀ n (i : Fin M.K), 0 < M.weight (ω n).2 i) :
    (moranMeasure M ω).support = moranSet M.toMoranIFSFamily (Prod.fst ∘ ω) := by
  let u := Prod.fst ∘ ω
  ext x; constructor
  · intro hx; by_contra hxF
    have hpos_m := (Measure.mem_support_iff_forall x).mp hx _
      ((moranSet_closed M.toMoranIFSFamily u).isOpen_compl.mem_nhds hxF)
    rw [moranMeasure_compl_moranSet] at hpos_m; exact lt_irrefl 0 hpos_m
  · intro hxF; rw [Measure.mem_support_iff_forall]; intro U hU
    rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
    rw [← range_moranCode_eq_moranSet] at hxF; rcases hxF with ⟨σ, rfl⟩
    rcases (Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one M.toMoranIFSFamily.B_pos.le M.B_lt_one)) ε hε
      with ⟨N, hN⟩
    have hNε : M.B ^ N < ε := by
      have h := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg M.toMoranIFSFamily.B_pos.le N)] at h
    have hsub : moranInterval M.toMoranIFSFamily u N (takeWord σ N) ⊆ U := fun y hy ↦ hball <| by
      rw [Metric.mem_ball]
      have hd := Metric.dist_le_diam_of_mem
        (moranInterval_compact M.toMoranIFSFamily u N (takeWord σ N)).isBounded hy
        (moranCode_mem_moranInterval M.toMoranIFSFamily u σ N)
      have hBN : Metric.diam (moranInterval M.toMoranIFSFamily u N (takeWord σ N)) ≤ M.B ^ N := by
        rw [moranInterval_diam_eq, ← moranComp_ratio]
        exact moranComp_ratio_le_pow_B M.toMoranIFSFamily u N (takeWord σ N)
      exact lt_of_le_of_lt (le_trans hd hBN) hNε
    have hprod_pos : (0 : ℝ≥0∞) <
        ∏ k : Fin N, ENNReal.ofReal (M.weight (ω k).2 (takeWord σ N k)) :=
      pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ ↦
        (ENNReal.ofReal_pos.mpr (hpos k _)).ne')
    exact lt_of_lt_of_le hprod_pos
      ((moranMeasure_moranInterval M ω N (takeWord σ N)).symm.trans_le (measure_mono hsub))

/-- Almost surely under `M.prodMeasure`, the support of `moranMeasure M ω` equals `moranSet`. -/
lemma ae_support_moranMeasure_eq_moranSet :
    ∀ᵐ ω ∂M.prodMeasure,
      (moranMeasure M ω).support = moranSet M.toMoranIFSFamily (Prod.fst ∘ ω) := by
  filter_upwards [M.ae_prodMeasure_weight_pos] with ω hω
  exact support_moranMeasure_eq_moranSet M ω hω

/-- Uniform lower bound on the distance between distinct level-`n` Moran intervals. -/
private lemma dist_ge_of_moranInterval_ne (u : ℕ → 𝒜) {n : ℕ} {w₁ w₂ : Fin n → Fin M.K}
    (hne : w₁ ≠ w₂) {x y : ℝ}
    (hx : x ∈ moranInterval M.toMoranIFSFamily u n w₁)
    (hy : y ∈ moranInterval M.toMoranIFSFamily u n w₂) :
    M.τ * (∏ k : Fin n, M.toMoranIFSFamily.ratio (u k) (w₁ k)) / M.B ≤ dist x y := by
  rcases first_diff_moranInterval M.toMoranIFSFamily u hne with
    ⟨m, hm_lt, p, hp_eq, hm_ne, hsub₁, hsub₂⟩
  have hsep := moranInterval_sibling_sep M.toMoranIFSFamily u m p hm_ne (hsub₁ hx) (hsub₂ hy)
  rw [moranInterval_diam_eq] at hsep
  have hprod_le : (∏ k : Fin n, M.toMoranIFSFamily.ratio (u k) (w₁ k)) ≤
      M.B * (∏ j : Fin m, M.toMoranIFSFamily.ratio (u j) (p j)) := by
    have hsplit : (∏ k : Fin n, M.toMoranIFSFamily.ratio (u k) (w₁ k)) =
        (∏ j : Fin m, M.toMoranIFSFamily.ratio (u j) (p j)) *
          ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ m ≤ k.1),
            M.toMoranIFSFamily.ratio (u k) (w₁ k) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin n ↦ k.1 < m)]
      congr 1
      · refine Finset.prod_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro a _ b _ hab
          exact Fin.ext (congrArg (fun z : Fin m ↦ z.1) hab)
        · intro j _
          exact ⟨⟨j.1, lt_trans j.2 hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
        · intro k hk; dsimp only; rw [hp_eq ⟨k.1, (Finset.mem_filter.mp hk).2⟩]
      · congr 1; ext k; simp [not_lt]
    rw [hsplit, mul_comm M.B]
    refine mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun j _ ↦ (M.toMoranIFSFamily.ratio_pos _ _).le)
    have hm_mem : (⟨m, hm_lt⟩ : Fin n) ∈ Finset.univ.filter (fun k : Fin n ↦ m ≤ k.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    rw [← Finset.mul_prod_erase _ _ hm_mem]
    have hrest_le : ∏ k ∈ (Finset.univ.filter (fun k : Fin n ↦ m ≤ k.1)).erase ⟨m, hm_lt⟩,
        M.toMoranIFSFamily.ratio (u k.1) (w₁ k) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ ↦ (M.toMoranIFSFamily.ratio_pos _ _).le)
        (fun k _ ↦ (M.toMoranIFSFamily.ratio_lt_one _ _).le)
    nlinarith [M.toMoranIFSFamily.ratio_le_B (u m) (w₁ ⟨m, hm_lt⟩),
      M.toMoranIFSFamily.ratio_pos (u m) (w₁ ⟨m, hm_lt⟩)]
  have hBpos := M.toMoranIFSFamily.B_pos
  exact le_trans ((div_le_iff₀ hBpos).mpr (by nlinarith [M.τ_pos])) hsep

/-- If the weights along `ω` are uniformly bounded below by `δ > 0`, then the random measure
`moranMeasure M ω` satisfies a local support doubling bound: there exist `D > 0` and `r₀ > 0`
such that `μ(B(x, 2r)) ≤ D * μ(B(x, r))` for all `x ∈ supp μ` and `0 < r < r₀`. -/
theorem isSupportDoubling_moranMeasure (ω : ℕ → 𝒜 × 𝒲)
    (hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ n (i : Fin M.K), δ ≤ M.weight (ω n).2 i) :
    ∃ D : ℝ, 0 < D ∧ ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ x ∈ (moranMeasure M ω).support, ∀ r : ℝ, 0 < r → r < r₀ →
        moranMeasure M ω (Metric.ball x (2 * r)) ≤
          ENNReal.ofReal D * moranMeasure M ω (Metric.ball x r) := by
  rcases hδ with ⟨δ, hδ_pos, hδ_le⟩
  let u := Prod.fst ∘ ω
  have hsupp : (moranMeasure M ω).support = moranSet M.toMoranIFSFamily u :=
    support_moranMeasure_eq_moranSet M ω fun n i ↦ lt_of_lt_of_le hδ_pos (hδ_le n i)
  have hB_lim : Tendsto (fun k : ℕ ↦ M.B ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one M.toMoranIFSFamily.B_pos.le M.B_lt_one
  rcases (Metric.tendsto_atTop.mp hB_lim) (M.τ / (2 * M.B))
    (div_pos M.τ_pos (mul_pos (by norm_num) M.toMoranIFSFamily.B_pos)) with ⟨s, hs⟩
  have hBs : M.B ^ s < M.τ / (2 * M.B) := by
    have h := hs s le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg M.toMoranIFSFamily.B_pos.le s)] at h
  have hD_pos : 0 < (1 / δ) ^ (s + 1) := pow_pos (div_pos zero_lt_one hδ_pos) (s + 1)
  refine ⟨(1 / δ) ^ (s + 1), hD_pos, M.A ^ (s + 1), pow_pos M.A_pos (s + 1), ?_⟩
  intro x hx r hr_pos hr_lt
  rw [hsupp, ← range_moranCode_eq_moranSet] at hx; rcases hx with ⟨σ, rfl⟩
  let d : ℕ → ℝ := fun k ↦ Metric.diam (moranInterval M.toMoranIFSFamily u k (takeWord σ k))
  have hd_tendsto : Tendsto d atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Metric.diam_nonneg) (fun k ↦ by
      simp only [d, moranInterval_diam_eq, ← moranComp_ratio]
      exact moranComp_ratio_le_pow_B M.toMoranIFSFamily u k _) hB_lim
  have hex : ∃ k : ℕ, d k < r := by
    rcases (Metric.tendsto_atTop.mp hd_tendsto) r hr_pos with ⟨N, hN⟩
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at h
    exact ⟨N, h⟩
  classical
  let n : ℕ := Nat.find hex
  have hn_lt : d n < r := Nat.find_spec hex
  have hn_ge : s + 2 ≤ n := by
    by_contra hlt; push Not at hlt
    have hAn : M.A ^ n ≤ d n := by
      simp only [d, moranInterval_diam_eq, ← moranComp_ratio]
      exact pow_A_le_moranComp_ratio M.toMoranIFSFamily u n _
    have hpow := pow_le_pow_of_le_one M.A_pos.le M.toMoranIFSFamily.A_lt_one.le
      (Nat.lt_succ_iff.mp hlt)
    linarith
  let m : ℕ := n - (s + 1)
  have hms : m + s < n := by omega
  have hms_eq : m + (s + 1) = n := by omega
  have hge_r : r ≤ d (m + s) := not_lt.mp (Nat.find_min hex hms)
  have hdm_bound : d (m + s) ≤ d m * M.B ^ s := by
    simp only [d, moranInterval_diam_eq]; rw [Fin.prod_univ_add]
    refine mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun k _ ↦ (M.toMoranIFSFamily.ratio_pos _ _).le)
    exact (Finset.prod_le_prod₀ (fun k _ ↦ (M.toMoranIFSFamily.ratio_pos _ _).le)
      (fun k _ ↦ M.toMoranIFSFamily.ratio_le_B _ _)).trans_eq (by simp)
  have hsep_gt : 2 * r < M.τ * d m / M.B := by
    have hdm_pos : 0 < d m := by
      simp only [d, moranInterval_diam_eq]
      exact Finset.prod_pos fun k _ ↦ M.toMoranIFSFamily.ratio_pos _ _
    have h3 := lt_of_le_of_lt (le_trans hge_r hdm_bound) (mul_lt_mul_of_pos_left hBs hdm_pos)
    have hBpos := M.toMoranIFSFamily.B_pos
    rw [lt_div_iff₀ hBpos]
    have h4 := mul_lt_mul_of_pos_left h3 (mul_pos (by norm_num : (0 : ℝ) < 2) hBpos)
    field_simp [hBpos.ne'] at h4; linarith
  have hball_le_Im :
      moranMeasure M ω (Metric.ball (moranCode M.toMoranIFSFamily u σ) (2 * r)) ≤
        moranMeasure M ω (moranInterval M.toMoranIFSFamily u m (takeWord σ m)) := by
    have hsub : Metric.ball (moranCode M.toMoranIFSFamily u σ) (2 * r) ∩
        moranSet M.toMoranIFSFamily u ⊆
        moranInterval M.toMoranIFSFamily u m (takeWord σ m) := by
      rintro y ⟨hy_ball, hyF⟩; rw [← range_moranCode_eq_moranSet] at hyF; rcases hyF with ⟨τ, rfl⟩
      by_contra hnot
      have hne : takeWord σ m ≠ takeWord τ m := fun heq ↦
        hnot (heq ▸ moranCode_mem_moranInterval M.toMoranIFSFamily u τ m)
      have hdist := dist_ge_of_moranInterval_ne M u hne
        (moranCode_mem_moranInterval M.toMoranIFSFamily u σ m)
        (moranCode_mem_moranInterval M.toMoranIFSFamily u τ m)
      have hy_lt : dist (moranCode M.toMoranIFSFamily u σ) (moranCode M.toMoranIFSFamily u τ) <
          2 * r := by rw [dist_comm]; exact Metric.mem_ball.mp hy_ball
      rw [← moranInterval_diam_eq M.toMoranIFSFamily u m (takeWord σ m)] at hdist; linarith
    have hsplit : moranMeasure M ω (Metric.ball (moranCode M.toMoranIFSFamily u σ) (2 * r)) ≤
        moranMeasure M ω (Metric.ball (moranCode M.toMoranIFSFamily u σ) (2 * r) ∩
          moranSet M.toMoranIFSFamily u) +
        moranMeasure M ω (moranSet M.toMoranIFSFamily u)ᶜ :=
      (measure_mono fun y hy ↦ by
        by_cases hyF : y ∈ moranSet M.toMoranIFSFamily u
        · exact Or.inl ⟨hy, hyF⟩
        · exact Or.inr hyF).trans (measure_union_le _ _)
    rw [moranMeasure_compl_moranSet, add_zero] at hsplit
    exact le_trans hsplit (measure_mono hsub)
  have hIn_le_ball :
      moranMeasure M ω (moranInterval M.toMoranIFSFamily u n (takeWord σ n)) ≤
        moranMeasure M ω (Metric.ball (moranCode M.toMoranIFSFamily u σ) r) :=
    measure_mono fun y hy ↦ Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.dist_le_diam_of_mem
      (moranInterval_compact M.toMoranIFSFamily u n (takeWord σ n)).isBounded hy
      (moranCode_mem_moranInterval M.toMoranIFSFamily u σ n)) hn_lt)
  have hIm_le_In :
      moranMeasure M ω (moranInterval M.toMoranIFSFamily u m (takeWord σ m)) ≤
        ENNReal.ofReal ((1 / δ) ^ (s + 1)) *
          moranMeasure M ω (moranInterval M.toMoranIFSFamily u n (takeWord σ n)) := by
    rw [moranMeasure_moranInterval, moranMeasure_moranInterval]
    have hsplit : (∏ k : Fin n, ENNReal.ofReal (M.weight (ω k).2 (takeWord σ n k))) =
        (∏ k : Fin m, ENNReal.ofReal (M.weight (ω k).2 (takeWord σ m k))) *
        (∏ k : Fin (s + 1), ENNReal.ofReal (M.weight (ω (m + k.1)).2 (σ (m + k.1)))) := by
      let f : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (M.weight (ω k).2 (σ k))
      have hcast : ∀ a b (hab : a = b), (∏ k : Fin a, f k.1) = ∏ k : Fin b, f k.1 := by
        rintro a _ rfl; rfl
      change (∏ k : Fin n, f k.1) = (∏ k : Fin m, f k.1) * ∏ k : Fin (s + 1), f (m + k.1)
      rw [hcast n (m + (s + 1)) hms_eq.symm, Fin.prod_univ_add]; rfl
    rw [hsplit, ← mul_assoc, mul_comm (ENNReal.ofReal ((1 / δ) ^ (s + 1))), mul_assoc]
    have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 / δ) ^ (s + 1)) *
        ∏ k : Fin (s + 1), ENNReal.ofReal (M.weight (ω (m + k.1)).2 (σ (m + k.1))) := by
      have hprod_ge : ENNReal.ofReal (δ ^ (s + 1)) ≤
          ∏ k : Fin (s + 1), ENNReal.ofReal (M.weight (ω (m + k.1)).2 (σ (m + k.1))) := by
        calc ENNReal.ofReal (δ ^ (s + 1)) = ∏ _k : Fin (s + 1), ENNReal.ofReal δ := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                ENNReal.ofReal_pow hδ_pos.le]
          _ ≤ _ := Finset.prod_le_prod fun k _ ↦ ENNReal.ofReal_le_ofReal (hδ_le _ _)
      calc (1 : ℝ≥0∞) = ENNReal.ofReal ((1 / δ) ^ (s + 1) * δ ^ (s + 1)) := by
              rw [← mul_pow, one_div_mul_cancel hδ_pos.ne', one_pow, ENNReal.ofReal_one]
        _ = ENNReal.ofReal ((1 / δ) ^ (s + 1)) * ENNReal.ofReal (δ ^ (s + 1)) :=
              ENNReal.ofReal_mul hD_pos.le
        _ ≤ _ := mul_le_mul_right hprod_ge _
    exact (mul_one _).symm.trans_le (mul_le_mul_right hone _)
  exact le_trans hball_le_Im (le_trans hIm_le_In (mul_le_mul_right hIn_le_ball _))

end MoranMeasure

/-! ### Almost sure Hausdorff dimension parameter `D` -/

section HausdorffDimParam

variable {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)

/-- The pressure function `x ↦ ∫ u, log (∑ i, a(i, u)^x) ∂F.Q` whose unique nonnegative zero
is the almost sure Hausdorff dimension parameter `D` of `F_ω`. -/
noncomputable def hausdorffPressure (x : ℝ) : ℝ :=
  ∫ u, Real.log (∑ i : Fin F.K, F.ratio u i ^ x) ∂F.Q

lemma hausdorffPressure_def (x : ℝ) :
    hausdorffPressure F x = ∫ u, Real.log (∑ i : Fin F.K, F.ratio u i ^ x) ∂F.Q := rfl

lemma sum_rpow_ratio_pos (u : 𝒜) (x : ℝ) : 0 < ∑ i : Fin F.K, F.ratio u i ^ x :=
  Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (F.ratio_pos u i) x)
    ⟨⟨0, F.K_pos⟩, Finset.mem_univ _⟩

lemma measurable_log_sum_rpow_ratio (x : ℝ) :
    Measurable (fun u ↦ Real.log (∑ i : Fin F.K, F.ratio u i ^ x)) :=
  Real.measurable_log.comp
    (Finset.measurable_sum Finset.univ fun i _ ↦ (F.measurable_ratio i).pow_const x)

/-- Uniform pointwise bound on `|log (∑ i, a(i, u)^x)|` for `|x| ≤ R`. -/
private lemma abs_log_sum_rpow_ratio_le (u : 𝒜) {x R : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) :
    |Real.log (∑ i : Fin F.K, F.ratio u i ^ x)| ≤
      |Real.log (F.K : ℝ)| + R * |Real.log F.A| := by
  have hKpos : (0 : ℝ) < (F.K : ℝ) := Nat.cast_pos.mpr F.K_pos
  have hlo : (F.K : ℝ) * F.A ^ R ≤ ∑ i : Fin F.K, F.ratio u i ^ x := by
    calc (F.K : ℝ) * F.A ^ R = ∑ _i : Fin F.K, F.A ^ R := by simp
      _ ≤ ∑ i : Fin F.K, F.ratio u i ^ x := Finset.sum_le_sum fun i _ ↦
          le_trans (Real.rpow_le_rpow F.A_pos.le (F.A_le_ratio u i) hR)
            (Real.rpow_le_rpow_of_exponent_ge (F.ratio_pos u i) (F.ratio_lt_one u i).le
              (le_trans (le_abs_self x) hx))
  have hhi : ∑ i : Fin F.K, F.ratio u i ^ x ≤ (F.K : ℝ) * F.A ^ (-R) := by
    calc ∑ i : Fin F.K, F.ratio u i ^ x
        ≤ ∑ _i : Fin F.K, F.A ^ (-R) := Finset.sum_le_sum fun i _ ↦
          le_trans (Real.rpow_le_rpow_of_exponent_ge (F.ratio_pos u i) (F.ratio_lt_one u i).le
              (le_trans (neg_le_neg hx) (neg_abs_le x)))
            (Real.rpow_le_rpow_of_nonpos F.A_pos (F.A_le_ratio u i) (neg_nonpos.mpr hR))
      _ = (F.K : ℝ) * F.A ^ (-R) := by simp
  have hlog_lo : Real.log (F.K : ℝ) + R * Real.log F.A ≤
      Real.log (∑ i : Fin F.K, F.ratio u i ^ x) := by
    calc Real.log (F.K : ℝ) + R * Real.log F.A = Real.log ((F.K : ℝ) * F.A ^ R) := by
          rw [Real.log_mul hKpos.ne' (Real.rpow_pos_of_pos F.A_pos _).ne', Real.log_rpow F.A_pos]
      _ ≤ _ := Real.log_le_log (mul_pos hKpos (Real.rpow_pos_of_pos F.A_pos _)) hlo
  have hlog_hi : Real.log (∑ i : Fin F.K, F.ratio u i ^ x) ≤
      Real.log (F.K : ℝ) + (-R) * Real.log F.A := by
    calc Real.log (∑ i : Fin F.K, F.ratio u i ^ x)
        ≤ Real.log ((F.K : ℝ) * F.A ^ (-R)) := Real.log_le_log (sum_rpow_ratio_pos F u x) hhi
      _ = Real.log (F.K : ℝ) + (-R) * Real.log F.A := by
          rw [Real.log_mul hKpos.ne' (Real.rpow_pos_of_pos F.A_pos _).ne', Real.log_rpow F.A_pos]
  have hlogK_nonneg : 0 ≤ Real.log (F.K : ℝ) :=
    Real.log_nonneg (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) F.two_le_K)
  rw [abs_of_neg F.log_A_neg, abs_of_nonneg hlogK_nonneg, abs_le]
  constructor <;> linarith

lemma integrable_log_sum_rpow_ratio (x : ℝ) :
    Integrable (fun u ↦ Real.log (∑ i : Fin F.K, F.ratio u i ^ x)) F.Q := by
  refine Integrable.of_bound
    (Measurable.aestronglyMeasurable (μ := F.Q) (measurable_log_sum_rpow_ratio F x))
    (|Real.log (F.K : ℝ)| + |x| * |Real.log F.A|) (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_log_sum_rpow_ratio_le F u (abs_nonneg x) le_rfl

/-- The pressure function `hausdorffPressure F` is continuous on `ℝ`. -/
lemma continuous_hausdorffPressure : Continuous (hausdorffPressure F) := by
  rw [continuous_iff_continuousAt]; intro x₀
  let R : ℝ := |x₀| + 1
  have hR_nonneg : 0 ≤ R := by positivity
  have hcontOn : ContinuousOn (hausdorffPressure F) (Icc (x₀ - 1) (x₀ + 1)) := by
    refine continuousOn_of_dominated
      (bound := fun _ ↦ |Real.log (F.K : ℝ)| + R * |Real.log F.A|) ?_ ?_ (integrable_const _) ?_
    · intro x _
      exact Measurable.aestronglyMeasurable (μ := F.Q) (measurable_log_sum_rpow_ratio F x)
    · intro x hx
      refine Eventually.of_forall fun u ↦ ?_
      rw [Real.norm_eq_abs]
      have hx_le : |x| ≤ R := by
        rw [abs_le]; have hx0 := abs_le.mp (le_rfl : |x₀| ≤ |x₀|)
        constructor <;> linarith [hx.1, hx.2, hx0.1, hx0.2]
      exact abs_log_sum_rpow_ratio_le F u hR_nonneg hx_le
    · refine Eventually.of_forall fun u ↦ Continuous.continuousOn ?_
      refine Continuous.log ?_ (fun x ↦ (sum_rpow_ratio_pos F u x).ne')
      have hterm : ∀ i : Fin F.K, Continuous (fun x : ℝ ↦ F.ratio u i ^ x) :=
        fun i ↦ Real.continuous_const_rpow (F.ratio_pos u i).ne'
      have hsum : ∀ s : Finset (Fin F.K), Continuous (fun x : ℝ ↦ ∑ i ∈ s, F.ratio u i ^ x) := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          have hadd : Continuous (fun x : ℝ ↦ F.ratio u a ^ x + ∑ i ∈ s, F.ratio u i ^ x) :=
            Continuous.add (hterm a) ih
          simpa [Finset.sum_insert ha] using hadd
      exact hsum Finset.univ
  exact hcontOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- The pressure function `hausdorffPressure F` is strictly decreasing on `ℝ`. -/
lemma strictAnti_hausdorffPressure : StrictAnti (hausdorffPressure F) := by
  intro x y hxy
  rw [hausdorffPressure_def, hausdorffPressure_def]
  have hpoint : ∀ u : 𝒜,
      Real.log (∑ i : Fin F.K, F.ratio u i ^ y) + (y - x) * (-Real.log F.B) ≤
        Real.log (∑ i : Fin F.K, F.ratio u i ^ x) := fun u ↦ by
    have hmul : ∑ i : Fin F.K, F.ratio u i ^ y ≤
        F.B ^ (y - x) * ∑ i : Fin F.K, F.ratio u i ^ x := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hr_pos := F.ratio_pos u i
      rw [show F.ratio u i ^ y = F.ratio u i ^ (y - x) * F.ratio u i ^ x by
        rw [← Real.rpow_add hr_pos, sub_add_cancel]]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hr_pos.le (F.ratio_le_B u i) (sub_nonneg.mpr hxy.le))
        (Real.rpow_pos_of_pos hr_pos x).le
    have hlog := Real.log_le_log (sum_rpow_ratio_pos F u y) hmul
    rw [Real.log_mul (Real.rpow_pos_of_pos F.B_pos _).ne' (sum_rpow_ratio_pos F u x).ne',
      Real.log_rpow F.B_pos] at hlog; linarith
  have hint_x := integrable_log_sum_rpow_ratio F x
  have hint_y := integrable_log_sum_rpow_ratio F y
  have hint_le : ∫ u, (Real.log (∑ i : Fin F.K, F.ratio u i ^ y) +
      (y - x) * (-Real.log F.B)) ∂F.Q ≤
      ∫ u, Real.log (∑ i : Fin F.K, F.ratio u i ^ x) ∂F.Q :=
    integral_mono (hint_y.add (integrable_const _)) hint_x hpoint
  rw [integral_add hint_y (integrable_const _), integral_const, probReal_univ, one_smul] at hint_le
  linarith [mul_pos (sub_pos.mpr hxy) (neg_pos.mpr F.log_B_neg)]

lemma hausdorffPressure_zero : hausdorffPressure F 0 = Real.log F.K := by
  simp [hausdorffPressure_def]

lemma hausdorffPressure_zero_pos : 0 < hausdorffPressure F 0 := by
  rw [hausdorffPressure_zero]; apply Real.log_pos
  have hK : (2 : ℝ) ≤ (F.K : ℝ) := by exact_mod_cast F.two_le_K
  linarith

lemma hausdorffPressure_one_le : hausdorffPressure F 1 ≤ Real.log F.B := by
  rw [hausdorffPressure_def]
  have hle : ∫ u, Real.log (∑ i : Fin F.K, F.ratio u i ^ (1 : ℝ)) ∂F.Q ≤
      ∫ _u, Real.log F.B ∂F.Q := by
    refine integral_mono (integrable_log_sum_rpow_ratio F 1) (integrable_const _) fun u ↦ ?_
    simp only [Real.rpow_one]
    exact Real.log_le_log (by simpa using sum_rpow_ratio_pos F u 1) (F.sum_ratio_le_B u)
  simpa using hle

lemma hausdorffPressure_one_neg : hausdorffPressure F 1 < 0 :=
  lt_of_le_of_lt (hausdorffPressure_one_le F) F.log_B_neg

/-- There is a unique `x ≥ 0` with `hausdorffPressure F x = 0`, and it lies in `(0, 1)`. -/
theorem existsUnique_hausdorffPressure_eq_zero :
    ∃! x : ℝ, 0 ≤ x ∧ hausdorffPressure F x = 0 := by
  rcases intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
      (continuous_hausdorffPressure F).continuousOn
      ⟨(hausdorffPressure_one_neg F).le, (hausdorffPressure_zero_pos F).le⟩ with
    ⟨D, ⟨hD0, _⟩, hD_eq⟩
  exact ⟨D, ⟨hD0, hD_eq⟩, fun y ⟨_, hy_eq⟩ ↦
    (strictAnti_hausdorffPressure F).injective (hy_eq.trans hD_eq.symm)⟩

/-- The almost sure Hausdorff dimension parameter `D` of the random Moran set `F_ω`: the unique
nonnegative solution to `∫ u, log (∑ i, a(i, u)^x) ∂F.Q = 0`. -/
noncomputable def hausdorffDimParam : ℝ :=
  (existsUnique_hausdorffPressure_eq_zero F).choose

lemma hausdorffPressure_hausdorffDimParam :
    hausdorffPressure F (hausdorffDimParam F) = 0 :=
  (existsUnique_hausdorffPressure_eq_zero F).choose_spec.1.2

lemma hausdorffDimParam_nonneg : 0 ≤ hausdorffDimParam F :=
  (existsUnique_hausdorffPressure_eq_zero F).choose_spec.1.1

lemma hausdorffDimParam_unique {x : ℝ} (hx0 : 0 ≤ x) (hx : hausdorffPressure F x = 0) :
    x = hausdorffDimParam F :=
  (existsUnique_hausdorffPressure_eq_zero F).choose_spec.2 x ⟨hx0, hx⟩

lemma hausdorffDimParam_eq_of_pressure_eq_zero {x : ℝ} (hx : hausdorffPressure F x = 0) :
    x = hausdorffDimParam F :=
  (strictAnti_hausdorffPressure F).injective
    (hx.trans (hausdorffPressure_hausdorffDimParam F).symm)

lemma hausdorffDimParam_pos : 0 < hausdorffDimParam F := by
  by_contra hle; push Not at hle
  have h0 : hausdorffDimParam F = 0 := le_antisymm hle (hausdorffDimParam_nonneg F)
  have h := hausdorffPressure_hausdorffDimParam F; rw [h0] at h
  linarith [hausdorffPressure_zero_pos F]

lemma hausdorffDimParam_lt_one : hausdorffDimParam F < 1 := by
  by_contra hge; push Not at hge
  have hle := (strictAnti_hausdorffPressure F).antitone hge
  rw [hausdorffPressure_hausdorffDimParam] at hle
  linarith [hausdorffPressure_one_neg F]

lemma hausdorffPressure_pos_of_lt {x : ℝ} (hx : x < hausdorffDimParam F) :
    0 < hausdorffPressure F x := by
  rw [← hausdorffPressure_hausdorffDimParam F]; exact strictAnti_hausdorffPressure F hx

lemma hausdorffPressure_neg_of_gt {x : ℝ} (hx : hausdorffDimParam F < x) :
    hausdorffPressure F x < 0 := by
  rw [← hausdorffPressure_hausdorffDimParam F]; exact strictAnti_hausdorffPressure F hx

lemma hausdorffPressure_nonneg_of_le {x : ℝ} (hx : x ≤ hausdorffDimParam F) :
    0 ≤ hausdorffPressure F x := by
  rw [← hausdorffPressure_hausdorffDimParam F]; exact (strictAnti_hausdorffPressure F).antitone hx

lemma hausdorffPressure_nonpos_of_ge {x : ℝ} (hx : hausdorffDimParam F ≤ x) :
    hausdorffPressure F x ≤ 0 := by
  rw [← hausdorffPressure_hausdorffDimParam F]; exact (strictAnti_hausdorffPressure F).antitone hx

/-- In the equicontractive case where all contraction ratios at each `u` coincide `F.Q`-a.e.,
`hausdorffDimParam F = -Real.log F.K / ∫ u, Real.log (F.ratio u ⟨0, F.K_pos⟩) ∂F.Q`. -/
theorem hausdorffDimParam_equicontractive
    (heq : ∀ᵐ u ∂F.Q, ∀ i j : Fin F.K, F.ratio u i = F.ratio u j) :
    hausdorffDimParam F =
      -Real.log F.K / ∫ u, Real.log (F.ratio u ⟨0, F.K_pos⟩) ∂F.Q := by
  let i₀ : Fin F.K := ⟨0, F.K_pos⟩
  have hm : AEStronglyMeasurable (fun u ↦ Real.log (F.ratio u i₀)) F.Q :=
    Measurable.aestronglyMeasurable (Real.measurable_log.comp (F.measurable_ratio i₀))
  have hint : Integrable (fun u ↦ Real.log (F.ratio u i₀)) F.Q :=
    Integrable.of_bound hm |Real.log F.A| (Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs]; exact (F.abs_log_ratio_bounds u i₀).2)
  have hneg : ∫ u, Real.log (F.ratio u i₀) ∂F.Q < 0 := by
    calc ∫ u, Real.log (F.ratio u i₀) ∂F.Q
        ≤ ∫ _u, Real.log F.B ∂F.Q :=
          integral_mono hint (integrable_const _) (fun u ↦ F.log_ratio_le_log_B u i₀)
      _ = Real.log F.B := by simp
      _ < 0 := F.log_B_neg
  let x : ℝ := -Real.log F.K / ∫ u, Real.log (F.ratio u i₀) ∂F.Q
  symm; apply hausdorffDimParam_eq_of_pressure_eq_zero F
  rw [hausdorffPressure_def]
  have hae : (fun u ↦ Real.log (∑ i : Fin F.K, F.ratio u i ^ x)) =ᵐ[F.Q]
      (fun u ↦ Real.log F.K + x * Real.log (F.ratio u i₀)) := by
    filter_upwards [heq] with u hu
    have hsum : ∑ i : Fin F.K, F.ratio u i ^ x = (F.K : ℝ) * F.ratio u i₀ ^ x := by
      calc ∑ i : Fin F.K, F.ratio u i ^ x
          = ∑ _i : Fin F.K, F.ratio u i₀ ^ x := Finset.sum_congr rfl fun i _ ↦ by rw [hu i i₀]
        _ = (F.K : ℝ) * F.ratio u i₀ ^ x := by simp
    rw [hsum, Real.log_mul (Nat.cast_pos.mpr F.K_pos).ne'
      (Real.rpow_pos_of_pos (F.ratio_pos u i₀) x).ne', Real.log_rpow (F.ratio_pos u i₀)]
  rw [integral_congr_ae hae, integral_add (integrable_const _) (hint.const_mul x),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  dsimp only [x]; field_simp [hneg.ne]; ring

end HausdorffDimParam

/-! ### Concrete non-degenerate intended-domain witness -/

/-- Orientation-preserving similarity `x ↦ a * x + b` on `[0, 1]`. -/
def UnitSimilarity.mkPos (a b : ℝ) (ha : 0 < a) (hb0 : 0 ≤ b) (hab : a + b ≤ 1) :
    UnitSimilarity where
  ratio := a
  offset := b
  sign := 1
  ratio_pos := ha
  sign_eq := Or.inl rfl
  mapsTo_unit := fun _ ⟨hx0, hx1⟩ ↦ by simp only [one_mul, mem_Icc]; constructor <;> nlinarith

/-- Concrete non-degenerate, non-equicontractive 2-map random Moran IFS family on `Fin 2`
with uniform probability distribution `Q`:
- `u = 0`: `S₀(x) = (1/4) x`, `S₁(x) = (1/2) x + 1/2` (ratios `1/4, 1/2`, gap `1/4`);
- `u = 1`: `S₀(x) = (1/2) x`, `S₁(x) = (1/4) x + 3/4` (ratios `1/2, 1/4`, gap `1/4`). -/
noncomputable def sampleNonEquiFamily : MoranIFSFamily (Fin 2) where
  K := 2
  two_le_K := le_rfl
  A := 1 / 4
  B := 3 / 4
  τ := 1 / 8
  A_pos := by norm_num
  K_mul_A_le_B := by norm_num
  B_lt_one := by norm_num
  τ_pos := by norm_num
  τ_le := by norm_num
  ifs := fun u i ↦
    match u.1, i.1 with
    | 0, 0 => UnitSimilarity.mkPos (1 / 4) 0 (by norm_num) (by norm_num) (by norm_num)
    | 0, _ => UnitSimilarity.mkPos (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    | _, 0 => UnitSimilarity.mkPos (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)
    | _, _ => UnitSimilarity.mkPos (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  measurable_ratio := fun _ ↦ measurable_of_finite _
  measurable_offset := fun _ ↦ measurable_of_finite _
  measurable_sign := fun _ ↦ measurable_of_finite _
  A_le_ratio := fun u i ↦ by fin_cases u <;> fin_cases i <;> norm_num [UnitSimilarity.mkPos]
  sum_ratio_le_B := fun u ↦ by
    fin_cases u <;> simp [Fin.sum_univ_two, UnitSimilarity.mkPos] <;> norm_num
  separated := fun u i j hij x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ ↦ by
    fin_cases u <;> fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp only [UnitSimilarity.mkPos, UnitSimilarity.toFun_def, Real.dist_eq, one_mul]
         rw [le_abs]; first | left; linarith | right; linarith)
  Q := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  isProb_Q := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

/-- Concrete valid probability vector `(1/3, 2/3)` on `Fin 2`. -/
noncomputable def sampleValidProbVec : ValidProbVec 2 :=
  ⟨![1 / 3, 2 / 3], ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩⟩

/-- Concrete non-degenerate random Moran model built from `sampleNonEquiFamily` and
`sampleValidProbVec`. -/
noncomputable def sampleRandomMoranModel : RandomMoranModel (Fin 2) Unit :=
  sampleNonEquiFamily.singleWeightModel sampleValidProbVec

end Papers.arxiv_2604_09899
