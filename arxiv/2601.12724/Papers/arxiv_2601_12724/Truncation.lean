module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishabh Iyer, "Explicit Entropic
   Constructions for Coverage, Facility Location, and Graph Cuts", arXiv:2601.12724 (v1),
   https://arxiv.org/abs/2601.12724. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12724.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Entropic Constructions for Linear Matroids, Cardinality Truncations, and Weighted Truncations

Formalization of Section II.A (linear-matroid example) and Section VI
(, Theorem 3 and Corollary 1) of `arXiv:2601.12724v1`, stated on the
canonical `PaperLib` carriers `InformationTheory.IsEntropicRank`,
`InformationTheory.IsAlmostEntropic`, and `InformationTheory.cappedCardFn`:

* **Linear-measurement entropic polymatroids over finite fields (Section II.A & Section VI)**:
  For a finite field $\mathbb{F}_q$ and any family of linear measurements
  $L_i : V \to_{\mathbb{F}_q} \mathbb{F}_q$ on a finite $\mathbb{F}_q$-vector space $V$, pushing
  forward the uniform distribution on $V$ along $L_A$ yields the uniform distribution on
  $\mathrm{range}(L_A)$ with Shannon entropy
  $H((L_i(U))_{i \in A}) = \mathrm{finrank}_{\mathbb{F}_q}(\mathrm{range}(L_A)) \cdot \log q$.
* **Theorem 3**:
  Using distinct evaluation points $\alpha_1, \dots, \alpha_n \in \mathbb{F}_q$ ($q \ge n$) and
  Vandermonde linear forms $X_i(U) = \sum_{j=0}^{k-1} \alpha_i^j U_{j+1}$, the submatrix $M_A$ has
  rank $\mathrm{finrank}_{\mathbb{F}_q}(\mathrm{range}(M_A)) = \min(|A|, k)$ (Eq. (6)) and joint
  Shannon entropy $H(X_A) = \min(|A|, k) \cdot \log q$ (Eq. (7)), showing canonical
  `InformationTheory.cappedCardFn k` is entropic up to a $\log q$ factor.
* **Corollary 1**:
  For nonnegative integer weights $(w_i)_{i \in I}$ and $w(A) = \sum_{i \in A} w_i$, partitioning
  $\sum_{i \in I} w_i$ clones into groups `itemClones w i` of size $w_i$ and pulling back via
  `InformationTheory.IsEntropicRank.pullbackProfile` realizes
  $H(X_A) = \min(w(A), k) \cdot \log q$, showing `weightedTruncSetFn w k` is entropic up to a
  constant factor (and therefore almost-entropic and a polymatroid rank function).

## Main declarations

* `Papers.arxiv_2601_12724.pmfShannonEntropyReal_map_linearMap_uniformFintype`,
  `Papers.arxiv_2601_12724.subsetEntropyRVReal_linearMeasurements`,
  `Papers.arxiv_2601_12724.isScaledEntropicRank_linearMatroidRank`: Section II.A linear
  matroid rank entropy theorem.
* `Papers.arxiv_2601_12724.vandermondeLinearForm`,
  `Papers.arxiv_2601_12724.vandermondeEvalMap`,
  `Papers.arxiv_2601_12724.finrank_range_vandermondeEvalMap`,
  `Papers.arxiv_2601_12724.subsetEntropyRVReal_vandermondeRV`,
  `Papers.arxiv_2601_12724.isEntropicRank_cappedCardFn_mul_log`,
  `Papers.arxiv_2601_12724.exists_cappedCardFn_entropic`,
  `isScaledEntropicRank_cappedCardFn`: Theorem 3 on canonical `InformationTheory.cappedCardFn`.
* `Papers.arxiv_2601_12724.natModularWeight`,
  `Papers.arxiv_2601_12724.weightedTruncSetFn`,
  `Papers.arxiv_2601_12724.itemClones`,
  `Papers.arxiv_2601_12724.isEntropicRank_weightedTruncSetFn_mul_log`,
  `Papers.arxiv_2601_12724.exists_weightedTruncSetFn_entropic`,
  `Papers.arxiv_2601_12724.isScaledEntropicRank_weightedTruncSetFn`,
  `Papers.arxiv_2601_12724.isAlmostEntropic_weightedTruncSetFn`: Corollary 1.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.12724v1`):
* Section II.A (linear matroids): `subsetEntropyRVReal_linearMeasurements`,
  `isScaledEntropicRank_linearMatroidRank`.
* Section VI:
  * Theorem 3: `vandermondeLinearForm`, `vandermondeEvalMap`,
    `finrank_range_vandermondeEvalMap`, `subsetEntropyRVReal_vandermondeRV`,
    `isEntropicRank_cappedCardFn_mul_log`, `exists_cappedCardFn_entropic`,
    `isScaledEntropicRank_cappedCardFn`.
  * Corollary 1: `natModularWeight`, `weightedTruncSetFn`,
    `itemClones`, `isEntropicRank_weightedTruncSetFn_mul_log`,
    `exists_weightedTruncSetFn_entropic`, `isScaledEntropicRank_weightedTruncSetFn`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory PaperLib.InformationTheory

namespace Papers.arxiv_2601_12724

/-! ### Linear-measurement entropic polymatroids over finite fields (Section II.A) -/

section LinearMeasurements

/-- If a `PMF` on a finite nonempty type `Y` assigns the same probability mass `c` to every element,
then it is equal to `PMF.uniformFintype Y`. -/
private lemma pmf_eq_uniformFintype_of_const {Y : Type*} [Fintype Y] [Nonempty Y] (q : PMF Y)
    {c : ℝ≥0∞} (hc : ∀ y : Y, q y = c) :
    q = PMF.uniformFintype Y := by
  have hsum : (∑ y : Y, q y) = 1 := by
    rw [← tsum_fintype (L := .unconditional _), q.tsum_coe]
  simp_rw [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard_ne0 : (Fintype.card Y : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_top : (Fintype.card Y : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hc_eq : c = (Fintype.card Y : ℝ≥0∞)⁻¹ := by
    rw [← one_mul c, ← ENNReal.inv_mul_cancel hcard_ne0 hcard_top, mul_assoc, hsum, mul_one]
  ext y
  rw [hc y, hc_eq, PMF.uniformFintype_apply]

/-- Pushing forward `PMF.uniformFintype V` along `L.rangeRestrict` for any linear map
`L : V →ₗ[R] W` yields `PMF.uniformFintype (LinearMap.range L)`. -/
theorem pmf_uniformFintype_map_rangeRestrict {R V W : Type*} [Ring R] [AddCommGroup V]
    [Module R V] [Fintype V] [AddCommGroup W] [Module R W]
    (L : V →ₗ[R] W) [Fintype (LinearMap.range L)] :
    (PMF.uniformFintype V).map L.rangeRestrict = PMF.uniformFintype (LinearMap.range L) := by
  classical
  let c : ℝ≥0∞ :=
    ∑ z : V, if z ∈ LinearMap.ker L then (Fintype.card V : ℝ≥0∞)⁻¹ else 0
  refine pmf_eq_uniformFintype_of_const _ (c := c) fun y ↦ ?_
  obtain ⟨x₀, hx₀⟩ := y.2
  rw [PMF.map_apply, tsum_fintype]
  let tr : V ≃ V := Equiv.addLeft x₀
  rw [← tr.sum_comp]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hiff : (y = L.rangeRestrict (tr z)) ↔ z ∈ LinearMap.ker L := by
    rw [Subtype.ext_iff, LinearMap.mem_ker]
    change (y : W) = L (x₀ + z) ↔ L z = 0
    rw [map_add, hx₀]
    exact ⟨fun h ↦ add_left_cancel (h.symm.trans (add_zero (y : W)).symm),
      fun h ↦ by rw [h, add_zero]⟩
  by_cases hz : z ∈ LinearMap.ker L
  · simp only [hiff, hz, ite_true, PMF.uniformFintype_apply]
  · simp only [hiff, hz, ite_false]

/-- For any linear map `L : V →ₗ[R] W` between finite modules, the Shannon entropy of the image of
`PMF.uniformFintype V` under `L` equals `Real.log (Fintype.card (LinearMap.range L))`. -/
theorem pmfShannonEntropyReal_map_linearMap_uniformFintype {R V W : Type*} [Ring R]
    [AddCommGroup V] [Module R V] [Fintype V] [AddCommGroup W] [Module R W] [Fintype W]
    (L : V →ₗ[R] W) [Fintype (LinearMap.range L)] :
    pmfShannonEntropyReal ((PMF.uniformFintype V).map L) =
      Real.log (Fintype.card (LinearMap.range L)) := by
  classical
  have hcomp : (PMF.uniformFintype V).map L =
      ((PMF.uniformFintype V).map L.rangeRestrict).map Subtype.val := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, pmfShannonEntropyReal_map_of_injective _ Subtype.val_injective,
    pmf_uniformFintype_map_rangeRestrict L]
  exact (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (LinearMap.range L))).mpr rfl

/-- **Section II.A linear-measurement entropy identity**: for a finite field `F`, finite
`F`-vector space `V`, and linear measurements `L : I → (V →ₗ[F] F)`, the joint Shannon entropy of
`(L i U)_{i ∈ A}` for uniform `U` over `V` equals
`finrank_F(range (L_A)) * log |F|`. -/
theorem subsetEntropyRVReal_linearMeasurements {I F V : Type*} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    [AddCommGroup V] [Module F V] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (L : I → (V →ₗ[F] F)) (A : Finset I) :
    subsetEntropyRVReal (fun i (u : V) ↦ L i u) (PMF.uniformFintype V).toMeasure A =
      (Module.finrank F (LinearMap.range (LinearMap.pi fun i : ↥A ↦ L i.1)) : ℝ) *
        Real.log (Fintype.card F) := by
  classical
  let LA : V →ₗ[F] (↥A → F) := LinearMap.pi fun i : ↥A ↦ L i.1
  have hmeas : Measurable (LA : V → (↥A → F)) :=
    measurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete
  have hcard : Fintype.card (LinearMap.range LA) =
      (Fintype.card F) ^ Module.finrank F (LinearMap.range LA) := by
    have _ : Module.Finite F (LinearMap.range LA) := Module.Finite.of_finite
    let b := Module.finBasis F (LinearMap.range LA)
    rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]
  rw [subsetEntropyRVReal_eq_shannonEntropyRVReal, shannonEntropyRVReal_def,
    show (fun (u : V) (i : ↥A) ↦ L i.1 u) = ⇑LA from rfl,
    PMF.toMeasure_map _ _ hmeas, shannonEntropyReal_toMeasure,
    pmfShannonEntropyReal_map_linearMap_uniformFintype LA, hcard, Nat.cast_pow, Real.log_pow]

/-- **Section II.A linear matroid rank functions are scaled-entropic**: for any finite field `F`,
finite `F`-vector space `V`, and linear measurements `L : I → (V →ₗ[F] F)` on a finite ground set
`I`, the linear matroid rank function `A ↦ finrank_F(range L_A)` is entropic up to a factor
`log |F| > 0`. -/
theorem isScaledEntropicRank_linearMatroidRank {I F V : Type*} [Finite I] [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [Finite V] (L : I → (V →ₗ[F] F)) :
    IsScaledEntropicRank
      (fun A : Finset I ↦
        (Module.finrank F (LinearMap.range (LinearMap.pi fun i : ↥A ↦ L i.1)) : ℝ)) := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have _ : Fintype V := Fintype.ofFinite V
  have hcardF : 1 < Fintype.card F := Fintype.one_lt_card
  have hlog_pos : 0 < Real.log (Fintype.card F) := Real.log_pos (by exact_mod_cast hcardF)
  rw [isScaledEntropicRank_iff]
  refine ⟨Real.log (Fintype.card F), hlog_pos, ?_⟩
  let _ : MeasurableSpace F := ⊤
  let _ : MeasurableSingletonClass F := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  let eF : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [isEntropicRank_iff_exists_rv]
  refine ⟨Fin (Fintype.card F), inferInstance, ⟨⟨0, Fintype.card_pos⟩⟩, inferInstance,
    inferInstance, Fin (Fintype.card V), inferInstance,
    ((PMF.uniformFintype V).map eV).toMeasure, inferInstance,
    fun i ω ↦ eF (L i (eV.symm ω)), fun _ ↦ Measurable.of_discrete, fun A ↦ ?_⟩
  have hL_ent := subsetEntropyRVReal_linearMeasurements L A
  have hLA : Measurable (fun (u : V) (i : ↥A) ↦ L i.1 u) := Measurable.of_discrete
  have heV_meas : Measurable eV := Measurable.of_discrete
  let gA : (↥A → F) ≃ (↥A → Fin (Fintype.card F)) := Equiv.piCongrRight fun _ ↦ eF
  let gA_meas : (↥A → F) ≃ᵐ (↥A → Fin (Fintype.card F)) :=
    ⟨gA, Measurable.of_discrete, Measurable.of_discrete⟩
  have hmap : (((PMF.uniformFintype V).map eV).toMeasure.map
        fun ω (i : ↥A) ↦ eF (L i.1 (eV.symm ω))) =
      (((PMF.uniformFintype V).toMeasure.map fun u (i : ↥A) ↦ L i.1 u).map gA_meas) := by
    rw [← PMF.toMeasure_map eV (PMF.uniformFintype V) heV_meas,
      Measure.map_map Measurable.of_discrete heV_meas,
      Measure.map_map gA_meas.measurable hLA]
    congr 1
    ext u i
    simp [gA_meas, gA]
  rw [subsetEntropyRVReal_eq_shannonEntropyRVReal] at hL_ent
  rw [subsetEntropyRVReal_eq_shannonEntropyRVReal, shannonEntropyRVReal_def, hmap,
    shannonEntropyReal_map_equiv gA_meas, ← shannonEntropyRVReal_def, hL_ent, mul_comm]

end LinearMeasurements

/-! ### Section VI: Cardinality Truncation via Vandermonde Matrices (Theorem 3) -/

section CardinalityTruncation

/-- Vandermonde linear evaluation form $X_i(u) := \sum_{j \in \mathrm{Fin}\,k} \alpha_i^j u_j$ over
a commutative ring $F$. -/
def vandermondeLinearForm {I F : Type*} [CommRing F] (k : ℕ) (α : I → F) (i : I) :
    (Fin k → F) →ₗ[F] F where
  toFun u := ∑ j : Fin k, (α i) ^ j.val * u j
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.add_apply, mul_add]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pointwise evaluation of `vandermondeLinearForm`. -/
@[simp] lemma vandermondeLinearForm_apply {I F : Type*} [CommRing F] (k : ℕ) (α : I → F)
    (i : I) (u : Fin k → F) :
    vandermondeLinearForm k α i u = ∑ j : Fin k, (α i) ^ j.val * u j := by rfl

/-- Joint Vandermonde evaluation linear map $M_A : (\mathrm{Fin}\,k \to F) \to_F (\↥A \to F)$
for a subset $A \subseteq I$. -/
def vandermondeEvalMap {I F : Type*} [CommRing F] (k : ℕ) (α : I → F) (A : Finset I) :
    (Fin k → F) →ₗ[F] (↥A → F) :=
  LinearMap.pi fun i : ↥A ↦ vandermondeLinearForm k α i.1

/-- Pointwise evaluation of `vandermondeEvalMap`. -/
@[simp] lemma vandermondeEvalMap_apply {I F : Type*} [CommRing F] (k : ℕ) (α : I → F)
    (A : Finset I) (u : Fin k → F) (i : ↥A) :
    vandermondeEvalMap k α A u i = ∑ j : Fin k, (α i.1) ^ j.val * u j := by rfl

private lemma det_vandermonde_ne_zero_of_injective {m : ℕ} {F : Type*} [Field F] {v : Fin m → F}
    (hv : Function.Injective v) :
    (Matrix.vandermonde v).det ≠ 0 := by
  rw [Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  rw [Finset.mem_Ioi] at hj
  exact sub_ne_zero.mpr (hv.ne hj.ne')

/-- When $|A| \le k$ and $\alpha : I \to F$ is injective on $A$, the Vandermonde linear map
`vandermondeEvalMap k α A` is surjective. -/
theorem surjective_vandermondeEvalMap_of_card_le {I F : Type*} [Field F] {k : ℕ} {α : I → F}
    {A : Finset I} (hα : Set.InjOn α A) (hAk : A.card ≤ k) :
    Function.Surjective (vandermondeEvalMap k α A) := by
  intro y
  let m : ℕ := A.card
  let eA : Fin m ≃ ↥A := A.equivFin.symm
  let v : Fin m → F := fun r ↦ α (eA r).1
  have hv_inj : Function.Injective v := fun r₁ r₂ h ↦
    eA.injective (Subtype.ext (hα (eA r₁).2 (eA r₂).2 h))
  let V : Matrix (Fin m) (Fin m) F := Matrix.vandermonde v
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_of_injective hv_inj)
  let w : Fin m → F := V⁻¹.mulVec (fun r ↦ y (eA r))
  have hVw : V.mulVec w = fun r ↦ y (eA r) := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hdet, Matrix.one_mulVec]
  let u : Fin k → F := fun j ↦ if hj : j.val < m then w ⟨j.val, hj⟩ else 0
  refine ⟨u, ?_⟩
  ext i
  rw [vandermondeEvalMap_apply]
  have hi_eq : i = eA (eA.symm i) := (eA.apply_symm_apply i).symm
  have hfilt : (∑ j : Fin k, (α i.1) ^ j.val * u j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < m), (α i.1) ^ j.val * u j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val < m <;> simp [u, hj]
  have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < m), (α i.1) ^ j.val * u j) =
      ∑ c : Fin m, (α i.1) ^ c.val * w c := by
    symm
    refine Finset.sum_bij (fun (c : Fin m) _ ↦ Fin.castLE hAk c)
      (fun c _ ↦ by simp [c.isLt])
      (fun c₁ _ c₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj ↦ ?_)
      (fun c _ ↦ by simp [u, c.isLt])
    rw [Finset.mem_filter] at hj
    exact ⟨⟨j.val, hj.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [hfilt, hsum, hi_eq]
  have hmul : (∑ c : Fin m, (α (eA (eA.symm i)).1) ^ c.val * w c) =
      (V.mulVec w) (eA.symm i) := by
    simp [V, Matrix.mulVec, dotProduct, Matrix.vandermonde, v]
  rw [hmul, hVw]

/-- When $k \le |A|$ and $\alpha : I \to F$ is injective on $A$, the Vandermonde linear map
`vandermondeEvalMap k α A` is injective. -/
theorem injective_vandermondeEvalMap_of_le_card {I F : Type*} [Field F] {k : ℕ} {α : I → F}
    {A : Finset I} (hα : Set.InjOn α A) (hkA : k ≤ A.card) :
    Function.Injective (vandermondeEvalMap k α A) := by
  intro u₁ u₂ hu
  let eA : Fin A.card ≃ ↥A := A.equivFin.symm
  let emb : Fin k → ↥A := fun r ↦ eA (Fin.castLE hkA r)
  have hemb_inj : Function.Injective emb := fun r₁ r₂ h ↦
    Fin.ext (by simpa using congrArg Fin.val (eA.injective h))
  let v : Fin k → F := fun r ↦ α (emb r).1
  have hv_inj : Function.Injective v := fun r₁ r₂ h ↦
    hemb_inj (Subtype.ext (hα (emb r₁).2 (emb r₂).2 h))
  let V : Matrix (Fin k) (Fin k) F := Matrix.vandermonde v
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_of_injective hv_inj)
  have hVu : V.mulVec u₁ = V.mulVec u₂ := by
    ext r
    have h1 : (V.mulVec u₁) r = vandermondeEvalMap k α A u₁ (emb r) := by
      simp [V, Matrix.mulVec, dotProduct, Matrix.vandermonde, v]
    have h2 : (V.mulVec u₂) r = vandermondeEvalMap k α A u₂ (emb r) := by
      simp [V, Matrix.mulVec, dotProduct, Matrix.vandermonde, v]
    rw [h1, h2, hu]
  have hinv := congrArg (V⁻¹.mulVec) hVu
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hdet,
    Matrix.one_mulVec, Matrix.one_mulVec] at hinv

/-- **Equation (6) of Theorem 3**: for any field $F$ and
$\alpha : I \to F$ injective on $A$, the $\mathbb{F}$-rank
`Module.finrank F (LinearMap.range (vandermondeEvalMap k α A))` equals $\min(|A|, k)$. -/
theorem finrank_range_vandermondeEvalMap {I F : Type*} [Field F] (k : ℕ) {α : I → F}
    {A : Finset I} (hα : Set.InjOn α A) :
    Module.finrank F (LinearMap.range (vandermondeEvalMap k α A)) = min A.card k := by
  classical
  rcases le_total A.card k with hAk | hkA
  · have hsurj := surjective_vandermondeEvalMap_of_card_le hα hAk
    have htop : LinearMap.range (vandermondeEvalMap k α A) = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    rw [(LinearEquiv.ofTop _ htop).finrank_eq, Module.finrank_pi, Fintype.card_coe,
      Nat.min_eq_left hAk]
  · have hinj := injective_vandermondeEvalMap_of_le_card hα hkA
    rw [← (LinearEquiv.ofInjective (vandermondeEvalMap k α A) hinj).finrank_eq,
      Module.finrank_pi, Fintype.card_fin, Nat.min_eq_right hkA]

/-- **Equation (7) of Theorem 3**: over any finite field $F$
equipped with the discrete sigma-algebra, if
$U \sim \mathrm{PMF.uniformFintype}(\mathrm{Fin}\,k \to F)$ and
$X_i(u) = \sum_{j=0}^{k-1} \alpha_i^j u_j$ for injective $\alpha : I \hookrightarrow F$, then for
every $A \subseteq I$, $H(X_A) = \min(|A|, k) \cdot \log |F|$ (stated on canonical
`InformationTheory.cappedCardFn`). -/
theorem subsetEntropyRVReal_vandermondeRV {I F : Type*} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (k : ℕ) {α : I → F}
    (hα : Function.Injective α) (A : Finset I) :
    subsetEntropyRVReal (fun i (u : Fin k → F) ↦ vandermondeLinearForm k α i u)
      (PMF.uniformFintype (Fin k → F)).toMeasure A =
      cappedCardFn k A * Real.log (Fintype.card F) := by
  have hlin := subsetEntropyRVReal_linearMeasurements (vandermondeLinearForm k α) A
  have hrank := finrank_range_vandermondeEvalMap k (A := A) hα.injOn
  rw [hlin]
  change (Module.finrank F (LinearMap.range (vandermondeEvalMap k α A)) : ℝ) *
      Real.log (Fintype.card F) = cappedCardFn k A * Real.log (Fintype.card F)
  rw [hrank, cappedCardFn_def, Nat.cast_min]

/-- For any finite index type `I`, any `k : ℕ`, and any prime `q ≥ Fintype.card I`,
`fun A ↦ cappedCardFn k A * Real.log q` is an entropic rank function
(`InformationTheory.IsEntropicRank`). -/
theorem isEntropicRank_cappedCardFn_mul_log {I : Type*} [Fintype I] (k : ℕ) {q : ℕ}
    [Fact (Nat.Prime q)] (hq : Fintype.card I ≤ q) :
    IsEntropicRank (fun A : Finset I ↦ cappedCardFn k A * Real.log q) := by
  let _ : MeasurableSpace (ZMod q) := ⊤
  let _ : MeasurableSingletonClass (ZMod q) := ⟨fun _ ↦ trivial⟩
  let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let α : I → ZMod q := fun i ↦ (Fin.castLE hq (eI i) : ZMod q)
  have hα_inj : Function.Injective α := fun i₁ i₂ h ↦ by
    have hval : (Fin.castLE hq (eI i₁)).val = (Fin.castLE hq (eI i₂)).val := by
      have h1 := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (Fin.is_lt _), ZMod.val_natCast_of_lt (Fin.is_lt _)] at h1
    exact eI.injective (Fin.ext hval)
  rw [isEntropicRank_iff_exists_rv]
  refine ⟨ZMod q, inferInstance, ⟨0⟩, inferInstance, inferInstance,
    Fin k → ZMod q, inferInstance, (PMF.uniformFintype (Fin k → ZMod q)).toMeasure,
    inferInstance, fun i u ↦ vandermondeLinearForm k α i u, fun _ ↦ Measurable.of_discrete,
    fun A ↦ ?_⟩
  have hcard := subsetEntropyRVReal_vandermondeRV (F := ZMod q) k hα_inj A
  rw [ZMod.card q] at hcard
  exact hcard.symm

/-- **Theorem 3 — Cardinality truncation $\min(|A|, k)$ is
entropic up to a constant factor**: for any finite index type `I` and any `k : ℕ`, there exists a
prime field size `q ≥ max (Fintype.card I) 2` such that `fun A ↦ cappedCardFn k A * Real.log q` is
an entropic rank function (`InformationTheory.IsEntropicRank`). -/
theorem exists_cappedCardFn_entropic {I : Type*} [Fintype I] (k : ℕ) :
    ∃ q : ℕ, Fintype.card I ≤ q ∧ 2 ≤ q ∧
      IsEntropicRank (fun A : Finset I ↦ cappedCardFn k A * Real.log q) := by
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max (Fintype.card I) 2)
  have hqI : Fintype.card I ≤ q := (le_max_left _ _).trans hq_ge
  have hq2 : 2 ≤ q := (le_max_right _ _).trans hq_ge
  have _ : Fact (Nat.Prime q) := ⟨hq_prime⟩
  exact ⟨q, hqI, hq2, isEntropicRank_cappedCardFn_mul_log k hqI⟩

/-- Cardinality truncation `InformationTheory.cappedCardFn k` is entropic up to a positive constant
factor (`IsScaledEntropicRank`). -/
theorem isScaledEntropicRank_cappedCardFn {I : Type*} [Finite I] (k : ℕ) :
    IsScaledEntropicRank (cappedCardFn (E := I) k) := by
  have _ : Fintype I := Fintype.ofFinite I
  obtain ⟨q, _, hq2, hent⟩ := exists_cappedCardFn_entropic (I := I) k
  have hlog_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  rw [isScaledEntropicRank_iff]
  refine ⟨Real.log q, hlog_pos, ?_⟩
  have heq : (fun A : Finset I ↦ Real.log q * cappedCardFn k A) =
      (fun A : Finset I ↦ cappedCardFn k A * Real.log q) := by
    ext A; ring
  rwa [heq]

/-- Cardinality truncation `InformationTheory.cappedCardFn k` lies in the almost-entropic cone
(`InformationTheory.IsAlmostEntropic`). -/
theorem isAlmostEntropic_cappedCardFn {I : Type*} [Finite I] (k : ℕ) :
    IsAlmostEntropic (cappedCardFn (E := I) k) :=
  (isScaledEntropicRank_cappedCardFn k).isAlmostEntropic

end CardinalityTruncation

/-! ### Section VI (continued): Weighted Truncation (Corollary 1) -/

section WeightedTruncation

/-- Nonnegative integer modular weight $w(A) := \sum_{i \in A} w_i$. -/
def natModularWeight {I : Type*} (w : I → ℕ) (A : Finset I) : ℕ :=
  ∑ i ∈ A, w i

/-- Definitional unfolding of `natModularWeight`. -/
lemma natModularWeight_def {I : Type*} (w : I → ℕ) (A : Finset I) :
    natModularWeight w A = ∑ i ∈ A, w i := by rfl

/-- On the empty set, `natModularWeight w ∅ = 0`. -/
@[simp, grind =] lemma natModularWeight_empty {I : Type*} (w : I → ℕ) :
    natModularWeight w ∅ = 0 := by simp [natModularWeight_def]

/-- Monotonicity of `natModularWeight`. -/
lemma natModularWeight_mono {I : Type*} (w : I → ℕ) :
    Monotone (natModularWeight w) := fun _ _ hAB ↦
  Finset.sum_le_sum_of_subset hAB

/-- **Weighted truncation set function** $A \mapsto \min(w(A), k)$ for nonnegative integer weights
$w : I \to \mathbb{N}$. -/
def weightedTruncSetFn {I : Type*} (w : I → ℕ) (k : ℕ) (A : Finset I) : ℝ :=
  (min (natModularWeight w A) k : ℕ)

/-- Definitional unfolding of `weightedTruncSetFn`. -/
lemma weightedTruncSetFn_def {I : Type*} (w : I → ℕ) (k : ℕ) (A : Finset I) :
    weightedTruncSetFn w k A = (min (natModularWeight w A) k : ℕ) := by rfl

/-- Weighted truncation on the empty set vanishes. -/
@[simp, grind =] lemma weightedTruncSetFn_empty {I : Type*} (w : I → ℕ) (k : ℕ) :
    weightedTruncSetFn w k ∅ = 0 := by
  simp [weightedTruncSetFn_def]

/-- Clone subset assigned to item `i : I` in the clone ground set `Σ i : I, Fin (w i)`. -/
def itemClones {I : Type*} (w : I → ℕ) (i : I) : Finset (Σ j : I, Fin (w j)) :=
  Finset.univ.map ⟨fun r : Fin (w i) ↦ ⟨i, r⟩,
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩

/-- The cardinality of `A.biUnion (itemClones w)` equals `natModularWeight w A = ∑ i ∈ A, w i`. -/
theorem card_biUnion_itemClones {I : Type*} [DecidableEq I] (w : I → ℕ) (A : Finset I) :
    (A.biUnion (itemClones w)).card = natModularWeight w A := by
  rw [Finset.card_biUnion]
  · rw [natModularWeight_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [itemClones]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro c hci hcj
    simp only [itemClones, Finset.mem_map, Finset.mem_univ, true_and] at hci hcj
    rcases hci with ⟨r₁, rfl⟩
    rcases hcj with ⟨r₂, h⟩
    exact hij (Sigma.mk.inj_iff.mp h).1.symm

/-- **Corollary 1 — Weighted truncation $\min(w(A), k)$ is
entropic (integer weights)**: for any finite ground set `I`, nonnegative integer weights
`w : I → ℕ`, and prime `q` with `∑ i : I, w i ≤ q`, the scaled weighted truncation
`fun A ↦ weightedTruncSetFn w k A * Real.log q` is an entropic rank function
(`InformationTheory.IsEntropicRank`) for every `k : ℕ`. -/
theorem isEntropicRank_weightedTruncSetFn_mul_log {I : Type*} [Fintype I] (w : I → ℕ) (k : ℕ)
    {q : ℕ} [Fact (Nat.Prime q)] (hq : ∑ i : I, w i ≤ q) :
    IsEntropicRank (fun A : Finset I ↦ weightedTruncSetFn w k A * Real.log q) := by
  classical
  have hcardC : Fintype.card (Σ i : I, Fin (w i)) ≤ q := by
    simpa [Fintype.card_sigma, Fintype.card_fin] using hq
  have hclone :=
    (isEntropicRank_cappedCardFn_mul_log (I := Σ i : I, Fin (w i)) k hcardC).pullbackProfile
      (itemClones w)
  have heq : pullbackProfile (itemClones w)
      (fun S : Finset (Σ i : I, Fin (w i)) ↦ cappedCardFn k S * Real.log q) =
      fun A : Finset I ↦ weightedTruncSetFn w k A * Real.log q := by
    ext A
    simp only [pullbackProfile_def, cappedCardFn_def, card_biUnion_itemClones,
      weightedTruncSetFn_def, Nat.cast_min]
  rwa [heq] at hclone

/-- Existential form of Corollary 1. -/
theorem exists_weightedTruncSetFn_entropic {I : Type*} [Fintype I] (w : I → ℕ) (k : ℕ) :
    ∃ q : ℕ, ∑ i : I, w i ≤ q ∧ 2 ≤ q ∧
      IsEntropicRank (fun A : Finset I ↦ weightedTruncSetFn w k A * Real.log q) := by
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max (∑ i : I, w i) 2)
  have hqW : ∑ i : I, w i ≤ q := (le_max_left _ _).trans hq_ge
  have hq2 : 2 ≤ q := (le_max_right _ _).trans hq_ge
  have _ : Fact (Nat.Prime q) := ⟨hq_prime⟩
  exact ⟨q, hqW, hq2, isEntropicRank_weightedTruncSetFn_mul_log w k hqW⟩

/-- Weighted truncation `weightedTruncSetFn w k` is entropic up to a positive constant factor
(`IsScaledEntropicRank`). -/
theorem isScaledEntropicRank_weightedTruncSetFn {I : Type*} [Finite I] (w : I → ℕ) (k : ℕ) :
    IsScaledEntropicRank (weightedTruncSetFn w k) := by
  have _ : Fintype I := Fintype.ofFinite I
  obtain ⟨q, _, hq2, hent⟩ := exists_weightedTruncSetFn_entropic w k
  have hlog_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  rw [isScaledEntropicRank_iff]
  refine ⟨Real.log q, hlog_pos, ?_⟩
  have heq : (fun A : Finset I ↦ Real.log q * weightedTruncSetFn w k A) =
      (fun A : Finset I ↦ weightedTruncSetFn w k A * Real.log q) := by
    ext A; ring
  rwa [heq]

/-- Weighted truncation `weightedTruncSetFn w k` lies in the almost-entropic cone
(`InformationTheory.IsAlmostEntropic`). -/
theorem isAlmostEntropic_weightedTruncSetFn {I : Type*} [Finite I] (w : I → ℕ) (k : ℕ) :
    IsAlmostEntropic (weightedTruncSetFn w k) :=
  (isScaledEntropicRank_weightedTruncSetFn w k).isAlmostEntropic

/-- Every weighted truncation function with nonnegative integer weights on a finite ground set is a
polymatroid rank function (`InformationTheory.IsPolymatroidRank`). -/
theorem isPolymatroidRank_weightedTruncSetFn {I : Type*} [Finite I] [DecidableEq I]
    (w : I → ℕ) (k : ℕ) : IsPolymatroidRank (weightedTruncSetFn w k) :=
  (isScaledEntropicRank_weightedTruncSetFn w k).isPolymatroidRank

end WeightedTruncation

end Papers.arxiv_2601_12724

end
