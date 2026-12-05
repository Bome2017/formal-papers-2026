module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Lacroix, Bertrand Michel, Franck
   Picard, Vincent Rivoirard, "Non-asymptotic two-sample kernel testing with the spectrally
   truncated normalized MMD", arXiv:2604.07153, https://arxiv.org/abs/2604.07153. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07153.Spectral
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counterexamples for Genuine Source Discrepancies in `arXiv:2604.07153v1`

Constructs concrete, genuine-carrier counterexamples under standard Lean axioms establishing that
literal statements in `KernelTesting_arxiv.tex`
(`arXiv:2604.07153v1`) fail as written:

* `counterexample_literalBoundarySpectralGap`: the literal boundary gap `Δ_T` (line 280)
  omitting `λ_{T+1}` breaks Corollary `P_V_theo` (line 1169) and Theorem
  `Zwald_Blanchard_Theo` (line 1381) even when all eigenvalues are simple and positive.
* `counterexample_minorangle_line754`: the sign-cancellation bound on line 754 of Appendix B.1
  fails for balanced samples with `∑ W_i = 0` in a 2-dimensional RKHS.
* `counterexample_prop1_asymptotic_regime`, `counterexample_prop1_log_regime`, and
  `counterexample_prop1_eigenvalue_lower_bound_scale`: Proposition 1 (line 402) omits the kernel
  scale `M_k`, so no constant `c₂ > 0` independent of `M_k` exists even for a fixed `M_k`
  across all large `n`.

## Main declarations

* `Papers.arxiv_2604_07153.scaledFinRKHS`
* `Papers.arxiv_2604_07153.featureMap_scaledFinRKHS`,
  `Papers.arxiv_2604_07153.scalarKernel_scaledFinRKHS`,
  `Papers.arxiv_2604_07153.isBoundedKernel_scaledFinRKHS`,
  `Papers.arxiv_2604_07153.stronglyMeasurable_scaledFinRKHS`
* `Papers.arxiv_2604_07153.isSymmNonnegHS_sum_outerSq`,
  `Papers.arxiv_2604_07153.opEigenvalue_of_basis_antitone`
* `Papers.arxiv_2604_07153.twoPointWeightedMeasure`,
  `Papers.arxiv_2604_07153.isProbabilityMeasure_twoPointWeighted`,
  `Papers.arxiv_2604_07153.twoPointCovBasis`,
  `Papers.arxiv_2604_07153.covOp_twoPointWeighted`,
  `Papers.arxiv_2604_07153.twoPointWeighted_spectral_data`
* `Papers.arxiv_2604_07153.counterexample_literalBoundarySpectralGap`
* `Papers.arxiv_2604_07153.counterexample_minorangle_line754`
* `Papers.arxiv_2604_07153.counterexample_prop1_asymptotic_regime`
* `Papers.arxiv_2604_07153.counterexample_prop1_log_regime`
* `Papers.arxiv_2604_07153.counterexample_prop1_eigenvalue_lower_bound_scale`

## Source correspondence

* `KernelTesting_arxiv.tex` (`arXiv:2604.07153v1`), lines
  276–289, 395–412, 750–760, 1165–1184, and 1245–1286.
-/

public section

namespace Papers.arxiv_2604_07153

open MeasureTheory Filter Topology InnerProductSpace
open scoped RealInnerProductSpace BigOperators ENNReal

/-! ### 1. Finite-Dimensional Scaled RKHS Carrier and Diagonal Spectral Helpers -/

section ConcreteRKHS

/-- Concrete `d`-dimensional real RKHS structure on `EuclideanSpace ℝ (Fin d)` over `Fin d` with
feature vectors `√c • e_i` and scalar kernel `k(i, j) = c • δ_{ij}` for `c > 0`. -/
@[instance_reducible]
noncomputable def scaledFinRKHS (d : ℕ) (c : ℝ) (hc : 0 < c) :
    RKHS ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) ℝ where
  coeCLM := ContinuousLinearMap.pi fun i ↦ √c • EuclideanSpace.proj i
  coeCLM_injective := by
    intro f g hfg
    have hne : √c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    refine PiLp.ext fun i ↦ mul_left_cancel₀ hne ?_
    have hi := congr_fun hfg i
    change √c * f i = √c * g i at hi
    exact hi

namespace ScaledUnitRKHS

/-- Scoped unit-kernel `RKHS` instance `scaledFinRKHS d 1 zero_lt_one` on
`EuclideanSpace ℝ (Fin d)`. -/
@[instance_reducible]
noncomputable scoped instance instScaledUnitRKHS (d : ℕ) :
    RKHS ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) ℝ :=
  scaledFinRKHS d 1 zero_lt_one

end ScaledUnitRKHS

/-- Feature map `φ(i) = √c • e_i` for the concrete scaled RKHS `scaledFinRKHS d c hc`. -/
theorem featureMap_scaledFinRKHS {d : ℕ} {c : ℝ} (hc : 0 < c) (i : Fin d) :
    let _ : RKHS ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) ℝ := scaledFinRKHS d c hc
    featureMap (EuclideanSpace ℝ (Fin d)) i = √c • EuclideanSpace.basisFun (Fin d) ℝ i := by
  let _ : RKHS ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) ℝ := scaledFinRKHS d c hc
  refine ext_inner_right ℝ fun f ↦ ?_
  rw [inner_featureMap_left, inner_smul_left, RCLike.conj_to_real, EuclideanSpace.basisFun_inner]
  rfl

/-- Scalar kernel `k(i, j) = if i = j then c else 0` for `scaledFinRKHS d c hc`. -/
theorem scalarKernel_scaledFinRKHS {d : ℕ} {c : ℝ} (hc : 0 < c) (i j : Fin d) :
    let _ : RKHS ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) ℝ := scaledFinRKHS d c hc
    scalarKernel (EuclideanSpace ℝ (Fin d)) i j = if i = j then c else 0 := by
  dsimp only
  rw [← inner_featureMap_featureMap, featureMap_scaledFinRKHS hc, featureMap_scaledFinRKHS hc,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  by_cases hij : i = j
  · subst hij
    rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i,
      one_pow, mul_one, Real.mul_self_sqrt hc.le]
    simp
  · rw [(EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.2 hij]
    simp [hij]

/-- Kernel boundedness `IsBoundedKernel _ c` for `scaledFinRKHS d c hc`. -/
theorem isBoundedKernel_scaledFinRKHS {d : ℕ} {c : ℝ} (hc : 0 < c) :
    let _ : RKHS ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) ℝ := scaledFinRKHS d c hc
    IsBoundedKernel (EuclideanSpace ℝ (Fin d)) c := by
  let _ : RKHS ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) ℝ := scaledFinRKHS d c hc
  refine (isBoundedKernel_iff (EuclideanSpace ℝ (Fin d))).mpr ⟨hc.le, fun i ↦ ?_⟩
  simp [scalarKernel_scaledFinRKHS hc]

/-- Strong measurability of `featureMap` on `Fin d` under `scaledFinRKHS d c hc`. -/
theorem stronglyMeasurable_scaledFinRKHS {d : ℕ} {c : ℝ} (hc : 0 < c) :
    let _ : RKHS ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) ℝ := scaledFinRKHS d c hc
    StronglyMeasurable (featureMap (EuclideanSpace ℝ (Fin d))) := by
  let _ : RKHS ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) ℝ := scaledFinRKHS d c hc
  exact continuous_of_discreteTopology.stronglyMeasurable

end ConcreteRKHS

section SpectralHelpers

/-- Finite nonnegative linear combination of rank-one operators `outerSq (v i)` is symmetric and
positive semidefinite. -/
theorem isSymmNonnegHS_sum_outerSq {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (v : ι → E) :
    IsSymmNonnegHS (∑ i ∈ s, w i • outerSq (v i)) := by
  rw [isSymmNonnegHS_iff]
  have hlin : (∑ i ∈ s, w i • outerSq (v i)).toContinuousLinearMap =
      ∑ i ∈ s, w i • (outerSq (v i)).toContinuousLinearMap := by
    rw [toContinuousLinearMap_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul (w i) (outerSq (v i))
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪(∑ i ∈ s, w i • outerSq (v i)).toContinuousLinearMap x, y⟫_ℝ =
      ⟪x, (∑ i ∈ s, w i • outerSq (v i)).toContinuousLinearMap y⟫_ℝ
    rw [hlin, sum_apply, sum_apply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_apply, inner_smul_left, inner_smul_right,
      toContinuousLinearMap_outerSq_apply, RCLike.conj_to_real]
    rw [real_inner_comm (v i) x, real_inner_comm y (v i)]
    ring
  · rw [hlin, sum_apply, inner_sum]
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [smul_apply, inner_smul_right, inner_apply_outerSq]
    exact mul_nonneg (hw i hi) (sq_nonneg _)

/-- Exact eigenvalue evaluation `opEigenvalue C t` for an operator diagonalized in an
orthonormal basis `b : HilbertBasis (Fin d) ℝ E` with antitone nonnegative eigenvalues `lam`. -/
theorem opEigenvalue_of_basis_antitone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ} (b : HilbertBasis (Fin d) ℝ E)
    {C : TauCeti.HilbertSchmidtOp ℝ E E} {lam : Fin d → ℝ} (hnonneg : ∀ i, 0 ≤ lam i)
    (hant : Antitone lam) (hCb : ∀ i, C.toContinuousLinearMap (b i) = lam i • b i) (t : ℕ) :
    opEigenvalue C t = if h : t < d then lam ⟨t, h⟩ else 0 := by
  have hpair : Pairwise fun i j ↦
      ⟪C.toContinuousLinearMap (b i), C.toContinuousLinearMap (b j)⟫_ℝ = 0 := fun i j hij ↦ by
    dsimp only; rw [hCb i, hCb j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij]; simp
  have hnorm : ∀ i, ‖C.toContinuousLinearMap (b i)‖ = lam i := fun i ↦ by
    rw [hCb i, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_of_nonneg (hnonneg i)]
  rw [opEigenvalue_def]
  split_ifs with htd
  · let s : Finset (Fin d) := Finset.univ.filter fun i ↦ i.val < t
    have hcard_s : s.card = t := by
      have hbij : s = Finset.univ.map ⟨fun k : Fin t ↦ ⟨k.1, k.2.trans htd⟩,
          fun _ _ hab ↦ Fin.ext (Fin.mk.injEq .. |>.mp hab)⟩ := by
        ext ⟨i, hi⟩
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun h ↦ ⟨⟨i, h⟩, rfl⟩, fun ⟨⟨k, hk⟩, hEq⟩ ↦ by cases hEq; exact hk⟩
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hupper : (C.toContinuousLinearMap.singularValue t : ℝ) ≤ lam ⟨t, htd⟩ := by
      exact_mod_cast b.singularValue_le_of_pairwise_inner_eq_zero
        (c := ⟨lam ⟨t, htd⟩, hnonneg ⟨t, htd⟩⟩) hpair hcard_s.le fun i hi ↦ by
        rw [hnorm i]; exact hant (Fin.mk_le_mk.mpr (by simpa [s] using hi))
    let s' : Finset (Fin d) := Finset.univ.filter fun i ↦ i.val ≤ t
    have hcard_s' : t < s'.card := by
      have hsub : insert (⟨t, htd⟩ : Fin d) s ⊆ s' := fun i hi ↦ by
        simp only [Finset.mem_insert, s, s', Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases hi with rfl | hi' <;> [exact le_rfl; exact hi'.le]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [s]), hcard_s] at hle
      omega
    have hlower : lam ⟨t, htd⟩ ≤ (C.toContinuousLinearMap.singularValue t : ℝ) :=
      b.le_singularValue_of_pairwise_inner_eq_zero hpair hcard_s' fun i hi ↦ by
        rw [hnorm i]; exact hant (Fin.mk_le_mk.mpr (by simpa [s'] using hi))
    exact le_antisymm hupper hlower
  · have hle : C.toContinuousLinearMap.singularValue t ≤ 0 :=
      b.singularValue_le_of_pairwise_inner_eq_zero hpair (s := Finset.univ)
        (by simpa [Fintype.card_fin] using Nat.le_of_not_lt htd) fun i hi ↦
        absurd (Finset.mem_univ i) hi
    exact NNReal.coe_eq_zero.mpr (nonpos_iff_eq_zero.mp hle)

/-- Two-point weighted measure `(1 - q) δ_0 + q δ_1` on `Fin 2`. -/
noncomputable def twoPointWeightedMeasure (q : ℝ) : Measure (Fin 2) :=
  ENNReal.ofReal (1 - q) • Measure.dirac 0 + ENNReal.ofReal q • Measure.dirac 1

/-- Definitional unfolding of `twoPointWeightedMeasure`. -/
theorem twoPointWeightedMeasure_def (q : ℝ) :
    twoPointWeightedMeasure q =
      ENNReal.ofReal (1 - q) • Measure.dirac 0 + ENNReal.ofReal q • Measure.dirac 1 := by rfl

/-- `twoPointWeightedMeasure q` is a probability measure whenever `0 ≤ q ≤ 1`. -/
theorem isProbabilityMeasure_twoPointWeighted {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (twoPointWeightedMeasure q) := by
  refine ⟨?_⟩
  simp only [twoPointWeightedMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq0]
  norm_num

/-- Explicit orthonormal eigenbasis `![(e_0 - e_1)/√2, (e_0 + e_1)/√2]` of
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def twoPointCovBasis : HilbertBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let u : EuclideanSpace ℝ (Fin 2) := (1 / √2) • (e 0 - e 1)
  let v : EuclideanSpace ℝ (Fin 2) := (1 / √2) • (e 0 + e 1)
  have he : ∀ i j : Fin 2, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp e.orthonormal
  have hu : ‖u‖ = 1 := by
    have h1 : ⟪u, u⟫_ℝ = 1 := by
      simp only [u, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
        RCLike.conj_to_real, he]
      norm_num; ring_nf; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg u), ← real_inner_self_eq_norm_sq, h1, Real.sqrt_one]
  have hv : ‖v‖ = 1 := by
    have h1 : ⟪v, v⟫_ℝ = 1 := by
      simp only [v, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        RCLike.conj_to_real, he]
      norm_num; ring_nf; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg v), ← real_inner_self_eq_norm_sq, h1, Real.sqrt_one]
  have huv : ⟪u, v⟫_ℝ = 0 := by
    simp only [u, v, inner_smul_left, inner_smul_right, inner_sub_left, inner_add_right,
      RCLike.conj_to_real, he]
    norm_num
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
  have horth : Orthonormal ℝ ![u, v] := orthonormal_iff_ite.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [hu, hv, huv, hvu]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range ![u, v]) := fun x _ ↦ by
    let S := Submodule.span ℝ (Set.range ![u, v])
    have hu_mem : u ∈ S := Submodule.subset_span ⟨0, rfl⟩
    have hv_mem : v ∈ S := Submodule.subset_span ⟨1, rfl⟩
    have hinv : (1 / √2) * (1 / √2) * 2 = 1 := by
      rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have he0 : e 0 = (1 / √2) • (u + v) := by
      dsimp [u, v]
      rw [← smul_add, smul_smul, show (e 0 - e 1) + (e 0 + e 1) = (2 : ℝ) • e 0 by module,
        smul_smul, hinv, one_smul]
    have he1 : e 1 = (1 / √2) • (v - u) := by
      dsimp [u, v]
      rw [← smul_sub, smul_smul, show (e 0 + e 1) - (e 0 - e 1) = (2 : ℝ) • e 1 by module,
        smul_smul, hinv, one_smul]
    have hx : x = x 0 • e 0 + x 1 • e 1 := PiLp.ext fun i ↦ by fin_cases i <;> simp [e]
    rw [hx]
    refine S.add_mem (S.smul_mem _ ?_) (S.smul_mem _ ?_)
    · rw [he0]; exact S.smul_mem _ (S.add_mem hu_mem hv_mem)
    · rw [he1]; exact S.smul_mem _ (S.sub_mem hv_mem hu_mem)
  exact (OrthonormalBasis.mk horth hspan).toHilbertBasis

/-- The leading basis vector `twoPointCovBasis 0` equals `(1 / √2) • (e_0 - e_1)`. -/
theorem twoPointCovBasis_zero :
    twoPointCovBasis 0 =
      (1 / √2) • (EuclideanSpace.basisFun (Fin 2) ℝ 0 -
        EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  simp [twoPointCovBasis]

private lemma integral_twoPointWeighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (g : Fin 2 → E) :
    ∫ z, g z ∂twoPointWeightedMeasure q = (1 - q) • g 0 + q • g 1 := by
  have hfin : ∀ (r : ℝ) (i : Fin 2), Integrable g (ENNReal.ofReal r • Measure.dirac i) := by
    intro r i
    have : IsFiniteMeasure (ENNReal.ofReal r • Measure.dirac i) := ⟨by simp⟩
    exact Integrable.of_finite
  rw [twoPointWeightedMeasure_def, integral_add_measure (hfin (1 - q) 0) (hfin q 1),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hq1), ENNReal.toReal_ofReal hq0]

/-- Centered covariance operator of `twoPointWeightedMeasure q` (`0 ≤ q ≤ 1`) under
`scaledFinRKHS 2 Mk hMk` (`0 < Mk`). -/
theorem covOp_twoPointWeighted {Mk q : ℝ} (hMk : 0 < Mk) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let _ : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ := scaledFinRKHS 2 Mk hMk
    covOp (EuclideanSpace ℝ (Fin 2)) (twoPointWeightedMeasure q) =
      (2 * Mk * q * (1 - q)) • outerSq (twoPointCovBasis 0) := by
  dsimp only
  let _ : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ := scaledFinRKHS 2 Mk hMk
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hmean : meanEmbedding (EuclideanSpace ℝ (Fin 2)) (twoPointWeightedMeasure q) =
      (1 - q) • (√Mk • e 0) + q • (√Mk • e 1) := by
    rw [meanEmbedding_def, integral_twoPointWeighted hq0 hq1,
      featureMap_scaledFinRKHS hMk, featureMap_scaledFinRKHS hMk]
  have hmul : √(2 * Mk) * (1 / √2) = √Mk := by
    rw [Real.sqrt_mul (by norm_num) Mk, mul_one_div,
      mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have hmul0 : q * √(2 * Mk) * (1 / √2) = q * √Mk := by rw [mul_assoc, hmul]
  have hmul1 : (1 - q) * √(2 * Mk) * (1 / √2) = (1 - q) * √Mk := by rw [mul_assoc, hmul]
  have hd0 : featureMap (EuclideanSpace ℝ (Fin 2)) 0 -
        meanEmbedding (EuclideanSpace ℝ (Fin 2)) (twoPointWeightedMeasure q) =
      (q * √(2 * Mk)) • twoPointCovBasis 0 := by
    rw [featureMap_scaledFinRKHS hMk, hmean, twoPointCovBasis_zero]
    simp only [smul_smul, hmul0]; module
  have hd1 : featureMap (EuclideanSpace ℝ (Fin 2)) 1 -
        meanEmbedding (EuclideanSpace ℝ (Fin 2)) (twoPointWeightedMeasure q) =
      -(((1 - q) * √(2 * Mk)) • twoPointCovBasis 0) := by
    rw [featureMap_scaledFinRKHS hMk, hmean, twoPointCovBasis_zero]
    simp only [smul_smul, hmul1]; module
  rw [covOp_def, integral_twoPointWeighted hq0 hq1]
  change (1 - q) • outerSq (featureMap (EuclideanSpace ℝ (Fin 2)) 0 -
        meanEmbedding (EuclideanSpace ℝ (Fin 2)) (twoPointWeightedMeasure q)) +
      q • outerSq (featureMap (EuclideanSpace ℝ (Fin 2)) 1 -
        meanEmbedding (EuclideanSpace ℝ (Fin 2)) (twoPointWeightedMeasure q)) =
    (2 * Mk * q * (1 - q)) • outerSq (twoPointCovBasis 0)
  rw [hd0, hd1, outerSq_neg, outerSq_smul, outerSq_smul, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), smul_smul, smul_smul, ← add_smul]
  congr 1; ring

/-- Spectral data of `covOp (EuclideanSpace ℝ (Fin 2)) (twoPointWeightedMeasure q)` under
`scaledFinRKHS 2 Mk hMk` for `0 < Mk` and `0 < q < 1`. -/
theorem twoPointWeighted_spectral_data {Mk q : ℝ} (hMk : 0 < Mk) (hq0 : 0 < q) (hq1 : q < 1) :
    let _ : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ := scaledFinRKHS 2 Mk hMk
    let C := covOp (EuclideanSpace ℝ (Fin 2)) (twoPointWeightedMeasure q)
    IsSymmNonnegHS C ∧
    HasSimpleEigenvalues C ∧
    opEigenvalue C 0 = 2 * Mk * q * (1 - q) ∧
    opEigenvalue C 1 = 0 ∧
    spectralHalfGap C 0 = Mk * q * (1 - q) := by
  let _ : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ := scaledFinRKHS 2 Mk hMk
  let C := covOp (EuclideanSpace ℝ (Fin 2)) (twoPointWeightedMeasure q)
  let lam0 : ℝ := 2 * Mk * q * (1 - q)
  have hlam0_pos : 0 < lam0 := mul_pos (mul_pos (mul_pos (by norm_num) hMk) hq0) (sub_pos.mpr hq1)
  have hC_eq : C = lam0 • outerSq (twoPointCovBasis 0) :=
    covOp_twoPointWeighted hMk hq0.le hq1.le
  have hsymm : IsSymmNonnegHS C := by
    rw [show C = ∑ i : Fin 2, (![lam0, 0] : Fin 2 → ℝ) i • outerSq (twoPointCovBasis i) by
      rw [hC_eq, Fin.sum_univ_two]; simp]
    exact isSymmNonnegHS_sum_outerSq Finset.univ ![lam0, 0]
      (fun i _ ↦ by fin_cases i <;> [exact hlam0_pos.le; exact le_rfl]) twoPointCovBasis
  have hCb : ∀ i : Fin 2, C.toContinuousLinearMap (twoPointCovBasis i) =
      (![lam0, 0] : Fin 2 → ℝ) i • twoPointCovBasis i := fun i ↦ by
    rw [hC_eq, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul lam0 _,
      smul_apply, toContinuousLinearMap_outerSq_apply]
    fin_cases i <;> dsimp
    · rw [real_inner_self_eq_norm_sq, twoPointCovBasis.orthonormal.1 0, one_pow, one_smul]
    · rw [twoPointCovBasis.orthonormal.2 (by decide), zero_smul, smul_zero, zero_smul]
  have heig : ∀ t : ℕ, opEigenvalue C t =
      if h : t < 2 then (![lam0, 0] : Fin 2 → ℝ) ⟨t, h⟩ else 0 :=
    opEigenvalue_of_basis_antitone twoPointCovBasis
      (fun i ↦ by fin_cases i <;> [exact hlam0_pos.le; exact le_rfl])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; linarith) hCb
  have h0 : opEigenvalue C 0 = lam0 := by simp [heig]
  have h1 : opEigenvalue C 1 = 0 := by simp [heig]
  have hsimple : HasSimpleEigenvalues C := by
    rw [hasSimpleEigenvalues_iff]; intro t ht
    rcases lt_or_ge t 2 with ht2 | ht2
    · interval_cases t
      · simp [heig, hlam0_pos]
      · simp [heig] at ht
    · exact absurd ht (by simp [heig, Nat.not_lt.mpr ht2])
  have hgap : spectralHalfGap C 0 = Mk * q * (1 - q) := by
    rw [spectralHalfGap_def, spectralHalfGapFromSeq_zero, h0, h1]; dsimp [lam0]; ring
  exact ⟨hsymm, hsimple, h0, h1, hgap⟩

end SpectralHelpers

/-! ### 2. Erratum 1: Literal Boundary Spectral Gap `Δ_T` (Line 280) vs Corollary `P_V_theo` -/

section Erratum1

private noncomputable def antipodalFeatureVec : Fin 6 → EuclideanSpace ℝ (Fin 3)
  | 0 => √30 • EuclideanSpace.basisFun (Fin 3) ℝ 0
  | 1 => -(√30 • EuclideanSpace.basisFun (Fin 3) ℝ 0)
  | 2 => √3 • EuclideanSpace.basisFun (Fin 3) ℝ 1
  | 3 => -(√3 • EuclideanSpace.basisFun (Fin 3) ℝ 1)
  | 4 => √(297 / 100) • EuclideanSpace.basisFun (Fin 3) ℝ 2
  | 5 => -(√(297 / 100) • EuclideanSpace.basisFun (Fin 3) ℝ 2)

private lemma antipodalCoe_injective :
    Function.Injective
      (ContinuousLinearMap.pi fun k : Fin 6 ↦ innerSL ℝ (antipodalFeatureVec k)) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf ↦ ?_
  have h0 : ⟪antipodalFeatureVec 0, f⟫_ℝ = 0 := congrFun hf 0
  have h2 : ⟪antipodalFeatureVec 2, f⟫_ℝ = 0 := congrFun hf 2
  have h4 : ⟪antipodalFeatureVec 4, f⟫_ℝ = 0 := congrFun hf 4
  simp only [antipodalFeatureVec, inner_smul_left, RCLike.conj_to_real,
    EuclideanSpace.basisFun_inner] at h0 h2 h4
  have hf0 : f 0 = 0 :=
    (mul_eq_zero.mp h0).resolve_left (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hf1 : f 1 = 0 :=
    (mul_eq_zero.mp h2).resolve_left (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hf2 : f 2 = 0 :=
    (mul_eq_zero.mp h4).resolve_left (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> assumption

@[instance_reducible]
private noncomputable def antipodalRKHS :
    RKHS ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 6) ℝ where
  coeCLM := ContinuousLinearMap.pi fun k : Fin 6 ↦ innerSL ℝ (antipodalFeatureVec k)
  coeCLM_injective := antipodalCoe_injective

attribute [local instance] antipodalRKHS

private lemma antipodal_featureMap_eq (k : Fin 6) :
    featureMap (EuclideanSpace ℝ (Fin 3)) k = antipodalFeatureVec k := by
  refine ext_inner_left ℝ fun f ↦ ?_
  rw [inner_featureMap_right]
  change (ContinuousLinearMap.pi fun j : Fin 6 ↦ innerSL ℝ (antipodalFeatureVec j)) f k =
    ⟪f, antipodalFeatureVec k⟫_ℝ
  rw [ContinuousLinearMap.pi_apply]
  simp [real_inner_comm]

private lemma antipodal_stronglyMeasurable :
    StronglyMeasurable (featureMap (EuclideanSpace ℝ (Fin 3))) :=
  continuous_of_discreteTopology.stronglyMeasurable

private lemma antipodal_isBoundedKernel :
    IsBoundedKernel (EuclideanSpace ℝ (Fin 3)) 30 := by
  refine (isBoundedKernel_iff _).mpr ⟨by norm_num, fun k ↦ ?_⟩
  rw [← norm_featureMap_sq, antipodal_featureMap_eq]
  fin_cases k <;>
    simp only [antipodalFeatureVec, norm_neg, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1, mul_one] <;>
    rw [Real.sq_sqrt (by norm_num)] <;>
    norm_num

private lemma sum_univ_six {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) :
    ∑ i : Fin 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  abel_nf

private noncomputable def antipodalMeasure : Measure (Fin 6) :=
  (1 / 6 : ℝ≥0∞) • ∑ k : Fin 6, Measure.dirac k

private lemma isProbabilityMeasure_antipodalMeasure :
    IsProbabilityMeasure antipodalMeasure := by
  refine ⟨?_⟩
  simp only [antipodalMeasure, sum_univ_six, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
    Pi.add_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, one_div]
  rw [show (1 + 1 + 1 + 1 + 1 + 1 : ℝ≥0∞) = 6 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma antipodal_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Fin 6 → E) :
    ∫ z, g z ∂antipodalMeasure = (1 / 6 : ℝ) • ∑ k : Fin 6, g k := by
  have hprob := isProbabilityMeasure_antipodalMeasure
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  have hreal : ∀ k : Fin 6, antipodalMeasure.real {k} = 1 / 6 := fun k ↦ by
    rw [measureReal_def, antipodalMeasure, sum_univ_six]
    fin_cases k <;>
      simp [Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  simp_rw [hreal, ← Finset.smul_sum]

private lemma antipodal_meanEmbedding :
    meanEmbedding (EuclideanSpace ℝ (Fin 3)) antipodalMeasure = 0 := by
  rw [meanEmbedding_def]
  simp_rw [antipodal_featureMap_eq]
  rw [antipodal_integral_eq, sum_univ_six]
  simp [antipodalFeatureVec]

private lemma antipodal_covOp_eq :
    covOp (EuclideanSpace ℝ (Fin 3)) antipodalMeasure =
      (10 : ℝ) • outerSq (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
        (1 : ℝ) • outerSq (EuclideanSpace.basisFun (Fin 3) ℝ 1) +
        (99 / 100 : ℝ) • outerSq (EuclideanSpace.basisFun (Fin 3) ℝ 2) := by
  rw [covOp_def]
  simp_rw [antipodal_featureMap_eq, antipodal_meanEmbedding, sub_zero]
  rw [antipodal_integral_eq, sum_univ_six]
  dsimp [antipodalFeatureVec]
  rw [outerSq_neg, outerSq_neg, outerSq_neg, outerSq_smul, outerSq_smul, outerSq_smul,
    Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  module

private def antipodalSample (i : Fin 60) : Fin 6 :=
  if i.1 < 10 then 0
  else if i.1 < 20 then 1
  else if i.1 < 29 then 2
  else if i.1 < 38 then 3
  else if i.1 < 49 then 4
  else 5

private lemma antipodalSample_card :
    ∀ k : Fin 6, (Finset.univ.filter fun i : Fin 60 ↦ antipodalSample i = k).card =
      (![10, 10, 9, 9, 11, 11] : Fin 6 → ℕ) k := by
  decide

private lemma sum_antipodalSample {M : Type*} [AddCommMonoid M] (g : Fin 6 → M) :
    ∑ i : Fin 60, g (antipodalSample i) =
      10 • g 0 + 10 • g 1 + 9 • g 2 + 9 • g 3 + 11 • g 4 + 11 • g 5 := by
  rw [← Finset.sum_fiberwise' Finset.univ antipodalSample g]
  simp_rw [Finset.sum_const, antipodalSample_card, sum_univ_six]
  rfl

private lemma antipodal_empiricalMeanEmbedding :
    empiricalMeanEmbedding (EuclideanSpace ℝ (Fin 3)) antipodalSample = 0 := by
  rw [empiricalMeanEmbedding_def]
  simp_rw [antipodal_featureMap_eq]
  rw [sum_antipodalSample]
  have hsum : 10 • antipodalFeatureVec 0 + 10 • antipodalFeatureVec 1 +
      9 • antipodalFeatureVec 2 + 9 • antipodalFeatureVec 3 +
      11 • antipodalFeatureVec 4 + 11 • antipodalFeatureVec 5 = 0 := by
    simp only [antipodalFeatureVec, smul_neg]
    abel
  rw [hsum, smul_zero]

private lemma antipodal_empiricalWithinGroupCovOp_eq :
    empiricalWithinGroupCovOp (EuclideanSpace ℝ (Fin 3)) antipodalSample antipodalSample =
      (10 : ℝ) • outerSq (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
        (9 / 10 : ℝ) • outerSq (EuclideanSpace.basisFun (Fin 3) ℝ 1) +
        (1089 / 1000 : ℝ) • outerSq (EuclideanSpace.basisFun (Fin 3) ℝ 2) := by
  rw [empiricalWithinGroupCovOp_balanced _ (by decide : 0 < 60)]
  have heq : (1 / 2 : ℝ) • empiricalCovOp (EuclideanSpace ℝ (Fin 3)) antipodalSample +
      (1 / 2 : ℝ) • empiricalCovOp (EuclideanSpace ℝ (Fin 3)) antipodalSample =
      empiricalCovOp (EuclideanSpace ℝ (Fin 3)) antipodalSample := by
    module
  rw [heq, empiricalCovOp_def]
  simp_rw [antipodal_featureMap_eq, antipodal_empiricalMeanEmbedding, sub_zero]
  rw [sum_antipodalSample (fun k ↦ outerSq (antipodalFeatureVec k))]
  dsimp [antipodalFeatureVec]
  rw [outerSq_neg, outerSq_neg, outerSq_neg, outerSq_smul, outerSq_smul, outerSq_smul,
    Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  simp only [← Nat.cast_smul_eq_nsmul ℝ]
  module

private lemma outerSq_opEigenvec_eq_basisFun
    {C : TauCeti.HilbertSchmidtOp ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hC : IsSymmNonnegHS C) (a : Fin 3 → ℝ)
    (hC_eq : C = a 0 • outerSq (EuclideanSpace.basisFun (Fin 3) ℝ 0) +
      a 1 • outerSq (EuclideanSpace.basisFun (Fin 3) ℝ 1) +
      a 2 • outerSq (EuclideanSpace.basisFun (Fin 3) ℝ 2))
    {t : ℕ} {k : Fin 3} (ht : 0 < opEigenvalue C t) (hk_eig : opEigenvalue C t = a k)
    (hk_ne : ∀ j : Fin 3, j ≠ k → a j ≠ a k) :
    outerSq (opEigenvec C t) = outerSq (EuclideanSpace.basisFun (Fin 3) ℝ k) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let v := opEigenvec C t
  obtain ⟨hv_norm, hv_eig⟩ := opEigenvec_spec hC ht
  change ‖v‖ = 1 at hv_norm
  rw [hk_eig] at hv_eig
  have hv_zero : ∀ j : Fin 3, j ≠ k → v j = 0 := by
    intro j hjk
    have hL : ⟪e j, C.toContinuousLinearMap v⟫_ℝ = a k * v j := by
      rw [hv_eig, inner_smul_right, EuclideanSpace.basisFun_inner (Fin 3) ℝ v j]
    have hR : ⟪e j, C.toContinuousLinearMap v⟫_ℝ = a j * v j := by
      rw [hC_eq, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
        add_apply, add_apply, smul_apply, smul_apply, smul_apply,
        toContinuousLinearMap_outerSq_apply, toContinuousLinearMap_outerSq_apply,
        toContinuousLinearMap_outerSq_apply, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_smul_right, EuclideanSpace.basisFun_inner (Fin 3) ℝ v 0,
        EuclideanSpace.basisFun_inner (Fin 3) ℝ v 1,
        EuclideanSpace.basisFun_inner (Fin 3) ℝ v 2]
      have horth : ∀ i m : Fin 3,
          ⟪e i, EuclideanSpace.basisFun (Fin 3) ℝ m⟫_ℝ = if i = m then 1 else 0 :=
        orthonormal_iff_ite.mp e.orthonormal
      rw [horth j 0, horth j 1, horth j 2]
      fin_cases j <;> simp
    have hmul : (a j - a k) * v j = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hk_ne j hjk))
  have hv_eq : v = v k • e k := by
    refine PiLp.ext fun j ↦ ?_
    change v j = (v k • e k) j
    rw [← EuclideanSpace.basisFun_inner (Fin 3) ℝ (v k • e k) j, inner_smul_right]
    by_cases hjk : j = k
    · subst hjk
      rw [real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow, mul_one]
    · rw [e.orthonormal.2 hjk, mul_zero, hv_zero j hjk]
  have hvk_sq : v k ^ 2 = 1 := by
    rw [hv_eq, norm_smul, Real.norm_eq_abs, e.orthonormal.1 k, mul_one] at hv_norm
    rw [← sq_abs, hv_norm, one_pow]
  change outerSq v = outerSq (e k)
  rw [hv_eq, outerSq_smul, hvk_sq, one_smul]

private lemma literalBoundarySpectralGap_at_two_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : TauCeti.HilbertSchmidtOp ℝ E E) :
    literalBoundarySpectralGap C 2 1 =
      (1 / 2 : ℝ) * min (opEigenvalue C 1) (opEigenvalue C 0 - opEigenvalue C 1) := by
  rw [literalBoundarySpectralGap_def]
  simp

/-- Counterexample establishing Erratum 1 (`literalBoundarySpectralGap C T t`, line 280 vs
Corollary `P_V_theo`, line 1169, and Theorem `Zwald_Blanchard_Theo`, line 1381): on a bounded
6-point antipodal RKHS in `ℝ³` (`M_k = 30`) with uniform population law `P` and balanced samples
`X = Y : Fin 60 → Fin 6`, both `Σ = covOp H P` (`λ = (10, 1, 99/100, 0, ...)`) and
`Σ̂ = empiricalWithinGroupCovOp H X Y` (`λ̂ = (10, 1089/1000, 9/10, 0, ...)`) have simple
positive eigenvalues up to `T = 2`. The literal boundary gap `literalBoundarySpectralGap Σ 2 1`
equals `1 / 2` (omitting `λ_1 - λ_2 = 1 / 100`), so `‖Σ̂ - Σ‖ < (1 / 4) = Δ_1 / 2`, yet the
second eigenprojection flips to an orthogonal axis, giving `‖Π_{f_1} - Π_{f̂_1}‖ = √2` and
violating `‖Π_{f_1} - Π_{f̂_1}‖ ≤ 2 ‖Σ̂ - Σ‖ / Δ_1`. -/
theorem counterexample_literalBoundarySpectralGap :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Fin 6) ℝ) (P : Measure (Fin 6)) (X Y : Fin 60 → Fin 6),
      let C := covOp H P
      let CHat := empiricalWithinGroupCovOp H X Y
      IsProbabilityMeasure P ∧
      StronglyMeasurable (featureMap H) ∧
      IsBoundedKernel H 30 ∧
      IsSymmNonnegHS C ∧
      HasSimpleEigenvalues C ∧
      0 < opEigenvalue C 1 ∧
      IsSymmNonnegHS CHat ∧
      HasSimpleEigenvalues CHat ∧
      0 < opEigenvalue CHat 1 ∧
      literalBoundarySpectralGap C 2 1 = 1 / 2 ∧
      ‖CHat - C‖ < literalBoundarySpectralGap C 2 1 / 2 ∧
      ‖outerSq (opEigenvec C 1) - outerSq (opEigenvec CHat 1)‖ = √2 ∧
      2 * ‖CHat - C‖ / literalBoundarySpectralGap C 2 1 <
        ‖outerSq (opEigenvec C 1) - outerSq (opEigenvec CHat 1)‖ ∧
      ¬ ‖outerSq (opEigenvec C 1) - outerSq (opEigenvec CHat 1)‖ ≤
        2 * ‖CHat - C‖ / literalBoundarySpectralGap C 2 1 := by
  refine ⟨EuclideanSpace ℝ (Fin 3), inferInstance, inferInstance, inferInstance, antipodalRKHS,
    antipodalMeasure, antipodalSample, antipodalSample, ?_⟩
  intro C CHat
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hprob := isProbabilityMeasure_antipodalMeasure
  have hC_eq : C = (10 : ℝ) • outerSq (e 0) + (1 : ℝ) • outerSq (e 1) +
      (99 / 100 : ℝ) • outerSq (e 2) := antipodal_covOp_eq
  have hCHat_eq : CHat = (10 : ℝ) • outerSq (e 0) + (9 / 10 : ℝ) • outerSq (e 1) +
      (1089 / 1000 : ℝ) • outerSq (e 2) := antipodal_empiricalWithinGroupCovOp_eq
  have hC_symm : IsSymmNonnegHS C :=
    isSymmNonnegHS_covOp (EuclideanSpace ℝ (Fin 3)) antipodalMeasure antipodal_isBoundedKernel
      antipodal_stronglyMeasurable
  have hCHat_symm : IsSymmNonnegHS CHat :=
    isSymmNonnegHS_empiricalWithinGroupCovOp (EuclideanSpace ℝ (Fin 3)) antipodalSample
      antipodalSample
  have horth := orthonormal_iff_ite.mp e.orthonormal
  have heigW : ∀ t : ℕ, opEigenvalue C t =
      if h : t < 3 then (![(10 : ℝ), 1, 99 / 100] : Fin 3 → ℝ) ⟨t, h⟩ else 0 := by
    refine opEigenvalue_of_basis_antitone e.toHilbertBasis (fun i ↦ by fin_cases i <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all <;> norm_num) (fun i ↦ ?_)
    rw [hC_eq]
    simp only [OrthonormalBasis.coe_toHilbertBasis,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, add_apply, smul_apply,
      toContinuousLinearMap_outerSq_apply]
    fin_cases i <;> simp [horth, -EuclideanSpace.basisFun_apply]
  have heigHat : ∀ t : ℕ, opEigenvalue CHat t =
      if h : t < 3 then (![(10 : ℝ), 1089 / 1000, 9 / 10] : Fin 3 → ℝ) ⟨t, h⟩ else 0 := by
    let bHat := (e.reindex (Equiv.swap (1 : Fin 3) 2)).toHilbertBasis
    refine opEigenvalue_of_basis_antitone bHat (fun i ↦ by fin_cases i <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all <;> norm_num) (fun i ↦ ?_)
    rw [hCHat_eq]
    simp only [bHat, OrthonormalBasis.coe_toHilbertBasis, OrthonormalBasis.reindex_apply,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, add_apply, smul_apply,
      toContinuousLinearMap_outerSq_apply]
    fin_cases i <;> simp [horth, -EuclideanSpace.basisFun_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne]
  have hC_0 : opEigenvalue C 0 = 10 := by simp [heigW]
  have hC_1 : opEigenvalue C 1 = 1 := by simp [heigW]
  have hCHat_1 : opEigenvalue CHat 1 = 1089 / 1000 := by simp [heigHat]
  have hC_simple : HasSimpleEigenvalues C := by
    rw [hasSimpleEigenvalues_iff]; intro t ht
    rcases lt_or_ge t 3 with ht3 | ht3
    · interval_cases t <;> simp [heigW]; norm_num
    · have : opEigenvalue C t = 0 := by simp [heigW, Nat.not_lt.mpr ht3]
      linarith
  have hCHat_simple : HasSimpleEigenvalues CHat := by
    rw [hasSimpleEigenvalues_iff]; intro t ht
    rcases lt_or_ge t 3 with ht3 | ht3
    · interval_cases t <;> simp [heigHat] <;> norm_num
    · have : opEigenvalue CHat t = 0 := by simp [heigHat, Nat.not_lt.mpr ht3]
      linarith
  have hgap : literalBoundarySpectralGap C 2 1 = 1 / 2 := by
    rw [literalBoundarySpectralGap_at_two_one, hC_0, hC_1]; norm_num
  have he12 : ⟪outerSq (e 1), outerSq (e 2)⟫_ℝ = 0 := by rw [inner_outerSq, horth 1 2]; norm_num
  have he_norm (j : Fin 3) : ‖outerSq (e j)‖ = 1 := by
    rw [norm_outerSq, e.orthonormal.1 j, one_pow]
  have hdiff_op : CHat - C = (-(1 / 10 : ℝ)) • outerSq (e 1) +
      (99 / 1000 : ℝ) • outerSq (e 2) := by rw [hCHat_eq, hC_eq]; module
  have hdiff_lt : ‖CHat - C‖ < 1 / 4 := by
    have hsq : ‖CHat - C‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      rw [hdiff_op, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        he_norm 1, he_norm 2, inner_smul_left, inner_smul_right, RCLike.conj_to_real, he12]
      simp only [mul_one, mul_zero, add_zero, sq_abs]; norm_num
    exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hprojW : outerSq (opEigenvec C 1) = outerSq (e 1) :=
    outerSq_opEigenvec_eq_basisFun hC_symm ![10, 1, 99 / 100] hC_eq
      (by linarith [hC_1]) hC_1 (fun j hj ↦ by fin_cases j <;> simp_all; norm_num)
  have hprojHat : outerSq (opEigenvec CHat 1) = outerSq (e 2) :=
    outerSq_opEigenvec_eq_basisFun hCHat_symm ![10, 9 / 10, 1089 / 1000] hCHat_eq
      (by linarith [hCHat_1]) hCHat_1 (fun j hj ↦ by fin_cases j <;> simp_all <;> norm_num)
  have hproj_norm : ‖outerSq (opEigenvec C 1) - outerSq (opEigenvec CHat 1)‖ = √2 := by
    have hsq : ‖outerSq (opEigenvec C 1) - outerSq (opEigenvec CHat 1)‖ ^ 2 = 2 := by
      rw [hprojW, hprojHat, norm_sub_sq_real, he_norm 1, he_norm 2, he12]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hlt_bound : 2 * ‖CHat - C‖ / literalBoundarySpectralGap C 2 1 <
      ‖outerSq (opEigenvec C 1) - outerSq (opEigenvec CHat 1)‖ := by
    have h1 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [hgap, hproj_norm]; linarith [hdiff_lt]
  exact ⟨hprob, antipodal_stronglyMeasurable, antipodal_isBoundedKernel, hC_symm, hC_simple,
    by linarith [hC_1], hCHat_symm, hCHat_simple, by linarith [hCHat_1], hgap,
    by rw [hgap]; linarith [hdiff_lt], hproj_norm, hlt_bound, not_le_of_gt hlt_bound⟩

end Erratum1

/-! ### 3. Erratum 2: Invalid Sign-Cancellation Inequality in `minorangle` (Line 754) -/

section Erratum2

/-- Counterexample showing that the sign-cancellation inequality on line 754 of Appendix B.1
fails for balanced samples `X, Y` in a bounded 2-dimensional RKHS with `∑ W_i = 0`. -/
theorem counterexample_minorangle_line754 :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Fin 2) ℝ) (X Y : Fin 2 → Fin 2) (f fHat : H),
      let W : Fin 2 → H := fun i ↦ featureMap H (X i) - featureMap H (Y i)
      IsBoundedKernel H 1 ∧
      ‖f‖ = 1 ∧ ‖fHat‖ = 1 ∧ 0 < ⟪f, fHat⟫_ℝ ∧
      unitSign ⟪f, fHat⟫_ℝ = 1 ∧
      ∑ i : Fin 2, W i = 0 ∧
      0 < (1 / (2 : ℝ)) * ∑ i : Fin 2,
        ⟪unitSign ⟪f, fHat⟫_ℝ • f - fHat, W i⟫_ℝ * ⟪unitSign ⟪f, fHat⟫_ℝ • f, W i⟫_ℝ ∧
      -(2 / (2 : ℝ)) * ∑ i : Fin 2,
        ⟪unitSign ⟪f, fHat⟫_ℝ • f - fHat, W i⟫_ℝ * ⟪unitSign ⟪f, fHat⟫_ℝ • f, W i⟫_ℝ <
        -(2 * |⟪unitSign ⟪f, fHat⟫_ℝ • f - fHat, (1 / (2 : ℝ)) • ∑ i : Fin 2, W i⟫_ℝ| *
          ‖unitSign ⟪f, fHat⟫_ℝ • f‖ * max ‖W 0‖ ‖W 1‖) ∧
      (1 / (2 : ℝ)) * ∑ i : Fin 2, ⟪fHat, W i⟫_ℝ ^ 2 <
        (1 / (2 : ℝ)) * ∑ i : Fin 2, ⟪f, W i⟫_ℝ ^ 2 -
          2 * |⟪unitSign ⟪f, fHat⟫_ℝ • f - fHat, (1 / (2 : ℝ)) • ∑ i : Fin 2, W i⟫_ℝ| *
            ‖unitSign ⟪f, fHat⟫_ℝ • f‖ * max ‖W 0‖ ‖W 1‖ := by
  let _ : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ := scaledFinRKHS 2 1 zero_lt_one
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
  let X : Fin 2 → Fin 2 := ![0, 1]
  let Y : Fin 2 → Fin 2 := ![1, 0]
  let f : EuclideanSpace ℝ (Fin 2) := e 0
  let fHat : EuclideanSpace ℝ (Fin 2) := (3 / 5 : ℝ) • e 0 + (4 / 5 : ℝ) • e 1
  let W : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    featureMap (EuclideanSpace ℝ (Fin 2)) (X i) - featureMap (EuclideanSpace ℝ (Fin 2)) (Y i)
  have he : ∀ i j : Fin 2, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  have hf_norm : ‖f‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
  have hfHat_norm : ‖fHat‖ = 1 := by
    have hsq : ‖fHat‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [fHat, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, he]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg fHat), hsq, Real.sqrt_one]
  have hinner_pos : 0 < ⟪f, fHat⟫_ℝ := by
    simp only [f, fHat, inner_add_right, inner_smul_right, he]; norm_num
  have hsign : unitSign ⟪f, fHat⟫_ℝ = 1 := by
    have hmul := unitSign_mul_self ⟪f, fHat⟫_ℝ
    rw [abs_of_pos hinner_pos] at hmul
    exact mul_right_cancel₀ hinner_pos.ne' (by linarith)
  have hW0 : W 0 = e 0 - e 1 := by
    dsimp [W, X, Y]
    rw [featureMap_scaledFinRKHS zero_lt_one, featureMap_scaledFinRKHS zero_lt_one,
      Real.sqrt_one, one_smul, one_smul]
  have hW1 : W 1 = e 1 - e 0 := by
    dsimp [W, X, Y]
    rw [featureMap_scaledFinRKHS zero_lt_one, featureMap_scaledFinRKHS zero_lt_one,
      Real.sqrt_one, one_smul, one_smul]
  have hW_sum : ∑ i : Fin 2, W i = 0 := by rw [Fin.sum_univ_two, hW0, hW1]; abel
  have hd0 : ⟪f - fHat, W 0⟫_ℝ = 6 / 5 := by
    rw [hW0]
    simp only [f, fHat, inner_sub_left, inner_sub_right, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, he]
    norm_num
  have hd1 : ⟪f - fHat, W 1⟫_ℝ = -(6 / 5) := by
    rw [hW1]
    simp only [f, fHat, inner_sub_left, inner_sub_right, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, he]
    norm_num
  have hf0 : ⟪f, W 0⟫_ℝ = 1 := by
    rw [hW0]; simp only [f, inner_sub_right, he]; norm_num
  have hf1 : ⟪f, W 1⟫_ℝ = -1 := by
    rw [hW1]; simp only [f, inner_sub_right, he]; norm_num
  have hfH0 : ⟪fHat, W 0⟫_ℝ = -(1 / 5) := by
    rw [hW0]
    simp only [fHat, inner_sub_right, inner_add_left, inner_smul_left, RCLike.conj_to_real, he]
    norm_num
  have hfH1 : ⟪fHat, W 1⟫_ℝ = 1 / 5 := by
    rw [hW1]
    simp only [fHat, inner_sub_right, inner_add_left, inner_smul_left, RCLike.conj_to_real, he]
    norm_num
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance,
    scaledFinRKHS 2 1 zero_lt_one, X, Y, f, fHat,
    isBoundedKernel_scaledFinRKHS zero_lt_one, hf_norm, hfHat_norm, hinner_pos, hsign,
    hW_sum, ?_, ?_, ?_⟩
  · change 0 < (1 / (2 : ℝ)) * ∑ i : Fin 2,
      ⟪unitSign ⟪f, fHat⟫_ℝ • f - fHat, W i⟫_ℝ * ⟪unitSign ⟪f, fHat⟫_ℝ • f, W i⟫_ℝ
    rw [hsign, one_smul, Fin.sum_univ_two, hd0, hd1, hf0, hf1]; norm_num
  · change -(2 / (2 : ℝ)) * ∑ i : Fin 2,
        ⟪unitSign ⟪f, fHat⟫_ℝ • f - fHat, W i⟫_ℝ * ⟪unitSign ⟪f, fHat⟫_ℝ • f, W i⟫_ℝ <
      -(2 * |⟪unitSign ⟪f, fHat⟫_ℝ • f - fHat, (1 / (2 : ℝ)) • ∑ i : Fin 2, W i⟫_ℝ| *
        ‖unitSign ⟪f, fHat⟫_ℝ • f‖ * max ‖W 0‖ ‖W 1‖)
    rw [hsign, one_smul, hW_sum, smul_zero, inner_zero_right, abs_zero, mul_zero, zero_mul,
      zero_mul, neg_zero, Fin.sum_univ_two, hd0, hd1, hf0, hf1]; norm_num
  · change (1 / (2 : ℝ)) * ∑ i : Fin 2, ⟪fHat, W i⟫_ℝ ^ 2 <
      (1 / (2 : ℝ)) * ∑ i : Fin 2, ⟪f, W i⟫_ℝ ^ 2 -
        2 * |⟪unitSign ⟪f, fHat⟫_ℝ • f - fHat, (1 / (2 : ℝ)) • ∑ i : Fin 2, W i⟫_ℝ| *
          ‖unitSign ⟪f, fHat⟫_ℝ • f‖ * max ‖W 0‖ ‖W 1‖
    rw [hsign, one_smul, hW_sum, smul_zero, inner_zero_right, abs_zero, mul_zero, zero_mul,
      zero_mul, sub_zero, Fin.sum_univ_two, Fin.sum_univ_two, hfH0, hfH1, hf0, hf1]; norm_num

end Erratum2

/-! ### 4. Erratum 3: Missing `M_k` Scale Factor in Proposition 1 (Line 402) -/

section Erratum3

private lemma quantileTermK1_antitone_Δ {n : ℕ} (hn : 1 ≤ n) {Mk δ Δ₁ Δ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ : Δ₁ ≤ Δ₂) :
    quantileTermK1 n Mk δ Δ₂ ≤ quantileTermK1 n Mk δ Δ₁ := by
  rw [quantileTermK1_def, quantileTermK1_def]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hratio_nn : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg n)
  have hmid_nn : 0 ≤ √2 * (1 + √(2 * δ)) / (n : ℝ) +
      (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 := by positivity
  have hsqrt_nn : 0 ≤ 1 + √(δ / 2) := by positivity
  have hdiv : 24 * Mk ^ 2 / Δ₂ ≤ 24 * Mk ^ 2 / Δ₁ :=
    div_le_div_of_nonneg_left (by positivity) hΔ₁ hΔ
  gcongr

private lemma rpow_quarter_sq_eq_sqrt {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 4)) ^ 2 = √x := by
  rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hx]
  norm_num
  rw [← Real.sqrt_eq_rpow]

private lemma tendsto_rpow_quarter_zero {δ : ℕ → ℝ} (hδ_lb : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n)
    (hδ_div : Tendsto (fun n : ℕ ↦ δ n / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (δ n / (n : ℝ)) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
  have hs0 : Tendsto (fun n : ℕ ↦ √(δ n / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hδ_div
  have hsqrt_s : Tendsto (fun n : ℕ ↦ √(√(δ n / (n : ℝ)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hs0
  have heq : (fun n : ℕ ↦ √(√(δ n / (n : ℝ)))) =ᶠ[atTop]
      fun n : ℕ ↦ (δ n / (n : ℝ)) ^ ((1 : ℝ) / 4) := by
    filter_upwards [hδ_lb] with n hδn
    have hnn : 0 ≤ δ n / (n : ℝ) := div_nonneg hδn (Nat.cast_nonneg n)
    rw [← rpow_quarter_sq_eq_sqrt hnn, Real.sqrt_sq (Real.rpow_nonneg hnn _)]
  exact hsqrt_s.congr' heq

private lemma quantileTermK1_scale_bound {c₂ δ₀ Mk : ℝ} (hc₂ : 0 < c₂) (hδ₀ : 0 < δ₀)
    (hMk : 0 < Mk) (hMk_ub : Mk ≤ c₂ / (30 * √(1 + 1 / √δ₀))) {δ : ℕ → ℝ}
    (hδ_lb : ∀ᶠ n : ℕ in atTop, δ₀ ≤ δ n)
    (hδ_div : Tendsto (fun n : ℕ ↦ δ n / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      quantileTermK1 n Mk (δ n) ((c₂ / 4) * (δ n / (n : ℝ)) ^ ((1 : ℝ) / 4)) <
        (1 / 2 : ℝ) * c₂ * (δ n / (n : ℝ)) ^ ((1 : ℝ) / 4) := by
  let s : ℕ → ℝ := fun n ↦ √(δ n / (n : ℝ))
  let r : ℕ → ℝ := fun n ↦ (δ n / (n : ℝ)) ^ ((1 : ℝ) / 4)
  let ε : ℕ → ℝ := fun n ↦
    12 * Mk * r n +
      (96 * Mk ^ 2 / c₂) * √2 * (1 / √δ₀ + √2) * (1 / √δ₀ + 1 / √2) * r n ^ 2 +
      2 * Mk * (2 / √δ₀ + 1) ^ 2 * r n ^ 3
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_rpow_quarter_zero (hδ_lb.mono fun _ h ↦ hδ₀.le.trans h) hδ_div
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ 12 * Mk * r n) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hr0
    have h2 : Tendsto
        (fun n ↦ (96 * Mk ^ 2 / c₂) * √2 * (1 / √δ₀ + √2) * (1 / √δ₀ + 1 / √2) * r n ^ 2)
        atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul (hr0.pow 2)
    have h3 : Tendsto (fun n ↦ 2 * Mk * (2 / √δ₀ + 1) ^ 2 * r n ^ 3) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hr0.pow 3)
    simpa [ε] using (h1.add h2).add h3
  have hε_lt : ∀ᶠ n : ℕ in atTop, ε n < (11 / 150 : ℝ) * c₂ :=
    hε0.eventually (Iio_mem_nhds (by positivity))
  have hA_pos : 0 < 1 + 1 / √δ₀ := by positivity
  have hMk_sq : Mk ^ 2 ≤ c₂ ^ 2 / (900 * (1 + 1 / √δ₀)) := by
    have hsq := pow_le_pow_left₀ hMk.le hMk_ub 2
    rw [div_pow, mul_pow, Real.sq_sqrt hA_pos.le] at hsq
    norm_num at hsq; simpa only [← one_div] using hsq
  have h2b_coeff : 384 * (1 / √δ₀ + 1 / √2) * (Mk ^ 2 / c₂) ≤ (32 / 75 : ℝ) * c₂ := by
    have hinv2 : 1 / √2 ≤ 1 :=
      div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by norm_num)) (by positivity)
    have hfac : 1 / √δ₀ + 1 / √2 ≤ 1 + 1 / √δ₀ := by linarith
    have hfrac : Mk ^ 2 / c₂ ≤ c₂ / (900 * (1 + 1 / √δ₀)) := by
      rw [div_le_iff₀ hc₂]
      exact hMk_sq.trans_eq (by ring)
    calc 384 * (1 / √δ₀ + 1 / √2) * (Mk ^ 2 / c₂)
        ≤ 384 * (1 + 1 / √δ₀) * (c₂ / (900 * (1 + 1 / √δ₀))) := by gcongr
    _ = (32 / 75 : ℝ) * c₂ := by field_simp [hA_pos.ne']; norm_num
  filter_upwards [eventually_ge_atTop 1, hδ_lb, hε_lt] with n hn1 hδn hεn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hδn_pos : 0 < δ n := lt_of_lt_of_le hδ₀ hδn
  have hdiv_pos : 0 < δ n / (n : ℝ) := div_pos hδn_pos hn_pos
  have hs_pos : 0 < s n := Real.sqrt_pos.mpr hdiv_pos
  have hr_pos : 0 < r n := Real.rpow_pos_of_pos hdiv_pos _
  have hr_sq : r n ^ 2 = s n := rpow_quarter_sq_eq_sqrt hdiv_pos.le
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hs_eq : s n = √(δ n) / √(n : ℝ) := Real.sqrt_div hδn_pos.le (n : ℝ)
  have hinv_sqrtn : 1 / √(n : ℝ) ≤ (1 / √δ₀) * s n := by
    have h1 : √δ₀ ≤ √(δ n) := Real.sqrt_le_sqrt hδn
    rw [hs_eq]
    calc 1 / √(n : ℝ) = (√δ₀ / √δ₀) / √(n : ℝ) := by rw [div_self (Real.sqrt_pos.mpr hδ₀).ne']
    _ ≤ (√(δ n) / √δ₀) / √(n : ℝ) := by gcongr
    _ = (1 / √δ₀) * (√(δ n) / √(n : ℝ)) := by ring
  have hratio_nn : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg (by linarith) hn_pos.le
  have hratio_le : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
  have ht1 : 4 * Mk * (1 + 2 * (((n : ℝ) - 1) / (n : ℝ))) * s n ≤ 12 * Mk * r n * r n := by
    calc 4 * Mk * (1 + 2 * (((n : ℝ) - 1) / (n : ℝ))) * s n ≤ 4 * Mk * (1 + 2 * 1) * s n := by
          gcongr
    _ = 12 * Mk * r n * r n := by rw [← hr_sq]; ring
  have hfac1 : (1 + √(2 * δ n)) / √(n : ℝ) ≤ (1 / √δ₀ + √2) * s n := by
    rw [Real.sqrt_mul zero_le_two (δ n), add_div]
    calc 1 / √(n : ℝ) + √2 * √(δ n) / √(n : ℝ) = 1 / √(n : ℝ) + √2 * s n := by rw [hs_eq]; ring
    _ ≤ (1 / √δ₀) * s n + √2 * s n := by gcongr
    _ = (1 / √δ₀ + √2) * s n := by ring
  have hfac2 : (1 + √(δ n / 2)) / √(n : ℝ) ≤ (1 / √δ₀ + 1 / √2) * s n := by
    rw [Real.sqrt_div hδn_pos.le 2, add_div]
    calc 1 / √(n : ℝ) + √(δ n) / √2 / √(n : ℝ) = 1 / √(n : ℝ) + s n / √2 := by
          rw [hs_eq]; ring
    _ ≤ (1 / √δ₀) * s n + s n / √2 := by gcongr
    _ = (1 / √δ₀ + 1 / √2) * s n := by ring
  have ht2a : (24 * Mk ^ 2 / ((c₂ / 4) * r n)) * (√2 * (1 + √(2 * δ n)) / (n : ℝ)) *
        (1 + √(δ n / 2)) ≤
      ((96 * Mk ^ 2 / c₂) * √2 * (1 / √δ₀ + √2) * (1 / √δ₀ + 1 / √2) * r n ^ 2) * r n := by
    have hin_le : (√2 * (1 + √(2 * δ n)) / (n : ℝ)) * (1 + √(δ n / 2)) ≤
        √2 * (1 / √δ₀ + √2) * (1 / √δ₀ + 1 / √2) * s n ^ 2 := by
      rw [show (√2 * (1 + √(2 * δ n)) / (n : ℝ)) * (1 + √(δ n / 2)) =
          √2 * ((1 + √(2 * δ n)) / √(n : ℝ)) * ((1 + √(δ n / 2)) / √(n : ℝ)) by
        field_simp [hsn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]]
      calc √2 * ((1 + √(2 * δ n)) / √(n : ℝ)) * ((1 + √(δ n / 2)) / √(n : ℝ))
          ≤ √2 * ((1 / √δ₀ + √2) * s n) * ((1 / √δ₀ + 1 / √2) * s n) := by gcongr
      _ = √2 * (1 / √δ₀ + √2) * (1 / √δ₀ + 1 / √2) * s n ^ 2 := by ring
    calc (24 * Mk ^ 2 / ((c₂ / 4) * r n)) * (√2 * (1 + √(2 * δ n)) / (n : ℝ)) * (1 + √(δ n / 2))
        = (24 * Mk ^ 2 / ((c₂ / 4) * r n)) *
            ((√2 * (1 + √(2 * δ n)) / (n : ℝ)) * (1 + √(δ n / 2))) := by ring
    _ ≤ (24 * Mk ^ 2 / ((c₂ / 4) * r n)) *
          (√2 * (1 / √δ₀ + √2) * (1 / √δ₀ + 1 / √2) * s n ^ 2) := by gcongr
    _ = ((96 * Mk ^ 2 / c₂) * √2 * (1 / √δ₀ + √2) * (1 / √δ₀ + 1 / √2) * r n ^ 2) * r n := by
        rw [← hr_sq]; field_simp [hc₂.ne', hr_pos.ne']; ring
  have ht2b : (24 * Mk ^ 2 / ((c₂ / 4) * r n)) *
        ((4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) * (1 + √(δ n / 2)) ≤
      ((32 / 75 : ℝ) * c₂) * r n := by
    have hsq1 : (((n : ℝ) - 1) / (n : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ hratio_nn hratio_le
    have hin_le : (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * (1 + √(δ n / 2)) ≤
        4 * (1 / √δ₀ + 1 / √2) * s n := by
      calc (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * (1 + √(δ n / 2))
          ≤ (4 / √(n : ℝ)) * 1 * (1 + √(δ n / 2)) := by gcongr
      _ = 4 * ((1 + √(δ n / 2)) / √(n : ℝ)) := by ring
      _ ≤ 4 * ((1 / √δ₀ + 1 / √2) * s n) := by gcongr
      _ = 4 * (1 / √δ₀ + 1 / √2) * s n := by ring
    calc (24 * Mk ^ 2 / ((c₂ / 4) * r n)) *
          ((4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) * (1 + √(δ n / 2))
        = (24 * Mk ^ 2 / ((c₂ / 4) * r n)) *
            ((4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * (1 + √(δ n / 2))) := by ring
    _ ≤ (24 * Mk ^ 2 / ((c₂ / 4) * r n)) * (4 * (1 / √δ₀ + 1 / √2) * s n) := by gcongr
    _ = (384 * (1 / √δ₀ + 1 / √2) * (Mk ^ 2 / c₂)) * r n := by
        rw [← hr_sq]; field_simp [hc₂.ne', hr_pos.ne']; ring
    _ ≤ ((32 / 75 : ℝ) * c₂) * r n := by gcongr
  have ht3 : (2 * Mk / (n : ℝ)) * (2 + √(δ n)) ^ 2 ≤
      (2 * Mk * (2 / √δ₀ + 1) ^ 2 * r n ^ 3) * r n := by
    have hin : (2 + √(δ n)) / √(n : ℝ) ≤ (2 / √δ₀ + 1) * s n := by
      rw [add_div]
      calc 2 / √(n : ℝ) + √(δ n) / √(n : ℝ) = 2 * (1 / √(n : ℝ)) + s n := by rw [← hs_eq]; ring
      _ ≤ 2 * ((1 / √δ₀) * s n) + s n := by gcongr
      _ = (2 / √δ₀ + 1) * s n := by ring
    rw [show (2 * Mk / (n : ℝ)) * (2 + √(δ n)) ^ 2 =
        2 * Mk * ((2 + √(δ n)) / √(n : ℝ)) ^ 2 by
      rw [div_pow, Real.sq_sqrt hn_pos.le]; ring]
    calc 2 * Mk * ((2 + √(δ n)) / √(n : ℝ)) ^ 2 ≤ 2 * Mk * ((2 / √δ₀ + 1) * s n) ^ 2 := by gcongr
    _ = (2 * Mk * (2 / √δ₀ + 1) ^ 2 * r n ^ 3) * r n := by rw [← hr_sq]; ring
  have hsplit : (24 * Mk ^ 2 / ((c₂ / 4) * r n)) *
        (√2 * (1 + √(2 * δ n)) / (n : ℝ) + (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) *
        (1 + √(δ n / 2)) =
      (24 * Mk ^ 2 / ((c₂ / 4) * r n)) * (√2 * (1 + √(2 * δ n)) / (n : ℝ)) * (1 + √(δ n / 2)) +
      (24 * Mk ^ 2 / ((c₂ / 4) * r n)) * ((4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) *
        (1 + √(δ n / 2)) := by ring
  have hsum_le : quantileTermK1 n Mk (δ n) ((c₂ / 4) * r n) ≤
      (ε n + (32 / 75 : ℝ) * c₂) * r n := by
    rw [quantileTermK1_def, hsplit]; dsimp [ε]; linarith
  exact hsum_le.trans_lt (mul_lt_mul_of_pos_right (by linarith) hr_pos)

/-- Counterexample showing that Proposition 1 (Section 3.4, line 402) omits the kernel scale
`M_k`: for any `c₁ : ℝ`, `c₂ > 0`, and positive sequence `δ(n) ≥ δ₀ > 0` with `δ(n)/n → 0`,
there exists a **fixed** bounded RKHS `(H, M_k)` (independent of `n`) and a threshold `N` such
that for every `n ≥ N` a two-point probability measure `P_n` satisfies `(SP1)`, `(SP2)`, and
`λ_0 Δ_0 ≥ c₁ M_k^2 √(δ/n)`, yet `λ_0 < c₂ (δ/n)^{1/4}`. -/
theorem counterexample_prop1_asymptotic_regime
    {c₁ c₂ δ₀ : ℝ} (hc₂ : 0 < c₂) (hδ₀ : 0 < δ₀) {δ : ℕ → ℝ}
    (hδ_lb : ∀ᶠ n : ℕ in atTop, δ₀ ≤ δ n)
    (hδ_div : Tendsto (fun n : ℕ ↦ δ n / (n : ℝ)) atTop (𝓝 0)) :
    ∃ (Mk : ℝ) (_ : 0 < Mk) (H : Type) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H) (_ : RKHS ℝ H (Fin 2) ℝ)
      (N : ℕ), IsBoundedKernel H Mk ∧ StronglyMeasurable (featureMap H) ∧
      ∀ n ≥ N, 0 < n ∧
        ∃ P : Measure (Fin 2), IsProbabilityMeasure P ∧
          let C := covOp H P
          IsSymmNonnegHS C ∧ HasSimpleEigenvalues C ∧
            SpectralGapCondition n 1 Mk (δ n) (spectralHalfGap C) ∧
            EigenvalueCondition n 1 Mk (δ n) (opEigenvalue C) (spectralHalfGap C) ∧
            c₁ * Mk ^ 2 * √(δ n / (n : ℝ)) ≤ opEigenvalue C 0 * spectralHalfGap C 0 ∧
            opEigenvalue C 0 < c₂ * (δ n / (n : ℝ)) ^ ((1 : ℝ) / 4) := by
  let c₁' : ℝ := max c₁ 1
  have hc₁' : 1 ≤ c₁' := le_max_right c₁ 1
  have hc₁'_pos : 0 < c₁' := by linarith
  let Mk : ℝ := min (c₂ / (4 * √c₁')) (c₂ / (30 * √(1 + 1 / √δ₀)))
  have hMk : 0 < Mk := lt_min (by positivity) (by positivity)
  have hc1_mk : c₁ * Mk ^ 2 ≤ c₂ ^ 2 / 8 := by
    have hsq : Mk ^ 2 ≤ (c₂ / (4 * √c₁')) ^ 2 := pow_le_pow_left₀ hMk.le (min_le_left _ _) 2
    rw [div_pow, mul_pow, Real.sq_sqrt hc₁'_pos.le] at hsq
    have h1 : c₁' * Mk ^ 2 ≤ c₂ ^ 2 / 16 :=
      (mul_le_mul_of_nonneg_left hsq hc₁'_pos.le).trans_eq (by
        field_simp [hc₁'_pos.ne']; norm_num)
    have h2 : c₁ * Mk ^ 2 ≤ c₁' * Mk ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left c₁ 1) (sq_nonneg _)
    linarith [sq_nonneg c₂]
  let r : ℕ → ℝ := fun n ↦ (δ n / (n : ℝ)) ^ ((1 : ℝ) / 4)
  let q : ℕ → ℝ := fun n ↦ (3 * c₂ / (8 * Mk)) * r n
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_rpow_quarter_zero (hδ_lb.mono fun _ h ↦ hδ₀.le.trans h) hδ_div
  have hq0 : Tendsto q atTop (𝓝 0) := by simpa [q] using tendsto_const_nhds.mul hr0
  have hq_le : ∀ᶠ n : ℕ in atTop, q n ≤ 1 / 3 := hq0.eventually (Iic_mem_nhds (by norm_num))
  have hsp1_0 : Tendsto (fun n ↦ 12 * Mk * (1 / √δ₀ + 1 / √2) * r n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hr0
  have hsp1_ev : ∀ᶠ n : ℕ in atTop, 12 * Mk * (1 / √δ₀ + 1 / √2) * r n < c₂ / 4 :=
    hsp1_0.eventually (Iio_mem_nhds (by positivity))
  have hsp2_ev := quantileTermK1_scale_bound hc₂ hδ₀ hMk (min_le_right _ _) hδ_lb hδ_div
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and (hδ_lb.and (hq_le.and (hsp1_ev.and hsp2_ev))))
  let _ : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ := scaledFinRKHS 2 Mk hMk
  refine ⟨Mk, hMk, EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance,
    scaledFinRKHS 2 Mk hMk, N, isBoundedKernel_scaledFinRKHS hMk,
    stronglyMeasurable_scaledFinRKHS hMk, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hδn, hqn_le, hsp1n, hsp2n⟩ := hN n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hδn_pos : 0 < δ n := lt_of_lt_of_le hδ₀ hδn
  have hdiv_pos : 0 < δ n / (n : ℝ) := div_pos hδn_pos hn_pos
  have hr_pos : 0 < r n := Real.rpow_pos_of_pos hdiv_pos _
  have hqn_pos : 0 < q n := mul_pos (by positivity) hr_pos
  have hqn_lt1 : q n < 1 := by linarith
  have h1q_ge : (2 / 3 : ℝ) ≤ 1 - q n := by linarith
  have h1q_lt1 : 1 - q n < 1 := by linarith
  let P := twoPointWeightedMeasure (q n)
  let C := covOp (EuclideanSpace ℝ (Fin 2)) P
  obtain ⟨hsymm, hsimple, h0, _, hgap⟩ := twoPointWeighted_spectral_data hMk hqn_pos hqn_lt1
  have hlam0_eq : opEigenvalue C 0 = (3 / 4 : ℝ) * c₂ * r n * (1 - q n) := by
    rw [h0]; dsimp [q]; field_simp [hMk.ne']; ring
  have hlam0_lb : (1 / 2 : ℝ) * c₂ * r n ≤ opEigenvalue C 0 := by
    rw [hlam0_eq]
    calc (1 / 2 : ℝ) * c₂ * r n = (3 / 4 : ℝ) * c₂ * r n * (2 / 3) := by ring
    _ ≤ (3 / 4 : ℝ) * c₂ * r n * (1 - q n) := by gcongr
  have hlam0_ub : opEigenvalue C 0 < c₂ * r n := by
    rw [hlam0_eq]
    calc (3 / 4 : ℝ) * c₂ * r n * (1 - q n) < (3 / 4 : ℝ) * c₂ * r n * 1 :=
          mul_lt_mul_of_pos_left h1q_lt1 (by positivity)
    _ < c₂ * r n := by linarith [mul_pos hc₂ hr_pos]
  have hgap_eq : spectralHalfGap C 0 = (3 / 8 : ℝ) * c₂ * r n * (1 - q n) := by
    rw [hgap]; dsimp [q]; field_simp [hMk.ne']
  have hgap_lb : (c₂ / 4) * r n ≤ spectralHalfGap C 0 := by
    rw [hgap_eq]
    calc (c₂ / 4) * r n = (3 / 8 : ℝ) * c₂ * r n * (2 / 3) := by ring
    _ ≤ (3 / 8 : ℝ) * c₂ * r n * (1 - q n) := by gcongr
  refine ⟨hn1, P, isProbabilityMeasure_twoPointWeighted hqn_pos.le hqn_lt1.le,
    hsymm, hsimple, ?_, ?_, ?_, hlam0_ub⟩
  · rw [spectralGapCondition_iff]; intro t ht
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    have hr_sq : r n ^ 2 = √(δ n / (n : ℝ)) := rpow_quarter_sq_eq_sqrt hdiv_pos.le
    have hinv_sqrtn : 1 / √(n : ℝ) ≤ (1 / √δ₀) * √(δ n / (n : ℝ)) := by
      have h1 : √δ₀ ≤ √(δ n) := Real.sqrt_le_sqrt hδn
      rw [Real.sqrt_div hδn_pos.le (n : ℝ)]
      calc 1 / √(n : ℝ) = (√δ₀ / √δ₀) / √(n : ℝ) := by rw [div_self (Real.sqrt_pos.mpr hδ₀).ne']
      _ ≤ (√(δ n) / √δ₀) / √(n : ℝ) := by gcongr
      _ = (1 / √δ₀) * (√(δ n) / √(n : ℝ)) := by ring
    have hsp1_le : (12 * Mk / √(n : ℝ)) * (1 + √(δ n / 2)) ≤
        (12 * Mk * (1 / √δ₀ + 1 / √2) * r n) * r n := by
      rw [show (12 * Mk / √(n : ℝ)) * (1 + √(δ n / 2)) =
          12 * Mk * (1 / √(n : ℝ) + √(δ n / (n : ℝ)) / √2) by
        rw [Real.sqrt_div hδn_pos.le 2, Real.sqrt_div hδn_pos.le (n : ℝ)]; ring]
      calc 12 * Mk * (1 / √(n : ℝ) + √(δ n / (n : ℝ)) / √2)
          ≤ 12 * Mk * ((1 / √δ₀) * √(δ n / (n : ℝ)) + √(δ n / (n : ℝ)) / √2) := by gcongr
      _ = (12 * Mk * (1 / √δ₀ + 1 / √2) * r n) * r n := by rw [← hr_sq]; ring
    exact lt_of_le_of_lt hsp1_le (lt_of_lt_of_le (mul_lt_mul_of_pos_right hsp1n hr_pos) hgap_lb)
  · rw [eigenvalueCondition_iff]; intro t ht
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    exact ((quantileTermK1_antitone_Δ hn1 (Mk := Mk) (δ := δ n) (by positivity)
      hgap_lb).trans_lt hsp2n).trans_le hlam0_lb
  · have hprod_lb : (c₂ ^ 2 / 8) * √(δ n / (n : ℝ)) ≤ opEigenvalue C 0 * spectralHalfGap C 0 := by
      have hr_sq : r n ^ 2 = √(δ n / (n : ℝ)) := rpow_quarter_sq_eq_sqrt hdiv_pos.le
      calc (c₂ ^ 2 / 8) * √(δ n / (n : ℝ))
          = ((1 / 2 : ℝ) * c₂ * r n) * ((c₂ / 4) * r n) := by rw [← hr_sq]; ring
      _ ≤ opEigenvalue C 0 * spectralHalfGap C 0 :=
          mul_le_mul hlam0_lb hgap_lb (by positivity) (opEigenvalue_nonneg _ 0)
    exact (mul_le_mul_of_nonneg_right hc1_mk (Real.sqrt_nonneg _)).trans hprod_lb

/-- Logarithmic-regime instantiation `δ(n) = log (n + 2)` of
`counterexample_prop1_asymptotic_regime`, with `δ(n) → +∞` and `δ(n) / n → 0`. -/
theorem counterexample_prop1_log_regime {c₁ c₂ : ℝ} (hc₂ : 0 < c₂) :
    let δ : ℕ → ℝ := fun n ↦ Real.log ((n : ℝ) + 2)
    Tendsto δ atTop atTop ∧ Tendsto (fun n : ℕ ↦ δ n / (n : ℝ)) atTop (𝓝 0) ∧
      ∃ (Mk : ℝ) (_ : 0 < Mk) (H : Type) (_ : NormedAddCommGroup H)
        (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H) (_ : RKHS ℝ H (Fin 2) ℝ)
        (N : ℕ), IsBoundedKernel H Mk ∧ StronglyMeasurable (featureMap H) ∧
        ∀ n ≥ N, 0 < n ∧
          ∃ P : Measure (Fin 2), IsProbabilityMeasure P ∧
            let C := covOp H P
            IsSymmNonnegHS C ∧ HasSimpleEigenvalues C ∧
              SpectralGapCondition n 1 Mk (δ n) (spectralHalfGap C) ∧
              EigenvalueCondition n 1 Mk (δ n) (opEigenvalue C) (spectralHalfGap C) ∧
              c₁ * Mk ^ 2 * √(δ n / (n : ℝ)) ≤ opEigenvalue C 0 * spectralHalfGap C 0 ∧
              opEigenvalue C 0 < c₂ * (δ n / (n : ℝ)) ^ ((1 : ℝ) / 4) := by
  let δ : ℕ → ℝ := fun n ↦ Real.log ((n : ℝ) + 2)
  have hδ₀ : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hδ_lb : ∀ᶠ n : ℕ in atTop, Real.log 2 ≤ δ n :=
    Eventually.of_forall fun n ↦ Real.log_le_log (by norm_num) (by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
  have hδ_inf : Tendsto δ atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hδ_div : Tendsto (fun n : ℕ ↦ δ n / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / (n : ℝ)) atTop (𝓝 1) := by
      refine Tendsto.congr' (f₁ := fun n : ℕ ↦ 1 + 2 * (n : ℝ)⁻¹) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]
      · simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    refine Tendsto.congr'
      (f₁ := fun n : ℕ ↦ (Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) * (((n : ℝ) + 2) / (n : ℝ)))
      ?_ (by simpa using h1.mul h2)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne2 : (n : ℝ) + 2 ≠ 0 := by positivity
    dsimp [δ]; field_simp [hne, hne2]
  exact ⟨hδ_inf, hδ_div, counterexample_prop1_asymptotic_regime hc₂ hδ₀ hδ_lb hδ_div⟩

/-- Fixed-`δ` counterexample for Proposition 1 (Section 3.4, line 402): for every `c₁ : ℝ`,
`c₂ > 0`, and `δ > 0`, there exist `Mk > 0`, a bounded 2-point RKHS `H`, `n > 0`, and a
probability measure satisfying `(SP1)`, `(SP2)`, and `λ_0 Δ_0 ≥ c₁ M_k^2 √(δ/n)`, yet
`λ_0 < c₂ (δ/n)^{1/4}`. -/
theorem counterexample_prop1_eigenvalue_lower_bound_scale
    {c₁ c₂ δ : ℝ} (hc₂ : 0 < c₂) (hδ : 0 < δ) :
    ∃ (Mk : ℝ) (_ : 0 < Mk) (H : Type) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H) (_ : RKHS ℝ H (Fin 2) ℝ)
      (n : ℕ), 0 < n ∧ IsBoundedKernel H Mk ∧ StronglyMeasurable (featureMap H) ∧
      ∃ P : Measure (Fin 2), IsProbabilityMeasure P ∧
        let C := covOp H P
        IsSymmNonnegHS C ∧ HasSimpleEigenvalues C ∧
          SpectralGapCondition n 1 Mk δ (spectralHalfGap C) ∧
          EigenvalueCondition n 1 Mk δ (opEigenvalue C) (spectralHalfGap C) ∧
          c₁ * Mk ^ 2 * √(δ / (n : ℝ)) ≤ opEigenvalue C 0 * spectralHalfGap C 0 ∧
          opEigenvalue C 0 < c₂ * (δ / (n : ℝ)) ^ ((1 : ℝ) / 4) := by
  have hdiv : Tendsto (fun n : ℕ ↦ δ / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨Mk, hMk, H, _, _, _, _, N, hbdd, hsm, hN⟩ :=
    counterexample_prop1_asymptotic_regime (c₁ := c₁) hc₂ hδ
      (Eventually.of_forall fun _ ↦ le_rfl) hdiv
  obtain ⟨hn, hrest⟩ := hN N le_rfl
  exact ⟨Mk, hMk, H, inferInstance, inferInstance, inferInstance, inferInstance, N, hn, hbdd, hsm,
    hrest⟩

end Erratum3

end Papers.arxiv_2604_07153
