module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Simnacher, Georg Keilbar, Benjamin
   König, Christoph Lippert, Sonja Greven, "Embedded Conditional Independence Tests for Large
   Language Model Generated Text with an Application to German Parliament Speeches",
   arXiv:2609.00946 (v1), https://arxiv.org/abs/2609.00946. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00946.ECITDefs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Validity and Characterization of Embedded Conditional Independence Tests

Formalization of Section 2 (`sec:motivation_llm_summaries`) and Section 3.1
(`subsec:suff_embedding_maps`) of `cit_for_llms.tex`:
* Corpus-independence null criterion for LLM-generated outputs with stochastic decoding (L165) and
  Example 1 (`ex:knn`, L177-186): concrete `k`-nearest-neighbor predictor on `ℝ^d`, out-of-sample
  null (`TextNull`) and in-sample Gaussian alternative (`TextAlt`) for `d = 10` and `1 ≤ k`.
* Sufficient conditions for Assumption 1 (`GammaNoCondDep`, L279-280) and Assumption 8
  (`GammaConverse`, L460), Lemma 2 (`lem:disintegration`, L285-297), Theorem 3
  (`thm:text0_implies_emb0_Z`, L308-348), Theorem 5 (`thm:ecit-valid`, L366-419) with a joint
  intended-domain non-vacuity witness, Remark 6 (`rem:no-marginal`, L421-431) counterexample,
  Corollary 7 (`cor:indep`, L437-448), Theorem 9 (`thm:emb0_implies_text0_Z`, L462-487),
  Corollary 10 (`cor:equivalence_nulls`, L491-500), and the L505-510 order-of-embedding weakening.

## Main declarations

* `Papers.arxiv_2609_00946.textNull_of_indep_corpus`, `knnPredict`, `knn_outOfSample_textNull`,
  `knn_inSample_textAlt_gaussian`
* `Papers.arxiv_2609_00946.disint_embeddedNull_iff`, `disint_xEmbeddedNull_iff`
* `Papers.arxiv_2609_00946.condIndep_emb_of_condIndep_xEmb`, `xEmbeddedNull_imp_embeddedNull`
* `Papers.arxiv_2609_00946.isValidECIT_of_isValidCIT`, `exists_nontrivial_valid_ecit`
* `Papers.arxiv_2609_00946.exists_embeddedNull_not_marginal_condIndep`,
  `isValidECIT_of_isValidCIT_product`
* `Papers.arxiv_2609_00946.condIndep_xEmb_of_condIndep_emb`, `embeddedNull_imp_xEmbeddedNull`,
  `condIndep_emb_iff_condIndep_xEmb`, `embeddedNull_iff_xEmbeddedNull`,
  `sufficientEmbeddingZ_left_of_text_condIndep`

## Source correspondence

* `cit_for_llms.tex` (`arXiv:2609.00946v1`), Section 2 (`sec:motivation_llm_summaries`, L153-186)
  and Section 3.1 (`subsec:suff_embedding_maps`, L259-514).

## Formalization Notes

None (Corollary 7 `cor:indep` uses `[NeZero n]` matching the standing sample setup
`i = 1, ..., n`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2609_00946

section PrivateHelpers

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map
    measurable_fst.aemeasurable measurable_snd.aemeasurable]
  simp

private lemma comap_prodMk_inst {Ω α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    (X : Ω → α) (Y : Ω → β) :
    (inferInstance : MeasurableSpace (α × β)).comap (fun ω ↦ (X ω, Y ω)) =
      mα.comap X ⊔ mβ.comap Y := MeasurableSpace.comap_prodMk X Y

private lemma comap_embedZ_le {n : ℕ} {Ω 𝒳 𝒴 𝒵 𝒞 𝔗 : Type*}
    [m𝒵 : MeasurableSpace 𝒵] [m𝒞 : MeasurableSpace 𝒞] [m𝔗 : MeasurableSpace 𝔗]
    {ωZ : 𝒵 × 𝒞 → 𝔗} (hωZ : Measurable ωZ) (S : Ω → Fin n → 𝒳 × 𝒴 × 𝒵) (γ_hat : Ω → 𝒞) :
    (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
        (fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω)) ≤
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω i ↦ (S ω i).2.2) ⊔
        m𝒞.comap γ_hat := by
  let f : (Fin n → 𝒵) × 𝒞 → Fin n → 𝔗 := fun p i ↦ ωZ (p.1 i, p.2)
  have hf : Measurable f := measurable_pi_iff.mpr fun i ↦
    hωZ.comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
  exact (comap_comp_le hf (fun ω ↦ (fun i ↦ (S ω i).2.2, γ_hat ω))).trans_eq
    (comap_prodMk_inst (fun ω i ↦ (S ω i).2.2) γ_hat)

private abbrev comapM {Ω α : Type*} [m : MeasurableSpace α] (f : Ω → α) : MeasurableSpace Ω :=
  m.comap f

private noncomputable def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := ⟨by
  simp only [fairBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]⟩
end PrivateHelpers

/-! ### Section 2: LLM Corpus Independence and Example 1 (kNN Memorization) -/

section Section2LLMAndKNN

/-- **Section 2 (L165)**: if an LLM output $X = f(Z, D_{\mathrm{LLM}}, \xi)$ is a measurable
function of the source text $Z$, training corpus $D_{\mathrm{LLM}}$, and decoding noise $\xi$, and
$(D_{\mathrm{LLM}}, \xi)$ is independent of $(Y, Z)$, then the text-level null hypothesis
$H_0 : Y \perp X \mid Z$ (`TextNull`) holds. -/
theorem textNull_of_indep_corpus {Ω 𝒳 𝒴 𝒵 𝒟 Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [m𝒳 : MeasurableSpace 𝒳] [m𝒴 : MeasurableSpace 𝒴] [m𝒵 : MeasurableSpace 𝒵]
    [m𝒟 : MeasurableSpace 𝒟] [mΞ : MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → 𝒵} {Y : Ω → 𝒴} {D_LLM : Ω → 𝒟} {ξ : Ω → Ξ} {f : 𝒵 × 𝒟 × Ξ → 𝒳}
    (hZ : Measurable Z) (hY : Measurable Y) (hD : Measurable D_LLM) (hξ : Measurable ξ)
    (hf : Measurable f) (h_indep : IndepFun (fun ω ↦ (D_LLM ω, ξ ω)) (fun ω ↦ (Y ω, Z ω)) P) :
    TextNull (fun ω ↦ f (Z ω, D_LLM ω, ξ ω)) Y Z P := by
  have hDξ := hD.prodMk hξ; have hYZ := hY.prodMk hZ
  have h_wu := condIndep_weak_union_right (mΩ := mΩ) hDξ hYZ measurable_snd bot_le
    (subsigmaCondIndep_of_indepFun hDξ hYZ h_indep)
  rw [bot_sup_eq] at h_wu
  have h_red := (subsigmaCondIndep_redundancy_iff hZ.comap_le hY.comap_le hDξ.comap_le).mp
    (h_wu.mono_right (comap_comp_le measurable_fst fun ω ↦ (Y ω, Z ω))).symm
  have h_comp := comap_comp_le hf (fun ω ↦ (Z ω, D_LLM ω, ξ ω))
  rw [comap_prodMk_inst Z (fun ω ↦ (D_LLM ω, ξ ω)), sup_comm] at h_comp
  exact h_red.mono_right h_comp

/-- Concrete `k`-nearest-neighbor regression predictor on `EuclideanSpace ℝ (Fin d)` fitted to a
training dataset `D : Fin N → EuclideanSpace ℝ (Fin d) × ℝ`. A training point `j` is selected if
fewer than `k` training points strictly precede `j` in the lexicographic order on
`(‖z - Z_j‖, j)`; for `1 ≤ k ≤ N` this selects the exact `k` nearest neighbors with deterministic
index tie-breaking (`ex:knn`, L178-181). -/
@[expose]
noncomputable def knnPredict {N d : ℕ} (k : ℕ)
    (D : Fin N → EuclideanSpace ℝ (Fin d) × ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((k : ℝ)⁻¹) * ∑ j : Fin N,
    if (Finset.univ.filter fun l : Fin N ↦
        ‖z - (D l).1‖ < ‖z - (D j).1‖ ∨ (‖z - (D l).1‖ = ‖z - (D j).1‖ ∧ l < j)).card < k
    then (D j).2 else 0

private lemma measurable_knnRankFilter {α : Type*} [MeasurableSpace α] {N d : ℕ}
    {Z : Fin N → α → EuclideanSpace ℝ (Fin d)} {q : α → EuclideanSpace ℝ (Fin d)}
    (hZ : ∀ i, Measurable (Z i)) (hq : Measurable q) (j : Fin N) (k : ℕ) :
    MeasurableSet {x : α | (Finset.univ.filter fun l : Fin N ↦
      ‖q x - Z l x‖ < ‖q x - Z j x‖ ∨ (‖q x - Z l x‖ = ‖q x - Z j x‖ ∧ l < j)).card < k} := by
  have hd : ∀ i, Measurable fun x : α ↦ ‖q x - Z i x‖ := fun i ↦ (hq.sub (hZ i)).norm
  have h_eq : (fun x : α ↦ (Finset.univ.filter fun l : Fin N ↦
      ‖q x - Z l x‖ < ‖q x - Z j x‖ ∨ (‖q x - Z l x‖ = ‖q x - Z j x‖ ∧ l < j)).card) =
      fun x ↦ ∑ l : Fin N, if (‖q x - Z l x‖ < ‖q x - Z j x‖ ∨
          (‖q x - Z l x‖ = ‖q x - Z j x‖ ∧ l < j)) then (1 : ℕ) else 0 := by
    ext x; rw [Finset.card_filter]
  refine measurableSet_lt (h_eq ▸ Finset.measurable_sum Finset.univ fun l _ ↦
    Measurable.ite ?_ measurable_const measurable_const) measurable_const
  exact (measurableSet_lt (hd l) (hd j)).union
    ((measurableSet_eq_fun (hd l) (hd j)).inter (MeasurableSet.const (l < j)))

/-- Joint measurability of `knnPredict k` in `(D, z)`. -/
lemma measurable_knnPredict {N d : ℕ} (k : ℕ) :
    Measurable fun p : (Fin N → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      knnPredict k p.1 p.2 :=
  measurable_const.mul <| Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite
    (measurable_knnRankFilter
      (fun i ↦ measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))
      measurable_snd j k)
    (measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst)) measurable_const

/-- **Example 1 (`ex:knn`, L181), out-of-sample null**: for any measurable predictor family
`knnFit : (Fin N → 𝒵 × ℝ) → 𝒵 → ℝ` fitted on training data `D_tr` independent of a test
observation `(Z_test, Y_test)`, the out-of-sample prediction `X_test = knnFit D_tr Z_test`
satisfies $H_0 : Y_{\mathrm{test}} \perp X_{\mathrm{test}} \mid Z_{\mathrm{test}}$. -/
theorem knn_outOfSample_textNull {N : ℕ} {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : Measure Ω} [IsProbabilityMeasure P] {D_tr : Ω → Fin N → 𝒵 × ℝ} {Z_test : Ω → 𝒵}
    {Y_test : Ω → ℝ} {knnFit : (Fin N → 𝒵 × ℝ) → 𝒵 → ℝ}
    (hD : Measurable D_tr) (hZ : Measurable Z_test) (hY : Measurable Y_test)
    (hfit : Measurable (Function.uncurry knnFit))
    (h_indep : IndepFun D_tr (fun ω ↦ (Y_test ω, Z_test ω)) P) :
    TextNull (fun ω ↦ knnFit (D_tr ω) (Z_test ω)) Y_test Z_test P :=
  textNull_of_indep_corpus hZ hY hD (measurable_const : Measurable fun _ : Ω ↦ ())
    (hfit.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
    (h_indep.comp
      (measurable_id.prodMk (measurable_const : Measurable fun _ : Fin N → 𝒵 × ℝ ↦ ()))
      measurable_id)

/-- Out-of-sample instantiation of `knn_outOfSample_textNull` on `knnPredict k` (`ex:knn`). -/
theorem knnPredict_outOfSample_textNull {N d : ℕ} (k : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {D_tr : Ω → Fin N → EuclideanSpace ℝ (Fin d) × ℝ}
    {Z_test : Ω → EuclideanSpace ℝ (Fin d)} {Y_test : Ω → ℝ}
    (hD : Measurable D_tr) (hZ : Measurable Z_test) (hY : Measurable Y_test)
    (h_indep : IndepFun D_tr (fun ω ↦ (Y_test ω, Z_test ω)) P) :
    TextNull (fun ω ↦ knnPredict k (D_tr ω) (Z_test ω)) Y_test Z_test P :=
  knn_outOfSample_textNull hD hZ hY (measurable_knnPredict k) h_indep

private lemma integral_mul_eq_zero_of_textNull_sub_zero_mean
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y ε : Ω → ℝ} {Z : Ω → EuclideanSpace ℝ (Fin 10)}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (hε_eq : ∀ ω, ε ω = Y ω - Z ω 0)
    (hε_indep_Z : IndepFun ε Z P) (hε_mean : ∫ ω, ε ω ∂P = 0)
    (hε_int : Integrable ε P) (hεX_int : Integrable (fun ω ↦ ε ω * X ω) P)
    (h_null : TextNull X Y Z P) : ∫ ω, ε ω * X ω ∂P = 0 := by
  have hε_meas_YZ : Measurable[comapM Y ⊔ comapM Z] ε := by
    have h1 : Measurable[comapM Y ⊔ comapM Z] Y :=
      (Measurable.of_comap_le le_rfl).mono le_sup_left le_rfl
    have h2 : Measurable[comapM Y ⊔ comapM Z] (fun ω ↦ Z ω 0) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 10)).continuous.measurable.comp
        (Measurable.of_comap_le le_rfl)).mono le_sup_right le_rfl
    exact (funext hε_eq).symm ▸ h1.sub h2
  have h_red : SubsigmaCondIndep (comapM Z) (comapM X) (comapM Y ⊔ comapM Z) P :=
    (subsigmaCondIndep_redundancy_iff hZ.comap_le hX.comap_le hY.comap_le).mp h_null.symm
  have h_ce_eq : P[ε | comapM X ⊔ comapM Z] =ᵐ[P] P[ε | comapM Z] :=
    condExp_eq_of_subsigmaCondIndep hε_int hZ.comap_le hX.comap_le
      (sup_le hY.comap_le hZ.comap_le) h_red hε_meas_YZ.stronglyMeasurable
  have hmε : comapM ε ≤ mΩ := hε_meas_YZ.comap_le.trans (sup_le hY.comap_le hZ.comap_le)
  have h_ce_zero : P[ε | comapM Z] =ᵐ[P] 0 := by
    have h_bot : SubsigmaCondIndep ⊥ (comapM Z) (comapM ε) P :=
      (subsigmaCondIndep_of_indep hmε hZ.comap_le ((IndepFun_iff_Indep ε Z P).mp hε_indep_Z)).symm
    have h_c0 := condExp_eq_of_subsigmaCondIndep hε_int bot_le hZ.comap_le hmε h_bot
      (Measurable.of_comap_le le_rfl).stronglyMeasurable
    rw [sup_bot_eq, condExp_bot] at h_c0
    exact h_c0.trans (Eventually.of_forall fun _ ↦ by simp [hε_mean])
  have hX_meas : Measurable[comapM X ⊔ comapM Z] X :=
    (Measurable.of_comap_le le_rfl).mono le_sup_left le_rfl
  have hX_sm : AEStronglyMeasurable[comapM X ⊔ comapM Z] X P :=
    hX_meas.stronglyMeasurable.aestronglyMeasurable
  have h_pull := condExp_mul_of_aestronglyMeasurable_right hX_sm
    (show Integrable (ε * X) P from hεX_int) hε_int
  calc ∫ ω, ε ω * X ω ∂P
      = ∫ ω, P[ε * X | comapM X ⊔ comapM Z] ω ∂P :=
        (integral_condExp (sup_le hX.comap_le hZ.comap_le)).symm
    _ = ∫ ω, P[ε | comapM X ⊔ comapM Z] ω * X ω ∂P := integral_congr_ae h_pull
    _ = ∫ _, (0 : ℝ) ∂P := integral_congr_ae (by
          filter_upwards [h_ce_eq.trans h_ce_zero] with ω hω; simp [hω])
    _ = 0 := integral_zero _ _

private abbrev KnnGaussSpace (N : ℕ) : Type := (Fin N → EuclideanSpace ℝ (Fin 10)) × (Fin N → ℝ)

private noncomputable def knnGaussZ (N : ℕ) : Measure (Fin N → EuclideanSpace ℝ (Fin 10)) :=
  Measure.pi fun _ ↦ stdGaussian (EuclideanSpace ℝ (Fin 10))

private noncomputable def knnGaussEps (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

private noncomputable def knnGaussP (N : ℕ) : Measure (KnnGaussSpace N) :=
  (knnGaussZ N).prod (knnGaussEps N)

private lemma isProbabilityMeasure_knnGaussZ (N : ℕ) : IsProbabilityMeasure (knnGaussZ N) :=
  by unfold knnGaussZ; infer_instance

private lemma isProbabilityMeasure_knnGaussEps (N : ℕ) :
    IsProbabilityMeasure (knnGaussEps N) := by unfold knnGaussEps; infer_instance

private lemma isProbabilityMeasure_knnGaussP (N : ℕ) : IsProbabilityMeasure (knnGaussP N) := by
  have := isProbabilityMeasure_knnGaussZ N; have := isProbabilityMeasure_knnGaussEps N
  unfold knnGaussP; infer_instance

private noncomputable def knnWeight {N : ℕ} [NeZero N] (k : ℕ) (j : Fin N)
    (z_vec : Fin N → EuclideanSpace ℝ (Fin 10)) : ℝ :=
  if (Finset.univ.filter fun l : Fin N ↦
      ‖z_vec 0 - z_vec l‖ < ‖z_vec 0 - z_vec j‖ ∨
        (‖z_vec 0 - z_vec l‖ = ‖z_vec 0 - z_vec j‖ ∧ l < j)).card < k then 1 else 0

private lemma measurable_knnWeight {N : ℕ} [NeZero N] (k : ℕ) (j : Fin N) :
    Measurable (knnWeight k j) :=
  Measurable.ite (measurable_knnRankFilter (fun i ↦ measurable_pi_apply i)
    (measurable_pi_apply 0) j k) measurable_const measurable_const

private lemma abs_knnWeight_le_one {N : ℕ} [NeZero N] (k : ℕ) (j : Fin N)
    (z_vec : Fin N → EuclideanSpace ℝ (Fin 10)) : |knnWeight k j z_vec| ≤ 1 := by
  dsimp only [knnWeight]; split_ifs <;> norm_num

private lemma knnWeight_zero {N : ℕ} [NeZero N] {k : ℕ} (hk1 : 1 ≤ k)
    (z_vec : Fin N → EuclideanSpace ℝ (Fin 10)) : knnWeight k 0 z_vec = 1 := by
  dsimp only [knnWeight]
  have h_empty : (Finset.univ.filter fun l : Fin N ↦
      ‖z_vec 0 - z_vec l‖ < ‖z_vec 0 - z_vec 0‖ ∨
        (‖z_vec 0 - z_vec l‖ = ‖z_vec 0 - z_vec 0‖ ∧ l < 0)) = ∅ := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      sub_self, norm_zero, not_or]
    exact ⟨not_lt.mpr (norm_nonneg _), fun h ↦ Fin.not_lt_zero l h.2⟩
  rw [h_empty, Finset.card_empty]
  exact ite_eq_left (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1)

private lemma knnGauss_eps_mp (N : ℕ) (j : Fin N) :
    MeasurePreserving (fun ω : KnnGaussSpace N ↦ ω.2 j) (knnGaussP N) (gaussianReal 0 1) := by
  have := isProbabilityMeasure_knnGaussZ N; have := isProbabilityMeasure_knnGaussEps N
  exact (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) j).comp
    (measurePreserving_snd (μ := knnGaussZ N) (ν := knnGaussEps N))

private lemma knnGauss_Zcoord_mp (N : ℕ) (j : Fin N) :
    MeasurePreserving (fun ω : KnnGaussSpace N ↦ ω.1 j 0) (knnGaussP N) (gaussianReal 0 1) := by
  have := isProbabilityMeasure_knnGaussZ N; have := isProbabilityMeasure_knnGaussEps N
  have hmp1 := (measurePreserving_eval
    (fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin 10))) j).comp
    (measurePreserving_fst (μ := knnGaussZ N) (ν := knnGaussEps N))
  have hmp2 : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 10) ↦ x 0)
      (stdGaussian (EuclideanSpace ℝ (Fin 10))) (gaussianReal 0 1) := by
    simpa [multivariateGaussian_zero_one] using measurePreserving_eval_multivariateGaussian
      (ι := Fin 10) (μ := 0) (S := 1) Matrix.PosSemidef.one (i := 0)
  exact hmp2.comp hmp1

private lemma knnGauss_eps_memLp (N : ℕ) (j : Fin N) :
    MemLp (fun ω : KnnGaussSpace N ↦ ω.2 j) 2 (knnGaussP N) :=
  (memLp_id_gaussianReal 2).comp_measurePreserving (knnGauss_eps_mp N j)

private lemma knnGauss_Zcoord_memLp (N : ℕ) (j : Fin N) :
    MemLp (fun ω : KnnGaussSpace N ↦ ω.1 j 0) 2 (knnGaussP N) :=
  (memLp_id_gaussianReal 2).comp_measurePreserving (knnGauss_Zcoord_mp N j)

private lemma knnGauss_eps_mean (N : ℕ) (j : Fin N) : ∫ ω, ω.2 j ∂(knnGaussP N) = 0 := by
  have hmp := knnGauss_eps_mp N j
  have h := integral_map (μ := knnGaussP N) hmp.measurable.aemeasurable
    (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable
  rw [hmp.map_eq, integral_id_gaussianReal] at h; exact h.symm

private lemma knnGauss_Zcoord_measurable (N : ℕ) (j : Fin N) :
    Measurable fun ω : KnnGaussSpace N ↦ ω.1 j 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 10)).continuous.measurable.comp
    ((measurable_pi_apply j).comp measurable_fst)

private lemma knnGauss_integral_Zpart {N : ℕ} [NeZero N] (k : ℕ) (j : Fin N) :
    ∫ ω, ω.2 0 * (knnWeight k j ω.1 * ω.1 j 0) ∂(knnGaussP N) = 0 := by
  have := isProbabilityMeasure_knnGaussZ N; have := isProbabilityMeasure_knnGaussEps N
  have h_ind : IndepFun (fun ω : KnnGaussSpace N ↦ ω.2 0)
      (fun ω : KnnGaussSpace N ↦ knnWeight k j ω.1 * ω.1 j 0) (knnGaussP N) :=
    (indepFun_fst_snd_prod (μ := knnGaussZ N) (ν := knnGaussEps N)).symm.comp
      (measurable_pi_apply 0) ((measurable_knnWeight k j).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 10)).continuous.measurable.comp
          (measurable_pi_apply j)))
  change ∫ ω, ((fun ω' : KnnGaussSpace N ↦ ω'.2 0) *
    (fun ω' : KnnGaussSpace N ↦ knnWeight k j ω'.1 * ω'.1 j 0)) ω ∂(knnGaussP N) = 0
  rw [h_ind.integral_mul_eq_mul_integral
    ((measurable_pi_apply 0).comp measurable_snd).aestronglyMeasurable
    (((measurable_knnWeight k j).comp measurable_fst).mul
      (knnGauss_Zcoord_measurable N j)).aestronglyMeasurable, knnGauss_eps_mean N 0, zero_mul]

private lemma knnGauss_integral_epsPart_ne {N : ℕ} [NeZero N] (k : ℕ) {j : Fin N} (hj : j ≠ 0) :
    ∫ ω, (ω.2 0 * ω.2 j) * knnWeight k j ω.1 ∂(knnGaussP N) = 0 := by
  have := isProbabilityMeasure_knnGaussZ N; have := isProbabilityMeasure_knnGaussEps N
  have := isProbabilityMeasure_knnGaussP N
  have h_ind_w : IndepFun (fun ω : KnnGaussSpace N ↦ ω.2 0 * ω.2 j)
      (fun ω : KnnGaussSpace N ↦ knnWeight k j ω.1) (knnGaussP N) :=
    (indepFun_fst_snd_prod (μ := knnGaussZ N) (ν := knnGaussEps N)).symm.comp
      ((measurable_pi_apply (a := (0 : Fin N))).mul (measurable_pi_apply (a := j)))
      (measurable_knnWeight k j)
  have h_ind_ε0 :
      IndepFun (fun v : Fin N → ℝ ↦ v 0) (fun v : Fin N → ℝ ↦ v j) (knnGaussEps N) :=
    (iIndepFun_pi (μ := fun _ : Fin N ↦ gaussianReal 0 1) fun _ ↦ aemeasurable_id).indepFun
      hj.symm
  have h_ind_ε : IndepFun (fun ω : KnnGaussSpace N ↦ ω.2 0)
      (fun ω : KnnGaussSpace N ↦ ω.2 j) (knnGaussP N) := by
    have h0m : Measurable fun ω : KnnGaussSpace N ↦ ω.2 0 :=
      (measurable_pi_apply 0).comp measurable_snd
    have hjm : Measurable fun ω : KnnGaussSpace N ↦ ω.2 j :=
      (measurable_pi_apply j).comp measurable_snd
    rw [indepFun_iff_map_prod_eq_prod_map_map h0m.aemeasurable hjm.aemeasurable]
    have hmp : Measure.map Prod.snd (knnGaussP N) = knnGaussEps N :=
      (measurePreserving_snd (μ := knnGaussZ N) (ν := knnGaussEps N)).map_eq
    rw [show (fun ω : KnnGaussSpace N ↦ (ω.2 0, ω.2 j)) =
        (fun v : Fin N → ℝ ↦ (v 0, v j)) ∘ Prod.snd from rfl,
      show (fun ω : KnnGaussSpace N ↦ ω.2 0) = (fun v : Fin N → ℝ ↦ v 0) ∘ Prod.snd from rfl,
      show (fun ω : KnnGaussSpace N ↦ ω.2 j) = (fun v : Fin N → ℝ ↦ v j) ∘ Prod.snd from rfl,
      ← Measure.map_map ((measurable_pi_apply 0).prodMk (measurable_pi_apply j)) measurable_snd,
      ← Measure.map_map (measurable_pi_apply 0) measurable_snd,
      ← Measure.map_map (measurable_pi_apply j) measurable_snd, hmp]
    exact (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
      (measurable_pi_apply j).aemeasurable).mp h_ind_ε0
  have h_eq0 : ∫ ω, ω.2 0 * ω.2 j ∂(knnGaussP N) = 0 := by
    change ∫ ω, ((fun ω' : KnnGaussSpace N ↦ ω'.2 0) *
      (fun ω' : KnnGaussSpace N ↦ ω'.2 j)) ω ∂(knnGaussP N) = 0
    rw [h_ind_ε.integral_mul_eq_mul_integral
      ((measurable_pi_apply 0).comp measurable_snd).aestronglyMeasurable
      ((measurable_pi_apply j).comp measurable_snd).aestronglyMeasurable,
      knnGauss_eps_mean N 0, zero_mul]
  change ∫ ω, ((fun ω' : KnnGaussSpace N ↦ ω'.2 0 * ω'.2 j) *
    (fun ω' : KnnGaussSpace N ↦ knnWeight k j ω'.1)) ω ∂(knnGaussP N) = 0
  rw [h_ind_w.integral_mul_eq_mul_integral
    (((measurable_pi_apply 0).comp measurable_snd).mul
      ((measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable
    ((measurable_knnWeight k j).comp measurable_fst).aestronglyMeasurable, h_eq0, zero_mul]

private lemma knnGauss_integral_eps0_sq {N : ℕ} [NeZero N] {k : ℕ} (hk1 : 1 ≤ k) :
    ∫ ω, (ω.2 0 * ω.2 0) * knnWeight k 0 ω.1 ∂(knnGaussP N) = 1 := by
  rw [show (fun ω : KnnGaussSpace N ↦ (ω.2 0 * ω.2 0) * knnWeight k 0 ω.1) =
      fun ω ↦ (ω.2 0) ^ 2 by ext ω; rw [knnWeight_zero hk1 ω.1, mul_one, sq]]
  have hvar : Var[id; gaussianReal 0 1] = 1 := by simp
  rw [variance_eq_integral measurable_id.aemeasurable] at hvar
  have hvar' : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [integral_id_gaussianReal] using hvar
  have hmp := knnGauss_eps_mp N 0
  have hmap := integral_map (μ := knnGaussP N) hmp.measurable.aemeasurable
    (f := fun x : ℝ ↦ x ^ 2) (measurable_id.pow_const 2).aestronglyMeasurable
  rw [hmp.map_eq] at hmap; exact hmap.symm.trans hvar'

private lemma knnGauss_memLp_mul_weight {N : ℕ} [NeZero N] {p : ℝ≥0∞} (k : ℕ) (j : Fin N)
    {f : KnnGaussSpace N → ℝ} (hf : MemLp f p (knnGaussP N)) (hfm : Measurable f) :
    MemLp (fun ω ↦ knnWeight k j ω.1 * f ω) p (knnGaussP N) :=
  hf.mono (((measurable_knnWeight k j).comp measurable_fst).mul hfm).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (abs_knnWeight_le_one k j ω.1) (abs_nonneg _)).trans_eq
        (one_mul _))

private lemma knnGauss_integrable_Zpart {N : ℕ} [NeZero N] (k : ℕ) (j : Fin N) :
    Integrable (fun ω : KnnGaussSpace N ↦ ω.2 0 * (knnWeight k j ω.1 * ω.1 j 0)) (knnGaussP N) :=
  (knnGauss_eps_memLp N 0).integrable_mul <|
    knnGauss_memLp_mul_weight k j (knnGauss_Zcoord_memLp N j) (knnGauss_Zcoord_measurable N j)

private lemma knnGauss_integrable_epsPart {N : ℕ} [NeZero N] (k : ℕ) (j : Fin N) :
    Integrable (fun ω : KnnGaussSpace N ↦ (ω.2 0 * ω.2 j) * knnWeight k j ω.1) (knnGaussP N) :=
  ((knnGauss_eps_memLp N 0).integrable_mul (knnGauss_eps_memLp N j)).mono
    ((((measurable_pi_apply 0).comp measurable_snd).mul
      ((measurable_pi_apply j).comp measurable_snd)).mul
      ((measurable_knnWeight k j).comp measurable_fst)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (abs_knnWeight_le_one k j ω.1) (abs_nonneg _)).trans_eq
        (mul_one _))

private lemma knnGauss_X0_memLp {N : ℕ} [NeZero N] (k : ℕ) :
    MemLp (fun ω : KnnGaussSpace N ↦
      (k : ℝ)⁻¹ * ∑ j : Fin N, knnWeight k j ω.1 * (ω.1 j 0 + ω.2 j)) 2 (knnGaussP N) := by
  have hterm : ∀ j : Fin N,
      MemLp (fun ω : KnnGaussSpace N ↦ knnWeight k j ω.1 * (ω.1 j 0 + ω.2 j)) 2 (knnGaussP N) :=
    fun j ↦ knnGauss_memLp_mul_weight k j
      ((knnGauss_Zcoord_memLp N j).add (knnGauss_eps_memLp N j))
      ((knnGauss_Zcoord_measurable N j).add ((measurable_pi_apply j).comp measurable_snd))
  have hsum : ∀ s : Finset (Fin N),
      MemLp (fun ω : KnnGaussSpace N ↦ ∑ j ∈ s, knnWeight k j ω.1 * (ω.1 j 0 + ω.2 j))
        2 (knnGaussP N) := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      have h_eq : (fun ω : KnnGaussSpace N ↦
            ∑ j ∈ insert a s, knnWeight k j ω.1 * (ω.1 j 0 + ω.2 j)) =
          (fun ω ↦ knnWeight k a ω.1 * (ω.1 a 0 + ω.2 a)) +
            fun ω ↦ ∑ j ∈ s, knnWeight k j ω.1 * (ω.1 j 0 + ω.2 j) := by
        ext ω; exact Finset.sum_insert ha
      rw [h_eq]; exact (hterm a).add ih
  exact (hsum Finset.univ).const_mul (k : ℝ)⁻¹

private lemma knnGauss_integral_mul_eq_inv {N k : ℕ} [NeZero N] (hk1 : 1 ≤ k) :
    ∫ ω, ω.2 0 * ((k : ℝ)⁻¹ * ∑ j : Fin N, knnWeight k j ω.1 * (ω.1 j 0 + ω.2 j))
      ∂(knnGaussP N) = (k : ℝ)⁻¹ := by
  let g : Fin N → KnnGaussSpace N → ℝ :=
    fun j ω ↦ ω.2 0 * (knnWeight k j ω.1 * ω.1 j 0) + (ω.2 0 * ω.2 j) * knnWeight k j ω.1
  have hg_int : ∀ j : Fin N, Integrable (g j) (knnGaussP N) := fun j ↦
    (knnGauss_integrable_Zpart k j).add (knnGauss_integrable_epsPart k j)
  have h_rw : (fun ω : KnnGaussSpace N ↦
        ω.2 0 * ((k : ℝ)⁻¹ * ∑ j : Fin N, knnWeight k j ω.1 * (ω.1 j 0 + ω.2 j))) =
      fun ω ↦ (k : ℝ)⁻¹ * ∑ j : Fin N, g j ω := by
    ext ω; rw [← mul_assoc, mul_comm (ω.2 0) (k : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by dsimp only [g]; ring)
  rw [h_rw, integral_const_mul]
  have h_sum_int : ∀ s : Finset (Fin N), Integrable (fun ω ↦ ∑ j ∈ s, g j ω) (knnGaussP N) ∧
      ∫ ω, ∑ j ∈ s, g j ω ∂(knnGaussP N) = ∑ j ∈ s, ∫ ω, g j ω ∂(knnGaussP N) := by
    intro s; classical
    induction s using Finset.induction with
    | empty => exact ⟨by simp, by simp⟩
    | @insert a s ha ih =>
      refine ⟨?_, by simp_rw [Finset.sum_insert ha]; rw [integral_add (hg_int a) ih.1, ih.2]⟩
      have h_eq : (fun ω ↦ ∑ j ∈ insert a s, g j ω) = g a + fun ω ↦ ∑ j ∈ s, g j ω := by
        ext ω; exact Finset.sum_insert ha
      rw [h_eq]; exact (hg_int a).add ih.1
  rw [(h_sum_int Finset.univ).2]
  have h_each : ∀ j : Fin N, ∫ ω, g j ω ∂(knnGaussP N) = if j = 0 then 1 else 0 := fun j ↦ by
    rw [integral_add (knnGauss_integrable_Zpart k j) (knnGauss_integrable_epsPart k j),
      knnGauss_integral_Zpart k j, zero_add]
    by_cases hj : j = 0
    · subst hj; simp [knnGauss_integral_eps0_sq hk1]
    · simp [hj, knnGauss_integral_epsPart_ne k hj]
  simp_rw [h_each]; simp

private lemma knnGauss_X0_eq {N : ℕ} [NeZero N] (k : ℕ) (ω : KnnGaussSpace N) :
    knnPredict k (fun j ↦ (ω.1 j, ω.1 j 0 + ω.2 j)) (ω.1 0) =
      (k : ℝ)⁻¹ * ∑ j : Fin N, knnWeight k j ω.1 * (ω.1 j 0 + ω.2 j) := by
  dsimp only [knnPredict, knnWeight]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring

private lemma knnGauss_X0_measurable {N : ℕ} [NeZero N] (k : ℕ) :
    Measurable fun ω : KnnGaussSpace N ↦
      knnPredict k (fun j ↦ (ω.1 j, ω.1 j 0 + ω.2 j)) (ω.1 0) :=
  (funext (knnGauss_X0_eq (N := N) k)) ▸
    ((measurable_const : Measurable fun _ : KnnGaussSpace N ↦ (k : ℝ)⁻¹).mul <|
      Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_knnWeight k j).comp measurable_fst).mul
          ((knnGauss_Zcoord_measurable N j).add ((measurable_pi_apply j).comp measurable_snd)))

private lemma knnGauss_textAlt_aux {N k : ℕ} [NeZero N] (hk1 : 1 ≤ k) :
    TextAlt
      (fun ω : KnnGaussSpace N ↦ knnPredict k (fun j ↦ (ω.1 j, ω.1 j 0 + ω.2 j)) (ω.1 0))
      (fun ω : KnnGaussSpace N ↦ ω.1 0 0 + ω.2 0)
      (fun ω : KnnGaussSpace N ↦ ω.1 0) (knnGaussP N) := by
  intro h_null
  have := isProbabilityMeasure_knnGaussZ N; have := isProbabilityMeasure_knnGaussEps N
  have := isProbabilityMeasure_knnGaussP N
  have hX₀_eq : (fun ω : KnnGaussSpace N ↦
        knnPredict k (fun j ↦ (ω.1 j, ω.1 j 0 + ω.2 j)) (ω.1 0)) =
      fun ω ↦ (k : ℝ)⁻¹ * ∑ j : Fin N, knnWeight k j ω.1 * (ω.1 j 0 + ω.2 j) :=
    funext (knnGauss_X0_eq k)
  have hY₀_meas : Measurable fun ω : KnnGaussSpace N ↦ ω.1 0 0 + ω.2 0 :=
    (knnGauss_Zcoord_measurable N 0).add ((measurable_pi_apply 0).comp measurable_snd)
  have hZ₀_meas : Measurable fun ω : KnnGaussSpace N ↦ ω.1 0 :=
    (measurable_pi_apply 0).comp measurable_fst
  have h_zero : ∫ ω : KnnGaussSpace N,
      ω.2 0 * knnPredict k (fun j ↦ (ω.1 j, ω.1 j 0 + ω.2 j)) (ω.1 0) ∂(knnGaussP N) = 0 :=
    integral_mul_eq_zero_of_textNull_sub_zero_mean (knnGauss_X0_measurable k) hY₀_meas hZ₀_meas
      (fun ω ↦ (add_sub_cancel_left (ω.1 0 0) (ω.2 0)).symm)
      ((indepFun_fst_snd_prod (μ := knnGaussZ N) (ν := knnGaussEps N)).symm.comp
        (measurable_pi_apply 0) (measurable_pi_apply 0))
      (knnGauss_eps_mean N 0) ((knnGauss_eps_memLp N 0).integrable one_le_two)
      ((knnGauss_eps_memLp N 0).integrable_mul (hX₀_eq ▸ knnGauss_X0_memLp k)) h_null
  have h_compute : ∫ ω : KnnGaussSpace N,
      ω.2 0 * knnPredict k (fun j ↦ (ω.1 j, ω.1 j 0 + ω.2 j)) (ω.1 0) ∂(knnGaussP N) =
      (k : ℝ)⁻¹ := by
    simp_rw [knnGauss_X0_eq k]; exact knnGauss_integral_mul_eq_inv hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
  exact inv_ne_zero hk_pos.ne' (h_compute.symm.trans h_zero)

/-- **Example 1 (`ex:knn`, L178-185), in-sample Gaussian alternative**: on the exact canonical
Gaussian data-generating process $Z_i \stackrel{\mathrm{iid}}{\sim} \mathcal{N}(0_{10}, I_{10})$,
$\varepsilon_i \stackrel{\mathrm{iid}}{\sim} \mathcal{N}(0, 1)$ independent of $Z^N$, with
$Y_i = Z_{i, 1} + \varepsilon_i$, the in-sample `k`-nearest-neighbor prediction
$X_0 = \mathrm{knn}_k(D_{\mathrm{tr}}, Z_0)$ satisfies $H_1 : Y_0 \not\perp X_0 \mid Z_0$
(`TextAlt`) for every $N \ge 1$ and $k \ge 1$ (covering $k = 2, 5, 10$ of Figure 1). -/
theorem knn_inSample_textAlt_gaussian
    {N k : ℕ} [NeZero N] (hk1 : 1 ≤ k) :
    let P_Z : Measure (Fin N → EuclideanSpace ℝ (Fin 10)) :=
      Measure.pi fun _ ↦ stdGaussian (EuclideanSpace ℝ (Fin 10))
    let P_ε : Measure (Fin N → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let P : Measure ((Fin N → EuclideanSpace ℝ (Fin 10)) × (Fin N → ℝ)) := P_Z.prod P_ε
    let D_tr : (Fin N → EuclideanSpace ℝ (Fin 10)) × (Fin N → ℝ) →
        Fin N → EuclideanSpace ℝ (Fin 10) × ℝ :=
      fun ω j ↦ (ω.1 j, ω.1 j 0 + ω.2 j)
    let Z₀ := fun ω : (Fin N → EuclideanSpace ℝ (Fin 10)) × (Fin N → ℝ) ↦ ω.1 0
    let Y₀ := fun ω : (Fin N → EuclideanSpace ℝ (Fin 10)) × (Fin N → ℝ) ↦ ω.1 0 0 + ω.2 0
    let X₀ := fun ω : (Fin N → EuclideanSpace ℝ (Fin 10)) × (Fin N → ℝ) ↦
      knnPredict k (D_tr ω) (Z₀ ω)
    TextAlt X₀ Y₀ Z₀ P :=
  knnGauss_textAlt_aux hk1

end Section2LLMAndKNN

/-! ### Section 3.1: Sufficient Conditions, Lemma 2, Theorems 3 and 5, Remark 6, Corollary 7,
    Theorem 9, and Corollary 10 -/

section Section31SufficientConditions

/-- **Section 3.1 (L279)**: Assumption 1 (`GammaNoCondDep`) holds whenever `γ_hat` is independent
of `(S, β_hat)`. -/
theorem gammaNoCondDep_of_indep {n : ℕ} {Ω 𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 : Type*} [mΩ : MeasurableSpace Ω]
    [m𝒳 : MeasurableSpace 𝒳] [m𝒴 : MeasurableSpace 𝒴] [m𝒵 : MeasurableSpace 𝒵]
    [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞] [m𝔛 : MeasurableSpace 𝔛]
    {P : Measure Ω} [IsProbabilityMeasure P] {ωX : 𝒳 × ℬ → 𝔛} (hωX : Measurable ωX)
    {S : Ω → Fin n → 𝒳 × 𝒴 × 𝒵} {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    (hS : Measurable S) (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    (h_indep : IndepFun γ_hat (fun ω ↦ (S ω, β_hat ω)) P) :
    GammaNoCondDep ωX S β_hat γ_hat P := by
  left
  have hSβ : Measurable fun ω ↦ (S ω, β_hat ω) := hS.prodMk hβ
  let fC : (Fin n → 𝒳 × 𝒴 × 𝒵) × ℬ → (Fin n → 𝔛) × (Fin n → 𝒵) × ℬ :=
    fun p ↦ (fun i ↦ ωX ((p.1 i).1, p.2), fun i ↦ (p.1 i).2.2, p.2)
  have hfC : Measurable fC :=
    (measurable_pi_iff.mpr fun i ↦ hωX.comp
      ((measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
        measurable_snd)).prodMk
    ((measurable_pi_iff.mpr fun i ↦ (measurable_snd.comp measurable_snd).comp
      ((measurable_pi_apply i).comp measurable_fst)).prodMk measurable_snd)
  have h_wu := condIndep_weak_union_right (mΩ := mΩ) hγ hSβ hfC bot_le
    (subsigmaCondIndep_of_indepFun hγ hSβ h_indep)
  rw [bot_sup_eq] at h_wu
  have h_dec := condIndep_decomposition_right (measurable_pi_iff.mpr fun i ↦
    (measurable_fst.comp measurable_snd).comp ((measurable_pi_apply i).comp measurable_fst)) h_wu
  have hC_eq : (inferInstance : MeasurableSpace ((Fin n → 𝔛) × (Fin n → 𝒵) × ℬ)).comap
      (fC ∘ fun ω ↦ (S ω, β_hat ω)) =
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
        (fun ω i ↦ ωX ((S ω i).1, β_hat ω)) ⊔
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω i ↦ (S ω i).2.2) ⊔
      mℬ.comap β_hat := by
    change (inferInstance : MeasurableSpace _).comap
      (fun ω ↦ (fun i ↦ ωX ((S ω i).1, β_hat ω), (fun i ↦ (S ω i).2.2, β_hat ω))) = _
    rw [comap_prodMk_inst, comap_prodMk_inst, sup_assoc]
  exact hC_eq ▸ h_dec

/-- **Section 3.1 (L280)**: branch (a) of Assumption 1 (`GammaNoCondDep`) holds by construction
whenever `γ_hat` is measurable with respect to `(X^{ω_X,n}, Z^n, β_hat)`. -/
theorem gammaNoCondDep_of_measurable_XZ {n : ℕ} {Ω 𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 : Type*} [mΩ : MeasurableSpace Ω]
    [m𝒴 : MeasurableSpace 𝒴] [m𝒵 : MeasurableSpace 𝒵] [mℬ : MeasurableSpace ℬ]
    [m𝒞 : MeasurableSpace 𝒞] [m𝔛 : MeasurableSpace 𝔛] {P : Measure Ω} [IsFiniteMeasure P]
    {ωX : 𝒳 × ℬ → 𝔛} {S : Ω → Fin n → 𝒳 × 𝒴 × 𝒵} {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    (hXω : Measurable fun ω i ↦ ωX ((S ω i).1, β_hat ω))
    (hY : Measurable fun ω i ↦ (S ω i).2.1) (hZ : Measurable fun ω i ↦ (S ω i).2.2)
    (hβ : Measurable β_hat)
    (hγ_le : m𝒞.comap γ_hat ≤ (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
        (fun ω i ↦ ωX ((S ω i).1, β_hat ω)) ⊔
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω i ↦ (S ω i).2.2) ⊔
      mℬ.comap β_hat) :
    GammaNoCondDep ωX S β_hat γ_hat P :=
  Or.inl (subsigmaCondIndep_of_le_left
    (sup_le (sup_le hXω.comap_le hZ.comap_le) hβ.comap_le) hγ_le hY.comap_le)

/-- **Section 3.1 (L460)**: Assumption 8 (`GammaConverse`, both branches (a) and (b)) holds
whenever `γ_hat` is independent of `(S, β_hat)`. -/
theorem gammaConverse_of_indep {n : ℕ} {Ω 𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 : Type*} [mΩ : MeasurableSpace Ω]
    [m𝒳 : MeasurableSpace 𝒳] [m𝒴 : MeasurableSpace 𝒴] [m𝒵 : MeasurableSpace 𝒵]
    [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞] [m𝔛 : MeasurableSpace 𝔛]
    {P : Measure Ω} [IsProbabilityMeasure P] {ωX : 𝒳 × ℬ → 𝔛} (hωX : Measurable ωX)
    {S : Ω → Fin n → 𝒳 × 𝒴 × 𝒵} {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    (hS : Measurable S) (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    (h_indep : IndepFun γ_hat (fun ω ↦ (S ω, β_hat ω)) P) :
    GammaConverseA S β_hat γ_hat P ∧ GammaConverseB ωX S β_hat γ_hat P := by
  have hSβ : Measurable fun ω ↦ (S ω, β_hat ω) := hS.prodMk hβ
  let fZβ : (Fin n → 𝒳 × 𝒴 × 𝒵) × ℬ → (Fin n → 𝒵) × ℬ := fun p ↦ (fun i ↦ (p.1 i).2.2, p.2)
  have hfZβ : Measurable fZβ :=
    (measurable_pi_iff.mpr fun i ↦ (measurable_snd.comp measurable_snd).comp
      ((measurable_pi_apply i).comp measurable_fst)).prodMk measurable_snd
  have h_wu := condIndep_weak_union_right (mΩ := mΩ) hγ hSβ hfZβ bot_le
    (subsigmaCondIndep_of_indepFun hγ hSβ h_indep)
  rw [bot_sup_eq] at h_wu
  have hZβ_eq : (inferInstance : MeasurableSpace ((Fin n → 𝒵) × ℬ)).comap
      (fZβ ∘ fun ω ↦ (S ω, β_hat ω)) =
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω i ↦ (S ω i).2.2) ⊔
        mℬ.comap β_hat := comap_prodMk_inst _ _
  rw [hZβ_eq] at h_wu
  have hfY : Measurable fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × ℬ ↦ fun i ↦ (p.1 i).2.1 :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_fst.comp measurable_snd).comp ((measurable_pi_apply i).comp measurable_fst)
  have hfXω : Measurable fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × ℬ ↦ fun i ↦ ωX ((p.1 i).1, p.2) :=
    measurable_pi_iff.mpr fun i ↦ hωX.comp
      ((measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk measurable_snd)
  exact ⟨condIndep_decomposition_right hfY h_wu, condIndep_decomposition_right hfXω h_wu⟩

/-- **Section 3.1 (L460)**: both branches of Assumption 8 (`GammaConverseA` and `GammaConverseB`)
hold whenever `γ_hat` is measurable with respect to `(Z^n, β_hat)`. -/
theorem gammaConverse_of_measurable_Z_beta {n : ℕ} {Ω 𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 : Type*}
    [mΩ : MeasurableSpace Ω] [m𝒴 : MeasurableSpace 𝒴] [m𝒵 : MeasurableSpace 𝒵]
    [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞] [m𝔛 : MeasurableSpace 𝔛]
    {P : Measure Ω} [IsFiniteMeasure P]
    {ωX : 𝒳 × ℬ → 𝔛} {S : Ω → Fin n → 𝒳 × 𝒴 × 𝒵} {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    (hXω : Measurable fun ω i ↦ ωX ((S ω i).1, β_hat ω))
    (hY : Measurable fun ω i ↦ (S ω i).2.1) (hZ : Measurable fun ω i ↦ (S ω i).2.2)
    (hβ : Measurable β_hat)
    (hγ_le : m𝒞.comap γ_hat ≤ (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap
      (fun ω i ↦ (S ω i).2.2) ⊔ mℬ.comap β_hat) :
    GammaConverseA S β_hat γ_hat P ∧ GammaConverseB ωX S β_hat γ_hat P :=
  ⟨subsigmaCondIndep_of_le_left (sup_le hZ.comap_le hβ.comap_le) hγ_le hY.comap_le,
   subsigmaCondIndep_of_le_left (sup_le hZ.comap_le hβ.comap_le) hγ_le hXω.comap_le⟩

end Section31SufficientConditions

section Lemma2AndTheorem3

/-- **Lemma 2 (`lem:disintegration`, L285-292)**: for standard Borel `𝔛, 𝒴, 𝔗` and arbitrary
measurable parameter spaces `ℬ, 𝒞`, if `κ` is a regular conditional distribution of the embedded
sample $S^\omega = \bar\omega(S, \hat\beta, \hat\gamma)$ given $(\hat\beta, \hat\gamma)$, then
$X^{\omega_X,n} \perp Y^n \mid (\hat\gamma, \hat\beta, Z^{\omega_Z,n})$ holds iff
`EmbeddedNull κ (fun ω ↦ (β_hat ω, γ_hat ω)) P`. -/
theorem disint_embeddedNull_iff {n : ℕ} {Ω 𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    [StandardBorelSpace 𝔛] [StandardBorelSpace 𝒴] [StandardBorelSpace 𝔗]
    {P : Measure Ω} [IsFiniteMeasure P]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗} (hωX : Measurable ωX) (hωZ : Measurable ωZ)
    {S : Ω → Fin n → 𝒳 × 𝒴 × 𝒵} {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    (hS : Measurable S) (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    {κ : Kernel (ℬ × 𝒞) (Fin n → 𝔛 × 𝒴 × 𝔗)} [IsMarkovKernel κ]
    (hκ : HasCondDistrib (fun ω ↦ embedSample ωX ωZ (S ω) (β_hat ω) (γ_hat ω))
      (fun ω ↦ (β_hat ω, γ_hat ω)) κ P) :
    SubsigmaCondIndep
        (m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
            fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω))
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
          fun ω i ↦ ωX ((S ω i).1, β_hat ω))
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun ω i ↦ (S ω i).2.1) P ↔
      EmbeddedNull κ (fun ω ↦ (β_hat ω, γ_hat ω)) P := by
  have hV : Measurable fun ω ↦ embedSample ωX ωZ (S ω) (β_hat ω) (γ_hat ω) :=
    (measurable_embedSample hωX hωZ).comp (hS.prodMk (hβ.prodMk hγ))
  have h_sup : (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
        (fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω)) ⊔
      (inferInstance : MeasurableSpace (ℬ × 𝒞)).comap (fun ω ↦ (β_hat ω, γ_hat ω)) =
      m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔ (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
        (fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω)) := by rw [comap_prodMk_inst β_hat γ_hat]; ac_rfl
  change _ ↔ ∀ᵐ θ ∂(P.map fun ω ↦ (β_hat ω, γ_hat ω)), κ θ ∈ SampleCondIndepNullSet n 𝔛 𝒴 𝔗
  simpa only [embedSample_apply, h_sup] using disintCondIndepNull_sample hV (hβ.prodMk hγ) hκ

/-- **Lemma 2 (`lem:disintegration`, L293, `X`-embedded case)**: if `κX` is a regular conditional
distribution of $S^{\omega_X}$ given $\hat\beta$, then $X^{\omega_X,n} \perp Y^n \mid (Z^n,
\hat\beta)$ holds iff `XEmbeddedNull κX β_hat P`. -/
theorem disint_xEmbeddedNull_iff {n : ℕ} {Ω 𝒳 𝒴 𝒵 ℬ 𝔛 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [mℬ : MeasurableSpace ℬ] [MeasurableSpace 𝔛]
    [StandardBorelSpace 𝔛] [StandardBorelSpace 𝒴] [StandardBorelSpace 𝒵]
    {P : Measure Ω} [IsFiniteMeasure P] {ωX : 𝒳 × ℬ → 𝔛} (hωX : Measurable ωX)
    {S : Ω → Fin n → 𝒳 × 𝒴 × 𝒵} {β_hat : Ω → ℬ} (hS : Measurable S) (hβ : Measurable β_hat)
    {κX : Kernel ℬ (Fin n → 𝔛 × 𝒴 × 𝒵)} [IsMarkovKernel κX]
    (hκX : HasCondDistrib (fun ω ↦ embedSampleX ωX (S ω) (β_hat ω)) β_hat κX P) :
    SubsigmaCondIndep
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω i ↦ (S ω i).2.2) ⊔
          mℬ.comap β_hat)
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
          fun ω i ↦ ωX ((S ω i).1, β_hat ω))
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun ω i ↦ (S ω i).2.1) P ↔
      XEmbeddedNull κX β_hat P := by
  have hVX : Measurable fun ω ↦ embedSampleX ωX (S ω) (β_hat ω) :=
    (measurable_embedSampleX hωX).comp (hS.prodMk hβ)
  change _ ↔ ∀ᵐ b ∂(P.map β_hat), κX b ∈ SampleCondIndepNullSet n 𝔛 𝒴 𝒵
  simpa only [embedSampleX_apply] using disintCondIndepNull_sample hVX hβ hκX

/-- **Theorem 3 (`thm:text0_implies_emb0_Z`, L308-348), σ-algebra core**: under Assumption 1
(`GammaNoCondDep`) and `SufficientEmbeddingZ` (all four combinations `(a)/(b) × (i)/(ii)`),
$X^{\omega_X,n} \perp Y^n \mid (Z^n, \hat\beta)$ implies
$X^{\omega_X,n} \perp Y^n \mid (\hat\gamma, \hat\beta, Z^{\omega_Z,n})$. -/
theorem condIndep_emb_of_condIndep_xEmb {n : ℕ} {Ω 𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [m𝒴 : MeasurableSpace 𝒴] [m𝒵 : MeasurableSpace 𝒵]
    [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞] [m𝔛 : MeasurableSpace 𝔛]
    [m𝔗 : MeasurableSpace 𝔗] {P : Measure Ω} [IsFiniteMeasure P]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗} (hωX : Measurable ωX) (hωZ : Measurable ωZ)
    {S : Ω → Fin n → 𝒳 × 𝒴 × 𝒵} {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    (hS : Measurable S) (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    (h_gamma : GammaNoCondDep ωX S β_hat γ_hat P)
    (h_suff : SufficientEmbeddingZ ωX ωZ S β_hat γ_hat P)
    (h_xEmb : SubsigmaCondIndep
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω i ↦ (S ω i).2.2) ⊔
        mℬ.comap β_hat)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
        fun ω i ↦ ωX ((S ω i).1, β_hat ω))
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun ω i ↦ (S ω i).2.1) P) :
    SubsigmaCondIndep
      (m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
          fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω))
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
        fun ω i ↦ ωX ((S ω i).1, β_hat ω))
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun ω i ↦ (S ω i).2.1) P := by
  have hmXω := (measurable_pi_iff.mpr fun i ↦
    hωX.comp ((measurable_fst.comp ((measurable_pi_apply i).comp hS)).prodMk hβ)).comap_le
  have hmY := (measurable_pi_iff.mpr fun i ↦
    (measurable_fst.comp measurable_snd).comp ((measurable_pi_apply i).comp hS)).comap_le
  have hmZ := (measurable_pi_iff.mpr fun i ↦
    (measurable_snd.comp measurable_snd).comp ((measurable_pi_apply i).comp hS)).comap_le
  have hmZω_le := comap_embedZ_le hωZ S γ_hat
  have hmZω := hmZω_le.trans (sup_le hmZ hγ.comap_le)
  let mXω := (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
    fun ω i ↦ ωX ((S ω i).1, β_hat ω)
  let mY := (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun ω i ↦ (S ω i).2.1
  let mZ := (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap fun ω i ↦ (S ω i).2.2
  let mZω := (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
    fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω)
  have h_mid : SubsigmaCondIndep (mZ ⊔ mℬ.comap β_hat ⊔ m𝒞.comap γ_hat) mXω mY P := by
    rcases h_gamma with ha | hb
    · have ha' : SubsigmaCondIndep (mXω ⊔ (mZ ⊔ mℬ.comap β_hat)) (m𝒞.comap γ_hat) mY P := by
        simpa only [mXω, mY, mZ, sup_assoc] using ha
      exact ((SubsigmaCondIndep.sup_left (mΩ := mΩ) (sup_le hmZ hβ.comap_le) hmXω hγ.comap_le hmY
        h_xEmb ha').symm.weak_union_sup (mΩ := mΩ)
          (sup_le hmZ hβ.comap_le) hmY hmXω hγ.comap_le).symm
    · have hb' : SubsigmaCondIndep (mY ⊔ (mZ ⊔ mℬ.comap β_hat)) (m𝒞.comap γ_hat) mXω P := by
        simpa only [mXω, mY, mZ, sup_assoc] using hb
      exact (SubsigmaCondIndep.sup_left (mΩ := mΩ) (sup_le hmZ hβ.comap_le) hmY hγ.comap_le hmXω
        h_xEmb.symm hb').symm.weak_union_sup (mΩ := mΩ)
          (sup_le hmZ hβ.comap_le) hmXω hmY hγ.comap_le
  let mC₀ := m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔ mZω
  have hmC₀ : mC₀ ≤ mΩ := sup_le (sup_le hγ.comap_le hβ.comap_le) hmZω
  have h_eq_C₀Z : mZ ⊔ mC₀ = mZ ⊔ mℬ.comap β_hat ⊔ m𝒞.comap γ_hat := le_antisymm
    (sup_le (le_sup_of_le_left le_sup_left) (sup_le (sup_le le_sup_right
      (le_sup_of_le_left le_sup_right))
      (hmZω_le.trans (sup_le (le_sup_of_le_left le_sup_left) le_sup_right))))
    (sup_le (sup_le le_sup_left (le_sup_of_le_right (le_sup_of_le_left le_sup_right)))
      (le_sup_of_le_right (le_sup_of_le_left le_sup_left)))
  have h_mid2 : SubsigmaCondIndep (mZ ⊔ mC₀) mXω mY P := h_eq_C₀Z ▸ h_mid
  rcases h_suff with hi | hii
  · exact ((SubsigmaCondIndep.sup_left (mΩ := mΩ) hmC₀ hmZ hmY hmXω hi.symm h_mid2.symm).mono_left
      le_sup_right).symm
  · exact (SubsigmaCondIndep.sup_left (mΩ := mΩ) hmC₀ hmZ hmXω hmY hii.symm h_mid2).mono_left
      le_sup_right

/-- **Theorem 3 (`thm:text0_implies_emb0_Z`, L308-348), kernel form**: under Assumption 1
(`GammaNoCondDep`) and `SufficientEmbeddingZ`, $H_0^{\omega_X} \implies H_0^\omega$. -/
theorem xEmbeddedNull_imp_embeddedNull {n : ℕ} {Ω 𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝒞] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    [StandardBorelSpace 𝔛] [StandardBorelSpace 𝒴] [StandardBorelSpace 𝒵] [StandardBorelSpace 𝔗]
    {P : Measure Ω} [IsFiniteMeasure P]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗} (hωX : Measurable ωX) (hωZ : Measurable ωZ)
    {S : Ω → Fin n → 𝒳 × 𝒴 × 𝒵} {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    (hS : Measurable S) (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    {κX : Kernel ℬ (Fin n → 𝔛 × 𝒴 × 𝒵)} [IsMarkovKernel κX]
    {κ : Kernel (ℬ × 𝒞) (Fin n → 𝔛 × 𝒴 × 𝔗)} [IsMarkovKernel κ]
    (hκX : HasCondDistrib (fun ω ↦ embedSampleX ωX (S ω) (β_hat ω)) β_hat κX P)
    (hκ : HasCondDistrib (fun ω ↦ embedSample ωX ωZ (S ω) (β_hat ω) (γ_hat ω))
      (fun ω ↦ (β_hat ω, γ_hat ω)) κ P)
    (h_gamma : GammaNoCondDep ωX S β_hat γ_hat P)
    (h_suff : SufficientEmbeddingZ ωX ωZ S β_hat γ_hat P) (hH0X : XEmbeddedNull κX β_hat P) :
    EmbeddedNull κ (fun ω ↦ (β_hat ω, γ_hat ω)) P :=
  (disint_embeddedNull_iff hωX hωZ hS hβ hγ hκ).mp <|
    condIndep_emb_of_condIndep_xEmb hωX hωZ hS hβ hγ h_gamma h_suff <|
      (disint_xEmbeddedNull_iff hωX hS hβ hκX).mpr hH0X

end Lemma2AndTheorem3

section Theorem5Remark6Corollary7

private lemma nonempty_embeddedSample_of_prob {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝒞] (ωX : 𝒳 × ℬ → 𝔛) (ωZ : 𝒵 × 𝒞 → 𝔗)
    {PS : Measure (Fin n → 𝒳 × 𝒴 × 𝒵)} [IsProbabilityMeasure PS]
    {estKernel : Kernel (Fin n → 𝒳 × 𝒴 × 𝒵) (ℬ × 𝒞)} [IsMarkovKernel estKernel] :
    Nonempty (Fin n → 𝔛 × 𝒴 × 𝔗) := by
  have hS : Nonempty (Fin n → 𝒳 × 𝒴 × 𝒵) := by
    by_contra h_empty; have := not_nonempty_iff.mp h_empty
    exact one_ne_zero (measure_univ.symm.trans
      (by simp [Set.eq_empty_of_isEmpty (Set.univ : Set _)] : PS Set.univ = 0))
  rcases hS with ⟨s₀⟩
  have hθ : Nonempty (ℬ × 𝒞) := by
    by_contra h_empty; have := not_nonempty_iff.mp h_empty
    exact one_ne_zero (measure_univ.symm.trans
      (by simp [Set.eq_empty_of_isEmpty (Set.univ : Set _)] : (estKernel s₀) Set.univ = 0))
  rcases hθ with ⟨⟨b₀, c₀⟩⟩; exact ⟨embedSample ωX ωZ s₀ b₀ c₀⟩

/-- **Steps 1 & 2 of Theorem 5 (`thm:ecit-valid`, L374-393)**: for every
`PS ∈ SufficientNullClass n ωX ωZ estKernel`, `PS` is a probability measure and `PS ⊗ₘ estKernel`
satisfies $X^{\omega_X,n} \perp Y^n \mid (\hat\gamma, \hat\beta, Z^{\omega_Z,n})$. -/
theorem condIndep_emb_of_mem_sufficientNullClass {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [m𝒳 : MeasurableSpace 𝒳] [m𝒴 : MeasurableSpace 𝒴] [m𝒵 : MeasurableSpace 𝒵]
    [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞]
    [m𝔛 : MeasurableSpace 𝔛] [m𝔗 : MeasurableSpace 𝔗]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗} (hωX : Measurable ωX) (hωZ : Measurable ωZ)
    {estKernel : Kernel (Fin n → 𝒳 × 𝒴 × 𝒵) (ℬ × 𝒞)} [IsMarkovKernel estKernel]
    {PS : Measure (Fin n → 𝒳 × 𝒴 × 𝒵)} (hPS : PS ∈ SufficientNullClass n ωX ωZ estKernel) :
    IsProbabilityMeasure PS ∧ SubsigmaCondIndep
      (m𝒞.comap (fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞) ↦ p.2.2) ⊔ mℬ.comap (fun p ↦ p.2.1) ⊔
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
          fun p i ↦ ωZ ((p.1 i).2.2, p.2.2))
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap fun p i ↦ ωX ((p.1 i).1, p.2.1))
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun p i ↦ (p.1 i).2.1)
      (PS ⊗ₘ estKernel) := by
  rcases hPS with ⟨⟨P0, hP0, rfl⟩, hβ_ci, h_gamma, h_suff⟩
  have : IsProbabilityMeasure P0 := (mem_condIndepNullSet_iff.mp hP0).1
  refine ⟨inferInstance, ?_⟩
  let PS := Measure.pi fun _ : Fin n ↦ P0; let Pjoint := PS ⊗ₘ estKernel
  have h_samp_PS := (mem_sampleCondIndepNullSet_iff.mp
    (pi_mem_sampleCondIndepNullSet_of_mem_condIndepNullSet (n := n) hP0)).2
  have h_samp_joint : SubsigmaCondIndep
      (comapM fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞) ↦ fun i ↦ (p.1 i).2.2)
      (comapM fun p i ↦ (p.1 i).1) (comapM fun p i ↦ (p.1 i).2.1) Pjoint := by
    refine (subsigmaCondIndep_comap_iff_map (P := Pjoint) measurable_fst
      (pA := fun s i ↦ (s i).1) (pB := fun s i ↦ (s i).2.1) (pC := fun s i ↦ (s i).2.2)
      (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
      (measurable_pi_iff.mpr fun i ↦
        (measurable_fst.comp measurable_snd).comp (measurable_pi_apply i))
      (measurable_pi_iff.mpr fun i ↦
        (measurable_snd.comp measurable_snd).comp (measurable_pi_apply i))).mpr ?_
    change SubsigmaCondIndep _ _ _ Pjoint.fst; rwa [Measure.fst_compProd]
  have hmX : comapM (fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞) ↦ fun i ↦ (p.1 i).1) ≤
      Prod.instMeasurableSpace :=
    (measurable_pi_iff.mpr fun i ↦
      measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).comap_le
  have hmY : comapM (fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞) ↦ fun i ↦ (p.1 i).2.1) ≤
      Prod.instMeasurableSpace :=
    (measurable_pi_iff.mpr fun i ↦
      (measurable_fst.comp measurable_snd).comp
        ((measurable_pi_apply i).comp measurable_fst)).comap_le
  have hmZ : comapM (fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞) ↦ fun i ↦ (p.1 i).2.2) ≤
      Prod.instMeasurableSpace :=
    (measurable_pi_iff.mpr fun i ↦
      (measurable_snd.comp measurable_snd).comp
        ((measurable_pi_apply i).comp measurable_fst)).comap_le
  have hmβ : mℬ.comap (fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞) ↦ p.2.1) ≤
      Prod.instMeasurableSpace := (measurable_fst.comp measurable_snd).comap_le
  have h_red := (subsigmaCondIndep_redundancy_iff (sup_le hmZ hmβ) hmY hmX).mp
    ((SubsigmaCondIndep.sup_left hmZ hmX hmβ hmY h_samp_joint hβ_ci).symm.weak_union_sup
      hmZ hmY hmX hmβ)
  let fXω : (Fin n → 𝒳) × ℬ → Fin n → 𝔛 := fun q i ↦ ωX (q.1 i, q.2)
  have hfXω : Measurable fXω := measurable_pi_iff.mpr fun i ↦
    hωX.comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
  have hXω_le : comapM (fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞) ↦ fun i ↦ ωX ((p.1 i).1, p.2.1)) ≤
      comapM (fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞) ↦ fun i ↦ (p.1 i).1) ⊔
      (comapM (fun p ↦ fun i ↦ (p.1 i).2.2) ⊔ mℬ.comap (fun p ↦ p.2.1)) :=
    ((comap_comp_le hfXω (fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞) ↦
      (fun i ↦ (p.1 i).1, p.2.1))).trans_eq (comap_prodMk_inst _ _)).trans
      (sup_le le_sup_left (le_sup_of_le_right le_sup_right))
  exact condIndep_emb_of_condIndep_xEmb hωX hωZ measurable_fst
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
    h_gamma h_suff (h_red.mono_right hXω_le).symm

/-- **Theorem 5 (`thm:ecit-valid`, L366-419)**: if the embedded CIT $\psi$ is valid for
$\mathcal{P}_0^\omega$ (`EmbeddedNullClass`) at level $\alpha$, then the eCIT
$\varphi_\omega = \psi \circ \bar\omega$ is valid for $\mathcal{P}_0^{\mathrm{suff}}$
(`SufficientNullClass`) at level $\alpha$. -/
theorem isValidECIT_of_isValidCIT {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝒞] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    [StandardBorelSpace 𝔛] [StandardBorelSpace 𝒴] [StandardBorelSpace 𝔗]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗} (hωX : Measurable ωX) (hωZ : Measurable ωZ)
    {ψ : (Fin n → 𝔛 × 𝒴 × 𝔗) × ℝ → Bool} (hψ : Measurable ψ)
    {estKernel : Kernel (Fin n → 𝒳 × 𝒴 × 𝒵) (ℬ × 𝒞)} [IsMarkovKernel estKernel]
    {α : ℝ} (h_valid : IsValidCIT ψ (EmbeddedNullClass n 𝔛 𝒴 𝔗) α) :
    IsValidECIT ωX ωZ ψ estKernel (SufficientNullClass n ωX ωZ estKernel) α := by
  intro PS hPS
  obtain ⟨hPS_prob, h_ci⟩ := condIndep_emb_of_mem_sufficientNullClass hωX hωZ hPS
  have : IsProbabilityMeasure PS := hPS_prob
  have : Nonempty (Fin n → 𝔛 × 𝒴 × 𝔗) :=
    nonempty_embeddedSample_of_prob ωX ωZ (PS := PS) (estKernel := estKernel)
  let Sω : (Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞) → Fin n → 𝔛 × 𝒴 × 𝔗 :=
    fun p ↦ embedSample ωX ωZ p.1 p.2.1 p.2.2
  have hSω : Measurable Sω := (measurable_embedSample hωX hωZ).comp
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_snd)))
  have hκ := hasCondDistrib_condDistrib (P := PS ⊗ₘ estKernel) hSω measurable_snd
  exact ecitRejectProb_le_of_ae_mem hωX hωZ hψ hκ h_valid <|
    (disint_embeddedNull_iff hωX hωZ measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd) hκ).mp h_ci

private lemma boolDiag_mem_sufficientNullClass (n : ℕ)
    (ωX : Bool × Bool → Bool) (νB : Measure Bool) [IsProbabilityMeasure νB] :
    let ωZ : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
    let estKernel : Kernel (Fin n → Bool × Bool × Bool) (Bool × Bool) :=
      Kernel.const _ (νB.prod fairBoolMeasure)
    let PS : Measure (Fin n → Bool × Bool × Bool) :=
      Measure.pi fun _ ↦ fairBoolMeasure.map fun z ↦ (z, z, z)
    PS ∈ SufficientNullClass n ωX ωZ estKernel := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  intro ωZ estKernel PS
  let P0 : Measure (Bool × Bool × Bool) := fairBoolMeasure.map fun z ↦ (z, z, z)
  have hP0_prob : IsProbabilityMeasure P0 :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hP0_null : P0 ∈ CondIndepNullSet Bool Bool Bool := mem_condIndepNullSet_iff.mpr ⟨hP0_prob,
    (subsigmaCondIndep_comap_iff_map (P := fairBoolMeasure) (V := fun z : Bool ↦ (z, z, z))
      (measurable_of_countable _) (pA := Prod.fst) (pB := fun v ↦ v.2.1) (pC := fun v ↦ v.2.2)
      measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd)).mp
      (subsigmaCondIndep_of_le_left le_top le_rfl le_top)⟩
  have h_joint : PS ⊗ₘ estKernel = PS.prod (νB.prod fairBoolMeasure) := Measure.compProd_const
  have h_ind_θS : IndepFun (Prod.snd : (Fin n → Bool × Bool × Bool) × (Bool × Bool) → Bool × Bool)
      Prod.fst (PS ⊗ₘ estKernel) := h_joint ▸ indepFun_fst_snd_prod.symm
  refine ⟨⟨P0, hP0_null, rfl⟩, ?_, ?_, ?_⟩
  · have h_bot := subsigmaCondIndep_of_indepFun (measurable_fst.comp measurable_snd)
      measurable_fst (h_ind_θS.comp measurable_fst measurable_id)
    let fXZ : (Fin n → Bool × Bool × Bool) → (Fin n → Bool) × (Fin n → Bool) :=
      fun s ↦ (fun i ↦ (s i).1, fun i ↦ (s i).2.2)
    have h_wu := condIndep_weak_union_right (measurable_fst.comp measurable_snd) measurable_fst
      (measurable_of_countable fXZ) bot_le h_bot
    rw [bot_sup_eq] at h_wu
    have h_eq : Prod.instMeasurableSpace.comap (fXZ ∘ Prod.fst) =
        comapM (fun p : (Fin n → Bool × Bool × Bool) × (Bool × Bool) ↦ fun i ↦ (p.1 i).1) ⊔
        comapM (fun p ↦ fun i ↦ (p.1 i).2.2) := comap_prodMk_inst _ _
    exact h_eq ▸ condIndep_decomposition_right
      (measurable_of_countable fun s : Fin n → Bool × Bool × Bool ↦ fun i ↦ (s i).2.1) h_wu
  · have hγ_ind : IndepFun (fun p : (Fin n → Bool × Bool × Bool) × (Bool × Bool) ↦ p.2.2)
        (fun p ↦ (p.1, p.2.1)) (PS ⊗ₘ estKernel) := by
      rw [h_joint]
      have h_assoc := measurePreserving_prodAssoc PS νB fairBoolMeasure
      have h_ind0 : IndepFun (Prod.snd : ((Fin n → Bool × Bool × Bool) × Bool) × Bool → Bool)
          Prod.fst ((PS.prod νB).prod fairBoolMeasure) := indepFun_fst_snd_prod.symm
      rw [← h_assoc.map_eq, indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop),
        Measure.map_map (by fun_prop) h_assoc.measurable,
        Measure.map_map (by fun_prop) h_assoc.measurable,
        Measure.map_map (by fun_prop) h_assoc.measurable]
      exact (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
        measurable_fst.aemeasurable).mp h_ind0
    exact gammaNoCondDep_of_indep (measurable_of_countable ωX) measurable_fst
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd) hγ_ind
  · left
    let g : Bool × (Fin n → Bool) → Fin n → Bool := fun q i ↦ xor (q.2 i) q.1
    have h_eq : (fun p : (Fin n → Bool × Bool × Bool) × (Bool × Bool) ↦ fun i ↦ (p.1 i).2.2) =
        g ∘ fun p ↦ (p.2.2, fun i ↦ ωZ ((p.1 i).2.2, p.2.2)) := by ext p i; simp [g, ωZ]
    have hZ_le : comapM (fun p : (Fin n → Bool × Bool × Bool) × (Bool × Bool) ↦
          fun i ↦ (p.1 i).2.2) ≤ comapM (fun p ↦ p.2.2) ⊔ comapM (fun p ↦ p.2.1) ⊔
          comapM (fun p ↦ fun i ↦ ωZ ((p.1 i).2.2, p.2.2)) := by
      rw [h_eq]
      exact ((comap_comp_le (measurable_of_countable g) _).trans_eq (comap_prodMk_inst _ _)).trans
        (sup_le (le_sup_of_le_left le_sup_left) le_sup_right)
    exact subsigmaCondIndep_of_le_right
      (sup_le (sup_le (measurable_snd.comp measurable_snd).comap_le
        (measurable_fst.comp measurable_snd).comap_le)
        (measurable_of_countable (fun p : (Fin n → Bool × Bool × Bool) × (Bool × Bool) ↦
          fun i ↦ ωZ ((p.1 i).2.2, p.2.2))).comap_le)
      (measurable_of_countable (fun p : (Fin n → Bool × Bool × Bool) × (Bool × Bool) ↦
        fun i ↦ ωX ((p.1 i).1, p.2.1))).comap_le hZ_le

/-- Joint intended-domain non-vacuity witness for **Theorem 5 (`thm:ecit-valid`)**: for any
`n : ℕ` and `α ∈ Set.Ioo 0 1`, on nontrivial `Bool` spaces with non-constant embeddings
`ωX (x, b) = xor x b` and `ωZ (z, c) = xor z c`, a randomized level-`α` CIT `ψ` and a fixed Markov
estimation kernel `estKernel` satisfy all hypotheses of `isValidECIT_of_isValidCIT` on a genuine
non-degenerate `PS ∈ SufficientNullClass`, with exact rejection probability `α`. -/
theorem exists_nontrivial_valid_ecit (n : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (ωX ωZ : Bool × Bool → Bool) (ψ : (Fin n → Bool × Bool × Bool) × ℝ → Bool)
      (estKernel : Kernel (Fin n → Bool × Bool × Bool) (Bool × Bool))
      (_ : IsMarkovKernel estKernel) (PS : Measure (Fin n → Bool × Bool × Bool)),
      Measurable ωX ∧ Measurable ωZ ∧ Measurable ψ ∧
      (∃ x₁ x₂ b, ωX (x₁, b) ≠ ωX (x₂, b)) ∧ (∃ z₁ z₂ c, ωZ (z₁, c) ≠ ωZ (z₂, c)) ∧
      PS ∈ SufficientNullClass n ωX ωZ estKernel ∧
      IsValidCIT ψ (EmbeddedNullClass n Bool Bool Bool) α ∧
      IsValidECIT ωX ωZ ψ estKernel (SufficientNullClass n ωX ωZ estKernel) α ∧
      ecitRejectProb ωX ωZ ψ estKernel PS = α := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  let ωX : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
  let ωZ : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
  let ψ : (Fin n → Bool × Bool × Bool) × ℝ → Bool := fun p ↦ decide (p.2 ≤ α)
  let estKernel : Kernel (Fin n → Bool × Bool × Bool) (Bool × Bool) :=
    Kernel.const _ (fairBoolMeasure.prod fairBoolMeasure)
  let PS : Measure (Fin n → Bool × Bool × Bool) :=
    Measure.pi fun _ ↦ fairBoolMeasure.map fun z ↦ (z, z, z)
  have : IsProbabilityMeasure (fairBoolMeasure.map fun z : Bool ↦ (z, z, z)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hPS_suff := boolDiag_mem_sufficientNullClass n ωX fairBoolMeasure
  have hψ_meas : Measurable ψ := by
    have h_eq : ψ = fun p : (Fin n → Bool × Bool × Bool) × ℝ ↦
        if p.2 ≤ α then true else false := by ext p; by_cases h : p.2 ≤ α <;> simp [ψ, h]
    exact h_eq ▸ Measurable.ite (measurableSet_le measurable_snd measurable_const)
      measurable_const measurable_const
  have h_valid_cit : IsValidCIT ψ (EmbeddedNullClass n Bool Bool Bool) α := fun Q hQ ↦ by
    have : IsProbabilityMeasure Q := (mem_sampleCondIndepNullSet_iff.mp hQ).1
    change (Q.prod (TauCeti.Probability.uniformMeasure 0 1)).real {p | ψ p = true} ≤ α
    rw [show {p : (Fin n → Bool × Bool × Bool) × ℝ | ψ p = true} =
        Set.univ ×ˢ {u : ℝ | u ≤ α} by ext ⟨_, u⟩; simp [ψ],
      measureReal_def, Measure.prod_prod, measure_univ, one_mul,
      uniformMeasure_zero_one_Iic hα.2.le, ENNReal.toReal_ofReal hα.1.le]
  have h_valid_ecit := isValidECIT_of_isValidCIT (estKernel := estKernel)
    (measurable_of_countable ωX) (measurable_of_countable ωZ) hψ_meas h_valid_cit
  have h_rej_eq : ecitRejectProb ωX ωZ ψ estKernel PS = α := by
    change (((PS ⊗ₘ estKernel).prod (TauCeti.Probability.uniformMeasure 0 1)).map
        MeasurableEquiv.prodAssoc).real {p | ecitTest ωX ωZ ψ p = true} = α
    have h_set : {p : (Fin n → Bool × Bool × Bool) × (Bool × Bool) × ℝ |
        ecitTest ωX ωZ ψ p = true} =
        (Set.univ : Set _) ×ˢ ((Set.univ : Set _) ×ˢ {u : ℝ | u ≤ α}) := by
      ext ⟨s, ⟨b, c⟩, u⟩; simp [ecitTest_apply, ψ]
    have h_meas_s : MeasurableSet ((Set.univ : Set (Fin n → Bool × Bool × Bool)) ×ˢ
        ((Set.univ : Set (Bool × Bool)) ×ˢ {u : ℝ | u ≤ α})) :=
      MeasurableSet.univ.prod (MeasurableSet.univ.prod (measurableSet_Iic (a := α)))
    have h_pre : MeasurableEquiv.prodAssoc ⁻¹'
        ((Set.univ : Set (Fin n → Bool × Bool × Bool)) ×ˢ
          ((Set.univ : Set (Bool × Bool)) ×ˢ {u : ℝ | u ≤ α})) =
        (Set.univ : Set _) ×ˢ {u : ℝ | u ≤ α} := by
      ext ⟨⟨_, _⟩, u⟩; simp [MeasurableEquiv.prodAssoc]
    rw [h_set, measureReal_def, Measure.map_apply MeasurableEquiv.prodAssoc.measurable h_meas_s,
      h_pre, Measure.prod_prod, measure_univ, one_mul, uniformMeasure_zero_one_Iic hα.2.le,
      ENNReal.toReal_ofReal hα.1.le]
  exact ⟨ωX, ωZ, ψ, estKernel, inferInstance, PS, measurable_of_countable ωX,
    measurable_of_countable ωZ, hψ_meas, ⟨false, true, false, by decide⟩,
    ⟨false, true, false, by decide⟩, hPS_suff, h_valid_cit, h_valid_ecit, h_rej_eq⟩

/-- **Remark 6 (`rem:no-marginal`, L421-431)**: an explicit counterexample on `Bool` (`n = 1`)
showing that `PS ∈ SufficientNullClass` and `EmbeddedNull` hold almost surely while the
**marginal** law of the embedded sample $S^\omega$ fails conditional independence
($S^\omega \notin \mathcal{P}_0^\omega$), because marginalizing over $\hat\gamma$ mixes
conditionally independent distributions. -/
theorem exists_embeddedNull_not_marginal_condIndep :
    ∃ (ωX ωZ : Bool × Bool → Bool) (estKernel : Kernel (Fin 1 → Bool × Bool × Bool) (Bool × Bool))
      (_ : IsMarkovKernel estKernel) (PS : Measure (Fin 1 → Bool × Bool × Bool))
      (_ : IsProbabilityMeasure PS), Measurable ωX ∧ Measurable ωZ ∧
      PS ∈ SufficientNullClass 1 ωX ωZ estKernel ∧
      EmbeddedNull
        (condDistrib (fun p : (Fin 1 → Bool × Bool × Bool) × (Bool × Bool) ↦
          embedSample ωX ωZ p.1 p.2.1 p.2.2) Prod.snd (PS ⊗ₘ estKernel))
        Prod.snd (PS ⊗ₘ estKernel) ∧
      (PS ⊗ₘ estKernel).map (fun p ↦ embedSample ωX ωZ p.1 p.2.1 p.2.2) ∉
        EmbeddedNullClass 1 Bool Bool Bool := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  let ωX : Bool × Bool → Bool := Prod.fst; let ωZ : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
  let estKernel : Kernel (Fin 1 → Bool × Bool × Bool) (Bool × Bool) :=
    Kernel.const _ ((Measure.dirac false).prod fairBoolMeasure)
  let P0 : Measure (Bool × Bool × Bool) := fairBoolMeasure.map fun z ↦ (z, z, z)
  have : IsProbabilityMeasure P0 :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let PS : Measure (Fin 1 → Bool × Bool × Bool) := Measure.pi fun _ ↦ P0
  have hPS_suff := boolDiag_mem_sufficientNullClass 1 ωX (Measure.dirac false)
  have h_embNull : EmbeddedNull
      (condDistrib (fun p : (Fin 1 → Bool × Bool × Bool) × (Bool × Bool) ↦
        embedSample ωX ωZ p.1 p.2.1 p.2.2) Prod.snd (PS ⊗ₘ estKernel))
      Prod.snd (PS ⊗ₘ estKernel) :=
    (disint_embeddedNull_iff (measurable_of_countable ωX) (measurable_of_countable ωZ)
      measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
      (hasCondDistrib_condDistrib (measurable_of_countable _) measurable_snd)).mp
      (condIndep_emb_of_mem_sufficientNullClass (measurable_of_countable ωX)
        (measurable_of_countable ωZ) hPS_suff).2
  let Q_marg := (PS ⊗ₘ estKernel).map (fun p ↦ embedSample ωX ωZ p.1 p.2.1 p.2.2)
  have h_not_marg : Q_marg ∉ EmbeddedNullClass 1 Bool Bool Bool := fun hQ ↦ by
    have hQ_ci := (mem_sampleCondIndepNullSet_iff.mp hQ).2
    let φ : Bool × Bool → Fin 1 → Bool × Bool × Bool := fun q _ ↦ (q.1, q.1, xor q.1 q.2)
    have h_PS_eq : PS = fairBoolMeasure.map (fun z : Bool ↦ fun _ : Fin 1 ↦ (z, z, z)) := by
      have h_u := measurePreserving_piUnique (fun _ : Fin 1 ↦ P0)
      dsimp only [PS]; rw [← h_u.symm.map_eq, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    have hQ_eq : Q_marg = (fairBoolMeasure.prod fairBoolMeasure).map φ := by
      dsimp only [Q_marg]; rw [Measure.compProd_const, h_PS_eq, Measure.dirac_prod]
      let f1 : Bool → Fin 1 → Bool × Bool × Bool := fun z _ ↦ (z, z, z)
      let f2 : Bool → Bool × Bool := Prod.mk false
      have : IsProbabilityMeasure (fairBoolMeasure.map f1) :=
        (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
      have : IsProbabilityMeasure (fairBoolMeasure.map f2) :=
        (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
      have h_mp : (fairBoolMeasure.map f1).prod (fairBoolMeasure.map f2) =
          (fairBoolMeasure.prod fairBoolMeasure).map (Prod.map f1 f2) :=
        Measure.prod_eq fun s t hs ht ↦ by
          rw [Measure.map_apply (measurable_of_countable _) (hs.prod ht),
            show Prod.map f1 f2 ⁻¹' s ×ˢ t = (f1 ⁻¹' s) ×ˢ (f2 ⁻¹' t) by ext ⟨_, _⟩; rfl,
            Measure.prod_prod, Measure.map_apply (measurable_of_countable _) hs,
            Measure.map_apply (measurable_of_countable _) ht]
      change Measure.map (fun p ↦ embedSample ωX ωZ p.1 p.2.1 p.2.2)
        ((fairBoolMeasure.map f1).prod (fairBoolMeasure.map f2)) = _
      rw [h_mp, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]; rfl
    have h_ff_ci : SubsigmaCondIndep
        (comapM fun q : Bool × Bool ↦ fun _ : Fin 1 ↦ xor q.1 q.2)
        (comapM fun q : Bool × Bool ↦ fun _ : Fin 1 ↦ q.1)
        (comapM fun q : Bool × Bool ↦ fun _ : Fin 1 ↦ q.1)
        (fairBoolMeasure.prod fairBoolMeasure) :=
      (subsigmaCondIndep_comap_iff_map (P := fairBoolMeasure.prod fairBoolMeasure) (V := φ)
        (measurable_of_countable φ) (pA := fun s i ↦ (s i).1) (pB := fun s i ↦ (s i).2.1)
        (pC := fun s i ↦ (s i).2.2) (measurable_of_countable _) (measurable_of_countable _)
        (measurable_of_countable _)).mpr (hQ_eq ▸ hQ_ci)
    let A : Set (Bool × Bool) := {q | q.1 = true}
    let C : Set (Bool × Bool) := {q | xor q.1 q.2 = false}
    have hA_meas : MeasurableSet[comapM fun q : Bool × Bool ↦ fun _ : Fin 1 ↦ q.1] A :=
      ⟨{f : Fin 1 → Bool | f 0 = true}, MeasurableSet.of_discrete, rfl⟩
    have hC_meas : MeasurableSet[comapM fun q : Bool × Bool ↦ fun _ : Fin 1 ↦ xor q.1 q.2] C :=
      ⟨{f : Fin 1 → Bool | f 0 = false}, MeasurableSet.of_discrete, rfl⟩
    have h_factor := h_ff_ci hA_meas hA_meas; rw [Set.inter_self] at h_factor
    have h_half : ∀ b : Bool, fairBoolMeasure {b} = (2 : ℝ≥0∞)⁻¹ := fun b ↦ by
      cases b <;> simp [fairBoolMeasure]
    have h_pos : ∀ q : Bool × Bool, (fairBoolMeasure.prod fairBoolMeasure) {q} = 1 / 4 := by
      intro ⟨a, b⟩
      rw [show ({(a, b)} : Set (Bool × Bool)) = {a} ×ˢ {b} by ext ⟨x, y⟩; simp, Measure.prod_prod,
        h_half a, h_half b, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    let g : Bool × Bool → ℝ :=
      (fairBoolMeasure.prod fairBoolMeasure)[A.indicator (fun _ ↦ (1 : ℝ)) |
        comapM fun q : Bool × Bool ↦ fun _ : Fin 1 ↦ xor q.1 q.2]
    have hg_sq : g (false, false) = g (false, false) ^ 2 := by
      by_contra hneq
      have h_mem : (false, false) ∈ {x | g x ≠ (g * g) x} := by simpa [sq] using hneq
      have h_zero := measure_mono_null (Set.singleton_subset_iff.mpr h_mem) h_factor
      rw [h_pos (false, false)] at h_zero; norm_num at h_zero
    have hg_const : g (false, false) = g (true, true) := by
      have hg_meas : Measurable[comapM fun q : Bool × Bool ↦ fun _ : Fin 1 ↦ xor q.1 q.2] g :=
        stronglyMeasurable_condExp.measurable
      rcases hg_meas (measurableSet_singleton (g (false, false))) with ⟨U, _, hU⟩
      have h_in : (false, false) ∈ g ⁻¹' {g (false, false)} := rfl
      rw [← hU] at h_in
      have h_in2 : (true, true) ∈ g ⁻¹' {g (false, false)} := by rw [← hU]; simpa using h_in
      exact h_in2.symm
    have h_setInt := setIntegral_condExp (μ := fairBoolMeasure.prod fairBoolMeasure)
      (m := comapM fun q : Bool × Bool ↦ fun _ : Fin 1 ↦ xor q.1 q.2)
      (f := A.indicator fun _ ↦ (1 : ℝ))
      (measurable_of_countable (fun q : Bool × Bool ↦ fun _ : Fin 1 ↦ xor q.1 q.2)).comap_le
      ((integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete) hC_meas
    have hC_eq : C = {(false, false)} ∪ {(true, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [C]
    have h_disj : Disjoint ({(false, false)} : Set (Bool × Bool)) {(true, true)} := by simp
    have h_lhs : ∫ q in C, g q ∂(fairBoolMeasure.prod fairBoolMeasure) =
        (1 / 2 : ℝ) * g (false, false) := by
      rw [hC_eq, setIntegral_union h_disj MeasurableSet.of_discrete
        (Integrable.of_finite.integrableOn) (Integrable.of_finite.integrableOn),
        integral_singleton, integral_singleton, ← hg_const]
      simp only [measureReal_def, h_pos, smul_eq_mul]; norm_num; ring
    have h_rhs :
        ∫ q in C, A.indicator (fun _ ↦ (1 : ℝ)) q ∂(fairBoolMeasure.prod fairBoolMeasure) =
          1 / 4 := by
      rw [hC_eq, setIntegral_union h_disj MeasurableSet.of_discrete
        Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn,
        integral_singleton, integral_singleton]
      simp only [A, Set.indicator, Set.mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte,
        measureReal_def, h_pos, smul_eq_mul, mul_one]; norm_num
    rw [show ∫ q in C, (fairBoolMeasure.prod fairBoolMeasure)[A.indicator fun _ ↦ (1 : ℝ) |
        comapM fun q : Bool × Bool ↦ fun _ : Fin 1 ↦ xor q.1 q.2] q
          ∂(fairBoolMeasure.prod fairBoolMeasure) = (1 / 2 : ℝ) * g (false, false) from h_lhs,
      h_rhs] at h_setInt
    rcases mul_eq_zero.mp (by linarith : g (false, false) * (g (false, false) - 1) = 0) with h | h
      <;> linarith
  exact ⟨ωX, ωZ, estKernel, inferInstance, PS, inferInstance,
    measurable_of_countable ωX, measurable_of_countable ωZ, hPS_suff, h_embNull, h_not_marg⟩

/-- **Corollary 7 (`cor:indep`, L437-448)**: if `n ≥ 1` (`[NeZero n]`) and the CIT $\psi$ is valid
for the product embedded null class $\mathcal{P}_0^{\omega,\otimes}$ (`EmbeddedProductNullClass`)
at level $\alpha$, then the eCIT $\varphi_\omega$ is valid at level $\alpha$ for all
`PS ∈ SufficientNullClass` such that $\hat\theta \perp S$ under `PS ⊗ₘ estKernel`. -/
theorem isValidECIT_of_isValidCIT_product {n : ℕ} [NeZero n] {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝒞] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    [StandardBorelSpace 𝔛] [StandardBorelSpace 𝒴] [StandardBorelSpace 𝔗]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗} (hωX : Measurable ωX) (hωZ : Measurable ωZ)
    {ψ : (Fin n → 𝔛 × 𝒴 × 𝔗) × ℝ → Bool} (hψ : Measurable ψ)
    {estKernel : Kernel (Fin n → 𝒳 × 𝒴 × 𝒵) (ℬ × 𝒞)} [IsMarkovKernel estKernel]
    {α : ℝ} (h_valid : IsValidCIT ψ (EmbeddedProductNullClass n 𝔛 𝒴 𝔗) α) :
    IsValidECIT ωX ωZ ψ estKernel
      {PS ∈ SufficientNullClass n ωX ωZ estKernel | IndepFun Prod.snd Prod.fst (PS ⊗ₘ estKernel)}
      α := by
  rintro PS ⟨hPS_suff, h_indep⟩
  obtain ⟨hPS_prob, h_ci⟩ := condIndep_emb_of_mem_sufficientNullClass hωX hωZ hPS_suff
  rcases hPS_suff.1 with ⟨P0, hP0_null, hPS_eq⟩
  have : IsProbabilityMeasure P0 := (mem_condIndepNullSet_iff.mp hP0_null).1
  have : IsProbabilityMeasure PS := hPS_prob
  let Pjoint := PS ⊗ₘ estKernel
  let Sω : (Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞) → Fin n → 𝔛 × 𝒴 × 𝔗 :=
    fun p ↦ embedSample ωX ωZ p.1 p.2.1 p.2.2
  have hSω : Measurable Sω := (measurable_embedSample hωX hωZ).comp
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_snd)))
  let embMap : (ℬ × 𝒞) × (Fin n → 𝒳 × 𝒴 × 𝒵) → Fin n → 𝔛 × 𝒴 × 𝔗 :=
    fun q ↦ embedSample ωX ωZ q.2 q.1.1 q.1.2
  have hembMap : Measurable embMap := (measurable_embedSample hωX hωZ).comp
    (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_fst)))
  let κ : Kernel (ℬ × 𝒞) (Fin n → 𝔛 × 𝒴 × 𝔗) :=
    (Kernel.id.prod (Kernel.const (ℬ × 𝒞) PS)).map embMap
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hembMap
  have hκ_apply : ∀ θ : ℬ × 𝒞, κ θ = PS.map (fun s ↦ embedSample ωX ωZ s θ.1 θ.2) := fun θ ↦ by
    rw [Kernel.map_apply _ hembMap, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hembMap measurable_prodMk_left]; rfl
  have h_prod_eq : Pjoint.map (fun p ↦ (p.2, p.1)) = (Pjoint.map Prod.snd).prod PS := by
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
      measurable_fst.aemeasurable).mp h_indep
    have hfst : Pjoint.map Prod.fst = PS := Measure.fst_compProd PS estKernel
    simpa only [Pjoint, hfst] using h1
  have hκ : HasCondDistrib Sω Prod.snd κ Pjoint := ⟨(measurable_snd.prodMk hSω).aemeasurable, by
    have h_comp_map : Pjoint.map (fun p ↦ (p.2, Sω p)) =
        (Pjoint.map (fun p ↦ (p.2, p.1))).map (fun q ↦ (q.1, embMap q)) := by
      rw [Measure.map_map (measurable_fst.prodMk hembMap) (measurable_snd.prodMk measurable_fst)]
      rfl
    rw [h_comp_map, h_prod_eq]; ext s hs
    rw [Measure.map_apply (measurable_fst.prodMk hembMap) hs,
      Measure.prod_apply ((measurable_fst.prodMk hembMap) hs), Measure.compProd_apply hs]
    refine lintegral_congr fun θ ↦ (hκ_apply θ).symm ▸ (Measure.map_apply
      (hembMap.comp measurable_prodMk_left) (measurable_prodMk_left hs)).symm⟩
  have h_ae_null : EmbeddedNull κ Prod.snd Pjoint :=
    (disint_embeddedNull_iff hωX hωZ measurable_fst
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd) hκ).mp h_ci
  have h_ae_prod : ∀ᵐ θ ∂(Pjoint.map Prod.snd), κ θ ∈ EmbeddedProductNullClass n 𝔛 𝒴 𝔗 := by
    filter_upwards [h_ae_null] with θ hθ
    let fθ : 𝒳 × 𝒴 × 𝒵 → 𝔛 × 𝒴 × 𝔗 := fun v ↦ (ωX (v.1, θ.1), v.2.1, ωZ (v.2.2, θ.2))
    have hfθ : Measurable fθ := (hωX.comp (measurable_fst.prodMk measurable_const)).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (hωZ.comp ((measurable_snd.comp measurable_snd).prodMk measurable_const)))
    have : IsProbabilityMeasure (P0.map fθ) :=
      (Measure.isProbabilityMeasure_map_iff hfθ.aemeasurable).mpr inferInstance
    have hκ_pi : κ θ = Measure.pi fun _ : Fin n ↦ P0.map fθ :=
      (hκ_apply θ).trans (hPS_eq ▸ Measure.pi_map_pi fun _ : Fin n ↦ hfθ.aemeasurable)
    rw [hκ_pi] at hθ ⊢
    exact ⟨P0.map fθ, (pi_mem_sampleCondIndepNullSet_iff (n := n) (M := P0.map fθ)).mp hθ, rfl⟩
  exact ecitRejectProb_le_of_ae_mem hωX hωZ hψ hκ h_valid h_ae_prod

end Theorem5Remark6Corollary7

section Theorem9Corollary10AndWeakening

/-- **Theorem 9 (`thm:emb0_implies_text0_Z`, L462-487), σ-algebra core**: under either
`(i) X^{ω_X,n} ⊥ Z^n | (β_hat, γ_hat, Z^{ω_Z,n}, Y^n)` with Assumption 8(a), or
`(ii) Y^n ⊥ Z^n | (β_hat, γ_hat, Z^{ω_Z,n}, X^{ω_X,n})` with Assumption 8(b),
$X^{\omega_X,n} \perp Y^n \mid (\hat\gamma, \hat\beta, Z^{\omega_Z,n})$ implies
$X^{\omega_X,n} \perp Y^n \mid (Z^n, \hat\beta)$. -/
theorem condIndep_xEmb_of_condIndep_emb {n : ℕ} {Ω 𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [m𝒴 : MeasurableSpace 𝒴] [m𝒵 : MeasurableSpace 𝒵]
    [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞] [m𝔛 : MeasurableSpace 𝔛]
    [m𝔗 : MeasurableSpace 𝔗] {P : Measure Ω} [IsFiniteMeasure P]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗} (hωX : Measurable ωX) (hωZ : Measurable ωZ)
    {S : Ω → Fin n → 𝒳 × 𝒴 × 𝒵} {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    (hS : Measurable S) (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    (h_conv :
      (SubsigmaCondIndep ((m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔
            (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
              fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω)) ⊔
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun ω i ↦ (S ω i).2.1)
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
          fun ω i ↦ ωX ((S ω i).1, β_hat ω))
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap fun ω i ↦ (S ω i).2.2) P ∧
        GammaConverseA S β_hat γ_hat P) ∨
      (SubsigmaCondIndep ((m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔
            (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
              fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω)) ⊔
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
            fun ω i ↦ ωX ((S ω i).1, β_hat ω))
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun ω i ↦ (S ω i).2.1)
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap fun ω i ↦ (S ω i).2.2) P ∧
        GammaConverseB ωX S β_hat γ_hat P))
    (h_emb : SubsigmaCondIndep
      (m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔ (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
        fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω))
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap fun ω i ↦ ωX ((S ω i).1, β_hat ω))
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun ω i ↦ (S ω i).2.1) P) :
    SubsigmaCondIndep
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω i ↦ (S ω i).2.2) ⊔
        mℬ.comap β_hat)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap fun ω i ↦ ωX ((S ω i).1, β_hat ω))
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun ω i ↦ (S ω i).2.1) P := by
  have hmXω : comapM (fun ω ↦ fun i ↦ ωX ((S ω i).1, β_hat ω)) ≤ mΩ :=
    (measurable_pi_iff.mpr fun i ↦
      hωX.comp ((measurable_fst.comp ((measurable_pi_apply i).comp hS)).prodMk hβ)).comap_le
  have hmY : comapM (fun ω ↦ fun i ↦ (S ω i).2.1) ≤ mΩ :=
    (measurable_pi_iff.mpr fun i ↦
      (measurable_fst.comp measurable_snd).comp ((measurable_pi_apply i).comp hS)).comap_le
  have hmZ : comapM (fun ω ↦ fun i ↦ (S ω i).2.2) ≤ mΩ :=
    (measurable_pi_iff.mpr fun i ↦
      (measurable_snd.comp measurable_snd).comp ((measurable_pi_apply i).comp hS)).comap_le
  have hmZω_le := comap_embedZ_le hωZ S γ_hat
  have hmC₀ : (m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔
      comapM (fun ω ↦ fun i ↦ ωZ ((S ω i).2.2, γ_hat ω))) ≤ mΩ :=
    sup_le (sup_le hγ.comap_le hβ.comap_le) (hmZω_le.trans (sup_le hmZ hγ.comap_le))
  have h_eq_C₀Z : (m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔
        comapM (fun ω ↦ fun i ↦ ωZ ((S ω i).2.2, γ_hat ω))) ⊔
      comapM (fun ω ↦ fun i ↦ (S ω i).2.2) =
      m𝒞.comap γ_hat ⊔ (comapM (fun ω ↦ fun i ↦ (S ω i).2.2) ⊔ mℬ.comap β_hat) := le_antisymm
    (sup_le (sup_le (sup_le le_sup_left (le_sup_of_le_right le_sup_right))
      (hmZω_le.trans (sup_le (le_sup_of_le_right le_sup_left) le_sup_left)))
      (le_sup_of_le_right le_sup_left))
    (sup_le (le_sup_of_le_left (le_sup_of_le_left le_sup_left))
      (sup_le le_sup_right (le_sup_of_le_left (le_sup_of_le_left le_sup_right))))
  rcases h_conv with ⟨hi, hga⟩ | ⟨hii, hgb⟩
  · have hi' := sup_comm (comapM fun ω i ↦ (S ω i).2.1)
      (m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔ comapM fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω)) ▸ hi
    have h_wu := h_eq_C₀Z ▸ (SubsigmaCondIndep.sup_right (mΩ := mΩ) hmC₀ hmXω hmY hmZ h_emb
      hi').weak_union_sup (mΩ := mΩ) hmC₀ hmXω hmY hmZ
    exact (SubsigmaCondIndep.sup_left (mΩ := mΩ) (sup_le hmZ hβ.comap_le) hγ.comap_le hmXω hmY
      hga h_wu).mono_left le_sup_right
  · have hii' := sup_comm (comapM fun ω i ↦ ωX ((S ω i).1, β_hat ω))
      (m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔ comapM fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω)) ▸ hii
    have h_wu := h_eq_C₀Z ▸ (SubsigmaCondIndep.sup_right (mΩ := mΩ) hmC₀ hmY hmXω hmZ h_emb.symm
      hii').weak_union_sup (mΩ := mΩ) hmC₀ hmY hmXω hmZ
    exact ((SubsigmaCondIndep.sup_left (mΩ := mΩ) (sup_le hmZ hβ.comap_le) hγ.comap_le hmY hmXω
      hgb h_wu).mono_left le_sup_right).symm

/-- **Theorem 9 (`thm:emb0_implies_text0_Z`, L462-487), kernel form**: under `(i) ∧ Ass. 8(a)`
or `(ii) ∧ Ass. 8(b)`, $H_0^\omega \implies H_0^{\omega_X}$. -/
theorem embeddedNull_imp_xEmbeddedNull {n : ℕ} {Ω 𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    [StandardBorelSpace 𝔛] [StandardBorelSpace 𝒴] [StandardBorelSpace 𝒵] [StandardBorelSpace 𝔗]
    {P : Measure Ω} [IsFiniteMeasure P]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗} (hωX : Measurable ωX) (hωZ : Measurable ωZ)
    {S : Ω → Fin n → 𝒳 × 𝒴 × 𝒵} {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    (hS : Measurable S) (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    {κX : Kernel ℬ (Fin n → 𝔛 × 𝒴 × 𝒵)} [IsMarkovKernel κX]
    {κ : Kernel (ℬ × 𝒞) (Fin n → 𝔛 × 𝒴 × 𝔗)} [IsMarkovKernel κ]
    (hκX : HasCondDistrib (fun ω ↦ embedSampleX ωX (S ω) (β_hat ω)) β_hat κX P)
    (hκ : HasCondDistrib (fun ω ↦ embedSample ωX ωZ (S ω) (β_hat ω) (γ_hat ω))
      (fun ω ↦ (β_hat ω, γ_hat ω)) κ P)
    (h_conv :
      (SubsigmaCondIndep ((m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔
            (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
              fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω)) ⊔
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun ω i ↦ (S ω i).2.1)
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
          fun ω i ↦ ωX ((S ω i).1, β_hat ω))
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap fun ω i ↦ (S ω i).2.2) P ∧
        GammaConverseA S β_hat γ_hat P) ∨
      (SubsigmaCondIndep ((m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔
            (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
              fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω)) ⊔
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
            fun ω i ↦ ωX ((S ω i).1, β_hat ω))
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun ω i ↦ (S ω i).2.1)
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap fun ω i ↦ (S ω i).2.2) P ∧
        GammaConverseB ωX S β_hat γ_hat P))
    (hH0 : EmbeddedNull κ (fun ω ↦ (β_hat ω, γ_hat ω)) P) :
    XEmbeddedNull κX β_hat P :=
  (disint_xEmbeddedNull_iff hωX hS hβ hκX).mp <|
    condIndep_xEmb_of_condIndep_emb hωX hωZ hS hβ hγ h_conv <|
      (disint_embeddedNull_iff hωX hωZ hS hβ hγ hκ).mpr hH0

/-- **Corollary 10 (`cor:equivalence_nulls`, L491-500), σ-algebra core**: under Assumptions 1
and 8 (`GammaNoCondDep`, `GammaConverse`) and $(*) : (X^{\omega_X,n}, Y^n) \perp Z^n \mid
(\hat\beta, \hat\gamma, Z^{\omega_Z,n})$, we have
$X^{\omega_X,n} \perp Y^n \mid (\hat\gamma, \hat\beta, Z^{\omega_Z,n}) \iff
X^{\omega_X,n} \perp Y^n \mid (Z^n, \hat\beta)$. -/
theorem condIndep_emb_iff_condIndep_xEmb {n : ℕ} {Ω 𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [mΩ : MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [m𝒴 : MeasurableSpace 𝒴] [m𝒵 : MeasurableSpace 𝒵]
    [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞] [m𝔛 : MeasurableSpace 𝔛]
    [m𝔗 : MeasurableSpace 𝔗] {P : Measure Ω} [IsFiniteMeasure P]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗} (hωX : Measurable ωX) (hωZ : Measurable ωZ)
    {S : Ω → Fin n → 𝒳 × 𝒴 × 𝒵} {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    (hS : Measurable S) (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    (h_gamma : GammaNoCondDep ωX S β_hat γ_hat P) (h_conv : GammaConverse ωX S β_hat γ_hat P)
    (h_star : SubsigmaCondIndep
      (m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔ (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
        fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω))
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
          (fun ω i ↦ ωX ((S ω i).1, β_hat ω)) ⊔
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun ω i ↦ (S ω i).2.1)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap fun ω i ↦ (S ω i).2.2) P) :
    SubsigmaCondIndep
        (m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
            fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω))
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
          fun ω i ↦ ωX ((S ω i).1, β_hat ω))
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun ω i ↦ (S ω i).2.1) P ↔
      SubsigmaCondIndep
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω i ↦ (S ω i).2.2) ⊔
          mℬ.comap β_hat)
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
          fun ω i ↦ ωX ((S ω i).1, β_hat ω))
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun ω i ↦ (S ω i).2.1) P := by
  have hmXω := (measurable_pi_iff.mpr fun i ↦
    hωX.comp ((measurable_fst.comp ((measurable_pi_apply i).comp hS)).prodMk hβ)).comap_le
  have hmY := (measurable_pi_iff.mpr fun i ↦
    (measurable_fst.comp measurable_snd).comp ((measurable_pi_apply i).comp hS)).comap_le
  have hmZ := (measurable_pi_iff.mpr fun i ↦
    (measurable_snd.comp measurable_snd).comp ((measurable_pi_apply i).comp hS)).comap_le
  have hmC₀ := sup_le (sup_le hγ.comap_le hβ.comap_le)
    ((comap_embedZ_le hωZ S γ_hat).trans (sup_le hmZ hγ.comap_le))
  refine ⟨condIndep_xEmb_of_condIndep_emb hωX hωZ hS hβ hγ ?_,
    condIndep_emb_of_condIndep_xEmb hωX hωZ hS hβ hγ h_gamma
      (Or.inl (h_star.mono_left le_sup_left))⟩
  rcases h_conv with ha | hb
  · exact Or.inl ⟨(h_star.symm.weak_union_sup (mΩ := mΩ) hmC₀ hmZ hmXω hmY).symm, ha⟩
  · have h_swap : SubsigmaCondIndep
        (m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
            fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω))
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap fun ω i ↦ (S ω i).2.2)
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap (fun ω i ↦ (S ω i).2.1) ⊔
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
            fun ω i ↦ ωX ((S ω i).1, β_hat ω)) P := by simpa only [sup_comm] using h_star.symm
    exact Or.inr ⟨(h_swap.weak_union_sup (mΩ := mΩ) hmC₀ hmZ hmY hmXω).symm, hb⟩

/-- **Corollary 10 (`cor:equivalence_nulls`, L491-500), kernel form**: under Assumptions 1 and 8
and $(*) : (X^{\omega_X,n}, Y^n) \perp Z^n \mid (\hat\beta, \hat\gamma, Z^{\omega_Z,n})$,
$H_0^\omega \iff H_0^{\omega_X}$. -/
theorem embeddedNull_iff_xEmbeddedNull {n : ℕ} {Ω 𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] [mℬ : MeasurableSpace ℬ]
    [m𝒞 : MeasurableSpace 𝒞] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    [StandardBorelSpace 𝔛] [StandardBorelSpace 𝒴] [StandardBorelSpace 𝒵] [StandardBorelSpace 𝔗]
    {P : Measure Ω} [IsFiniteMeasure P] {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗}
    (hωX : Measurable ωX) (hωZ : Measurable ωZ) {S : Ω → Fin n → 𝒳 × 𝒴 × 𝒵} {β_hat : Ω → ℬ}
    {γ_hat : Ω → 𝒞} (hS : Measurable S) (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    {κX : Kernel ℬ (Fin n → 𝔛 × 𝒴 × 𝒵)} [IsMarkovKernel κX]
    {κ : Kernel (ℬ × 𝒞) (Fin n → 𝔛 × 𝒴 × 𝔗)} [IsMarkovKernel κ]
    (hκX : HasCondDistrib (fun ω ↦ embedSampleX ωX (S ω) (β_hat ω)) β_hat κX P)
    (hκ : HasCondDistrib (fun ω ↦ embedSample ωX ωZ (S ω) (β_hat ω) (γ_hat ω))
      (fun ω ↦ (β_hat ω, γ_hat ω)) κ P)
    (h_gamma : GammaNoCondDep ωX S β_hat γ_hat P) (h_conv : GammaConverse ωX S β_hat γ_hat P)
    (h_star : SubsigmaCondIndep
      (m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔ (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
        fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω))
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
          (fun ω i ↦ ωX ((S ω i).1, β_hat ω)) ⊔
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun ω i ↦ (S ω i).2.1)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap fun ω i ↦ (S ω i).2.2) P) :
    EmbeddedNull κ (fun ω ↦ (β_hat ω, γ_hat ω)) P ↔ XEmbeddedNull κX β_hat P :=
  (disint_embeddedNull_iff hωX hωZ hS hβ hγ hκ).symm.trans <|
    (condIndep_emb_iff_condIndep_xEmb hωX hωZ hS hβ hγ h_gamma h_conv h_star).trans <|
      disint_xEmbeddedNull_iff hωX hS hβ hκX

/-- **Section 3.1 (L505-510) weakening**: since $X^{\omega_X,n}$ is
$\sigma(X^n, \hat\beta)$-measurable, sufficiency of $Z^{\omega_Z}$ with respect to the raw text
$X^n$, $X^n \perp Z^n \mid (\hat\beta, \hat\gamma, Z^{\omega_Z,n})$, implies condition `(i)` of
Theorem 3, $X^{\omega_X,n} \perp Z^n \mid (\hat\beta, \hat\gamma, Z^{\omega_Z,n})$. -/
theorem sufficientEmbeddingZ_left_of_text_condIndep {n : ℕ} {Ω 𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [mΩ : MeasurableSpace Ω] [m𝒳 : MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [m𝒵 : MeasurableSpace 𝒵]
    [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞] [m𝔛 : MeasurableSpace 𝔛]
    [m𝔗 : MeasurableSpace 𝔗] {P : Measure Ω} [IsFiniteMeasure P]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗} (hωX : Measurable ωX) (hωZ : Measurable ωZ)
    {S : Ω → Fin n → 𝒳 × 𝒴 × 𝒵} {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    (hS : Measurable S) (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    (h_text : SubsigmaCondIndep
      (m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔ (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
        fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω))
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒳)).comap fun ω i ↦ (S ω i).1)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap fun ω i ↦ (S ω i).2.2) P) :
    SubsigmaCondIndep
      (m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔ (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
        fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω))
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap fun ω i ↦ ωX ((S ω i).1, β_hat ω))
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap fun ω i ↦ (S ω i).2.2) P := by
  have hmX := (measurable_pi_iff.mpr fun i ↦
    measurable_fst.comp ((measurable_pi_apply i).comp hS)).comap_le
  have hmZ := (measurable_pi_iff.mpr fun i ↦
    (measurable_snd.comp measurable_snd).comp ((measurable_pi_apply i).comp hS)).comap_le
  have hmC₀ := sup_le (sup_le hγ.comap_le hβ.comap_le)
    ((comap_embedZ_le hωZ S γ_hat).trans (sup_le hmZ hγ.comap_le))
  let f : (Fin n → 𝒳) × ℬ → Fin n → 𝔛 := fun q i ↦ ωX (q.1 i, q.2)
  have hf : Measurable f := measurable_pi_iff.mpr fun i ↦
    hωX.comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
  exact (((subsigmaCondIndep_redundancy_iff hmC₀ hmZ hmX).mp h_text.symm).mono_right
    (((comap_comp_le hf (fun ω ↦ (fun i ↦ (S ω i).1, β_hat ω))).trans_eq
      (comap_prodMk_inst _ _)).trans
      (sup_le le_sup_left (le_sup_of_le_right (le_sup_of_le_left le_sup_right))))).symm
end Theorem9Corollary10AndWeakening

end Papers.arxiv_2609_00946
