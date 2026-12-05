module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Koshelev, "Modularity in planted
   partition model", arXiv:2609.07896, https://arxiv.org/abs/2609.07896, DOI:
   https://doi.org/10.1007/s10287-023-00466-y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.BorelCantelli
public import Papers.arxiv_2609_07896.RegularWeighted
public import Papers.arxiv_2609_07896.SimpleGraphModularity

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProductMeasure
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Corresponding Random Graphs and Concentration Inequalities

Probabilistic toolkit and auxiliary random-graph concentration results of Mikhail Koshelev,
*Modularity in planted partition model* (`arXiv:2609.07896`, Sections 3.1–3.2), formalized under
standard Lean axioms:

1. **Corresponding random graph**: `correspondingRandomEdgeProb` and `correspondingRandomGraph` via
   `SimpleGraph.inhomogeneousRandomMeasure`.
2. **Mutual independence of unordered edge indicators**: `edgeBool` and `iIndepFun` under
   `inhomogeneousRandomMeasure V p`.
3. **Hoeffding's inequality**: non-strict (`≤`) and strict (`<`) two-sided concentration bounds.
4. **Exponential Borel–Cantelli lemmas**: eventual non-membership and finiteness along `n` and
   general summable exponent sequences `N : ℕ → ℕ`.
5. **Random-graph concentration**: fixed-`n` exponential tails and sequence almost-sure bounds for
   total edges, balanced cuts, degree sums, and uniform additive `interedges` deviations.

## Main declarations

- `correspondingRandomEdgeProb`, `correspondingRandomGraph`,
  `instIsProbabilityMeasureCorrespondingRandomGraph`.
- `edgeBool`, `iIndepFun_edgeBool_inhomogeneousRandomMeasure`,
  `iIndepFun_edgeIndicator_inhomogeneousRandomMeasure`.
- `hoeffding_abs_sum_sub_integral_ge_le`, `hoeffding_abs_sum_sub_integral_ge_lt`.
- `ae_eventually_notMem_of_measureReal_le_mul_exp_neg_seq`,
  `ae_eventually_notMem_of_measureReal_le_exp_neg_seq`,
  `ae_finite_of_measureReal_le_exp_neg_seq`, `ae_eventually_notMem_of_measureReal_le_exp_neg`,
  `ae_finite_of_measureReal_le_exp_neg`.
- `measureReal_abs_edgeSet_ncard_sub_ge_le`, `measureReal_exists_abs_interedges_compl_sub_ge_le`,
  `measureReal_exists_abs_sum_degree_sub_ge_le`, `measureReal_exists_abs_interedges_sub_ge_le`.
- `ae_eventually_abs_edgeSet_ncard_sub_lt_of_isRegularWeight`,
  `ae_eventually_abs_edgeSet_ncard_sub_lt`, `ae_eventually_abs_interedges_compl_sub_lt`,
  `ae_eventually_abs_sum_degree_sub_lt_of_isRegularWeight`,
  `ae_eventually_abs_sum_degree_sub_lt`.

## Source correspondence

`main.tex` (Sections 3.1–3.2, lines 240–275 and 316–395):
- Definition 3.1 (`main.tex:240-242`): `correspondingRandomEdgeProb`, `correspondingRandomGraph`.
- Lemma 3.1 (`\label{Hf}`, `main.tex:263-269`): `hoeffding_abs_sum_sub_integral_ge_lt`,
  `hoeffding_abs_sum_sub_integral_ge_le`.
- Lemma 3.2 (`\label{BC}`, `main.tex:273-275`): `ae_eventually_notMem_of_measureReal_le_exp_neg`,
  `ae_finite_of_measureReal_le_exp_neg`, `ae_eventually_notMem_of_measureReal_le_exp_neg_seq`.
- Lemma 3.3 (`\label{LeG}`, `main.tex:320-337`): `measureReal_abs_edgeSet_ncard_sub_ge_le`,
  `ae_eventually_abs_edgeSet_ncard_sub_lt`.
- Lemma 3.4 (`\label{LeA}`, `main.tex:339-364`):
  `measureReal_exists_abs_interedges_compl_sub_ge_le`, `ae_eventually_abs_interedges_compl_sub_lt`.
- Lemma 3.5 (`\label{Ldeg}`, `main.tex:366-395`):
  `measureReal_exists_abs_sum_degree_sub_ge_le`, `ae_eventually_abs_sum_degree_sub_lt`.
-/

public section

namespace Papers.arxiv_2609_07896

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph unitInterval WeightedGraph
open scoped BigOperators ENNReal NNReal

/-! ### 1. Corresponding Random Graph -/

section CorrespondingRandomGraph

variable {V : Type*}

/-- Unordered edge-probability assignment lifted from a symmetric `[0, 1]`-valued weight `w`. -/
def correspondingRandomEdgeProb (w : V → V → ℝ) (hsym : ∀ u v, w u v = w v u)
    (hw0 : ∀ u v, 0 ≤ w u v) (hw1 : ∀ u v, w u v ≤ 1) : Sym2 V → unitInterval :=
  Sym2.lift ⟨fun u v ↦ ⟨w u v, hw0 u v, hw1 u v⟩, fun u v ↦ Subtype.ext (hsym u v)⟩

/-- Definitional expansion of `correspondingRandomEdgeProb`. -/
theorem correspondingRandomEdgeProb_def (w : V → V → ℝ) (hsym : ∀ u v, w u v = w v u)
    (hw0 : ∀ u v, 0 ≤ w u v) (hw1 : ∀ u v, w u v ≤ 1) :
    correspondingRandomEdgeProb w hsym hw0 hw1 =
      Sym2.lift ⟨fun u v ↦ ⟨w u v, hw0 u v, hw1 u v⟩, fun u v ↦ Subtype.ext (hsym u v)⟩ := by
  unfold correspondingRandomEdgeProb; rfl

@[simp, grind =]
theorem correspondingRandomEdgeProb_mk (w : V → V → ℝ) (hsym : ∀ u v, w u v = w v u)
    (hw0 : ∀ u v, 0 ≤ w u v) (hw1 : ∀ u v, w u v ≤ 1) (u v : V) :
    correspondingRandomEdgeProb w hsym hw0 hw1 s(u, v) = ⟨w u v, hw0 u v, hw1 u v⟩ := by
  rw [correspondingRandomEdgeProb_def]; rfl

/-- Probability measure of the random simple graph corresponding to a finite `[0, 1]`-weighted
symmetric graph `(V, w)`, with independent edge probabilities `w u v`. -/
noncomputable def correspondingRandomGraph [Fintype V] (w : V → V → ℝ)
    (hsym : ∀ u v, w u v = w v u) (hw0 : ∀ u v, 0 ≤ w u v) (hw1 : ∀ u v, w u v ≤ 1) :
    Measure (SimpleGraph V) :=
  inhomogeneousRandomMeasure V (correspondingRandomEdgeProb w hsym hw0 hw1)

/-- Definitional expansion of `correspondingRandomGraph`. -/
theorem correspondingRandomGraph_def [Fintype V] (w : V → V → ℝ)
    (hsym : ∀ u v, w u v = w v u) (hw0 : ∀ u v, 0 ≤ w u v) (hw1 : ∀ u v, w u v ≤ 1) :
    correspondingRandomGraph w hsym hw0 hw1 =
      inhomogeneousRandomMeasure V (correspondingRandomEdgeProb w hsym hw0 hw1) := by
  unfold correspondingRandomGraph; rfl

/-- `correspondingRandomGraph w hsym hw0 hw1` is a probability measure on `SimpleGraph V`. -/
instance instIsProbabilityMeasureCorrespondingRandomGraph [Fintype V] (w : V → V → ℝ)
    (hsym : ∀ u v, w u v = w v u) (hw0 : ∀ u v, 0 ≤ w u v) (hw1 : ∀ u v, w u v ≤ 1) :
    IsProbabilityMeasure (correspondingRandomGraph w hsym hw0 hw1) := by
  rw [correspondingRandomGraph_def]; infer_instance

end CorrespondingRandomGraph

/-! ### 2. Mutual Independence of Unordered Edge Indicators -/

section EdgeIndependence

/-- Boolean indicator of whether an unordered pair `e : Sym2 V` belongs to `G.edgeSet`. -/
noncomputable def edgeBool {V : Type*} (e : Sym2 V) (G : SimpleGraph V) : Bool :=
  let _ := Classical.propDecidable (e ∈ G.edgeSet); decide (e ∈ G.edgeSet)

/-- Definitional expansion of `edgeBool`. -/
theorem edgeBool_def {V : Type*} (e : Sym2 V) (G : SimpleGraph V) :
    edgeBool e G = (let _ := Classical.propDecidable (e ∈ G.edgeSet); decide (e ∈ G.edgeSet)) := by
  unfold edgeBool; rfl

@[simp, grind =]
theorem edgeBool_eq_true_iff {V : Type*} (e : Sym2 V) (G : SimpleGraph V) :
    edgeBool e G = true ↔ e ∈ G.edgeSet := by classical simp [edgeBool_def]

@[simp, grind =]
theorem edgeBool_eq_false_iff {V : Type*} (e : Sym2 V) (G : SimpleGraph V) :
    edgeBool e G = false ↔ e ∉ G.edgeSet := by classical simp [edgeBool_def]

private lemma iIndepFun_comp_measurable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {β γ : ι → Type*} [mβ : ∀ i, MeasurableSpace (β i)] [mγ : ∀ i, MeasurableSpace (γ i)]
    {f : ∀ i, Ω → β i} (hf : iIndepFun f μ) (g : ∀ i, β i → γ i) (hg : ∀ i, Measurable (g i)) :
    iIndepFun (fun i ω ↦ g i (f i ω)) μ := by
  rw [iIndepFun_iff_iIndep] at hf ⊢
  refine iIndep_of_iIndep_of_le hf fun i ↦ ?_
  change MeasurableSpace.comap (g i ∘ f i) (mγ i) ≤ MeasurableSpace.comap (f i) (mβ i)
  rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono (hg i).comap_le

/-- Under `inhomogeneousRandomMeasure V p`, the Boolean edge indicators `edgeBool e.1` indexed by
off-diagonal pairs `e : nonDiagSym2Finset V` are mutually independent. -/
theorem iIndepFun_edgeBool_inhomogeneousRandomMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    iIndepFun (fun e : nonDiagSym2Finset V ↦ edgeBool e.1) (inhomogeneousRandomMeasure V p) := by
  classical
  let μ := inhomogeneousRandomMeasure V p
  have hm : ∀ e : nonDiagSym2Finset V, Measurable (edgeBool e.1) := fun _ ↦ Measurable.of_discrete
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]; ext S
  rw [← (Set.toFinite S).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton f),
    Measure.infinitePi_singleton_of_fintype]
  let emb : nonDiagSym2Finset V ↪ Sym2 V := ⟨Subtype.val, Subtype.val_injective⟩
  let A := (Finset.univ.filter fun e : nonDiagSym2Finset V ↦ f e = true).map emb
  let B := (Finset.univ.filter fun e : nonDiagSym2Finset V ↦ f e = false).map emb
  have hA : ∀ x ∈ A, ¬ x.IsDiag := fun _ hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨e, _, rfl⟩; exact mem_nonDiagSym2Finset_iff.mp e.2
  have hB : ∀ x ∈ B, ¬ x.IsDiag := fun _ hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨e, _, rfl⟩; exact mem_nonDiagSym2Finset_iff.mp e.2
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; rintro _ hxA hxB
    rcases Finset.mem_map.mp hxA with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_map.mp hxB with ⟨e₂, he₂, heq⟩
    obtain rfl : e₁ = e₂ := Subtype.ext heq.symm
    exact Bool.noConfusion (((Finset.mem_filter.mp he₁).2).symm.trans (Finset.mem_filter.mp he₂).2)
  have hpre : (fun (G : SimpleGraph V) (e : nonDiagSym2Finset V) ↦ edgeBool e.1 G) ⁻¹' {f} =
      {G : SimpleGraph V | (∀ x ∈ A, x ∈ G.edgeSet) ∧ (∀ x ∈ B, x ∉ G.edgeSet)} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, A, B, emb, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Set.mem_ofPred_eq]
    refine ⟨fun hG ↦ ⟨fun _ ⟨e, he, h⟩ ↦ h ▸ (edgeBool_eq_true_iff e.1 G).mp ((hG e).trans he),
      fun _ ⟨e, he, h⟩ ↦ h ▸ (edgeBool_eq_false_iff e.1 G).mp ((hG e).trans he)⟩, ?_⟩
    rintro ⟨hGA, hGB⟩ e; cases hfe : f e
    · exact (edgeBool_eq_false_iff e.1 G).mpr (hGB e.1 ⟨e, hfe, rfl⟩)
    · exact (edgeBool_eq_true_iff e.1 G).mpr (hGA e.1 ⟨e, hfe, rfl⟩)
  rw [hpre, inhomogeneousRandomMeasure_cylinder p hA hB hdisj,
    ENNReal.ofReal_mul (Finset.prod_nonneg fun x _ ↦ (p x).2.1),
    ENNReal.ofReal_prod_of_nonneg (fun x _ ↦ (p x).2.1),
    ENNReal.ofReal_prod_of_nonneg (fun x _ ↦ sub_nonneg.mpr (p x).2.2)]
  simp only [A, B, emb, Finset.prod_map, Function.Embedding.coeFn_mk]
  rw [show (Finset.univ.filter fun e : nonDiagSym2Finset V ↦ f e = false) =
      Finset.univ.filter fun e : nonDiagSym2Finset V ↦ ¬ (f e = true) by ext e; cases f e <;> simp,
    ← Finset.prod_ite]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Measure.map_apply (hm e) (MeasurableSet.singleton (f e))]
  have hnd : ¬ e.1.IsDiag := mem_nonDiagSym2Finset_iff.mp e.2
  cases f e
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show edgeBool e.1 ⁻¹' ({false} : Set Bool) =
        {G : SimpleGraph V | (∀ x ∈ (∅ : Finset (Sym2 V)), x ∈ G.edgeSet) ∧
          (∀ x ∈ ({e.1} : Finset (Sym2 V)), x ∉ G.edgeSet)} by ext G; simp]
    simpa [μ] using (inhomogeneousRandomMeasure_cylinder p (A := ∅) (B := {e.1})
      (fun _ h ↦ (Finset.notMem_empty _ h).elim)
      (fun _ hx ↦ Finset.mem_singleton.mp hx ▸ hnd) (Finset.disjoint_empty_left _)).symm
  · simp only [↓reduceIte]
    rw [show edgeBool e.1 ⁻¹' ({true} : Set Bool) = {G | e.1 ∈ G.edgeSet} by ext G; simp,
      inhomogeneousRandomMeasure_edge_mem p hnd]

/-- Weighted real off-diagonal edge indicators are mutually independent under
`inhomogeneousRandomMeasure V p`. -/
theorem iIndepFun_edgeIndicator_inhomogeneousRandomMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (c : nonDiagSym2Finset V → ℝ) :
    iIndepFun (fun (e : nonDiagSym2Finset V) (G : SimpleGraph V) ↦
      let _ := Classical.propDecidable (e.1 ∈ G.edgeSet); if e.1 ∈ G.edgeSet then c e else 0)
      (inhomogeneousRandomMeasure V p) := by
  have h := iIndepFun_comp_measurable (iIndepFun_edgeBool_inhomogeneousRandomMeasure p)
    (fun e (b : Bool) ↦ if b = true then c e else 0) (fun _ ↦ Measurable.of_discrete)
  convert h using 3 with e G; by_cases he : e.1 ∈ G.edgeSet <;> simp [he]

end EdgeIndependence

/-! ### 3. Hoeffding's Inequality -/

section Hoeffding

private lemma measureReal_ge_lt_exp_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ℝ} {c : ℝ≥0}
    (hW : HasSubgaussianMGF W c μ) (hW0 : ∫ ω, W ω ∂μ = 0) (hc : 0 < (c : ℝ)) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ W ω} < Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
  let W' : Ω → ℝ := hW.aemeasurable.mk W
  have hWW' : W =ᵐ[μ] W' := hW.aemeasurable.ae_eq_mk
  have hW'_subG : HasSubgaussianMGF W' c μ := hW.congr hWW'
  have hW'_int0 : ∫ ω, W' ω ∂μ = 0 := (integral_congr_ae hWW'.symm).trans hW0
  rw [show μ.real {ω | t ≤ W ω} = μ.real {ω | t ≤ W' ω} from by
    rw [measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal (measure_congr (hWW'.mono fun _ hω ↦ by simp [hω]))]
  let A : Set Ω := {ω | t ≤ W' ω}
  have hmA : MeasurableSet A := measurableSet_Ici.preimage hW.aemeasurable.measurable_mk
  let lam : ℝ := t / (c : ℝ); have hlam : 0 < lam := div_pos ht hc
  let f : Ω → ℝ := fun ω ↦ Real.exp (lam * (W' ω - t))
  have hf_eq : ∀ ω, f ω = Real.exp (-lam * t) * Real.exp (lam * W' ω) := fun ω ↦ by
    simp only [f, ← Real.exp_add]; ring_nf
  have hf_int : Integrable f μ := by
    rw [funext hf_eq]; exact (hW'_subG.integrable_exp_mul lam).const_mul _
  have hint_le : ∫ ω, f ω ∂μ ≤ Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
    calc ∫ ω, f ω ∂μ
        = Real.exp (-lam * t) * mgf W' μ lam := by
          rw [integral_congr_ae (Filter.Eventually.of_forall hf_eq), integral_const_mul]; rfl
      _ ≤ Real.exp (-lam * t) * Real.exp ((c : ℝ) * lam ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (hW'_subG.mgf_le lam) (Real.exp_pos _).le
      _ = Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
          rw [← Real.exp_add]; congr 1; simp only [lam]; field_simp [hc.ne']; ring
  have hA_le : μ.real A ≤ ∫ ω in A, f ω ∂μ := by
    rw [show μ.real A = ∫ _ω in A, (1 : ℝ) ∂μ by simp]
    exact setIntegral_mono_on integrableOn_const hf_int.integrableOn hmA fun _ hω ↦
      Real.one_le_exp (mul_nonneg hlam.le (sub_nonneg.mpr hω))
  have hAc_pos : 0 < μ Aᶜ := by
    rw [pos_iff_ne_zero]; intro hzero
    have ht_le : t ≤ ∫ ω, W' ω ∂μ := by
      rw [← show ∫ _ω : Ω, t ∂μ = t by simp]
      exact integral_mono_ae (integrable_const t) hW'_subG.integrable (ae_iff.mpr hzero)
    linarith
  have hAc_int_pos : 0 < ∫ ω in Aᶜ, f ω ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hf_int.integrableOn]
    rwa [Set.inter_eq_right.mpr fun _ _ ↦ (Real.exp_pos _).ne']
  linarith [integral_add_compl hmA hf_int]

private lemma sum_centered_subgaussian {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Finset ι} {X : ι → Ω → ℝ} {a b : ι → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) :
    let c : ι → ℝ≥0 := fun i ↦ (‖b i - a i‖₊ / 2) ^ 2
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)) (∑ i ∈ s, c i) μ ∧
      (∀ ω, (∑ i ∈ s, X i ω) - ∫ ω', (∑ i ∈ s, X i ω') ∂μ =
        ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)) ∧
      ((∑ i ∈ s, c i : ℝ≥0) : ℝ) = (∑ i ∈ s, (b i - a i) ^ 2) / 4 := by
  intro c
  have hint : ∀ i ∈ s, Integrable (X i) μ := fun i hi ↦
    Integrable.of_mem_Icc (a i) (b i) (h_meas i hi) (h_mem i hi)
  have hY_indep := iIndepFun_comp_measurable h_indep (fun i x ↦ x - ∫ ω', X i ω' ∂μ)
    (fun _ ↦ measurable_id.sub measurable_const)
  refine ⟨HasSubgaussianMGF.sum_of_iIndepFun hY_indep
    (fun i hi ↦ hasSubgaussianMGF_of_mem_Icc (h_meas i hi) (h_mem i hi)),
    fun _ ↦ by rw [integral_finsetSum s hint, Finset.sum_sub_distrib], ?_⟩
  push_cast; rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs]
  rw [div_pow, sq_abs]; norm_num

/-- Non-strict two-sided Hoeffding inequality for a finite sum of independent almost-surely bounded
real random variables. -/
theorem hoeffding_abs_sum_sub_integral_ge_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Finset ι} {X : ι → Ω → ℝ} {a b : ι → ℝ} {t : ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(∑ i ∈ s, X i ω) - ∫ ω', (∑ i ∈ s, X i ω') ∂μ|} ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  obtain ⟨hZ, hZ_eq, hc_eq⟩ := sum_centered_subgaussian h_indep h_meas h_mem
  simp_rw [hZ_eq]
  let Z : Ω → ℝ := fun ω ↦ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)
  by_cases hsum : ∑ i ∈ s, (b i - a i) ^ 2 = 0
  · rw [hsum, div_zero, Real.exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
  · have h1 := hZ.measure_ge_le ht; have h2 := hZ.neg.measure_ge_le ht
    have hexp : -t ^ 2 / (2 * (((∑ i ∈ s, (‖b i - a i‖₊ / 2) ^ 2 : ℝ≥0)) : ℝ)) =
        -2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2 := by rw [hc_eq]; field_simp [hsum]; ring
    rw [hexp] at h1 h2
    have hsub : {ω | t ≤ |Z ω|} ⊆ {ω | t ≤ Z ω} ∪ {ω | t ≤ -Z ω} :=
      fun _ (hω : t ≤ |Z _|) ↦ le_abs.mp hω
    exact (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans ((add_le_add h1 h2).trans_eq (two_mul _).symm))

/-- Strict two-sided Hoeffding inequality: for independent almost-surely bounded real random
variables `X i ∈ [a i, b i]` with `0 ≤ t` and `0 < ∑ i ∈ s, (b i - a i) ^ 2`,
`P(|S - E[S]| ≥ t) < 2 exp(-2 t² / ∑ (b_i - a_i)²)`. -/
theorem hoeffding_abs_sum_sub_integral_ge_lt {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Finset ι} {X : ι → Ω → ℝ} {a b : ι → ℝ} {t : ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) (ht : 0 ≤ t)
    (hsum : 0 < ∑ i ∈ s, (b i - a i) ^ 2) :
    μ.real {ω | t ≤ |(∑ i ∈ s, X i ω) - ∫ ω', (∑ i ∈ s, X i ω') ∂μ|} <
      2 * Real.exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [sq, mul_zero, zero_div, Real.exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans_lt (by simp)
  · obtain ⟨hZ, hZ_eq, hc_eq⟩ := sum_centered_subgaussian h_indep h_meas h_mem
    simp_rw [hZ_eq]
    let Z : Ω → ℝ := fun ω ↦ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)
    have hint : ∀ i ∈ s, Integrable (X i) μ := fun i hi ↦
      Integrable.of_mem_Icc (a i) (b i) (h_meas i hi) (h_mem i hi)
    have hZ0 : ∫ ω, Z ω ∂μ = 0 := by
      dsimp only [Z]
      rw [integral_finsetSum (f := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂μ) s
        fun i hi ↦ (hint i hi).sub (integrable_const _)]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [integral_sub (hint i hi) (integrable_const _), integral_const]; simp
    have hnegZ0 : ∫ ω, (-Z) ω ∂μ = 0 := by simp [Pi.neg_apply, integral_neg, hZ0]
    have hc_pos : 0 < (((∑ i ∈ s, (‖b i - a i‖₊ / 2) ^ 2 : ℝ≥0)) : ℝ) := by rw [hc_eq]; positivity
    have h1 := measureReal_ge_lt_exp_of_hasSubgaussianMGF hZ hZ0 hc_pos ht_pos
    have h2 := measureReal_ge_lt_exp_of_hasSubgaussianMGF hZ.neg hnegZ0 hc_pos ht_pos
    have hexp : -t ^ 2 / (2 * (((∑ i ∈ s, (‖b i - a i‖₊ / 2) ^ 2 : ℝ≥0)) : ℝ)) =
        -2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2 := by rw [hc_eq]; field_simp [hsum.ne']; ring
    rw [hexp] at h1 h2
    have hsub : {ω | t ≤ |Z ω|} ⊆ {ω | t ≤ Z ω} ∪ {ω | t ≤ -Z ω} :=
      fun _ (hω : t ≤ |Z _|) ↦ le_abs.mp hω
    exact ((measureReal_mono hsub).trans
      (measureReal_union_le _ _)).trans_lt ((add_lt_add h1 h2).trans_eq (two_mul _).symm)

end Hoeffding

/-! ### 4. Exponential Borel–Cantelli Lemmas -/

section ExponentialBorelCantelli

/-- General exponential Borel–Cantelli lemma along an exponent sequence `N : ℕ → ℕ` with a
prefactor `M`: if `∑ exp(-C * N_i) < ∞` and `μ.real (Q i) ≤ M * exp(-C * N_i)` eventually, then
almost surely `ω ∉ Q i` for all sufficiently large `i`. -/
theorem ae_eventually_notMem_of_measureReal_le_mul_exp_neg_seq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Q : ℕ → Set Ω} {N : ℕ → ℕ} {M C : ℝ}
    (hsum : Summable (fun i ↦ Real.exp (-C * (N i : ℝ))))
    (hQ : ∀ᶠ i in atTop, μ.real (Q i) ≤ M * Real.exp (-C * (N i : ℝ))) :
    ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, ω ∉ Q i := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp hQ
  have hsum_shift : Summable (fun j ↦ μ.real (Q (j + k))) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun j ↦ hk (j + k) (Nat.le_add_left k j))
      ((hsum.mul_left M).comp_injective (add_left_injective k))
  exact ae_eventually_notMem
    ((tsum_measure_ne_top_iff_summable_measureReal Q).mpr ((summable_nat_add_iff k).mp hsum_shift))

/-- General exponential Borel–Cantelli lemma along an exponent sequence `N : ℕ → ℕ`: if
`∑ exp(-C * N_i) < ∞` and `μ.real (Q i) ≤ exp(-C * N_i)` eventually, then almost surely
`ω ∉ Q i` for all sufficiently large `i`. -/
theorem ae_eventually_notMem_of_measureReal_le_exp_neg_seq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Q : ℕ → Set Ω} {N : ℕ → ℕ} {C : ℝ}
    (hsum : Summable (fun i ↦ Real.exp (-C * (N i : ℝ))))
    (hQ : ∀ᶠ i in atTop, μ.real (Q i) ≤ Real.exp (-C * (N i : ℝ))) :
    ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, ω ∉ Q i :=
  ae_eventually_notMem_of_measureReal_le_mul_exp_neg_seq (M := 1) hsum
    (hQ.mono fun _ hi ↦ by simpa using hi)

/-- Almost-sure finiteness formulation of `ae_eventually_notMem_of_measureReal_le_exp_neg_seq`. -/
theorem ae_finite_of_measureReal_le_exp_neg_seq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Q : ℕ → Set Ω} {N : ℕ → ℕ} {C : ℝ}
    (hsum : Summable (fun i ↦ Real.exp (-C * (N i : ℝ))))
    (hQ : ∀ᶠ i in atTop, μ.real (Q i) ≤ Real.exp (-C * (N i : ℝ))) :
    ∀ᵐ ω ∂μ, {i : ℕ | ω ∈ Q i}.Finite := by
  refine (ae_eventually_notMem_of_measureReal_le_exp_neg_seq hsum hQ).mono fun ω hω ↦ ?_
  have hfin : {i : ℕ | ¬ ω ∉ Q i}.Finite :=
    Filter.eventually_cofinite.mp (Nat.cofinite_eq_atTop.symm ▸ hω)
  simpa using hfin

private lemma summable_exp_neg_mul_nat {C : ℝ} (hC : 0 < C) :
    Summable (fun n : ℕ ↦ Real.exp (-C * (n : ℝ))) := by
  rw [show (fun n : ℕ ↦ Real.exp (-C * (n : ℝ))) = fun n : ℕ ↦ (Real.exp (-C)) ^ n from
    funext fun n ↦ by rw [← Real.exp_nat_mul, mul_comm]]
  exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))

/-- Exponential Borel–Cantelli lemma: if `0 < C` and `μ.real (Q n) ≤ exp(-C * n)` eventually, then
almost surely `ω ∉ Q n` for all sufficiently large `n`. -/
theorem ae_eventually_notMem_of_measureReal_le_exp_neg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Q : ℕ → Set Ω} {C : ℝ} (hC : 0 < C)
    (hQ : ∀ᶠ n in atTop, μ.real (Q n) ≤ Real.exp (-C * (n : ℝ))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ Q n :=
  ae_eventually_notMem_of_measureReal_le_exp_neg_seq (N := id) (summable_exp_neg_mul_nat hC) hQ

/-- Almost-sure finiteness formulation of exponential Borel–Cantelli: if `0 < C` and
`μ.real (Q n) ≤ exp(-C * n)` eventually, then almost surely only finitely many `Q n` occur. -/
theorem ae_finite_of_measureReal_le_exp_neg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Q : ℕ → Set Ω} {C : ℝ} (hC : 0 < C)
    (hQ : ∀ᶠ n in atTop, μ.real (Q n) ≤ Real.exp (-C * (n : ℝ))) :
    ∀ᵐ ω ∂μ, {n : ℕ | ω ∈ Q n}.Finite :=
  ae_finite_of_measureReal_le_exp_neg_seq (N := id) (summable_exp_neg_mul_nat hC) hQ

end ExponentialBorelCantelli

/-! ### 5. Fixed-`n` Pointwise Concentration Tail Bounds -/

section PointwiseTails

private lemma sum_nonDiagSym2_eq_half {V : Type*} [Fintype V] [DecidableEq V]
    {f : V → V → ℝ} (hsym : ∀ u v, f u v = f v u) (hdiag : ∀ u, f u u = 0)
    {g : nonDiagSym2Finset V → ℝ}
    (hg : ∀ u v (h : s(u, v) ∈ nonDiagSym2Finset V), g ⟨s(u, v), h⟩ = f u v) :
    ∑ e : nonDiagSym2Finset V, g e = (∑ u : V, ∑ v : V, f u v) / 2 := by
  let S : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
  have hsum_S : ∑ u : V, ∑ v : V, f u v = ∑ p ∈ S, f p.1 p.2 := by
    rw [← Finset.sum_product']; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_
    have heq : p.1 = p.2 := by
      by_contra hne; exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    rw [heq, hdiag]
  have hmaps : ∀ p ∈ S, s(p.1, p.2) ∈ nonDiagSym2Finset V := fun p hp ↦ by
    rw [mem_nonDiagSym2Finset_iff, Sym2.mk_isDiag_iff]; exact (Finset.mem_filter.mp hp).2
  have hdouble : 2 * ∑ e : nonDiagSym2Finset V, g e = ∑ u : V, ∑ v : V, f u v := by
    rw [hsum_S, ← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_attach (nonDiagSym2Finset V),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := by rwa [mem_nonDiagSym2Finset_iff, Sym2.mk_isDiag_iff] at he
    have hfib : S.filter (fun p : V × V ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨x, y⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun ⟨_, h⟩ ↦ h,
        fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [huv, huv.symm]⟩
    rw [hfib, Finset.sum_pair (fun h ↦ huv (Prod.mk.inj h).1), hg u v he, hsym v u]; ring
  linarith

private def interIndicator {V : Type*} [DecidableEq V] (A B : Finset V) (u v : V) : ℝ :=
  if u = v then 0 else (if u ∈ A ∧ v ∈ B then 1 else 0) + (if v ∈ A ∧ u ∈ B then 1 else 0)

private lemma interIndicator_symm {V : Type*} [DecidableEq V] (A B : Finset V) (u v : V) :
    interIndicator A B u v = interIndicator A B v u := by
  by_cases huv : u = v <;> simp [interIndicator, huv, eq_comm, add_comm]

private lemma interIndicator_eval {V : Type*} [Fintype V] [DecidableEq V] (A B : Finset V)
    {g : V → V → ℝ} (hgg : IsGraphWeight g) :
    (∑ u : V, ∑ v : V, interIndicator A B u v * g u v) / 2 = interWeight g A B := by
  have h1 : ∀ u v : V, interIndicator A B u v * g u v =
      (if u ∈ A ∧ v ∈ B then g u v else 0) + (if v ∈ A ∧ u ∈ B then g u v else 0) := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp [interIndicator, hgg.diag u]
    · simp [interIndicator, huv, add_mul]
  have hrect : ∀ (X Y : Finset V) (h : V → V → ℝ),
      ∑ u : V, ∑ v : V, (if u ∈ X ∧ v ∈ Y then h u v else 0) = interWeight h X Y := fun X Y h ↦ by
    have hin : ∀ u : V, ∑ v : V, (if u ∈ X ∧ v ∈ Y then h u v else 0) =
        if u ∈ X then ∑ v ∈ Y, h u v else 0 := fun u ↦ by
      by_cases hu : u ∈ X <;> simp [hu, Finset.sum_ite_mem]
    simp_rw [hin]; rw [Finset.sum_ite_mem, Finset.univ_inter, interWeight_def]
  simp_rw [h1, Finset.sum_add_distrib]
  have hright : ∑ u : V, ∑ v : V, (if v ∈ A ∧ u ∈ B then g u v else 0) = interWeight g A B := by
    rw [Finset.sum_comm, hrect A B (fun x y ↦ g y x), interWeight_def, interWeight_def]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hgg.symm y x
  rw [hrect A B g, hright]; ring

private lemma sum_interIndicator_div_two_le {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Finset V) :
    (∑ u : V, ∑ v : V, interIndicator A B u v) / 2 ≤ (A.card : ℝ) * (B.card : ℝ) := by
  have hsum : ∑ u : V, ∑ v : V, interIndicator A B u v =
      ∑ u : V, ∑ v : V, interIndicator A B u v * simpleGraphWeight (⊤ : SimpleGraph V) u v :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      by_cases huv : u = v
      · subst huv; simp [interIndicator]
      · rw [simpleGraphWeight_eq_ite]; simp [huv]
  rw [hsum, interIndicator_eval A B (isGraphWeight_simpleGraphWeight ⊤), interWeight_def]
  exact (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
    show simpleGraphWeight (⊤ : SimpleGraph V) u v ≤ (1 : ℝ) by
      rw [simpleGraphWeight_eq_ite]; split_ifs <;> norm_num).trans_eq (by simp)

private lemma sum_interIndicator_sq_div_two_le {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Finset V) :
    (∑ u : V, ∑ v : V, (interIndicator A B u v) ^ 2) / 2 ≤ 2 * (A.card : ℝ) * (B.card : ℝ) := by
  have hle : ∑ u : V, ∑ v : V, (interIndicator A B u v) ^ 2 ≤
      ∑ u : V, ∑ v : V, 2 * interIndicator A B u v :=
    Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ by
      simp only [interIndicator]; split_ifs <;> norm_num
  simp_rw [← Finset.mul_sum] at hle; linarith [sum_interIndicator_div_two_le A B]

private lemma interIndicator_tail {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → V → ℝ} (hgw : IsGraphWeight w) (hw1 : ∀ u v, w u v ≤ 1)
    (A B : Finset V) {V_max E_bound : ℝ} (t : ℝ)
    (hV_le : (∑ u : V, ∑ v : V, (interIndicator A B u v) ^ 2) / 2 ≤ V_max)
    (hV_pos : 0 < V_max) (hE : E_bound * V_max ≤ 2 * t ^ 2) (ht : 0 ≤ t) :
    (correspondingRandomGraph w hgw.symm hgw.nonneg hw1).real
      {G : SimpleGraph V | t ≤ |interWeight (simpleGraphWeight G) A B - interWeight w A B|} ≤
        2 * Real.exp (-E_bound) := by
  classical
  let p := correspondingRandomEdgeProb w hgw.symm hgw.nonneg hw1
  let μ₀ := inhomogeneousRandomMeasure V p
  change μ₀.real {G | t ≤ |interWeight (simpleGraphWeight G) A B - interWeight w A B|} ≤ _
  let F : Sym2 V → ℝ := Sym2.lift ⟨interIndicator A B, interIndicator_symm A B⟩
  let X : nonDiagSym2Finset V → SimpleGraph V → ℝ := fun e G ↦
    let _ := Classical.propDecidable (e.1 ∈ G.edgeSet); if e.1 ∈ G.edgeSet then F e.1 else 0
  have hF_nn : ∀ e : Sym2 V, 0 ≤ F e := fun e ↦ by
    induction e using Sym2.ind with | _ u v =>
    simp only [F, Sym2.lift_mk, interIndicator]; split_ifs <;> norm_num
  have hX_sum : ∀ G : SimpleGraph V, ∑ e : nonDiagSym2Finset V, X e G =
      interWeight (simpleGraphWeight G) A B := fun G ↦
    (sum_nonDiagSym2_eq_half
      (fun u v ↦ by rw [interIndicator_symm A B u v, (isGraphWeight_simpleGraphWeight G).symm u v])
      (fun u ↦ by simp [interIndicator])
      (fun u v _ ↦ by simp [X, F, mem_edgeSet, simpleGraphWeight_eq_ite, mul_ite])).trans
        (interIndicator_eval A B (isGraphWeight_simpleGraphWeight G))
  have hX_int : ∫ G, (∑ e : nonDiagSym2Finset V, X e G) ∂μ₀ = interWeight w A B := by
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    refine (sum_nonDiagSym2_eq_half (fun u v ↦ by rw [interIndicator_symm A B u v, hgw.symm u v])
      (fun u ↦ by simp [interIndicator]) fun u v he ↦ ?_).trans (interIndicator_eval A B hgw)
    have hind : X ⟨s(u, v), he⟩ =
        ({G : SimpleGraph V | s(u, v) ∈ G.edgeSet}).indicator (fun _ ↦ F s(u, v)) := by
      ext G; by_cases h : G.Adj u v <;> simp [X, h]
    rw [hind, integral_indicator_const _ (Set.toFinite _).measurableSet,
      inhomogeneousRandomMeasure_real_edge_mem p (mem_nonDiagSym2Finset_iff.mp he),
      smul_eq_mul, mul_comm]; simp [F, p]
  have hsq_sum : ∑ e : nonDiagSym2Finset V, (F e.1 - 0) ^ 2 =
      (∑ u : V, ∑ v : V, (interIndicator A B u v) ^ 2) / 2 :=
    sum_nonDiagSym2_eq_half (fun u v ↦ by rw [interIndicator_symm A B u v])
      (fun u ↦ by simp [interIndicator]) (fun u v _ ↦ by simp [F])
  rw [show {G : SimpleGraph V | t ≤ |interWeight (simpleGraphWeight G) A B - interWeight w A B|} =
      {G | t ≤ |(∑ e : nonDiagSym2Finset V, X e G) -
        ∫ G', (∑ e : nonDiagSym2Finset V, X e G') ∂μ₀|} by
    ext G; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← hX_sum G, ← hX_int]]
  have hhf := hoeffding_abs_sum_sub_integral_ge_le
    (iIndepFun_edgeIndicator_inhomogeneousRandomMeasure p (fun e ↦ F e.1))
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable) (s := Finset.univ) (a := fun _ ↦ 0)
    (b := fun e ↦ F e.1) (fun e _ ↦ Filter.Eventually.of_forall fun G ↦ by
      dsimp only [X]; rw [Set.mem_Icc]; split_ifs
      · exact ⟨hF_nn e.1, le_rfl⟩
      · exact ⟨le_rfl, hF_nn e.1⟩) ht
  by_cases h0 : ∑ e : nonDiagSym2Finset V, (F e.1 - 0) ^ 2 = 0
  · have hF0 : ∀ e : nonDiagSym2Finset V, F e.1 = 0 := fun e ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 e (mem_univ e)))
    have hX0 : ∀ G : SimpleGraph V, ∑ e : nonDiagSym2Finset V, X e G = 0 := fun G ↦
      Finset.sum_eq_zero fun e _ ↦ by simp [X, hF0 e]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hE0 : E_bound ≤ 0 := nonpos_of_mul_nonpos_left (hE.trans_eq (by ring)) hV_pos
      have hexp1 : (1 : ℝ) ≤ Real.exp (-E_bound) := Real.one_le_exp (neg_nonneg.mpr hE0)
      exact (measureReal_mono (Set.subset_univ _)).trans (by simp; linarith)
    · rw [show {G : SimpleGraph V | t ≤ |(∑ e : nonDiagSym2Finset V, X e G) -
          ∫ G', (∑ e : nonDiagSym2Finset V, X e G') ∂μ₀|} = ∅ by
        ext G; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        simp_rw [hX0]; simpa using ht_pos, measureReal_empty]; positivity
  · have hpos : 0 < ∑ e : nonDiagSym2Finset V, (F e.1 - 0) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm h0)
    have hexp_le : -2 * t ^ 2 / ∑ e : nonDiagSym2Finset V, (F e.1 - 0) ^ 2 ≤ -E_bound := by
      have h1 : E_bound ≤ 2 * t ^ 2 / V_max := (le_div_iff₀ hV_pos).mpr hE
      have h2 : 2 * t ^ 2 / V_max ≤ 2 * t ^ 2 / ∑ e : nonDiagSym2Finset V, (F e.1 - 0) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) hpos (hsq_sum.trans_le hV_le)
      simp only [neg_mul, neg_div, neg_le_neg_iff]; exact h1.trans h2
    exact hhf.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))

private lemma measureReal_exists_and_le_card_mul {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {C : ι → Prop} {P : ι → Ω → Prop} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i : ι, C i → μ.real {ω | P i ω} ≤ B) :
    μ.real {ω | ∃ i : ι, C i ∧ P i ω} ≤ (Fintype.card ι : ℝ) * B := by
  have hsub : {ω | ∃ i : ι, C i ∧ P i ω} ⊆
      ⋃ i ∈ (Finset.univ : Finset ι), {ω | C i ∧ P i ω} := fun _ ⟨i, hi⟩ ↦
    Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩
  have hterm : ∀ i : ι, μ.real {ω | C i ∧ P i ω} ≤ B := fun i ↦ by
    by_cases hCi : C i
    · exact (measureReal_mono (s₁ := {ω | C i ∧ P i ω}) (s₂ := {ω | P i ω})
        (fun _ hω ↦ hω.2) (measure_ne_top _ _)).trans (h i hCi)
    · rw [show {ω | C i ∧ P i ω} = ∅ by ext ω; simp [hCi], measureReal_empty]; exact hB
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp [nsmul_eq_mul])

/-- Fixed-`n` total-edge concentration tail bound for the corresponding random graph of a
loop-free `d`-regular `[0, 1]`-weighted graph on `n` vertices. -/
theorem measureReal_abs_edgeSet_ncard_sub_ge_le {V : Type*} [Fintype V] {w : V → V → ℝ}
    {n : ℕ} {d : ℝ} (hcard : Fintype.card V = n) (hgw : IsGraphWeight w)
    (hreg : IsRegularWeight w d) (hw1 : ∀ u v, w u v ≤ 1) (hd : 0 < d) :
    (correspondingRandomGraph w hgw.symm hgw.nonneg hw1).real
      {G : SimpleGraph V | Real.sqrt (Real.sqrt (n : ℝ) / d) * (d * (n : ℝ) / 2) ≤
        |(G.edgeSet.ncard : ℝ) - d * (n : ℝ) / 2|} ≤ 2 * Real.exp (-Real.sqrt (n : ℝ) * d) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0; simp only [Nat.cast_zero, Real.sqrt_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hset : {G : SimpleGraph V | Real.sqrt (Real.sqrt (n : ℝ) / d) * (d * (n : ℝ) / 2) ≤
        |(G.edgeSet.ncard : ℝ) - d * (n : ℝ) / 2|} =
        {G | Real.sqrt (Real.sqrt (n : ℝ) / d) * (d * (n : ℝ)) ≤
          |interWeight (simpleGraphWeight G) Finset.univ Finset.univ -
            interWeight w Finset.univ Finset.univ|} := by
      ext G; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      have hG : (G.edgeSet.ncard : ℝ) = interWeight (simpleGraphWeight G) univ univ / 2 := by
        rw [← totalWeight_simpleGraphWeight, totalWeight_def, subsetWeight_def]
      have hw : d * (n : ℝ) / 2 = interWeight w univ univ / 2 := by
        rw [← subsetWeight_def, ← totalWeight_def, totalWeight_of_isRegularWeight hreg, hcard]
      rw [hG, hw, show interWeight (simpleGraphWeight G) univ univ / 2 -
          interWeight w univ univ / 2 = (interWeight (simpleGraphWeight G) univ univ -
            interWeight w univ univ) / 2 by ring, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
        show d * (n : ℝ) = 2 * (interWeight w univ univ / 2) by linarith]
      constructor <;> intro h <;> linarith
    rw [hset]
    have hV : (∑ u : V, ∑ v : V, (interIndicator univ univ u v) ^ 2) / 2 ≤ 2 * (n : ℝ) ^ 2 := by
      have h1 := sum_interIndicator_sq_div_two_le (Finset.univ : Finset V) univ
      rw [Finset.card_univ, hcard] at h1; nlinarith
    have hE : (Real.sqrt (n : ℝ) * d) * (2 * (n : ℝ) ^ 2) ≤
        2 * (Real.sqrt (Real.sqrt (n : ℝ) / d) * (d * (n : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hd.ne']; ring_nf; rfl
    simpa [neg_mul] using interIndicator_tail hgw hw1 univ univ
      (Real.sqrt (Real.sqrt (n : ℝ) / d) * (d * (n : ℝ))) hV (by positivity) hE (by positivity)

/-- Fixed-`n` balanced-cut concentration tail bound for the corresponding random graph of an
`(n, d, λ)`-weighted graph with weights in `[0, 1]` and `λ < d`. -/
theorem measureReal_exists_abs_interedges_compl_sub_ge_le {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → V → ℝ} {n k : ℕ} {d lam : ℝ}
    (hnd : IsNDLambdaGraph w n d lam) (hw1 : ∀ u v, w u v ≤ 1)
    (hd : 0 < d) (hlam : lam < d) (hk : 1 ≤ k) :
    (correspondingRandomGraph w hnd.isGraphWeight.symm hnd.isGraphWeight.nonneg hw1).real
      {G : SimpleGraph V | let _ := Classical.decRel G.Adj
        ∃ A : Finset V, n ≤ k * A.card ∧ k * A.card ≤ (k - 1) * n ∧
          Real.sqrt (Real.sqrt (n : ℝ) / d) * interWeight w A Aᶜ ≤
            |(#(G.interedges A Aᶜ) : ℝ) - interWeight w A Aᶜ|} ≤
        2 * (2 : ℝ) ^ n *
          Real.exp (-2 * (1 - lam / d) ^ 2 / (k : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * d)) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0; simp only [pow_zero, mul_one, Nat.cast_zero, Real.sqrt_zero, zero_mul, mul_zero,
      Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    simp_rw [← and_assoc, ← interWeight_simpleGraphWeight]
    rw [show 2 * (2 : ℝ) ^ n *
        Real.exp (-2 * (1 - lam / d) ^ 2 / (k : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * d)) =
        (Fintype.card (Finset V) : ℝ) *
          (2 * Real.exp (-(2 * (1 - lam / d) ^ 2 / (k : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * d)))) by
      rw [Fintype.card_finset, hnd.card_eq]; push_cast; ring_nf]
    refine measureReal_exists_and_le_card_mul (by positivity) fun A ⟨hA1, hA2⟩ ↦ ?_
    have hA_pos : 0 < A.card := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hA1; omega
    have hAc_pos : A.card < n :=
      lt_of_mul_lt_mul_left' (by nlinarith [Nat.sub_add_cancel hk] : k * A.card < k * n)
    have ha_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA_pos
    have hb_pos : (0 : ℝ) < (n : ℝ) - A.card := sub_pos.mpr (by exact_mod_cast hAc_pos)
    have hV : (∑ u : V, ∑ v : V, (interIndicator A Aᶜ u v) ^ 2) / 2 ≤
        (A.card : ℝ) * ((n : ℝ) - A.card) := by
      have hpt : ∀ u v : V, (interIndicator A Aᶜ u v) ^ 2 = interIndicator A Aᶜ u v := fun u v ↦ by
        simp only [interIndicator, Finset.mem_compl]; split_ifs <;> norm_num at *; tauto
      simp_rw [hpt]
      have hcompl : (Aᶜ.card : ℝ) = (n : ℝ) - A.card := by
        rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ A), hnd.card_eq]
      exact (sum_interIndicator_div_two_le A Aᶜ).trans_eq (by rw [hcompl])
    have ha_ge : (n : ℝ) / (k : ℝ) ≤ A.card := by
      rw [div_le_iff₀ hk_pos, mul_comm]; exact_mod_cast hA1
    have hb_ge : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) - A.card := by
      rw [div_le_iff₀ hk_pos]; have hcast := Nat.cast_le (α := ℝ).mpr hA2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one] at hcast; linarith
    have hab_ge : (n : ℝ) ^ 2 / (k : ℝ) ^ 2 ≤ (A.card : ℝ) * ((n : ℝ) - A.card) := by
      rw [show (n : ℝ) ^ 2 / (k : ℝ) ^ 2 = ((n : ℝ) / (k : ℝ)) * ((n : ℝ) / (k : ℝ)) by ring]
      exact mul_le_mul ha_ge hb_ge (by positivity) ha_pos.le
    have hlow := hnd.interWeight_compl_ge hn A
    have hlow_nn : 0 ≤ (d - lam) * (A.card : ℝ) * ((n : ℝ) - A.card) / (n : ℝ) := by
      have : 0 < d - lam := sub_pos.mpr hlam; positivity
    have hE : (2 * (1 - lam / d) ^ 2 / (k : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * d)) *
        ((A.card : ℝ) * ((n : ℝ) - A.card)) ≤
          2 * (Real.sqrt (Real.sqrt (n : ℝ) / d) * interWeight w A Aᶜ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc (2 * (1 - lam / d) ^ 2 / (k : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * d)) *
            ((A.card : ℝ) * ((n : ℝ) - A.card))
          = (2 * (Real.sqrt (n : ℝ) / d) * ((d - lam) / (n : ℝ)) ^ 2 *
              ((A.card : ℝ) * ((n : ℝ) - A.card))) * ((n : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
            field_simp [hd.ne', hn_pos.ne', hk_pos.ne']
        _ ≤ (2 * (Real.sqrt (n : ℝ) / d) * ((d - lam) / (n : ℝ)) ^ 2 *
              ((A.card : ℝ) * ((n : ℝ) - A.card))) * ((A.card : ℝ) * ((n : ℝ) - A.card)) :=
            mul_le_mul_of_nonneg_left hab_ge (by positivity)
        _ = 2 * (Real.sqrt (n : ℝ) / d *
              ((d - lam) * (A.card : ℝ) * ((n : ℝ) - A.card) / (n : ℝ)) ^ 2) := by ring
        _ ≤ 2 * (Real.sqrt (n : ℝ) / d * (interWeight w A Aᶜ) ^ 2) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlow_nn hlow 2) (by positivity))
            (by positivity)
    exact interIndicator_tail hnd.isGraphWeight hw1 A Aᶜ
      (Real.sqrt (Real.sqrt (n : ℝ) / d) * interWeight w A Aᶜ) hV (mul_pos ha_pos hb_pos) hE
      (mul_nonneg (Real.sqrt_nonneg _) (interWeight_nonneg hnd.isGraphWeight.nonneg A Aᶜ))

/-- Fixed-`n` large-set degree-sum concentration tail bound for the corresponding random graph of a
loop-free `d`-regular `[0, 1]`-weighted graph on `n` vertices. -/
theorem measureReal_exists_abs_sum_degree_sub_ge_le {V : Type*} [Fintype V]
    {w : V → V → ℝ} {n k : ℕ} {d : ℝ}
    (hcard : Fintype.card V = n) (hgw : IsGraphWeight w) (hreg : IsRegularWeight w d)
    (hw1 : ∀ u v, w u v ≤ 1) (hd : 0 < d) (hk : 1 ≤ k) :
    (correspondingRandomGraph w hgw.symm hgw.nonneg hw1).real
      {G : SimpleGraph V | let _ := Classical.decRel G.Adj
        ∃ A : Finset V, n ≤ k * A.card ∧
          Real.sqrt (Real.sqrt (n : ℝ) / d) * (∑ v ∈ A, weightedDegree w v) ≤
            |(∑ v ∈ A, (G.degree v : ℝ)) - ∑ v ∈ A, weightedDegree w v|} ≤
        2 * (2 : ℝ) ^ n * Real.exp (-(1 / (2 * (k : ℝ))) * (Real.sqrt (n : ℝ) * d)) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0; simp only [pow_zero, mul_one, Nat.cast_zero, Real.sqrt_zero, zero_mul, mul_zero,
      Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    rw [show 2 * (2 : ℝ) ^ n * Real.exp (-(1 / (2 * (k : ℝ))) * (Real.sqrt (n : ℝ) * d)) =
        (Fintype.card (Finset V) : ℝ) *
          (2 * Real.exp (-((1 / (2 * (k : ℝ))) * (Real.sqrt (n : ℝ) * d)))) by
      rw [Fintype.card_finset, hcard]; push_cast; ring_nf]
    refine measureReal_exists_and_le_card_mul (by positivity) fun A hA1 ↦ ?_
    have hA_pos : 0 < A.card := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hA1; omega
    have ha_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA_pos
    have hV : (∑ u : V, ∑ v : V, (interIndicator A univ u v) ^ 2) / 2 ≤ 4 * A.card * n := by
      have h1 := sum_interIndicator_sq_div_two_le A Finset.univ
      rw [Finset.card_univ, hcard] at h1; nlinarith
    have hdeg_sum : ∑ v ∈ A, weightedDegree w v = d * (A.card : ℝ) := by simp [hreg.2, mul_comm]
    have ha_ge : (n : ℝ) / (k : ℝ) ≤ A.card := by
      rw [div_le_iff₀ hk_pos, mul_comm]; exact_mod_cast hA1
    have hE : ((1 / (2 * (k : ℝ))) * (Real.sqrt (n : ℝ) * d)) * (4 * (A.card : ℝ) * (n : ℝ)) ≤
        2 * (Real.sqrt (Real.sqrt (n : ℝ) / d) * ∑ v ∈ A, weightedDegree w v) ^ 2 := by
      rw [hdeg_sum, mul_pow, Real.sq_sqrt (by positivity)]
      calc ((1 / (2 * (k : ℝ))) * (Real.sqrt (n : ℝ) * d)) * (4 * (A.card : ℝ) * (n : ℝ))
          = (2 * Real.sqrt (n : ℝ) * d * (A.card : ℝ)) * ((n : ℝ) / (k : ℝ)) := by
            field_simp [hk_pos.ne']; ring
        _ ≤ (2 * Real.sqrt (n : ℝ) * d * (A.card : ℝ)) * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_left ha_ge (by positivity)
        _ = 2 * (Real.sqrt (n : ℝ) / d * (d * (A.card : ℝ)) ^ 2) := by field_simp [hd.ne']
    have hset : {G : SimpleGraph V |
        Real.sqrt (Real.sqrt (n : ℝ) / d) * (∑ v ∈ A, weightedDegree w v) ≤
          |(∑ v ∈ A, (G.degree v : ℝ)) - ∑ v ∈ A, weightedDegree w v|} =
        {G | Real.sqrt (Real.sqrt (n : ℝ) / d) * (∑ v ∈ A, weightedDegree w v) ≤
          |interWeight (simpleGraphWeight G) A Finset.univ - interWeight w A Finset.univ|} := by
      ext G; simp only [Set.mem_ofPred_eq, ← interWeight_univ_right]
      rw [Finset.sum_congr rfl fun v _ ↦ (weightedDegree_simpleGraphWeight G v).symm,
        ← interWeight_univ_right (simpleGraphWeight G)]
    rw [hset]
    exact interIndicator_tail hgw hw1 A univ
      (Real.sqrt (Real.sqrt n / d) * ∑ v ∈ A, weightedDegree w v)
      hV (by positivity) hE (by rw [hdeg_sum]; positivity)

/-- Uniform additive `interedges` concentration tail bound across all subset pairs `A, B ⊆ V`
(used in the zero-gap regime): for `1 ≤ n`, `0 ≤ d`, and `0 ≤ η`,
`P(∃ A B, |#(G.interedges A B) - e_w(A, B)| ≥ η d n) ≤ 2 * 4^n * exp(-η² d² / 2)`. -/
theorem measureReal_exists_abs_interedges_sub_ge_le {V : Type*} [Fintype V]
    {w : V → V → ℝ} {n : ℕ} {d η : ℝ}
    (hcard : Fintype.card V = n) (hgw : IsGraphWeight w) (hw1 : ∀ u v, w u v ≤ 1)
    (hn : 1 ≤ n) (hd : 0 ≤ d) (hη : 0 ≤ η) :
    (correspondingRandomGraph w hgw.symm hgw.nonneg hw1).real
      {G : SimpleGraph V | let _ := Classical.decRel G.Adj
        ∃ A B : Finset V,
          η * (d * (n : ℝ)) ≤ |(#(G.interedges A B) : ℝ) - interWeight w A B|} ≤
        2 * (4 : ℝ) ^ n * Real.exp (-η ^ 2 * d ^ 2 / 2) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hprod_eq : {G : SimpleGraph V | ∃ A B : Finset V,
      η * (d * (n : ℝ)) ≤ |(#(G.interedges A B) : ℝ) - interWeight w A B|} =
      {G : SimpleGraph V | ∃ p : Finset V × Finset V, True ∧
        η * (d * (n : ℝ)) ≤
          |interWeight (simpleGraphWeight G) p.1 p.2 - interWeight w p.1 p.2|} := by
    ext G; simp [Prod.exists, interWeight_simpleGraphWeight]
  rw [hprod_eq, show 2 * (4 : ℝ) ^ n * Real.exp (-η ^ 2 * d ^ 2 / 2) =
      (Fintype.card (Finset V × Finset V) : ℝ) * (2 * Real.exp (-(η ^ 2 * d ^ 2 / 2))) by
    rw [Fintype.card_prod, Fintype.card_finset, hcard]; push_cast
    rw [show (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n by rw [← mul_pow]; norm_num]; ring_nf]
  refine measureReal_exists_and_le_card_mul (by positivity) fun ⟨A, B⟩ _ ↦ ?_
  have hV : (∑ u : V, ∑ v : V, (interIndicator A B u v) ^ 2) / 2 ≤ 2 * (n : ℝ) ^ 2 := by
    have hA : (A.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ A).trans_eq hcard
    have hB : (B.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ B).trans_eq hcard
    have hprod : (A.card : ℝ) * (B.card : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
      mul_le_mul hA hB (by positivity) (by positivity)
    linarith [sum_interIndicator_sq_div_two_le A B, show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]
  have hE : (η ^ 2 * d ^ 2 / 2) * (2 * (n : ℝ) ^ 2) ≤ 2 * (η * (d * (n : ℝ))) ^ 2 := by
    nlinarith [sq_nonneg (η * (d * (n : ℝ)))]
  exact interIndicator_tail hgw hw1 A B (η * (d * (n : ℝ))) hV (by positivity) hE (by positivity)

end PointwiseTails

/-! ### 6. Sequence Almost-Sure Concentration Lemmas -/

section SequenceConcentration

private lemma eventually_two_mul_two_pow_mul_exp_le {d : ℕ → ℝ}
    (hd : Tendsto (fun n ↦ d n / Real.sqrt (n : ℝ)) atTop atTop) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∀ᶠ (n : ℕ) in atTop,
      2 * (2 : ℝ) ^ n * Real.exp (-C₀ * (Real.sqrt (n : ℝ) * d n)) ≤ Real.exp (-(n : ℝ)) := by
  filter_upwards [eventually_ge_atTop 1, hd.eventually_ge_atTop ((Real.log 2 + 2) / C₀)]
    with n hn hdn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hdn_ge : (Real.log 2 + 2) * Real.sqrt (n : ℝ) ≤ C₀ * d n := by
    have h1 := mul_le_mul_of_nonneg_left hdn hC₀.le
    rw [mul_div_cancel₀ _ hC₀.ne', ← mul_div_assoc] at h1; exact (le_div_iff₀ hsqrt_pos).mp h1
  have hprod_ge : (Real.log 2 + 2) * (n : ℝ) ≤ C₀ * (Real.sqrt (n : ℝ) * d n) := by
    calc (Real.log 2 + 2) * (n : ℝ)
        = (Real.log 2 + 2) * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
          rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
      _ ≤ C₀ * d n * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right hdn_ge hsqrt_pos.le
      _ = C₀ * (Real.sqrt (n : ℝ) * d n) := by ring
  rw [show 2 * (2 : ℝ) ^ n = Real.exp (Real.log 2 + (n : ℝ) * Real.log 2) by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity)], ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlog2 : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp (by positivity)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private lemma ae_eventually_notMem_preimage_of_tail
    {V : ℕ → Type*} [∀ n, Finite (V n)] {d : ℕ → ℝ}
    (hd : Tendsto (fun n ↦ d n / Real.sqrt (n : ℝ)) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H' : ∀ n, Ω → SimpleGraph (V n)} (hH'_meas : ∀ n, Measurable (H' n))
    {μ₀ : ∀ n, Measure (SimpleGraph (V n))} (hH'_law : ∀ n, μ.map (H' n) = μ₀ n)
    {S : ∀ n, Set (SimpleGraph (V n))} {C₀ : ℝ} (hC₀ : 0 < C₀)
    (htail : ∀ᶠ n in atTop, 0 < n → 0 < d n →
      (μ₀ n).real (S n) ≤ 2 * (2 : ℝ) ^ n * Real.exp (-C₀ * (Real.sqrt (n : ℝ) * d n))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, H' n ω ∉ S n := by
  have hQ : ∀ᶠ n in atTop, μ.real (H' n ⁻¹' S n) ≤ Real.exp (-1 * (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1, hd.eventually_ge_atTop 1, htail,
      eventually_two_mul_two_pow_mul_exp_le hd hC₀] with n hn hdn ht hexp
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hdn_pos : 0 < d n := by
      have := mul_le_mul_of_nonneg_right hdn hsqrt_pos.le
      rw [div_mul_cancel₀ _ hsqrt_pos.ne'] at this; linarith
    have : Countable (V n) := Finite.to_countable
    have hmap : μ.real (H' n ⁻¹' S n) = (μ₀ n).real (S n) := by
      rw [measureReal_def, ← Measure.map_apply (hH'_meas n) (S n).toFinite.measurableSet,
        hH'_law n, ← measureReal_def]
    rw [neg_one_mul]; exact (hmap.trans_le (ht hn hdn_pos)).trans hexp
  exact ae_eventually_notMem_of_measureReal_le_exp_neg zero_lt_one hQ

/-- Almost-sure eventual concentration of total edges along a sequence of loop-free `d_n`-regular
`[0, 1]`-weighted graphs on `n` vertices with `d_n = ω(√n)`. -/
theorem ae_eventually_abs_edgeSet_ncard_sub_lt_of_isRegularWeight
    {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {w : ∀ n, V n → V n → ℝ} {d : ℕ → ℝ}
    (hcard : ∀ n, Fintype.card (V n) = n) (hgw : ∀ n, IsGraphWeight (w n))
    (hreg : ∀ n, IsRegularWeight (w n) (d n)) (hw1 : ∀ n u v, w n u v ≤ 1)
    (hd : Tendsto (fun n ↦ d n / Real.sqrt (n : ℝ)) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H' : ∀ n, Ω → SimpleGraph (V n)} (hH'_meas : ∀ n, Measurable (H' n))
    (hH'_law : ∀ n, μ.map (H' n) =
      correspondingRandomGraph (w n) (hgw n).symm (hgw n).nonneg (hw1 n)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |((H' n ω).edgeSet.ncard : ℝ) - d n * (n : ℝ) / 2| <
        Real.sqrt (Real.sqrt (n : ℝ) / d n) * (d n * (n : ℝ) / 2) := by
  have hae := ae_eventually_notMem_preimage_of_tail hd hH'_meas hH'_law zero_lt_one
    (S := fun n ↦ {G : SimpleGraph (V n) |
      Real.sqrt (Real.sqrt (n : ℝ) / d n) * (d n * (n : ℝ) / 2) ≤
        |(G.edgeSet.ncard : ℝ) - d n * (n : ℝ) / 2|})
    (Filter.Eventually.of_forall fun n _ hdn_pos ↦ by
      have ht := measureReal_abs_edgeSet_ncard_sub_ge_le (hcard n) (hgw n) (hreg n) (hw1 n) hdn_pos
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      rw [show -Real.sqrt (n : ℝ) * d n = -1 * (Real.sqrt (n : ℝ) * d n) by ring] at ht
      exact ht.trans (by nlinarith [Real.exp_pos (-1 * (Real.sqrt (n : ℝ) * d n))]))
  exact hae.mono fun _ hω ↦ hω.mono fun _ hn ↦ not_le.mp hn

/-- Almost-sure eventual concentration of total edges along a sequence of `(n, d_n, λ_n)`-weighted
graphs with `[0, 1]` weights and `d_n = ω(√n)`. -/
theorem ae_eventually_abs_edgeSet_ncard_sub_lt
    {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {w : ∀ n, V n → V n → ℝ} {d lam : ℕ → ℝ}
    (hnd : ∀ n, IsNDLambdaGraph (w n) n (d n) (lam n)) (hw1 : ∀ n u v, w n u v ≤ 1)
    (hd : Tendsto (fun n ↦ d n / Real.sqrt (n : ℝ)) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H' : ∀ n, Ω → SimpleGraph (V n)} (hH'_meas : ∀ n, Measurable (H' n))
    (hH'_law : ∀ n, μ.map (H' n) =
      correspondingRandomGraph (w n) (hnd n).isGraphWeight.symm
        (hnd n).isGraphWeight.nonneg (hw1 n)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |((H' n ω).edgeSet.ncard : ℝ) - d n * (n : ℝ) / 2| <
        Real.sqrt (Real.sqrt (n : ℝ) / d n) * (d n * (n : ℝ) / 2) :=
  ae_eventually_abs_edgeSet_ncard_sub_lt_of_isRegularWeight
    (fun n ↦ (hnd n).card_eq) (fun n ↦ (hnd n).isGraphWeight) (fun n ↦ (hnd n).isRegularWeight)
    hw1 hd hH'_meas hH'_law

/-- Almost-sure eventual uniform concentration of balanced cuts `|A| ∈ [n/k, (k-1)n/k]` along a
sequence of `(n, d_n, λ_n)`-weighted graphs with `[0, 1]` weights, `d_n = ω(√n)`, and
`limsup (λ_n / d_n) < 1`. -/
theorem ae_eventually_abs_interedges_compl_sub_lt
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {w : ∀ n, V n → V n → ℝ} {d lam : ℕ → ℝ} {k : ℕ}
    (hnd : ∀ n, IsNDLambdaGraph (w n) n (d n) (lam n)) (hw1 : ∀ n u v, w n u v ≤ 1)
    (hd : Tendsto (fun n ↦ d n / Real.sqrt (n : ℝ)) atTop atTop)
    (hgap : limsup (fun n ↦ ((lam n / d n : ℝ) : EReal)) atTop < 1) (hk : 1 ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H' : ∀ n, Ω → SimpleGraph (V n)} (hH'_meas : ∀ n, Measurable (H' n))
    (hH'_law : ∀ n, μ.map (H' n) =
      correspondingRandomGraph (w n) (hnd n).isGraphWeight.symm
        (hnd n).isGraphWeight.nonneg (hw1 n)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ A : Finset (V n),
      n ≤ k * A.card → k * A.card ≤ (k - 1) * n →
        let _ := Classical.decRel (H' n ω).Adj
        |(#((H' n ω).interedges A Aᶜ) : ℝ) - interWeight (w n) A Aᶜ| <
          Real.sqrt (Real.sqrt (n : ℝ) / d n) * interWeight (w n) A Aᶜ := by
  classical
  obtain ⟨x, hx_gt, hx_lt⟩ := exists_between hgap
  lift x to ℝ using ⟨ne_top_of_lt hx_lt, fun h ↦ not_lt_bot (h ▸ hx_gt)⟩
  have hx1 : x < 1 := by exact_mod_cast hx_lt
  have hev_ratio : ∀ᶠ n in atTop, lam n / d n ≤ x := by
    rw [Filter.limsup_eq] at hx_gt; obtain ⟨b, hb_ev, hb_lt⟩ := sInf_lt_iff.mp hx_gt
    exact hb_ev.mono fun n hn ↦ EReal.coe_le_coe_iff.mp (hn.trans hb_lt.le)
  let C₀ : ℝ := 2 * (1 - x) ^ 2 / (k : ℝ) ^ 2
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hae := ae_eventually_notMem_preimage_of_tail hd hH'_meas hH'_law (C₀ := C₀) (by positivity)
    (S := fun n ↦ {G : SimpleGraph (V n) | let _ := Classical.decRel G.Adj
      ∃ A : Finset (V n), n ≤ k * A.card ∧ k * A.card ≤ (k - 1) * n ∧
        Real.sqrt (Real.sqrt (n : ℝ) / d n) * interWeight (w n) A Aᶜ ≤
          |(#(G.interedges A Aᶜ) : ℝ) - interWeight (w n) A Aᶜ|})
    (hev_ratio.mono fun n hrat hn hdn_pos ↦ by
      have ht := measureReal_exists_abs_interedges_compl_sub_ge_le (hnd n) (hw1 n)
        hdn_pos ((div_lt_one hdn_pos).mp (hrat.trans_lt hx1)) hk
      have hcoef : C₀ ≤ 2 * (1 - lam n / d n) ^ 2 / (k : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1mx.le (by linarith) 2) (by positivity))
          (by positivity)
      have hexp_mono :
          -2 * (1 - lam n / d n) ^ 2 / (k : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * d n) ≤
            -C₀ * (Real.sqrt (n : ℝ) * d n) := by
        simp only [neg_mul, neg_div, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_right hcoef (mul_nonneg (Real.sqrt_nonneg _) hdn_pos.le)
      exact ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_mono) (by positivity)))
  refine hae.mono fun ω hω ↦ hω.mono fun n hn A hA1 hA2 ↦ ?_
  by_contra hge; exact hn ⟨A, hA1, hA2, not_lt.mp hge⟩

/-- Almost-sure eventual uniform concentration of large-set degree sums `|A| ≥ n/k` along a
sequence of loop-free `d_n`-regular `[0, 1]`-weighted graphs on `n` vertices with `d_n = ω(√n)`. -/
theorem ae_eventually_abs_sum_degree_sub_lt_of_isRegularWeight
    {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {w : ∀ n, V n → V n → ℝ} {d : ℕ → ℝ} {k : ℕ}
    (hcard : ∀ n, Fintype.card (V n) = n) (hgw : ∀ n, IsGraphWeight (w n))
    (hreg : ∀ n, IsRegularWeight (w n) (d n)) (hw1 : ∀ n u v, w n u v ≤ 1)
    (hd : Tendsto (fun n ↦ d n / Real.sqrt (n : ℝ)) atTop atTop) (hk : 1 ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H' : ∀ n, Ω → SimpleGraph (V n)} (hH'_meas : ∀ n, Measurable (H' n))
    (hH'_law : ∀ n, μ.map (H' n) =
      correspondingRandomGraph (w n) (hgw n).symm (hgw n).nonneg (hw1 n)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ A : Finset (V n),
      n ≤ k * A.card →
        let _ := Classical.decRel (H' n ω).Adj
        |(∑ v ∈ A, ((H' n ω).degree v : ℝ)) - ∑ v ∈ A, weightedDegree (w n) v| <
          Real.sqrt (Real.sqrt (n : ℝ) / d n) * ∑ v ∈ A, weightedDegree (w n) v := by
  classical
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hae := ae_eventually_notMem_preimage_of_tail hd hH'_meas hH'_law
    (C₀ := 1 / (2 * (k : ℝ))) (by positivity)
    (S := fun n ↦ {G : SimpleGraph (V n) | let _ := Classical.decRel G.Adj
      ∃ A : Finset (V n), n ≤ k * A.card ∧
        Real.sqrt (Real.sqrt (n : ℝ) / d n) * (∑ v ∈ A, weightedDegree (w n) v) ≤
          |(∑ v ∈ A, (G.degree v : ℝ)) - ∑ v ∈ A, weightedDegree (w n) v|})
    (Filter.Eventually.of_forall fun n _ hdn_pos ↦
      measureReal_exists_abs_sum_degree_sub_ge_le (hcard n) (hgw n) (hreg n) (hw1 n) hdn_pos hk)
  refine hae.mono fun ω hω ↦ hω.mono fun n hn A hA1 ↦ ?_
  by_contra hge; exact hn ⟨A, hA1, not_lt.mp hge⟩

/-- Almost-sure eventual uniform concentration of large-set degree sums `|A| ≥ n/k` along a
sequence of `(n, d_n, λ_n)`-weighted graphs with `[0, 1]` weights and `d_n = ω(√n)`. -/
theorem ae_eventually_abs_sum_degree_sub_lt
    {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {w : ∀ n, V n → V n → ℝ} {d lam : ℕ → ℝ} {k : ℕ}
    (hnd : ∀ n, IsNDLambdaGraph (w n) n (d n) (lam n)) (hw1 : ∀ n u v, w n u v ≤ 1)
    (hd : Tendsto (fun n ↦ d n / Real.sqrt (n : ℝ)) atTop atTop) (hk : 1 ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H' : ∀ n, Ω → SimpleGraph (V n)} (hH'_meas : ∀ n, Measurable (H' n))
    (hH'_law : ∀ n, μ.map (H' n) =
      correspondingRandomGraph (w n) (hnd n).isGraphWeight.symm
        (hnd n).isGraphWeight.nonneg (hw1 n)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ A : Finset (V n),
      n ≤ k * A.card →
        let _ := Classical.decRel (H' n ω).Adj
        |(∑ v ∈ A, ((H' n ω).degree v : ℝ)) - ∑ v ∈ A, weightedDegree (w n) v| <
          Real.sqrt (Real.sqrt (n : ℝ) / d n) * ∑ v ∈ A, weightedDegree (w n) v :=
  ae_eventually_abs_sum_degree_sub_lt_of_isRegularWeight
    (fun n ↦ (hnd n).card_eq) (fun n ↦ (hnd n).isGraphWeight) (fun n ↦ (hnd n).isRegularWeight)
    hw1 hd hk hH'_meas hH'_law

end SequenceConcentration

end Papers.arxiv_2609_07896
