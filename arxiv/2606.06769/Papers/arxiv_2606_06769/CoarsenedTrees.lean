module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Sequential testing of
   conditionally constrained hypotheses", arXiv:2606.06769, https://arxiv.org/abs/2606.06769v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06769.EffectiveDomain

import Mathlib.Analysis.Convex.Caratheodory

/-!
# Coarsened Finite Trees and Parameterizations

This module defines the coarsened tree branching degree `coarseDim`, finite `d`-ary tree node
carriers and path traces, the finite tree parameter space `finTreeParamSet` (`Θ_T`), the induced
discrete probability measures `finTreeMeasure` (`Q_θ`), and the finite-horizon coarsened
hypothesis `finCoarseHyp` (`bar ℋ_{Φ, S}^T`), together with the cylinder-probability formula
(`eq:pi`) for `arXiv:2606.06769`.

## Main declarations

- `Papers.arxiv_2606_06769.coarseDim`: branching degree `d = min(|𝒳_{Φ, S}|, m + 1)`.
- `Papers.arxiv_2606_06769.FinTreeNode`, `Papers.arxiv_2606_06769.FinTreeNonRoot`,
  `Papers.arxiv_2606_06769.FinTreeInternal`, `Papers.arxiv_2606_06769.finTreeRoot`,
  `Papers.arxiv_2606_06769.finTreeChild`, `Papers.arxiv_2606_06769.finTreeChildNode`,
  `Papers.arxiv_2606_06769.finTreeLeafNode`, `Papers.arxiv_2606_06769.finTreePrefixNonRoot`,
  `Papers.arxiv_2606_06769.finTreeTrace`, `Papers.arxiv_2606_06769.finTreeLeafTrace`,
  `Papers.arxiv_2606_06769.finTreePathProb`: finite `d`-ary tree geometry, path traces, and
  path weights.
- `Papers.arxiv_2606_06769.finTreeParamSet`, `Papers.arxiv_2606_06769.finTreeMeasure`,
  `Papers.arxiv_2606_06769.finCoarseHyp`,
  `Papers.arxiv_2606_06769.finTreePathProb_eq_measure`: finite-horizon coarsened hypothesis
  `bar ℋ_{Φ, S}^T` and cylinder identity (`eq:pi`).

## Source correspondence

Read against `main.tex` (`arXiv:2606.06769v2`):
- Appendix F.1 (`Coarsened hypotheses`): `coarseDim`, tree carriers, `finTreeParamSet`,
  `finTreeMeasure`, `finCoarseHyp`, `finTreePathProb_eq_measure` (`eq:pi`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory

namespace Papers.arxiv_2606_06769

/-! ### Branching Degree `coarseDim` and Finite Dirac Sum Helpers -/

section CoarseDim

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-- Branching degree `d = min(|𝒳_{Φ, S}|, m + 1)` of the coarsened tree. -/
noncomputable def coarseDim (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) : ℕ :=
  (min (effDomain Phi S).encard ((m + 1 : ℕ) : ℕ∞)).toNat

theorem coarseDim_def (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    coarseDim Phi S = (min (effDomain Phi S).encard ((m + 1 : ℕ) : ℕ∞)).toNat := by rfl

private lemma coarseDim_coe (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    (coarseDim Phi S : ℕ∞) = min (effDomain Phi S).encard ((m + 1 : ℕ) : ℕ∞) := by
  rw [coarseDim_def]
  exact ENat.natCast_toNat (lt_of_le_of_lt (min_le_right _ _) (ENat.natCast_lt_top _)).ne

theorem coarseDim_le (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) : coarseDim Phi S ≤ m + 1 := by
  rw [← Nat.cast_le (α := ℕ∞), coarseDim_coe]; exact min_le_right _ _

theorem coarseDim_le_encard (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) :
    (coarseDim Phi S : ℕ∞) ≤ (effDomain Phi S).encard := by
  rw [coarseDim_coe]; exact min_le_left _ _

theorem measure_eq_of_subsingleton {α : Type*} [MeasurableSpace α] [Subsingleton α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext A _; rcases Set.eq_empty_or_nonempty A with rfl | ⟨x, hx⟩
  · simp
  · have hA : A = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
    rw [hA, measure_univ, measure_univ]

theorem sum_measure_apply {Y ι : Type*} [MeasurableSpace Y] (s : Finset ι)
    (c : ι → ℝ≥0∞) (μ : ι → Measure Y) (A : Set Y) :
    (∑ i ∈ s, c i • μ i) A = ∑ i ∈ s, c i * μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, smul_apply, smul_eq_mul, ih]

theorem isProbabilityMeasure_sum_dirac {Y ι : Type*} [MeasurableSpace Y] (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (x : ι → Y) :
    IsProbabilityMeasure (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) :=
  ⟨by rw [sum_measure_apply]; simp_rw [Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg hw, hsum, ENNReal.ofReal_one]⟩

theorem integrable_sum_dirac {Y E ι : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {f : Y → E}
    (hf : Measurable f) (s : Finset ι) (w : ι → ℝ) (x : ι → Y) :
    Integrable f (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((integrable_dirac' hf.stronglyMeasurable (by simp)).smul_measure
      ENNReal.ofReal_lt_top.ne).add_measure ih

theorem integral_sum_dirac {Y E ι : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] {f : Y → E} (hf : Measurable f) (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (x : ι → Y) :
    ∫ z, f z ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) = ∑ i ∈ s, w i • f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, integral_add_measure
      ((integrable_dirac' hf.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)
      (integrable_sum_dirac hf s w x), integral_smul_measure,
      integral_dirac' _ _ hf.stronglyMeasurable,
      ENNReal.toReal_ofReal (hw i (Finset.mem_insert_self i s)),
      ih fun j hj ↦ hw j (Finset.mem_insert_of_mem hj)]

theorem lintegral_sum_dirac {Y ι : Type*} [MeasurableSpace Y] {f : Y → ℝ≥0∞}
    (hf : Measurable f) (s : Finset ι) (w : ι → ℝ) (x : ι → Y) :
    ∫⁻ z, f z ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) =
      ∑ i ∈ s, ENNReal.ofReal (w i) * f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, lintegral_add_measure, ih,
      lintegral_smul_measure, lintegral_dirac' _ hf, smul_eq_mul]

theorem setIntegral_sum_dirac {Y E ι : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] {f : Y → E} (hf : Measurable f) {B : Set Y} (hB : MeasurableSet B)
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (x : ι → Y) :
    ∫ z in B, f z ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) =
      ∑ i ∈ s, B.indicator (fun y ↦ w i • f y) (x i) := by
  classical
  rw [← integral_indicator hB, integral_sum_dirac (hf.indicator hB) s w hw x]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hx : x i ∈ B <;> simp [Set.indicator, hx]

theorem map_sum_dirac {Y Z ι : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (s : Finset ι) (w : ι → ℝ) (x : ι → Y) {f : Y → Z} (hf : Measurable f) :
    (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)).map f =
      ∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (f (x i)) := by
  ext A hA; rw [Measure.map_apply hf hA, sum_measure_apply, sum_measure_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (hA.preimage hf)]; rfl

theorem sum_dirac_compProd_map {Y Z W ι : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] (s : Finset ι) (w : ι → ℝ) (x : ι → Y)
    (κ : Kernel Y Z) [IsMarkovKernel κ] {f : Y × Z → W} (hf : Measurable f) :
    ((∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) ⊗ₘ κ).map f =
      ∑ i ∈ s, ENNReal.ofReal (w i) • (κ (x i)).map (fun z ↦ f (x i, z)) := by
  have : IsFiniteMeasure (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) := ⟨by
    rw [sum_measure_apply]
    exact ENNReal.sum_lt_top.mpr fun j _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)⟩
  ext A hA; rw [Measure.map_apply hf hA, Measure.compProd_apply (hA.preimage hf),
    lintegral_sum_dirac (Kernel.measurable_kernel_prodMk_left (hA.preimage hf)),
    sum_measure_apply]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (ENNReal.ofReal (w i) * ·)
    (Measure.map_apply (hf.comp measurable_prodMk_left) hA).symm

/-- When `Phi` is measurable and `ℋ_{Φ, S}` is nonempty, `𝒳_{Φ, S}` is nonempty. -/
theorem nonempty_effDomain_of_singleHyp_nonempty {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hne : (singleHyp Phi S).Nonempty) : (effDomain Phi S).Nonempty := by
  classical
  obtain ⟨P, hP⟩ := hne; obtain ⟨_, hP_int, hP_S⟩ := mem_singleHyp_iff.mp hP
  obtain ⟨ι, _, z₀, w, hz₀, _, hw_pos, hw_sum, hw_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull (integral_mem_convexHull_range hPhi hP_int)
  choose x hx using fun i ↦ hz₀ (mem_range_self i)
  let Q : Measure X := ∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (x i)
  have hQ_hyp : Q ∈ singleHyp Phi S := mem_singleHyp_iff.mpr
    ⟨isProbabilityMeasure_sum_dirac Finset.univ w (fun i _ ↦ (hw_pos i).le) hw_sum x,
      integrable_sum_dirac hPhi Finset.univ w x,
      ((integral_sum_dirac hPhi Finset.univ w (fun i _ ↦ (hw_pos i).le) x).trans
        ((Finset.sum_congr rfl fun i _ ↦ by rw [hx i]).trans hw_comb)).symm ▸ hP_S⟩
  have hne_ι : Nonempty ι := by by_contra h; rw [not_nonempty_iff] at h; simp at hw_sum
  obtain ⟨i₀⟩ := hne_ι
  refine ⟨x i₀, mem_effDomain_iff.mpr ⟨Q, hQ_hyp, lt_of_lt_of_le
    (ENNReal.ofReal_pos.mpr (hw_pos i₀)) ?_⟩⟩
  rw [← mul_one (ENNReal.ofReal (w i₀)), ← Measure.dirac_apply_of_mem (Set.mem_singleton (x i₀))]
  dsimp only [Q]; rw [sum_measure_apply]
  exact Finset.single_le_sum (f := fun i ↦ ENNReal.ofReal (w i) * Measure.dirac (x i) {x i₀})
    (fun _ _ ↦ bot_le) (Finset.mem_univ i₀)

theorem one_le_coarseDim {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi)
    {S : Set (Fin m → ℝ)} (hne : (singleHyp Phi S).Nonempty) : 1 ≤ coarseDim Phi S := by
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_one, coarseDim_coe]
  exact le_min (Order.one_le_iff_pos.mpr
    (nonempty_effDomain_of_singleHyp_nonempty hPhi hne).encard_pos)
    (by exact_mod_cast Nat.succ_pos m)

theorem exists_fin_inj_mem_effDomain_diff {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    (pts : Finset X) (hpts : (pts : Set X) ⊆ effDomain Phi S)
    (hle : pts.card ≤ coarseDim Phi S) :
    ∃ extra : Fin (coarseDim Phi S - pts.card) → X,
      Function.Injective extra ∧ (∀ i, extra i ∈ effDomain Phi S ∧ extra i ∉ pts) := by
  classical
  let R := effDomain Phi S \ (pts : Set X)
  have hR_ge : ((coarseDim Phi S - pts.card : ℕ) : ℕ∞) ≤ R.encard := by
    by_cases hfin : (effDomain Phi S).Finite
    · have hR_fin : R.Finite := hfin.sdiff
      have hsum := Set.encard_union_eq (s := R) (t := (pts : Set X)) disjoint_sdiff_self_left
      rw [Set.sdiff_union_of_subset hpts, Set.encard_coe_eq_coe_finsetCard, hfin.encard_eq_coe,
        hR_fin.encard_eq_coe] at hsum
      have hE_nat : coarseDim Phi S ≤ (effDomain Phi S).encard.toNat := by
        rw [← ENat.toNat_natCast (coarseDim Phi S)]
        exact ENat.toNat_le_of_le_natCast
          ((coarseDim_le_encard Phi S).trans_eq hfin.encard_eq_coe)
      have hcard_eq : R.encard.toNat + pts.card = (effDomain Phi S).encard.toNat := by
        exact_mod_cast hsum.symm
      rw [hR_fin.encard_eq_coe, Nat.cast_le]; omega
    · rw [((Set.not_finite.mp hfin).sdiff pts.finite_toSet).encard_eq]; exact le_top
  by_cases hR_fin : R.Finite
  · have : Fintype R := hR_fin.fintype
    have hcard : coarseDim Phi S - pts.card ≤ Fintype.card R := by
      rw [← Nat.cast_le (α := ℕ∞), Set.coe_fintypeCard]; exact hR_ge
    let emb := (⟨Fin.castLE hcard, Fin.castLE_injective hcard⟩ :
      Fin (coarseDim Phi S - pts.card) ↪ Fin (Fintype.card R)).trans
      (Fintype.equivFin R).symm.toEmbedding
    exact ⟨fun i ↦ (emb i).1, Subtype.val_injective.comp emb.injective,
      fun i ↦ ⟨(emb i).2.1, (emb i).2.2⟩⟩
  · have : Infinite R := (Set.not_finite.mp hR_fin).to_subtype
    let emb := Infinite.natEmbedding R
    exact ⟨fun i ↦ (emb i.1).1, fun _ _ hij ↦ Fin.ext (emb.injective (Subtype.ext hij)),
      fun i ↦ ⟨(emb i.1).2.1, (emb i.1).2.2⟩⟩

end CoarseDim

/-! ### Finite `d`-ary Tree Carriers and Measures -/

section TreeCarriers

variable {X : Type*} {d T m : ℕ}

/-- Prefix of length `s ≤ T` of a sequence `v : Fin T → α`. -/
def finTake {α : Type*} {s : ℕ} (hs : s ≤ T) (v : Fin T → α) : Fin s → α :=
  fun i ↦ v ⟨i.1, lt_of_lt_of_le i.isLt hs⟩

theorem finTake_def {α : Type*} {s : ℕ} (hs : s ≤ T) (v : Fin T → α) :
    finTake hs v = fun i ↦ v ⟨i.1, lt_of_lt_of_le i.isLt hs⟩ := by rfl

@[simp]
theorem finTake_apply {α : Type*} {s : ℕ} (hs : s ≤ T) (v : Fin T → α) (i : Fin s) :
    finTake hs v i = v ⟨i.1, lt_of_lt_of_le i.isLt hs⟩ := by rfl

theorem finTake_snoc_iff {α : Type*} {s : ℕ} (hs : s < T) (v : Fin T → α)
    (u : Fin s → α) (j : α) :
    finTake hs v = @Fin.snoc s (fun _ ↦ α) u j ↔ finTake hs.le v = u ∧ v ⟨s, hs⟩ = j :=
  ⟨fun h ↦ ⟨funext fun i ↦ by simpa [finTake, Fin.snoc_castSucc] using congrFun h i.castSucc,
    by simpa [finTake] using congrFun h (Fin.last s)⟩,
  fun ⟨h1, h2⟩ ↦ funext (Fin.lastCases (by simp [finTake, h2])
    (fun i ↦ by simpa [finTake, Fin.snoc_castSucc] using congrFun h1 i))⟩

/-- Nodes of the full `d`-ary tree of depth `T` (`𝕋_T`). -/
abbrev FinTreeNode (d T : ℕ) : Type := Σ s : Fin (T + 1), Fin s.1 → Fin d
/-- Non-root nodes of the full `d`-ary tree of depth `T` (`𝒱_T`). -/
abbrev FinTreeNonRoot (d T : ℕ) : Type := Σ s : Fin T, Fin (s.1 + 1) → Fin d
/-- Internal nodes of the full `d`-ary tree of depth `T` (`ℐ_T`). -/
abbrev FinTreeInternal (d T : ℕ) : Type := Σ s : Fin T, Fin s.1 → Fin d

/-- Root node `⊛` of `FinTreeNode d T`. -/
@[expose] def finTreeRoot (d T : ℕ) : FinTreeNode d T := ⟨0, Fin.elim0⟩
theorem finTreeRoot_def (d T : ℕ) : finTreeRoot d T = ⟨0, Fin.elim0⟩ := by rfl
@[simp] theorem finTreeRoot_fst (d T : ℕ) : (finTreeRoot d T).1 = 0 := by rfl

/-- `j`-th child of an internal node `u : FinTreeInternal d T` inside `FinTreeNonRoot d T`. -/
@[expose] def finTreeChild (u : FinTreeInternal d T) (j : Fin d) : FinTreeNonRoot d T :=
  ⟨u.1, @Fin.snoc u.1.1 (fun _ ↦ Fin d) u.2 j⟩
theorem finTreeChild_def (u : FinTreeInternal d T) (j : Fin d) :
    finTreeChild u j = ⟨u.1, @Fin.snoc u.1.1 (fun _ ↦ Fin d) u.2 j⟩ := by rfl
@[simp] theorem finTreeChild_fst (u : FinTreeInternal d T) (j : Fin d) :
    (finTreeChild u j).1 = u.1 := by rfl

theorem finTreeChild_injective {u v : FinTreeInternal d T} {j k : Fin d}
    (h : finTreeChild u j = finTreeChild v k) : u = v ∧ j = k := by
  rcases u with ⟨s₁, p₁⟩; rcases v with ⟨s₂, p₂⟩; obtain rfl : s₁ = s₂ := congrArg Sigma.fst h
  have hp : @Fin.snoc s₁.1 (fun _ ↦ Fin d) p₁ j = @Fin.snoc s₁.1 (fun _ ↦ Fin d) p₂ k :=
    eq_of_heq (Sigma.ext_iff.mp h).2
  exact ⟨Sigma.ext rfl (heq_of_eq (funext fun i ↦ by simpa using congrFun hp i.castSucc)),
    by simpa using congrFun hp (Fin.last s₁.1)⟩

/-- `j`-th child of `u : FinTreeNode d T` inside `FinTreeNode d T` when `u.1.1 < T`. -/
def finTreeChildNode (u : FinTreeNode d T) (j : Fin d) : FinTreeNode d T :=
  if h : u.1.1 < T then ⟨⟨u.1.1 + 1, Nat.succ_lt_succ h⟩, @Fin.snoc u.1.1 (fun _ ↦ Fin d) u.2 j⟩
  else u
theorem finTreeChildNode_def (u : FinTreeNode d T) (j : Fin d) : finTreeChildNode u j =
    if h : u.1.1 < T then ⟨⟨u.1.1 + 1, Nat.succ_lt_succ h⟩, @Fin.snoc u.1.1 (fun _ ↦ Fin d) u.2 j⟩
    else u := by rfl
theorem finTreeChildNode_of_lt {u : FinTreeNode d T} (hu : u.1.1 < T) (j : Fin d) :
    finTreeChildNode u j =
      ⟨⟨u.1.1 + 1, Nat.succ_lt_succ hu⟩, @Fin.snoc u.1.1 (fun _ ↦ Fin d) u.2 j⟩ := by
  simp [finTreeChildNode_def, hu]
@[simp] theorem finTreeChildNode_fst_of_lt {u : FinTreeNode d T} (hu : u.1.1 < T) (j : Fin d) :
    (finTreeChildNode u j).1.1 = u.1.1 + 1 := by rw [finTreeChildNode_of_lt hu j]

/-- Leaf node at depth `T` corresponding to a branch sequence `v : Fin T → Fin d`. -/
@[expose] def finTreeLeafNode (v : Fin T → Fin d) : FinTreeNode d T := ⟨Fin.last T, v⟩
theorem finTreeLeafNode_def (v : Fin T → Fin d) : finTreeLeafNode v = ⟨Fin.last T, v⟩ := by rfl
@[simp] theorem finTreeLeafNode_fst (v : Fin T → Fin d) :
    (finTreeLeafNode v).1 = Fin.last T := by rfl

/-- Ancestor in `FinTreeNonRoot d T` at step `i : Fin v.1.1` along the path to `v`. -/
def finTreePrefixNonRoot (v : FinTreeNode d T) (i : Fin v.1.1) : FinTreeNonRoot d T :=
  ⟨⟨i.1, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ v.1.isLt)⟩,
    fun k ↦ v.2 ⟨k.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩⟩
theorem finTreePrefixNonRoot_def (v : FinTreeNode d T) (i : Fin v.1.1) :
    finTreePrefixNonRoot v i = ⟨⟨i.1, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ v.1.isLt)⟩,
      fun k ↦ v.2 ⟨k.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩⟩ := by rfl
@[simp] theorem finTreePrefixNonRoot_fst (v : FinTreeNode d T) (i : Fin v.1.1) :
    (finTreePrefixNonRoot v i).1.1 = i.1 := by rfl

/-- Location trace `ξ_θ(v) : Fin v.1.1 → X` along the path from the root to `v`. -/
def finTreeTrace (θ : FinTreeNonRoot d T → X × ℝ) (v : FinTreeNode d T) : Fin v.1.1 → X :=
  fun i ↦ (θ (finTreePrefixNonRoot v i)).1
theorem finTreeTrace_def (θ : FinTreeNonRoot d T → X × ℝ) (v : FinTreeNode d T) :
    finTreeTrace θ v = fun i ↦ (θ (finTreePrefixNonRoot v i)).1 := by rfl
@[simp] theorem finTreeTrace_apply (θ : FinTreeNonRoot d T → X × ℝ) (v : FinTreeNode d T)
    (i : Fin v.1.1) : finTreeTrace θ v i = (θ (finTreePrefixNonRoot v i)).1 := by rfl
@[simp] theorem finTreeTrace_root (θ : FinTreeNonRoot d T → X × ℝ) :
    finTreeTrace θ (finTreeRoot d T) = (Fin.elim0 ∘ Fin.cast (by simp)) := by
  ext ⟨i, hi⟩; simp at hi

/-- Location trace at a leaf `v : Fin T → Fin d`. -/
def finTreeLeafTrace (θ : FinTreeNonRoot d T → X × ℝ) (v : Fin T → Fin d) : Fin T → X :=
  finTreeTrace θ (finTreeLeafNode v)
theorem finTreeLeafTrace_def (θ : FinTreeNonRoot d T → X × ℝ) (v : Fin T → Fin d) :
    finTreeLeafTrace θ v = finTreeTrace θ (finTreeLeafNode v) := by rfl
@[simp] theorem finTreeLeafTrace_apply (θ : FinTreeNonRoot d T → X × ℝ) (v : Fin T → Fin d)
    (i : Fin T) : finTreeLeafTrace θ v i =
      (θ ⟨i, fun k ↦ v ⟨k.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩⟩).1 := by rfl

/-- Path probability `π_θ(v) = ∏_{i < |v|} p̂_{u_i}` along the path from the root to `v`. -/
def finTreePathProb (θ : FinTreeNonRoot d T → X × ℝ) (v : FinTreeNode d T) : ℝ :=
  ∏ i : Fin v.1.1, (θ (finTreePrefixNonRoot v i)).2
theorem finTreePathProb_def (θ : FinTreeNonRoot d T → X × ℝ) (v : FinTreeNode d T) :
    finTreePathProb θ v = ∏ i : Fin v.1.1, (θ (finTreePrefixNonRoot v i)).2 := by rfl
@[simp] theorem finTreePathProb_root (θ : FinTreeNonRoot d T → X × ℝ) :
    finTreePathProb θ (finTreeRoot d T) = 1 := by
  rw [finTreePathProb_def]; exact Fin.prod_univ_zero _

private lemma finTreePrefixNonRoot_succ_castSucc {s : ℕ} (hs : s + 1 < T + 1)
    (p : Fin (s + 1) → Fin d) (k : Fin s) :
    finTreePrefixNonRoot (⟨⟨s + 1, hs⟩, p⟩ : FinTreeNode d T) k.castSucc =
      finTreePrefixNonRoot (⟨⟨s, Nat.lt_of_succ_lt hs⟩, Fin.init p⟩ : FinTreeNode d T) k := rfl

private lemma finTreePrefixNonRoot_succ_last {s : ℕ} (hs : s + 1 < T + 1)
    (p : Fin (s + 1) → Fin d) :
    finTreePrefixNonRoot (⟨⟨s + 1, hs⟩, p⟩ : FinTreeNode d T) (Fin.last s) =
      finTreeChild (⟨⟨s, Nat.lt_of_succ_lt_succ hs⟩, Fin.init p⟩ : FinTreeInternal d T)
        (p (Fin.last s)) :=
  Sigma.ext (Fin.ext rfl) (heq_of_eq (by
    dsimp only [finTreeChild, finTreePrefixNonRoot]; rw [Fin.snoc_init_self p]; rfl))

theorem finTreeTrace_succ (θ : FinTreeNonRoot d T → X × ℝ)
    {s : ℕ} (hs : s + 1 < T + 1) (p : Fin (s + 1) → Fin d) :
    finTreeTrace θ ⟨⟨s + 1, hs⟩, p⟩ =
      @Fin.snoc s (fun _ ↦ X) (finTreeTrace θ ⟨⟨s, Nat.lt_of_succ_lt hs⟩, Fin.init p⟩)
        (θ (finTreeChild ⟨⟨s, Nat.lt_of_succ_lt_succ hs⟩, Fin.init p⟩ (p (Fin.last s)))).1 := by
  ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i <;>
    simp [finTreeTrace_apply, finTreePrefixNonRoot_succ_last, finTreePrefixNonRoot_succ_castSucc]

theorem finTreeTrace_finTreeChildNode (θ : FinTreeNonRoot d T → X × ℝ)
    {u : FinTreeNode d T} (hu : u.1.1 < T) (j : Fin d) (i : Fin (u.1.1 + 1)) :
    finTreeTrace θ (finTreeChildNode u j)
        ⟨i.1, by rw [finTreeChildNode_of_lt hu j]; exact i.isLt⟩ =
      (@Fin.snoc u.1.1 (fun _ ↦ X) (finTreeTrace θ u)
        (θ (finTreeChild ⟨⟨u.1.1, hu⟩, u.2⟩ j)).1) i := by
  have hgen : ∀ (v : FinTreeNode d T) (hv : v = ⟨⟨u.1.1 + 1, Nat.succ_lt_succ hu⟩,
        @Fin.snoc u.1.1 (fun _ ↦ Fin d) u.2 j⟩),
      finTreeTrace θ v ⟨i.1, by rw [hv]; exact i.isLt⟩ =
        (@Fin.snoc u.1.1 (fun _ ↦ X) (finTreeTrace θ u)
          (θ (finTreeChild ⟨⟨u.1.1, hu⟩, u.2⟩ j)).1) i := by
    rintro v rfl; rw [finTreeTrace_succ, Fin.init_snoc, Fin.snoc_last]
  exact hgen _ (finTreeChildNode_of_lt hu j)

theorem finTreePathProb_succ (θ : FinTreeNonRoot d T → X × ℝ)
    {s : ℕ} (hs : s + 1 < T + 1) (p : Fin (s + 1) → Fin d) :
    finTreePathProb θ ⟨⟨s + 1, hs⟩, p⟩ =
      finTreePathProb θ ⟨⟨s, Nat.lt_of_succ_lt hs⟩, Fin.init p⟩ *
        (θ (finTreeChild ⟨⟨s, Nat.lt_of_succ_lt_succ hs⟩, Fin.init p⟩ (p (Fin.last s)))).2 := by
  rw [finTreePathProb_def, Fin.prod_univ_castSucc]
  simp_rw [finTreePrefixNonRoot_succ_castSucc, finTreePrefixNonRoot_succ_last]; rfl

@[simp] theorem finTreePathProb_finTreeChildNode (θ : FinTreeNonRoot d T → X × ℝ)
    {u : FinTreeNode d T} (hu : u.1.1 < T) (j : Fin d) :
    finTreePathProb θ (finTreeChildNode u j) =
      finTreePathProb θ u * (θ (finTreeChild ⟨⟨u.1.1, hu⟩, u.2⟩ j)).2 := by
  rcases u with ⟨⟨s, hs⟩, p⟩; dsimp only at hu
  rw [finTreeChildNode_of_lt hu j, finTreePathProb_succ]; simp [Fin.init_snoc, Fin.snoc_last]

@[fun_prop] theorem measurable_finTreeTrace [MeasurableSpace X] (v : FinTreeNode d T) :
    Measurable (fun θ : FinTreeNonRoot d T → X × ℝ ↦ finTreeTrace θ v) :=
  Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply (finTreePrefixNonRoot v i))

@[fun_prop] theorem measurable_finTreePathProb [MeasurableSpace X] (v : FinTreeNode d T) :
    Measurable (fun θ : FinTreeNonRoot d T → X × ℝ ↦ finTreePathProb θ v) :=
  Finset.measurable_prod _ fun i _ ↦
    measurable_snd.comp (measurable_pi_apply (finTreePrefixNonRoot v i))

end TreeCarriers

section FiniteTrees

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-- Parameter set `Θ_T ⊆ (X × ℝ)^{𝒱_T}` of valid `d`-ary coarsened tree laws of depth `T`. -/
def finTreeParamSet (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) (T : ℕ) :
    Set (FinTreeNonRoot (coarseDim Phi S) T → X × ℝ) :=
  {θ | (∀ v, (θ v).1 ∈ effDomain Phi S) ∧ (∀ v, (θ v).2 ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ u : FinTreeInternal (coarseDim Phi S) T,
      ∑ j, (θ (finTreeChild u j)).2 = 1 ∧
      ∑ j, (θ (finTreeChild u j)).2 • Phi (θ (finTreeChild u j)).1 ∈ S ∧
      Function.Injective fun j ↦ (θ (finTreeChild u j)).1)}

theorem finTreeParamSet_def (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) (T : ℕ) :
    finTreeParamSet Phi S T = {θ | (∀ v, (θ v).1 ∈ effDomain Phi S) ∧
      (∀ v, (θ v).2 ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ u : FinTreeInternal (coarseDim Phi S) T,
        ∑ j, (θ (finTreeChild u j)).2 = 1 ∧
        ∑ j, (θ (finTreeChild u j)).2 • Phi (θ (finTreeChild u j)).1 ∈ S ∧
        Function.Injective fun j ↦ (θ (finTreeChild u j)).1)} := by rfl

@[simp] theorem mem_finTreeParamSet_iff {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)} {T : ℕ}
    {θ : FinTreeNonRoot (coarseDim Phi S) T → X × ℝ} :
    θ ∈ finTreeParamSet Phi S T ↔ (∀ v, (θ v).1 ∈ effDomain Phi S) ∧
      (∀ v, (θ v).2 ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ u : FinTreeInternal (coarseDim Phi S) T,
        ∑ j, (θ (finTreeChild u j)).2 = 1 ∧
        ∑ j, (θ (finTreeChild u j)).2 • Phi (θ (finTreeChild u j)).1 ∈ S ∧
        Function.Injective fun j ↦ (θ (finTreeChild u j)).1) := by exact Iff.rfl

/-- Induced finite-horizon measure `Q_θ` on `Fin T → X` associated with a tree parameter `θ`. -/
noncomputable def finTreeMeasure (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) (T : ℕ)
    (θ : FinTreeNonRoot (coarseDim Phi S) T → X × ℝ) : Measure (Fin T → X) :=
  ∑ v : Fin T → Fin (coarseDim Phi S),
    ENNReal.ofReal (finTreePathProb θ (finTreeLeafNode v)) • Measure.dirac (finTreeLeafTrace θ v)

theorem finTreeMeasure_def (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) (T : ℕ)
    (θ : FinTreeNonRoot (coarseDim Phi S) T → X × ℝ) :
    finTreeMeasure Phi S T θ = ∑ v : Fin T → Fin (coarseDim Phi S),
      ENNReal.ofReal (finTreePathProb θ (finTreeLeafNode v)) •
        Measure.dirac (finTreeLeafTrace θ v) := by rfl

theorem integrable_finTreeMeasure {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)} {T : ℕ}
    (θ : FinTreeNonRoot (coarseDim Phi S) T → X × ℝ) {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : (Fin T → X) → E} (hf : Measurable f) : Integrable f (finTreeMeasure Phi S T θ) := by
  rw [finTreeMeasure_def]; exact integrable_sum_dirac hf Finset.univ _ _

theorem lintegral_finTreeMeasure (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) (T : ℕ)
    (θ : FinTreeNonRoot (coarseDim Phi S) T → X × ℝ) {g : (Fin T → X) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, g x ∂(finTreeMeasure Phi S T θ) = ∑ v : Fin T → Fin (coarseDim Phi S),
      ENNReal.ofReal (finTreePathProb θ (finTreeLeafNode v)) * g (finTreeLeafTrace θ v) := by
  rw [finTreeMeasure_def, lintegral_sum_dirac hg]

/-- Coarsened finite-horizon hypothesis `bar ℋ_{Φ, S}^T`. -/
def finCoarseHyp (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) (T : ℕ) :
    Set (Measure (Fin T → X)) :=
  {Q | ∃ θ ∈ finTreeParamSet Phi S T, Q = finTreeMeasure Phi S T θ}

theorem finCoarseHyp_def (Phi : X → Fin m → ℝ) (S : Set (Fin m → ℝ)) (T : ℕ) :
    finCoarseHyp Phi S T =
      {Q | ∃ θ ∈ finTreeParamSet Phi S T, Q = finTreeMeasure Phi S T θ} := by rfl

@[simp] theorem mem_finCoarseHyp_iff {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)} {T : ℕ}
    {Q : Measure (Fin T → X)} : Q ∈ finCoarseHyp Phi S T ↔
      ∃ θ ∈ finTreeParamSet Phi S T, Q = finTreeMeasure Phi S T θ := by exact Iff.rfl

theorem finTreePathProb_nonneg {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)} {T : ℕ}
    {θ : FinTreeNonRoot (coarseDim Phi S) T → X × ℝ} (hθ : θ ∈ finTreeParamSet Phi S T)
    (v : FinTreeNode (coarseDim Phi S) T) : 0 ≤ finTreePathProb θ v := by
  rw [finTreePathProb_def]
  exact Finset.prod_nonneg fun i _ ↦ ((mem_finTreeParamSet_iff.mp hθ).2.1 _).1

/-- Injectivity of `finTreeTrace θ` at every fixed depth `s ≤ T` for `θ ∈ Θ_T`. -/
theorem finTreeTrace_injective_of_depth {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)} {T : ℕ}
    {θ : FinTreeNonRoot (coarseDim Phi S) T → X × ℝ} (hθ : θ ∈ finTreeParamSet Phi S T) :
    ∀ {s : ℕ} (hs : s < T + 1) {p₁ p₂ : Fin s → Fin (coarseDim Phi S)},
      finTreeTrace θ ⟨⟨s, hs⟩, p₁⟩ = finTreeTrace θ ⟨⟨s, hs⟩, p₂⟩ → p₁ = p₂
  | 0, _, _, _, _ => Subsingleton.elim _ _
  | s + 1, hs, p₁, p₂, heq => by
    have hinit : Fin.init p₁ = Fin.init p₂ :=
      finTreeTrace_injective_of_depth hθ (Nat.lt_of_succ_lt hs) (funext fun i ↦ by
        have hi := congrFun heq i.castSucc
        rwa [finTreeTrace_succ, finTreeTrace_succ, Fin.snoc_castSucc, Fin.snoc_castSucc] at hi)
    have hlast :
        (θ (finTreeChild ⟨⟨s, Nat.lt_of_succ_lt_succ hs⟩, Fin.init p₁⟩ (p₁ (Fin.last s)))).1 =
          (θ (finTreeChild ⟨⟨s, Nat.lt_of_succ_lt_succ hs⟩, Fin.init p₁⟩
            (p₂ (Fin.last s)))).1 := by
      have hl := congrFun heq (Fin.last s)
      rw [finTreeTrace_succ, finTreeTrace_succ, Fin.snoc_last, Fin.snoc_last] at hl
      simpa [hinit] using hl
    rw [← Fin.snoc_init_self p₁, ← Fin.snoc_init_self p₂, hinit,
      ((mem_finTreeParamSet_iff.mp hθ).2.2
        ⟨⟨s, Nat.lt_of_succ_lt_succ hs⟩, Fin.init p₁⟩).2.2 hlast]

theorem sum_finTreeLeaf_prefix {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)} {T : ℕ}
    {θ : FinTreeNonRoot (coarseDim Phi S) T → X × ℝ} (hθ : θ ∈ finTreeParamSet Phi S T) :
    ∀ (k s : ℕ) (hs : s ≤ T) (_hks : T - s = k) (u : Fin s → Fin (coarseDim Phi S)),
      (∑ v : Fin T → Fin (coarseDim Phi S),
        if finTake hs v = u then finTreePathProb θ (finTreeLeafNode v) else 0) =
        finTreePathProb θ ⟨⟨s, Nat.lt_succ_of_le hs⟩, u⟩
  | 0, s, hs, _, u => by
    obtain rfl : s = T := by omega
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ u)]
    · have hself : finTake hs u = u := rfl; simp only [hself, ↓reduceIte]; rfl
    · exact fun v _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (funext fun i ↦ congrFun h i) hne
  | k + 1, s, hs, _, u => by
    classical
    have hs_lt : s < T := by omega
    have hsplit (v : Fin T → Fin (coarseDim Phi S)) :
        (if finTake hs v = u then finTreePathProb θ (finTreeLeafNode v) else 0) =
          ∑ j : Fin (coarseDim Phi S),
            if finTake hs_lt v = @Fin.snoc s (fun _ ↦ Fin (coarseDim Phi S)) u j then
              finTreePathProb θ (finTreeLeafNode v) else 0 := by
      rw [Finset.sum_eq_single_of_mem (v ⟨s, hs_lt⟩) (Finset.mem_univ _)]
      · simp only [finTake_snoc_iff hs_lt v u, and_true]
      · exact fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦
          absurd ((finTake_snoc_iff hs_lt v u j).mp h).2.symm hj
    simp_rw [hsplit]; rw [Finset.sum_comm]
    simp_rw [fun j ↦ sum_finTreeLeaf_prefix hθ k (s + 1) hs_lt (by omega)
      (@Fin.snoc s (fun _ ↦ Fin (coarseDim Phi S)) u j), finTreePathProb_succ,
      Fin.init_snoc, Fin.snoc_last, ← Finset.mul_sum]
    rw [((mem_finTreeParamSet_iff.mp hθ).2.2 ⟨⟨s, hs_lt⟩, u⟩).1, mul_one]

/-- Cylinder probability identity (`eq:pi`): `Q_θ` assigns probability `π_θ(v)` to the cylinder
of paths sharing the prefix `ξ_θ(v)`. -/
theorem finTreePathProb_eq_measure [MeasurableSingletonClass X]
    {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)} {T : ℕ}
    {θ : FinTreeNonRoot (coarseDim Phi S) T → X × ℝ} (hθ : θ ∈ finTreeParamSet Phi S T)
    (v : FinTreeNode (coarseDim Phi S) T) :
    ENNReal.ofReal (finTreePathProb θ v) =
      finTreeMeasure Phi S T θ
        {x : Fin T → X | ∀ i : Fin v.1.1,
          x ⟨i.1, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ v.1.isLt)⟩ = finTreeTrace θ v i} := by
  classical
  let hs : v.1.1 ≤ T := Nat.le_of_lt_succ v.1.isLt
  let A : Set (Fin T → X) := {x | ∀ i : Fin v.1.1,
    x ⟨i.1, lt_of_lt_of_le i.isLt hs⟩ = finTreeTrace θ v i}
  have hA_meas : MeasurableSet A := by
    rw [show A = ⋂ i : Fin v.1.1, (fun x : Fin T → X ↦
        x ⟨i.1, lt_of_lt_of_le i.isLt hs⟩) ⁻¹' {finTreeTrace θ v i} from by ext x; simp [A]]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_singleton _).preimage (measurable_pi_apply _)
  change ENNReal.ofReal (finTreePathProb θ v) = finTreeMeasure Phi S T θ A
  rw [← lintegral_indicator_one hA_meas,
    show (A.indicator 1 : (Fin T → X) → ℝ≥0∞) = A.indicator (fun _ ↦ 1) from rfl,
    lintegral_finTreeMeasure Phi S T θ (measurable_const.indicator hA_meas)]
  have hcond (w : Fin T → Fin (coarseDim Phi S)) :
      finTreeLeafTrace θ w ∈ A ↔ finTake hs w = v.2 :=
    ⟨fun hw ↦ finTreeTrace_injective_of_depth hθ v.1.isLt (funext fun k ↦
      (congrArg (fun u ↦ (θ u).1) (Sigma.ext (Fin.ext rfl) (heq_of_eq rfl))).trans (hw k)),
      fun hw i ↦ congrArg (fun u ↦ (θ u).1) (Sigma.ext (Fin.ext rfl) (heq_of_eq (funext fun l ↦
        congrFun hw ⟨l.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp l.isLt) i.isLt⟩)))⟩
  rw [← sum_finTreeLeaf_prefix hθ (T - v.1.1) v.1.1 hs rfl v.2, ENNReal.ofReal_sum_of_nonneg
    (fun w _ ↦ by split_ifs <;> [exact finTreePathProb_nonneg hθ _; exact le_rfl])]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : finTake hs w = v.2
  · simp [hw, Set.indicator_of_mem ((hcond w).mpr hw)]
  · simp [hw, Set.indicator_of_notMem (mt (hcond w).mp hw)]

theorem isProbabilityMeasure_finTreeMeasure {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)}
    {T : ℕ} {θ : FinTreeNonRoot (coarseDim Phi S) T → X × ℝ}
    (hθ : θ ∈ finTreeParamSet Phi S T) :
    IsProbabilityMeasure (finTreeMeasure Phi S T θ) := by
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_finTreeMeasure Phi S T θ measurable_const]; simp only [mul_one]
  have heq :
      (∑ v : Fin T → Fin (coarseDim Phi S), finTreePathProb θ (finTreeLeafNode v)) = 1 := by
    rw [← show (∑ v, if finTake (Nat.zero_le T) v = Fin.elim0 then
        finTreePathProb θ (finTreeLeafNode v) else 0) = _ from
      Finset.sum_congr rfl fun v _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Subsingleton.elim _ _) h,
      sum_finTreeLeaf_prefix hθ T 0 (Nat.zero_le T) rfl Fin.elim0]
    exact finTreePathProb_root θ
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ finTreePathProb_nonneg hθ _), heq,
    ENNReal.ofReal_one]

end FiniteTrees

end Papers.arxiv_2606_06769
