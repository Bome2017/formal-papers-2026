module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Muñoz-Lahoz,
   "The Banach lattice Lean library", arXiv:2608.07388 (2026-08-20),
   https://arxiv.org/abs/2608.07388. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice

import Mathlib.Topology.UrysohnsLemma
import Papers.arxiv_2608_07388.KakutaniAM
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Positive Projections with Constant Diagonal

Formalization of the constant-diagonal quantization theorems from Section 2.2
(`\label{sec:wickstead}`, lines 315–352) of David Muñoz-Lahoz, *The Banach lattice Lean library*
(`arXiv:2608.07388`, 2026-08-20).

## Main declarations

- `ContinuousMap.instPosSMulMono`, `ContinuousMap.instHasSolidNorm`,
  `ContinuousMap.instCompleteSpaceOfCompact`: scoped scalar monotonicity, solid supremum norm,
  and completeness instances on `C(K, E)` for compact `K`.
- `BanachLattice.constantDiagonal_continuousMap`,
  `BanachLattice.constantDiagonal_continuousMap_clm`: quantization (`α = 0` or `α = 1 / n`)
  for positive projections on `C(K, ℝ)` satisfying `α • id ≤ P` and `0 ≤ M_f ≤ P → ‖f‖ ≤ α`.
- `BanachLattice.HasConstantDiagonal`, `BanachLattice.hasConstantDiagonal_def`,
  `BanachLattice.hasConstantDiagonal_iff`,
  `BanachLattice.constantDiagonal_of_conditionallyComplete`: constant-diagonal projections on
  nonzero Dedekind complete vector lattices.

## Source correspondence

- `main.tex` (`arXiv:2608.07388`), Section 2.2
  (`\label{sec:wickstead}`, lines 315–352):
  - `main_CK` (L333): `BanachLattice.constantDiagonal_continuousMap`,
    `BanachLattice.constantDiagonal_continuousMap_clm`.
  - Constant diagonal (L317–323) and `\label{cor:main}` (`main`, L345):
    `BanachLattice.HasConstantDiagonal`, `BanachLattice.constantDiagonal_of_conditionallyComplete`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2608_07388

namespace ContinuousMap

/-- Pointwise nonnegative scalar monotonicity on `C(α, M)`. -/
scoped instance instPosSMulMono {α R M : Type*} [TopologicalSpace α]
    [Zero R] [Preorder R] [TopologicalSpace M] [Zero M] [PartialOrder M] [SMulZeroClass R M]
    [ContinuousConstSMul R M] [PosSMulMono R M] : PosSMulMono R C(α, M) where
  smul_le_smul_of_nonneg_left _ hr _ _ hfg x := smul_le_smul_of_nonneg_left (hfg x) hr

/-- Solid supremum norm instance on `C(α, E)` for compact `α`. -/
scoped instance instHasSolidNorm {α E : Type*} [TopologicalSpace α]
    [CompactSpace α] [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [HasSolidNorm E] : HasSolidNorm C(α, E) where
  solid {f g} hfg := by
    refine (_root_.ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun x ↦ ?_
    have hx : |f x| ≤ |g x| := by
      simpa only [abs, ContinuousMap.sup_apply, ContinuousMap.neg_apply] using
        (show |f| x ≤ |g| x from hfg x)
    exact (HasSolidNorm.solid hx).trans (_root_.ContinuousMap.norm_coe_le_norm g x)

/-- Completeness of `C(K, E)` for compact `K` via `ContinuousMap.equivBoundedOfCompact`. -/
scoped instance instCompleteSpaceOfCompact {K : Type*}
    [TopologicalSpace K] [CompactSpace K] {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] :
    CompleteSpace C(K, E) := by
  rw [completeSpace_iff_isComplete_range
    (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact K E).isUniformInducing,
    Equiv.range_eq_univ, ← completeSpace_iff_isComplete_univ]
  infer_instance

end ContinuousMap

open scoped Papers.arxiv_2608_07388.ContinuousMap

namespace BanachLattice

/-! ### 1. Positive Projections on `C(K, ℝ)` (`main_CK`) -/

section ContinuousMapCase

private lemma continuousMap_proj_mono {K : Type*} [TopologicalSpace K]
    {P : C(K, ℝ) →ₗ[ℝ] C(K, ℝ)} (hP : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ P f) : Monotone P :=
  fun f g hfg ↦ sub_nonneg.mp <| by simpa only [map_sub] using hP (g - f) (sub_nonneg.mpr hfg)

private lemma continuousMap_proj_abs_eq_self {K : Type*} [TopologicalSpace K]
    {P : C(K, ℝ) →ₗ[ℝ] C(K, ℝ)} (hP_pos : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ P f)
    (hP_idem : ∀ f : C(K, ℝ), P (P f) = P f) {α : ℝ} (hα_pos : 0 < α)
    (hα_le : ∀ f : C(K, ℝ), 0 ≤ f → α • f ≤ P f) {h : C(K, ℝ)} (hh : h ∈ Set.range P) :
    P |h| = |h| := by
  obtain ⟨f₀, rfl⟩ := hh
  have hmono := continuousMap_proj_mono hP_pos
  have hle1 : P f₀ ≤ P |P f₀| := by have h1 := hmono (le_abs_self (P f₀)); rwa [hP_idem] at h1
  have hle2 : -P f₀ ≤ P |P f₀| := by
    have h2 := hmono (neg_le_abs (P f₀)); rwa [map_neg, hP_idem] at h2
  have hsub0 : 0 ≤ P |P f₀| - |P f₀| := sub_nonneg.mpr (sup_le hle1 hle2)
  have hα_sub := hα_le _ hsub0; rw [map_sub, hP_idem, sub_self] at hα_sub
  exact sub_eq_zero.mp <| le_antisymm
    (by simpa [smul_smul, hα_pos.ne'] using
      smul_le_smul_of_nonneg_left hα_sub (inv_pos.mpr hα_pos).le) hsub0

private lemma continuousMap_mem_range_sub_const_abs {K : Type*} [TopologicalSpace K]
    {P : C(K, ℝ) →ₗ[ℝ] C(K, ℝ)} (hP_pos : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ P f)
    (hP_idem : ∀ f : C(K, ℝ), P (P f) = P f) (hP_one : P 1 = 1) {α : ℝ} (hα_pos : 0 < α)
    (hα_le : ∀ f : C(K, ℝ), 0 ≤ f → α • f ≤ P f) {h : C(K, ℝ)} (hh : h ∈ Set.range P) (x : K) :
    P |h - h x • 1| = |h - h x • 1| ∧ |h - h x • 1| ∈ Set.range P := by
  obtain ⟨f₀, rfl⟩ := hh
  have heq := continuousMap_proj_abs_eq_self hP_pos hP_idem hα_pos hα_le
    ⟨P f₀ - (P f₀ x) • (1 : C(K, ℝ)), by rw [map_sub, map_smul, hP_idem, hP_one]⟩
  exact ⟨heq, |P f₀ - (P f₀ x) • 1|, heq⟩

private def projFiber {K : Type*} [TopologicalSpace K] (P : C(K, ℝ) →ₗ[ℝ] C(K, ℝ)) (x : K) :
    Set K := {y : K | ∀ h ∈ Set.range P, h y = h x}

private lemma self_mem_projFiber {K : Type*} [TopologicalSpace K] (P : C(K, ℝ) →ₗ[ℝ] C(K, ℝ))
    (x : K) : x ∈ projFiber P x := fun _ _ ↦ rfl

private lemma isClosed_projFiber {K : Type*} [TopologicalSpace K] (P : C(K, ℝ) →ₗ[ℝ] C(K, ℝ))
    (x : K) : IsClosed (projFiber P x) := by
  rw [show projFiber P x = ⋂ h : Set.range P, {y : K | h.1 y = h.1 x} by ext y; simp [projFiber]]
  exact isClosed_iInter fun h ↦ isClosed_eq h.1.continuous continuous_const

private noncomputable def rmkFiberMeasure {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] (P : C(K, ℝ) →ₗ[ℝ] C(K, ℝ))
    (hP_pos : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ P f) (hP_one : P 1 = 1) (x : K) :
    {μ : Measure K // IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ g : C(K, ℝ), ∫ s, g s ∂μ = P g x} := by
  let L : C(K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ P g x, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  have hex := LinearMap.exists_isProbabilityMeasure_integral_eq_div L (by simp [L, hP_one])
    (fun g hg ↦ hP_pos g hg x)
  exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1, fun g ↦ by
    have h1 : L 1 = 1 := by simp [L, hP_one]
    simpa [L, h1] using hex.choose_spec.2.2 g⟩

private lemma measure_projFiber_compl_eq_zero {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {P : C(K, ℝ) →ₗ[ℝ] C(K, ℝ)}
    (hP_pos : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ P f) (hP_idem : ∀ f : C(K, ℝ), P (P f) = P f)
    (hP_one : P 1 = 1) {α : ℝ} (hα_pos : 0 < α) (hα_le : ∀ f : C(K, ℝ), 0 ≤ f → α • f ≤ P f)
    (x : K) {μ : Measure K} [μ.Regular]
    (hμ : ∀ g : C(K, ℝ), ∫ s, g s ∂μ = P g x) : μ (projFiber P x)ᶜ = 0 := by
  have hlocal : ∀ y : {y : K // y ∈ (projFiber P x)ᶜ},
      ∃ U : Set K, IsOpen U ∧ y.1 ∈ U ∧ μ U = 0 := by
    rintro ⟨y, hy⟩; simp only [projFiber, mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hy
    obtain ⟨h, hh, hne⟩ := hy; let φ : C(K, ℝ) := |h - h x • 1|
    have hφP : P φ = φ :=
      (continuousMap_mem_range_sub_const_abs hP_pos hP_idem hP_one hα_pos hα_le hh x).1
    have hφ0 : ∫ s, φ s ∂μ = 0 := by rw [hμ φ, hφP]; simp [φ]
    have hφ_ae : (φ : K → ℝ) =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hφ0
    exact ⟨{s : K | 0 < φ s}, isOpen_lt continuous_const φ.continuous,
      by simpa [φ] using abs_pos.mpr (sub_ne_zero.mpr hne),
      measure_mono_null (fun _ hs ↦ ne_of_gt hs) (ae_iff.mp hφ_ae)⟩
  choose U hU_open hyU hU_zero using hlocal
  rw [(isClosed_projFiber P x).isOpen_compl.measure_eq_iSup_isCompact]
  simp only [ENNReal.iSup_eq_zero]; intro C hC_sub hC_comp
  obtain ⟨t, ht⟩ := hC_comp.elim_finite_subcover U hU_open fun y hy ↦
    Set.mem_iUnion.mpr ⟨⟨y, hC_sub hy⟩, hyU ⟨y, hC_sub hy⟩⟩
  exact le_antisymm ((measure_mono ht).trans ((measure_biUnion_finset_le t U).trans_eq
    (Finset.sum_eq_zero fun y _ ↦ hU_zero y))) bot_le

private lemma measure_eq_of_mem_projFiber {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] {P : C(K, ℝ) →ₗ[ℝ] C(K, ℝ)}
    {x y : K} (hy : y ∈ projFiber P x) {μ₁ μ₂ : Measure K} [μ₁.Regular] [μ₂.Regular]
    (hμ₁ : ∀ g : C(K, ℝ), ∫ s, g s ∂μ₁ = P g x) (hμ₂ : ∀ g : C(K, ℝ), ∫ s, g s ∂μ₂ = P g y) :
    μ₁ = μ₂ := Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ by
  simpa using ((hμ₁ f.toContinuousMap).trans
    (hy (P f.toContinuousMap) ⟨f.toContinuousMap, rfl⟩).symm).trans (hμ₂ f.toContinuousMap).symm

private lemma alpha_le_measureReal_singleton {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] {P : C(K, ℝ) →ₗ[ℝ] C(K, ℝ)}
    {α : ℝ} (hα_pos : 0 < α) (hα_le : ∀ f : C(K, ℝ), 0 ≤ f → α • f ≤ P f)
    (y : K) {μ : Measure K} [IsProbabilityMeasure μ] [μ.Regular]
    (hμ : ∀ g : C(K, ℝ), ∫ s, g s ∂μ = P g y) : α ≤ μ.real {y} := by
  have h_open : ∀ U : Set K, {y} ⊆ U → IsOpen U → ENNReal.ofReal α ≤ μ U := fun U hyU hUo ↦ by
    obtain ⟨g, hg0, hg1, hg_icc⟩ := exists_continuous_zero_one_of_isClosed hUo.isClosed_compl
      isClosed_singleton (Set.disjoint_compl_left_iff_subset.mpr hyU)
    have hg_le_ind : (g : K → ℝ) ≤ U.indicator (1 : K → ℝ) := fun s ↦ by
      by_cases hs : s ∈ U
      · simp [hs, (hg_icc s).2]
      · have hs' : s ∈ Uᶜ := hs; simp [hs, hg0 hs']
    have hα_le_int : α ≤ μ.real U := calc
      α = α * g y := by simp [hg1 (Set.mem_singleton y)]
      _ ≤ P g y := hα_le g (fun s ↦ (hg_icc s).1) y
      _ = ∫ s, g s ∂μ := (hμ g).symm
      _ ≤ ∫ s, U.indicator (1 : K → ℝ) s ∂μ := integral_mono
            (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            ((integrable_const (1 : ℝ)).indicator hUo.measurableSet) hg_le_ind
      _ = μ.real U := integral_indicator_one hUo.measurableSet
    exact (ENNReal.ofReal_le_ofReal hα_le_int).trans_eq (ENNReal.ofReal_toReal (measure_ne_top μ U))
  calc α = (ENNReal.ofReal α).toReal := (ENNReal.toReal_ofReal hα_pos.le).symm
    _ ≤ μ.real {y} := ENNReal.toReal_mono (measure_ne_top μ {y}) <| by
        rw [Set.measure_eq_iInf_isOpen {y} μ]
        exact le_iInf fun U ↦ le_iInf fun hyU ↦ le_iInf fun hUo ↦ h_open U hyU hUo

private lemma sum_measureReal_singleton {K : Type*} [MeasurableSpace K] [MeasurableSingletonClass K]
    (μ : Measure K) [IsFiniteMeasure μ] (S : Finset K) :
    ∑ y ∈ S, μ.real {y} = μ.real (S : Set K) := by
  have hbi : μ (⋃ y ∈ S, ({y} : Set K)) = ∑ y ∈ S, μ {y} :=
    measure_biUnion_finset (fun y₁ _ y₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
      fun y _ ↦ measurableSet_singleton y
  rw [show (⋃ y ∈ S, ({y} : Set K)) = (S : Set K) by ext z; simp] at hbi
  rw [measureReal_def, hbi, ENNReal.toReal_sum fun y _ ↦ measure_ne_top μ {y}]; rfl

private lemma finite_projFiber_and_card_bound {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] {P : C(K, ℝ) →ₗ[ℝ] C(K, ℝ)}
    {α : ℝ} (hα_pos : 0 < α) (hα_le : ∀ f : C(K, ℝ), 0 ≤ f → α • f ≤ P f)
    (μ : K → Measure K) (hprob : ∀ x, IsProbabilityMeasure (μ x))
    (hreg : ∀ x, (μ x).Regular) (hrepr : ∀ x (g : C(K, ℝ)), ∫ s, g s ∂(μ x) = P g x) (x : K) :
    (projFiber P x).Finite ∧ ∀ S : Finset K, (S : Set K) ⊆ projFiber P x →
      (S.card : ℝ) * α ≤ 1 := by
  let _ := hprob x; let _ := hreg x
  have hS_bound : ∀ S : Finset K, (S : Set K) ⊆ projFiber P x → (S.card : ℝ) * α ≤ 1 := fun S hS ↦
    have hsum : (S.card : ℝ) * α ≤ ∑ y ∈ S, (μ x).real {y} := calc
      (S.card : ℝ) * α = ∑ _ ∈ S, α := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ S, (μ x).real {y} := Finset.sum_le_sum fun y hy ↦ by
          let _ := hprob y; let _ := hreg y
          rw [measure_eq_of_mem_projFiber (hS hy) (hrepr x) (hrepr y)]
          exact alpha_le_measureReal_singleton hα_pos hα_le y (hrepr y)
    hsum.trans <| (sum_measureReal_singleton (μ x) S).le.trans <|
      (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [measureReal_def])
  refine ⟨?_, hS_bound⟩; by_contra hinf
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / α)
  obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have h1 := hS_bound S hS_sub; rw [hS_card] at h1; linarith [(div_lt_iff₀ hα_pos).mp hN]

private lemma exists_disjoint_open_urysohn_of_finset {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (S : Finset K) :
    ∃ (U W : K → Set K) (g : K → C(K, ℝ)),
      (∀ y ∈ S, IsOpen (U y)) ∧ (∀ y ∈ S, IsOpen (W y)) ∧ (∀ y ∈ S, y ∈ W y) ∧
      (∀ y ∈ S, W y ⊆ U y) ∧ (S : Set K).PairwiseDisjoint U ∧
      (∀ y ∈ S, Set.EqOn (g y) 1 (W y)) ∧ (∀ y ∈ S, Set.EqOn (g y) 0 (U y)ᶜ) ∧
      (∀ y ∈ S, ∀ s : K, (g y) s ∈ Set.Icc (0 : ℝ) 1) := by
  classical
  have hsep : ∀ p : K × K, p.1 ≠ p.2 →
      ∃ A B : Set K, IsOpen A ∧ IsOpen B ∧ p.1 ∈ A ∧ p.2 ∈ B ∧ Disjoint A B :=
    fun _ hne ↦ t2_separation hne
  let A : K → K → Set K := fun y y' ↦ if h : y = y' then Set.univ else (hsep (y, y') h).choose
  let B : K → K → Set K := fun y y' ↦
    if h : y = y' then Set.univ else (hsep (y, y') h).choose_spec.choose
  have hAB : ∀ {y y' : K} (hne : y ≠ y'), IsOpen (A y y') ∧ IsOpen (B y y') ∧
      y ∈ A y y' ∧ y' ∈ B y y' ∧ Disjoint (A y y') (B y y') := fun {y y'} hne ↦ by
    simpa [A, B, hne] using (hsep (y, y') hne).choose_spec.choose_spec
  let U : K → Set K := fun y ↦ ⋂ y' ∈ S.erase y, A y y' ∩ B y' y
  have hU_open : ∀ y, IsOpen (U y) := fun y ↦ isOpen_biInter_finset fun y' hy' ↦
    have hne : y ≠ y' := (Finset.mem_erase.mp hy').1.symm
    (hAB hne).1.inter (hAB hne.symm).2.1
  have hyU : ∀ y, y ∈ U y := fun y ↦ by
    simp only [U, Set.mem_iInter, Set.mem_inter_iff]; intro y' hy'
    have hne : y ≠ y' := (Finset.mem_erase.mp hy').1.symm
    exact ⟨(hAB hne).2.2.1, (hAB hne.symm).2.2.2.1⟩
  have hU_disj : (S : Set K).PairwiseDisjoint U := fun y₁ hy₁ y₂ hy₂ hne ↦
    Set.disjoint_left.mpr fun s hs₁ hs₂ ↦ (Set.disjoint_left.mp (hAB hne).2.2.2.2)
      ((Set.mem_iInter₂.mp hs₁) y₂ (Finset.mem_erase.mpr ⟨hne.symm, hy₂⟩)).1
      ((Set.mem_iInter₂.mp hs₂) y₁ (Finset.mem_erase.mpr ⟨hne, hy₁⟩)).2
  have hW_exists : ∀ y : K, ∃ (W₀ : Set K) (g₀ : C(K, ℝ)), IsOpen W₀ ∧ y ∈ W₀ ∧ W₀ ⊆ U y ∧
      Set.EqOn g₀ 1 W₀ ∧ Set.EqOn g₀ 0 (U y)ᶜ ∧ ∀ s : K, g₀ s ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
    obtain ⟨W₀, hW₀_open, hyW₀, hW₀_cl⟩ := normal_exists_closure_subset isClosed_singleton
      (hU_open y) (Set.singleton_subset_iff.mpr (hyU y))
    obtain ⟨g₀, hg0, hg1, hg_icc⟩ := exists_continuous_zero_one_of_isClosed
      (hU_open y).isClosed_compl isClosed_closure (Set.disjoint_compl_left_iff_subset.mpr hW₀_cl)
    exact ⟨W₀, g₀, hW₀_open, Set.singleton_subset_iff.mp hyW₀, subset_closure.trans hW₀_cl,
      fun s hs ↦ hg1 (subset_closure hs), hg0, hg_icc⟩
  choose W g hW_open hyW hWU hg1 hg0 hg_icc using hW_exists
  exact ⟨U, W, g, fun y _ ↦ hU_open y, fun y _ ↦ hW_open y, fun y _ ↦ hyW y,
    fun y _ ↦ hWU y, hU_disj, fun y _ ↦ hg1 y, fun y _ ↦ hg0 y, fun y _ ↦ hg_icc y⟩

private lemma exists_saturated_open_nhd {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] {P : C(K, ℝ) →ₗ[ℝ] C(K, ℝ)}
    (hP_pos : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ P f) (hP_idem : ∀ f : C(K, ℝ), P (P f) = P f)
    (hP_one : P 1 = 1) {α : ℝ} (hα_pos : 0 < α) (hα_le : ∀ f : C(K, ℝ), 0 ≤ f → α • f ≤ P f)
    (μ : K → Measure K) (hprob : ∀ x, IsProbabilityMeasure (μ x))
    (hreg : ∀ x, (μ x).Regular) (hrepr : ∀ x (g : C(K, ℝ)), ∫ s, g s ∂(μ x) = P g x)
    (x₀ : K) (S₀ : Finset K) (hS₀ : (S₀ : Set K) = projFiber P x₀)
    (U W : K → Set K) (g : K → C(K, ℝ)) (hW_open : ∀ y ∈ S₀, IsOpen (W y))
    (hWU : ∀ y ∈ S₀, W y ⊆ U y) (hyW : ∀ y ∈ S₀, y ∈ W y)
    (hU_disj : (S₀ : Set K).PairwiseDisjoint U)
    (hg1 : ∀ y ∈ S₀, Set.EqOn (g y) 1 (W y)) (hg0 : ∀ y ∈ S₀, Set.EqOn (g y) 0 (U y)ᶜ) :
    ∃ V : Set K, IsOpen V ∧ projFiber P x₀ ⊆ V ∧ V ⊆ ⋃ y ∈ S₀, W y ∧
      (∀ z ∈ V, ∀ w ∈ projFiber P z, w ∈ V) ∧ (∀ z ∈ V, ∀ y ∈ S₀, 0 < P (g y) z) := by
  let F : Set K := (⋃ y ∈ S₀, W y)ᶜ
  have hF_comp : IsCompact F := (isOpen_biUnion fun y hy ↦ hW_open y hy).isClosed_compl.isCompact
  have hF_cov : ∀ s : {s : K // s ∈ F},
      ∃ ψ : C(K, ℝ), ψ ∈ Set.range P ∧ 0 ≤ ψ ∧ (∀ z ∈ projFiber P x₀, ψ z = 0) ∧ 0 < ψ s.1 := by
    rintro ⟨s, hsF⟩
    have hs_not_fib : s ∉ projFiber P x₀ := fun hs_fib ↦
      have hsS₀ : s ∈ S₀ := by rwa [← Finset.mem_coe, hS₀]
      hsF (Set.mem_biUnion hsS₀ (hyW s hsS₀))
    simp only [projFiber, Set.mem_ofPred_eq, not_forall] at hs_not_fib
    obtain ⟨h, hh, hne⟩ := hs_not_fib; let ψ : C(K, ℝ) := |h - h x₀ • 1|
    exact ⟨ψ, (continuousMap_mem_range_sub_const_abs hP_pos hP_idem hP_one hα_pos hα_le hh x₀).2,
      fun _ ↦ abs_nonneg _, fun z hz ↦ by simp [ψ, hz h hh],
      by simpa [ψ] using abs_pos.mpr (sub_ne_zero.mpr hne)⟩
  choose ψ hψ_mem hψ_nonneg hψ_fib hψ_pos using hF_cov
  obtain ⟨T, hT⟩ := hF_comp.elim_finite_subcover (fun s ↦ {z : K | 0 < ψ s z})
    (fun s ↦ isOpen_lt continuous_const (ψ s).continuous)
    (fun s hs ↦ Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hψ_pos ⟨s, hs⟩⟩)
  let Ψ : C(K, ℝ) := ∑ s ∈ T, ψ s
  have hΨ_mem : Ψ ∈ Set.range P :=
    (show ∀ A : Finset {s : K // s ∈ F}, (∑ s ∈ A, ψ s) ∈ Set.range P from fun A ↦ by
      classical
      induction A using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a A ha ih =>
        obtain ⟨u, hu⟩ := hψ_mem a; obtain ⟨v, hv⟩ := ih
        exact ⟨u + v, by rw [Finset.sum_insert ha, map_add, hu, hv]⟩) T
  have hΨ_fib : ∀ z ∈ projFiber P x₀, Ψ z = 0 := fun z hz ↦ by
    simp only [Ψ, ContinuousMap.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun s _ ↦ hψ_fib s z hz
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ F, δ ≤ Ψ z := by
    by_cases hFe : F.Nonempty
    · obtain ⟨z_min, hz_min_F, hz_min⟩ := hF_comp.exists_isMinOn hFe Ψ.continuous.continuousOn
      obtain ⟨s, hsT, hzOs⟩ := Set.mem_iUnion₂.mp (hT hz_min_F)
      exact ⟨Ψ z_min, by
        simp only [Ψ, ContinuousMap.coe_sum, Finset.sum_apply]
        exact Finset.sum_pos' (fun a _ ↦ hψ_nonneg a z_min) ⟨s, hsT, hzOs⟩, fun z hz ↦ hz_min hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hFe
      exact ⟨1, zero_lt_one, fun z hz ↦ by simp [hFe] at hz⟩
  let V : Set K := {z : K | Ψ z < δ} ∩ ⋂ y ∈ S₀, {z : K | 0 < P (g y) z}
  refine ⟨V, (isOpen_lt Ψ.continuous continuous_const).inter
    (isOpen_biInter_finset fun y _ ↦ isOpen_lt continuous_const (P (g y)).continuous),
    fun z hz ↦ ⟨by simpa [hΨ_fib z hz] using hδ_pos, ?_⟩,
    fun z hz ↦ by by_contra hz_not; exact (hδ_le z hz_not).not_gt hz.1,
    fun z hz w hw ↦ ⟨by simpa [hw Ψ hΨ_mem] using hz.1, ?_⟩,
    fun z hz y hyS₀ ↦ (Set.mem_iInter₂.mp hz.2) y hyS₀⟩
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq]; intro y hyS₀
    have hy_fib : y ∈ projFiber P x₀ := by rwa [← hS₀, Finset.mem_coe]
    rw [hz (P (g y)) ⟨g y, rfl⟩, ← hrepr x₀ (g y)]
    let _ := hprob x₀; let _ := hreg x₀; let _ := hprob y; let _ := hreg y
    have hg_ae : (g y : K → ℝ) =ᵐ[μ x₀] ({y} : Set K).indicator 1 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨projFiber P x₀,
        mem_ae_iff.mpr (measure_projFiber_compl_eq_zero hP_pos hP_idem hP_one hα_pos hα_le x₀
          (hrepr x₀)), fun s hs ↦ by
        have hsS₀ : s ∈ S₀ := by rwa [← Finset.mem_coe, hS₀]
        by_cases hsy : s = y
        · subst hsy; simp [hg1 s hyS₀ (hyW s hyS₀)]
        · simp [hsy, hg0 y hyS₀ fun hsUy ↦ (Set.disjoint_left.mp (hU_disj hyS₀ hsS₀ (Ne.symm hsy)))
            hsUy (hWU s hsS₀ (hyW s hsS₀))]⟩
    rw [integral_congr_ae hg_ae, integral_indicator_one (measurableSet_singleton y),
      measure_eq_of_mem_projFiber hy_fib (hrepr x₀) (hrepr y)]
    exact hα_pos.trans_le (alpha_le_measureReal_singleton hα_pos hα_le y (hrepr y))
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq]; intro y hyS₀
    simpa [hw (P (g y)) ⟨g y, rfl⟩] using (Set.mem_iInter₂.mp hz.2) y hyS₀

private lemma measureReal_singleton_eq_proj_of_mem {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] {P : C(K, ℝ) →ₗ[ℝ] C(K, ℝ)}
    (hP_pos : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ P f) (hP_idem : ∀ f : C(K, ℝ), P (P f) = P f)
    (hP_one : P 1 = 1) {α : ℝ} (hα_pos : 0 < α) (hα_le : ∀ f : C(K, ℝ), 0 ≤ f → α • f ≤ P f)
    (μ : K → Measure K) (hprob : ∀ x, IsProbabilityMeasure (μ x))
    (hreg : ∀ x, (μ x).Regular) (hrepr : ∀ x (g : C(K, ℝ)), ∫ s, g s ∂(μ x) = P g x)
    (hfin : ∀ x, (projFiber P x).Finite) (S₀ : Finset K)
    (hmax : ∀ x : K, (hfin x).toFinset.card ≤ S₀.card)
    (U W : K → Set K) (g : K → C(K, ℝ)) (hWU : ∀ y ∈ S₀, W y ⊆ U y)
    (hU_disj : (S₀ : Set K).PairwiseDisjoint U)
    (hg1 : ∀ y ∈ S₀, Set.EqOn (g y) 1 (W y)) (hg0 : ∀ y ∈ S₀, Set.EqOn (g y) 0 (U y)ᶜ)
    (V : Set K) (_hV_sub : V ⊆ ⋃ y ∈ S₀, W y) (_hV_sat : ∀ z ∈ V, ∀ w ∈ projFiber P z, w ∈ V)
    (hV_pos : ∀ z ∈ V, ∀ y ∈ S₀, 0 < P (g y) z)
    {z y₀ : K} (hzV : z ∈ V) (hy₀ : y₀ ∈ S₀) (hzW : z ∈ W y₀) :
    (μ z).real {z} = P (g y₀) z := by
  classical
  let _ := hprob z; let _ := hreg z
  have hcompl0 := measure_projFiber_compl_eq_zero hP_pos hP_idem hP_one hα_pos hα_le z (hrepr z)
  let Fz : Finset K := (hfin z).toFinset
  have hmeet : ∀ y ∈ S₀, (Fz.filter (fun w ↦ w ∈ U y)).Nonempty := fun y hyS₀ ↦ by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hg_ae : (g y : K → ℝ) =ᵐ[μ z] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨projFiber P z, mem_ae_iff.mpr hcompl0, fun w hw ↦ hg0 y hyS₀ fun hwU ↦ by
        have hwF : w ∈ Fz.filter (fun w ↦ w ∈ U y) :=
          Finset.mem_filter.mpr ⟨(hfin z).mem_toFinset.mpr hw, hwU⟩
        rw [hempty] at hwF; exact Finset.notMem_empty w hwF⟩
    exact (hV_pos z hzV y hyS₀).ne' (by rw [← hrepr z (g y), integral_congr_ae hg_ae]; simp)
  have hcard_sum : ∑ y ∈ S₀, (Fz.filter (fun w ↦ w ∈ U y)).card ≤ Fz.card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card fun w hw ↦
        (Finset.mem_filter.mp (Finset.mem_biUnion.mp hw).choose_spec.2).1
    · exact fun y₁ hy₁ y₂ hy₂ hne ↦ Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
        (Set.disjoint_left.mp (hU_disj hy₁ hy₂ hne))
          (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
  have hcard_ge1 : ∀ y ∈ S₀, 1 ≤ (Fz.filter (fun w ↦ w ∈ U y)).card :=
    fun y hy ↦ Finset.card_pos.mpr (hmeet y hy)
  have hcard_eq1 : (Fz.filter (fun w ↦ w ∈ U y₀)).card = 1 := by
    by_contra hne1
    have hsum_gt : S₀.card < ∑ y ∈ S₀, (Fz.filter (fun w ↦ w ∈ U y)).card :=
      (by simp : S₀.card = ∑ _ ∈ S₀, 1).trans_lt <| Finset.sum_lt_sum hcard_ge1
        ⟨y₀, hy₀, lt_of_le_of_ne (hcard_ge1 y₀ hy₀) (Ne.symm hne1)⟩
    linarith [hmax z, hcard_sum]
  have hz_mem_filt : z ∈ Fz.filter (fun w ↦ w ∈ U y₀) :=
    Finset.mem_filter.mpr ⟨(hfin z).mem_toFinset.mpr (self_mem_projFiber P z), hWU y₀ hy₀ hzW⟩
  have hfilt_eq : Fz.filter (fun w ↦ w ∈ U y₀) = {z} :=
    Finset.card_eq_one.mp hcard_eq1 |>.elim fun a ha ↦ by
      rw [ha] at hz_mem_filt ⊢; simp [Finset.mem_singleton.mp hz_mem_filt]
  have hg_ae : (g y₀ : K → ℝ) =ᵐ[μ z] ({z} : Set K).indicator 1 :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨projFiber P z, mem_ae_iff.mpr hcompl0, fun s hs ↦ by
      by_cases hsz : s = z
      · subst hsz; simp [hg1 y₀ hy₀ hzW]
      · simp [hsz, hg0 y₀ hy₀ fun hsU ↦ hsz <| by
          have hmem : s ∈ Fz.filter (fun w ↦ w ∈ U y₀) :=
            Finset.mem_filter.mpr ⟨(hfin z).mem_toFinset.mpr hs, hsU⟩
          rwa [hfilt_eq, Finset.mem_singleton] at hmem]⟩
  rw [← hrepr z (g y₀), integral_congr_ae hg_ae,
    integral_indicator_one (measurableSet_singleton z)]

/-- **Main $C(K)$ Theorem (`main_CK`)**: let `K` be a nonempty compact Hausdorff space,
`P : C(K, ℝ) →ₗ[ℝ] C(K, ℝ)` a positive projection with `P 1 = 1`, and `α ≥ 0` satisfying:
(i) `α • f ≤ P f` for all `0 ≤ f`, and
(ii) `‖f‖ ≤ α` whenever `0 ≤ f * g ≤ P g` for all `0 ≤ g`.
Then either `α = 0` or `α = 1 / n` for some `n : ℕ` with `0 < n`. -/
theorem constantDiagonal_continuousMap {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Nonempty K] (P : C(K, ℝ) →ₗ[ℝ] C(K, ℝ))
    (hP_pos : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ P f) (hP_idem : ∀ f : C(K, ℝ), P (P f) = P f)
    (hP_one : P 1 = 1) {α : ℝ} (hα0 : 0 ≤ α)
    (hα_le : ∀ f : C(K, ℝ), 0 ≤ f → α • f ≤ P f)
    (hmult : ∀ f : C(K, ℝ), (∀ g : C(K, ℝ), 0 ≤ g → 0 ≤ f * g ∧ f * g ≤ P g) → ‖f‖ ≤ α) :
    α = 0 ∨ ∃ n : ℕ, 0 < n ∧ α = 1 / (n : ℝ) := by
  by_cases hα_eq : α = 0
  · exact Or.inl hα_eq
  right
  have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα_eq)
  let _ : MeasurableSpace K := borel K; let _ : BorelSpace K := ⟨rfl⟩
  let μ_raw := fun x : K ↦ rmkFiberMeasure P hP_pos hP_one x
  let μ : K → Measure K := fun x ↦ (μ_raw x).1
  have hprob : ∀ x, IsProbabilityMeasure (μ x) := fun x ↦ (μ_raw x).2.1
  have hreg : ∀ x, (μ x).Regular := fun x ↦ (μ_raw x).2.2.1
  have hrepr : ∀ x (g : C(K, ℝ)), ∫ s, g s ∂(μ x) = P g x := fun x ↦ (μ_raw x).2.2.2
  have hfin_all := fun x ↦ finite_projFiber_and_card_bound hα_pos hα_le μ hprob hreg hrepr x
  let hfin : ∀ x : K, (projFiber P x).Finite := fun x ↦ (hfin_all x).1
  let cards : Set ℕ := {n : ℕ | ∃ x : K, (hfin x).toFinset.card = n}
  have hcards_ne : cards.Nonempty := ⟨_, Classical.arbitrary K, rfl⟩
  have hcards_bdd : BddAbove cards := ⟨Nat.ceil (1 / α), by
    rintro _ ⟨x, rfl⟩
    exact_mod_cast ((le_div_iff₀ hα_pos).mpr ((hfin_all x).2 _ (by simp))).trans
      (Nat.le_ceil (1 / α))⟩
  obtain ⟨x₀, hx₀⟩ := Nat.sSup_mem hcards_ne hcards_bdd
  let S₀ : Finset K := (hfin x₀).toFinset
  have hS₀_eq : (S₀ : Set K) = projFiber P x₀ := (hfin x₀).coe_toFinset
  have hN₀_pos : 0 < S₀.card := Finset.card_pos.mpr ⟨x₀, by simp [S₀, self_mem_projFiber]⟩
  have hmax : ∀ x : K, (hfin x).toFinset.card ≤ S₀.card := fun x ↦
    hx₀ ▸ le_csSup hcards_bdd ⟨x, rfl⟩
  refine ⟨S₀.card, hN₀_pos, ?_⟩
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hN₀_pos.ne'), mul_comm]
  by_contra hne_one
  have hlt_one : (S₀.card : ℝ) * α < 1 := lt_of_le_of_ne ((hfin_all x₀).2 S₀ (by simp [S₀])) hne_one
  let _ := hprob x₀; let _ := hreg x₀
  have hcompl0 : μ x₀ (projFiber P x₀)ᶜ = 0 :=
    measure_projFiber_compl_eq_zero hP_pos hP_idem hP_one hα_pos hα_le x₀ (hrepr x₀)
  have hsum_one : ∑ y ∈ S₀, (μ x₀).real {y} = 1 := by
    have hfib1 : (μ x₀) (projFiber P x₀) = 1 :=
      (prob_compl_eq_zero_iff (isClosed_projFiber P x₀).measurableSet).mp hcompl0
    rw [sum_measureReal_singleton (μ x₀) S₀, hS₀_eq, measureReal_def, hfib1]; simp
  have hex_y₀ : ∃ y₀ ∈ S₀, α < (μ x₀).real {y₀} := by
    by_contra hno; push Not at hno
    linarith [(Finset.sum_le_sum hno).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul] : ∑ _ ∈ S₀, α = (S₀.card : ℝ) * α)]
  obtain ⟨y₀, hy₀, hy₀_gt⟩ := hex_y₀
  obtain ⟨U, W, g, -, hW_open, hyW, hWU, hU_disj, hg1, hg0, -⟩ :=
    exists_disjoint_open_urysohn_of_finset S₀
  obtain ⟨V, hV_open, hV_fib, hV_sub, hV_sat, hV_pos⟩ :=
    exists_saturated_open_nhd hP_pos hP_idem hP_one hα_pos hα_le μ hprob hreg hrepr x₀ S₀
      hS₀_eq U W g hW_open hWU hyW hU_disj hg1 hg0
  have hy₀_mem : y₀ ∈ projFiber P x₀ := hS₀_eq ▸ Finset.mem_coe.mpr hy₀
  have hPg_y₀ : P (g y₀) y₀ = (μ x₀).real {y₀} := by
    have hsing := measureReal_singleton_eq_proj_of_mem hP_pos hP_idem hP_one hα_pos hα_le μ hprob
      hreg hrepr hfin S₀ hmax U W g hWU hU_disj hg1 hg0 V hV_sub hV_sat hV_pos
      (hV_fib hy₀_mem) hy₀ (hyW y₀ hy₀)
    rw [measure_eq_of_mem_projFiber hy₀_mem (hrepr x₀) (hrepr y₀), hsing]
  let β : ℝ := (α + P (g y₀) y₀) / 2
  have hα_lt_β : α < β := by dsimp [β]; linarith
  have hβ_lt_Pg : β < P (g y₀) y₀ := by dsimp [β]; linarith
  let W' : Set K := V ∩ W y₀ ∩ {z : K | β < P (g y₀) z}
  have hW'_open : IsOpen W' :=
    (hV_open.inter (hW_open y₀ hy₀)).inter (isOpen_lt continuous_const (P (g y₀)).continuous)
  obtain ⟨h_ury, hh0, hh1, hh_icc⟩ := exists_continuous_zero_one_of_isClosed hW'_open.isClosed_compl
    isClosed_singleton (Set.disjoint_compl_left_iff_subset.mpr
      (Set.singleton_subset_iff.mpr ⟨⟨hV_fib hy₀_mem, hyW y₀ hy₀⟩, hβ_lt_Pg⟩))
  let f : C(K, ℝ) := β • h_ury
  have hf_le : ∀ k : C(K, ℝ), 0 ≤ k → 0 ≤ f * k ∧ f * k ≤ P k := fun k hk0 ↦
    ⟨fun z ↦ mul_nonneg (mul_nonneg (hα_pos.le.trans hα_lt_β.le) (hh_icc z).1) (hk0 z), fun z ↦ by
      change β * h_ury z * k z ≤ P k z
      by_cases hzW' : z ∈ W'
      · have hPg_z : (μ z).real {z} = P (g y₀) z :=
          measureReal_singleton_eq_proj_of_mem hP_pos hP_idem hP_one hα_pos hα_le μ hprob hreg
            hrepr hfin S₀ hmax U W g hWU hU_disj hg1 hg0 V hV_sub hV_sat hV_pos
            hzW'.1.1 hy₀ hzW'.1.2
        let _ := hprob z; let _ := hreg z
        have hind_le : ({z} : Set K).indicator (fun _ ↦ k z) ≤ (k : K → ℝ) := fun s ↦ by
          by_cases hsz : s = z
          · subst hsz; simp
          · simp only [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hsz)]; exact hk0 s
        have hle_sing : (μ z).real {z} * k z ≤ P k z := calc
          (μ z).real {z} * k z = ∫ s, ({z} : Set K).indicator (fun _ ↦ k z) s ∂(μ z) := by
            rw [integral_indicator_const (k z) (measurableSet_singleton z), smul_eq_mul]
          _ ≤ ∫ s, k s ∂(μ z) := integral_mono
            ((integrable_const (k z)).indicator (measurableSet_singleton z))
            (k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            hind_le
          _ = P k z := hrepr z k
        have h1 : β * h_ury z ≤ (μ z).real {z} := calc
          β * h_ury z ≤ β * 1 := mul_le_mul_of_nonneg_left (hh_icc z).2 (hα_pos.le.trans hα_lt_β.le)
          _ = β := mul_one β
          _ ≤ P (g y₀) z := hzW'.2.le
          _ = (μ z).real {z} := hPg_z.symm
        exact (mul_le_mul_of_nonneg_right h1 (hk0 z)).trans hle_sing
      · rw [show h_ury z = 0 from hh0 hzW', mul_zero, zero_mul]; exact hP_pos k hk0 z⟩
  have hf_norm_le : ‖f‖ ≤ α := hmult f hf_le
  have hβ_le_norm : β ≤ ‖f‖ := calc
    β = |f y₀| := by simp [f, hh1 (Set.mem_singleton y₀), abs_of_pos (hα_pos.trans hα_lt_β)]
    _ = ‖f y₀‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f‖ := f.norm_coe_le_norm y₀
  linarith

/-- Specialization of `constantDiagonal_continuousMap` to continuous linear projections
`P : C(K, ℝ) →L[ℝ] C(K, ℝ)`. -/
theorem constantDiagonal_continuousMap_clm {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Nonempty K] (P : C(K, ℝ) →L[ℝ] C(K, ℝ))
    (hP_pos : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ P f) (hP_idem : ∀ f : C(K, ℝ), P (P f) = P f)
    (hP_one : P 1 = 1) {α : ℝ} (hα0 : 0 ≤ α)
    (hα_le : ∀ f : C(K, ℝ), 0 ≤ f → α • f ≤ P f)
    (hmult : ∀ f : C(K, ℝ), (∀ g : C(K, ℝ), 0 ≤ g → 0 ≤ f * g ∧ f * g ≤ P g) → ‖f‖ ≤ α) :
    α = 0 ∨ ∃ n : ℕ, 0 < n ∧ α = 1 / (n : ℝ) :=
  constantDiagonal_continuousMap P.toLinearMap hP_pos hP_idem hP_one hα0 hα_le hmult

end ContinuousMapCase

/-! ### 2. Constant Diagonal on Dedekind Complete Vector Lattices (`\label{cor:main}`) -/

section ConeHelpers

/-- Kantorovich cone-additive linear extension of a positive-homogeneous additive map on `X₊`. -/
def extendConeLinearMap {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] [PosSMulMono ℝ X] (τ : X → X)
    (hadd : ∀ ⦃x y : X⦄, 0 ≤ x → 0 ≤ y → τ (x + y) = τ x + τ y)
    (hsmul : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃x : X⦄, 0 ≤ x → τ (c • x) = c • τ x) :
    X →ₗ[ℝ] X :=
  have hdiff : ∀ ⦃u v : X⦄, 0 ≤ u → 0 ≤ v → τ (u - v)⁺ - τ (u - v)⁻ = τ u - τ v :=
    fun u v hu hv ↦ sub_eq_sub_iff_add_eq_add.mpr <| by
      have h1 := sub_eq_iff_eq_add.mp (posPart_sub_negPart (u - v))
      have hτ := congr_arg τ (show (u - v)⁺ + v = u + (u - v)⁻ by rw [h1]; abel)
      rwa [hadd (posPart_nonneg _) hv, hadd hu (negPart_nonneg _)] at hτ
  { toFun := fun x ↦ τ x⁺ - τ x⁻
    map_add' := fun x y ↦ by
      rw [show x + y = (x⁺ + y⁺) - (x⁻ + y⁻) by
          conv_lhs => rw [← posPart_sub_negPart x, ← posPart_sub_negPart y]
          abel,
        hdiff (add_nonneg (posPart_nonneg x) (posPart_nonneg y))
          (add_nonneg (negPart_nonneg x) (negPart_nonneg y)),
        hadd (posPart_nonneg x) (posPart_nonneg y), hadd (negPart_nonneg x) (negPart_nonneg y)]
      abel
    map_smul' := fun c x ↦ by
      simp only [RingHom.id_apply]
      rcases le_total 0 c with hc | hc
      · rw [show c • x = c • x⁺ - c • x⁻ by rw [← smul_sub, posPart_sub_negPart],
          hdiff (smul_nonneg hc (posPart_nonneg x)) (smul_nonneg hc (negPart_nonneg x)),
          hsmul hc (posPart_nonneg x), hsmul hc (negPart_nonneg x), smul_sub]
      · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
        rw [show c • x = (-c) • x⁻ - (-c) • x⁺ by
            conv_lhs => rw [← posPart_sub_negPart x]
            rw [smul_sub, neg_smul, neg_smul, sub_neg_eq_add, sub_eq_add_neg, add_comm],
          hdiff (smul_nonneg hnc (negPart_nonneg x)) (smul_nonneg hnc (posPart_nonneg x)),
          hsmul hnc (negPart_nonneg x), hsmul hnc (posPart_nonneg x)]
        simp [neg_smul, sub_eq_add_neg, add_comm] }

/-- Evaluation of `extendConeLinearMap` on nonnegative elements `0 ≤ x`. -/
lemma extendConeLinearMap_apply_of_nonneg {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] (τ : X → X)
    (hadd : ∀ ⦃x y : X⦄, 0 ≤ x → 0 ≤ y → τ (x + y) = τ x + τ y)
    (hsmul : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃x : X⦄, 0 ≤ x → τ (c • x) = c • τ x) {x : X} (hx : 0 ≤ x) :
    extendConeLinearMap τ hadd hsmul x = τ x := by
  have hzero : τ 0 = 0 := by simpa using hsmul (le_refl (0 : ℝ)) (le_refl (0 : X))
  change τ x⁺ - τ x⁻ = τ x
  rw [posPart_eq_self.mpr hx, negPart_eq_zero.mpr hx, hzero, sub_zero]

/-- Additivity and positive homogeneity of `x ↦ sSup (A x)` for a Riesz-splitting cone family. -/
lemma sSup_cone_homog {X : Type*} [AddCommGroup X] [ConditionallyCompleteLattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] (A : X → Set X)
    (h0 : ∀ {x : X}, 0 ≤ x → (A x).Nonempty ∧ BddAbove (A x))
    (hsplit : ∀ ⦃x₁ x₂ : X⦄, 0 ≤ x₁ → 0 ≤ x₂ →
      ∀ w ∈ A (x₁ + x₂), ∃ w₁ ∈ A x₁, ∃ w₂ ∈ A x₂, w = w₁ + w₂)
    (hadd : ∀ ⦃x₁ x₂ : X⦄, 0 ≤ x₁ → 0 ≤ x₂ → ∀ w₁ ∈ A x₁, ∀ w₂ ∈ A x₂, w₁ + w₂ ∈ A (x₁ + x₂))
    (hsmul0 : A 0 = {0})
    (hsmul_pos : ∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃x : X⦄, 0 ≤ x → A (c • x) = (c • ·) '' A x) :
    (∀ ⦃x₁ x₂ : X⦄, 0 ≤ x₁ → 0 ≤ x₂ → sSup (A (x₁ + x₂)) = sSup (A x₁) + sSup (A x₂)) ∧
    (∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃x : X⦄, 0 ≤ x → sSup (A (c • x)) = c • sSup (A x)) := by
  refine ⟨fun x₁ x₂ hx₁ hx₂ ↦ le_antisymm ?_ ?_, fun c hc x hx ↦ ?_⟩
  · refine csSup_le (h0 (add_nonneg hx₁ hx₂)).1 fun w hw ↦ ?_
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hsplit hx₁ hx₂ w hw
    exact add_le_add (le_csSup (h0 hx₁).2 hw₁) (le_csSup (h0 hx₂).2 hw₂)
  · rw [← le_sub_iff_add_le]; refine csSup_le (h0 hx₁).1 fun w₁ hw₁ ↦ ?_
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']; refine csSup_le (h0 hx₂).1 fun w₂ hw₂ ↦ ?_
    exact le_sub_iff_add_le'.mpr (le_csSup (h0 (add_nonneg hx₁ hx₂)).2 (hadd hx₁ hx₂ w₁ hw₁ w₂ hw₂))
  · rcases hc.eq_or_lt with rfl | hc_pos
    · simp [hsmul0]
    · rw [hsmul_pos hc_pos hx]
      exact ((OrderIso.smulRight hc_pos).map_csSup' (h0 hx).1 (h0 hx).2).symm

end ConeHelpers

section ConstantDiagonal

/-- A linear operator `P : X →ₗ[ℝ] X` on a real vector lattice has *constant diagonal* `α : ℝ` if
`0 ≤ α`, `α • id ≤ P`, and every positive operator `T : X →ₗ[ℝ] X` bounded above by both `l • id`
(for some `l ≥ 0`) and `P` satisfies `T ≤ α • id`. -/
def HasConstantDiagonal {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    (P : X →ₗ[ℝ] X) (α : ℝ) : Prop :=
  0 ≤ α ∧ (∀ x : X, 0 ≤ x → α • x ≤ P x) ∧
    ∀ T : X →ₗ[ℝ] X, (∀ x : X, 0 ≤ x → 0 ≤ T x) →
      (∃ l : ℝ, 0 ≤ l ∧ ∀ x : X, 0 ≤ x → T x ≤ l • x) →
      (∀ x : X, 0 ≤ x → T x ≤ P x) → ∀ x : X, 0 ≤ x → T x ≤ α • x

/-- Definitional unfolding of `BanachLattice.HasConstantDiagonal`. -/
theorem hasConstantDiagonal_def {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    (P : X →ₗ[ℝ] X) (α : ℝ) :
    HasConstantDiagonal P α = (0 ≤ α ∧ (∀ x : X, 0 ≤ x → α • x ≤ P x) ∧
      ∀ T : X →ₗ[ℝ] X, (∀ x : X, 0 ≤ x → 0 ≤ T x) →
        (∃ l : ℝ, 0 ≤ l ∧ ∀ x : X, 0 ≤ x → T x ≤ l • x) →
        (∀ x : X, 0 ≤ x → T x ≤ P x) → ∀ x : X, 0 ≤ x → T x ≤ α • x) := rfl

/-- Characterization of `BanachLattice.HasConstantDiagonal`. -/
@[simp, grind =]
theorem hasConstantDiagonal_iff {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    (P : X →ₗ[ℝ] X) (α : ℝ) :
    HasConstantDiagonal P α ↔ 0 ≤ α ∧ (∀ x : X, 0 ≤ x → α • x ≤ P x) ∧
      ∀ T : X →ₗ[ℝ] X, (∀ x : X, 0 ≤ x → 0 ≤ T x) →
        (∃ l : ℝ, 0 ≤ l ∧ ∀ x : X, 0 ≤ x → T x ≤ l • x) →
        (∀ x : X, 0 ≤ x → T x ≤ P x) → ∀ x : X, 0 ≤ x → T x ≤ α • x := Iff.rfl

private lemma exists_extension_of_mult_le_proj {X : Type*} [AddCommGroup X]
    [ConditionallyCompleteLattice X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    {P : X →ₗ[ℝ] X} (hP_pos : ∀ x : X, 0 ≤ x → 0 ≤ P x) {v : X} (hv : 0 ≤ v) (hv0 : v ≠ 0)
    [CompleteSpace (VectorLattice.PrincipalIdeal X v hv)]
    (P_I : VectorLattice.PrincipalIdeal X v hv →ₗ[ℝ] VectorLattice.PrincipalIdeal X v hv)
    (hPI_val : ∀ y : VectorLattice.PrincipalIdeal X v hv, (P_I y).1 = P y.1)
    (f : C(AMCharacter (VectorLattice.PrincipalIdeal X v hv) VectorLattice.PrincipalIdeal.unit, ℝ))
    (hf_le : ∀ g, 0 ≤ g →
      0 ≤ f * g ∧ f * g ≤ principalIdealEquivContinuousMap hv hv0
        (P_I ((principalIdealEquivContinuousMap hv hv0).symm g))) :
    ∃ T : X →ₗ[ℝ] X,
      (∀ x : X, 0 ≤ x → 0 ≤ T x) ∧ (∀ x : X, 0 ≤ x → T x ≤ ‖f‖ • x) ∧
      (∀ x : X, 0 ≤ x → T x ≤ P x) ∧
      ∀ y : VectorLattice.PrincipalIdeal X v hv, 0 ≤ y →
        T y.1 = ((principalIdealEquivContinuousMap hv hv0).symm
          (f * principalIdealEquivContinuousMap hv hv0 y)).1 := by
  let e := principalIdealEquivContinuousMap hv hv0
  have he_le_iff : ∀ x y : VectorLattice.PrincipalIdeal X v hv, e x ≤ e y ↔ x ≤ y := fun x y ↦ by
    rw [← sup_eq_right, ← sup_eq_right, ← principalIdealEquivContinuousMap_map_sup hv hv0 x y]
    exact e.toEquiv.apply_eq_iff_eq
  have he_symm_le_iff : ∀ g₁ g₂, e.symm g₁ ≤ e.symm g₂ ↔ g₁ ≤ g₂ := fun g₁ g₂ ↦ by
    rw [← he_le_iff, e.apply_symm_apply, e.apply_symm_apply]
  let S_f : VectorLattice.PrincipalIdeal X v hv →ₗ[ℝ] VectorLattice.PrincipalIdeal X v hv :=
    { toFun := fun y ↦ e.symm (f * e y), map_add' := fun _ _ ↦ by simp [mul_add]
      map_smul' := fun _ _ ↦ by simp }
  have hSf_pos : ∀ y, 0 ≤ y → 0 ≤ S_f y := fun y hy ↦ by
    simpa [S_f] using (he_symm_le_iff 0 (f * e y)).mpr
      (hf_le (e y) (by simpa [e] using (he_le_iff 0 y).mpr hy)).1
  have hSf_le_PI : ∀ y, 0 ≤ y → S_f y ≤ P_I y := fun y hy ↦ by
    simpa [S_f, e] using (he_symm_le_iff (f * e y) (e (P_I y))).mpr
      (by simpa [e] using (hf_le (e y) (by simpa [e] using (he_le_iff 0 y).mpr hy)).2)
  have hSf_le_norm : ∀ y, 0 ≤ y → S_f y ≤ ‖f‖ • y := fun y hy ↦ by
    have hey0 : (0 : C(_, ℝ)) ≤ e y := by simpa [e] using (he_le_iff 0 y).mpr hy
    simpa [S_f] using (he_symm_le_iff (f * e y) (‖f‖ • e y)).mpr
      fun s ↦ mul_le_mul_of_nonneg_right (f.apply_le_norm s) (hey0 s)
  have hSf_mono : Monotone S_f := fun y₁ y₂ hy ↦
    sub_nonneg.mp <| by simpa only [map_sub] using hSf_pos (y₂ - y₁) (sub_nonneg.mpr hy)
  have hP_mono : Monotone P := fun a b hab ↦
    sub_nonneg.mp <| by simpa only [map_sub] using hP_pos (b - a) (sub_nonneg.mpr hab)
  let A : X → Set X := fun x ↦
    {w : X | ∃ y : VectorLattice.PrincipalIdeal X v hv, 0 ≤ y ∧ y.1 ≤ x ∧ w = (S_f y).1}
  have hA_bdd_P : ∀ {x : X}, 0 ≤ x → ∀ w ∈ A x, w ≤ P x := by
    rintro x _ _ ⟨y, hy0, hyx, rfl⟩
    exact (VectorLattice.PrincipalIdeal.le_iff.mp (hSf_le_PI y hy0)).trans
      ((hPI_val y).symm ▸ hP_mono hyx)
  have hA_bdd_norm : ∀ {x : X}, 0 ≤ x → ∀ w ∈ A x, w ≤ ‖f‖ • x := by
    rintro x _ _ ⟨y, hy0, hyx, rfl⟩
    exact (VectorLattice.PrincipalIdeal.le_iff.mp (hSf_le_norm y hy0)).trans
      (smul_le_smul_of_nonneg_left hyx (norm_nonneg f))
  have hA0_ne_bdd : ∀ {x : X}, 0 ≤ x → (A x).Nonempty ∧ BddAbove (A x) := fun {x} hx ↦
    ⟨⟨0, 0, le_rfl, hx, by simp⟩, ⟨P x, hA_bdd_P hx⟩⟩
  have hhomog := sSup_cone_homog A hA0_ne_bdd
    (by
      rintro x₁ x₂ hx₁ hx₂ _ ⟨y, hy0, hyx, rfl⟩; obtain ⟨c, hc0, hcy⟩ := y.2
      let z₁ := y.1 ⊓ x₁; let z₂ := y.1 - z₁
      have hz₁0 : 0 ≤ z₁ := le_inf hy0 hx₁
      let y₁ : VectorLattice.PrincipalIdeal X v hv := ⟨z₁, c, hc0, by
        rw [abs_of_nonneg hz₁0]; exact inf_le_left.trans ((le_abs_self y.1).trans hcy)⟩
      have hz₂0 : 0 ≤ z₂ := sub_nonneg.mpr inf_le_left
      let y₂ : VectorLattice.PrincipalIdeal X v hv := ⟨z₂, c, hc0, by
        rw [abs_of_nonneg hz₂0]; exact (sub_le_self y.1 hz₁0).trans ((le_abs_self y.1).trans hcy)⟩
      have hz₂x₂ : z₂ ≤ x₂ := by
        dsimp [z₂, z₁]; rw [sub_eq_add_neg, neg_inf, add_sup, add_neg_cancel, ← sub_eq_add_neg]
        exact sup_le hx₂ (sub_le_iff_le_add'.mpr hyx)
      exact ⟨(S_f y₁).1, ⟨y₁, hz₁0, inf_le_right, rfl⟩, (S_f y₂).1, ⟨y₂, hz₂0, hz₂x₂, rfl⟩,
        by rw [show y = y₁ + y₂ from by ext; exact (add_sub_cancel z₁ y.1).symm, map_add,
          VectorLattice.PrincipalIdeal.val_add]⟩)
    (by
      rintro x₁ x₂ _ _ _ ⟨y₁, hy₁0, hy₁x, rfl⟩ _ ⟨y₂, hy₂0, hy₂x, rfl⟩
      exact ⟨y₁ + y₂, add_nonneg hy₁0 hy₂0, add_le_add hy₁x hy₂x,
        by rw [map_add, VectorLattice.PrincipalIdeal.val_add]⟩)
    (by
      ext w; simp only [A, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨y, hy0, hyx, rfl⟩; simp [show y = 0 from by ext; exact le_antisymm hyx hy0],
        by rintro rfl; exact ⟨0, le_rfl, le_rfl, by simp⟩⟩)
    (by
      intro c hc_pos x _; ext w; simp only [A, Set.mem_ofPred_eq, Set.mem_image]; refine ⟨?_, ?_⟩
      · rintro ⟨y, hy0, hycx, rfl⟩
        have hcyx : (c⁻¹ • y).1 ≤ x := by
          simpa [smul_smul, hc_pos.ne'] using
            smul_le_smul_of_nonneg_left hycx (inv_nonneg.mpr hc_pos.le)
        exact ⟨(S_f (c⁻¹ • y)).1, ⟨c⁻¹ • y, smul_nonneg (inv_nonneg.mpr hc_pos.le) hy0, hcyx, rfl⟩,
          by rw [← VectorLattice.PrincipalIdeal.val_smul, ← map_smul, smul_inv_smul₀ hc_pos.ne']⟩
      · rintro ⟨_, ⟨z, hz0, hzx, rfl⟩, rfl⟩
        exact ⟨c • z, smul_nonneg hc_pos.le hz0, smul_le_smul_of_nonneg_left hzx hc_pos.le,
          by rw [map_smul, VectorLattice.PrincipalIdeal.val_smul]⟩)
  let T := extendConeLinearMap (fun x ↦ sSup (A x)) hhomog.1 hhomog.2
  refine ⟨T, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [extendConeLinearMap_apply_of_nonneg _ hhomog.1 hhomog.2 hx]
    exact le_csSup (hA0_ne_bdd hx).2 ⟨0, le_rfl, hx, by simp⟩
  · rw [extendConeLinearMap_apply_of_nonneg _ hhomog.1 hhomog.2 hx]
    exact csSup_le (hA0_ne_bdd hx).1 (hA_bdd_norm hx)
  · rw [extendConeLinearMap_apply_of_nonneg _ hhomog.1 hhomog.2 hx]
    exact csSup_le (hA0_ne_bdd hx).1 (hA_bdd_P hx)
  · have hy1 : 0 ≤ y.1 := VectorLattice.PrincipalIdeal.nonneg_iff.mp hy
    rw [extendConeLinearMap_apply_of_nonneg _ hhomog.1 hhomog.2 hy1]
    exact le_antisymm (csSup_le (hA0_ne_bdd hy1).1
      (by rintro _ ⟨w, _, hwy, rfl⟩; exact hSf_mono hwy))
      (le_csSup (hA0_ne_bdd hy1).2 ⟨y, hy, le_rfl, rfl⟩)

/-- **Main Corollary (`\label{cor:main}`)**: let `X` be a nonzero Dedekind complete real vector
lattice and `P : X →ₗ[ℝ] X` a positive projection with constant diagonal `α`. Then either `α = 0`
or `α = 1 / n` for some `n : ℕ` with `0 < n`. -/
theorem constantDiagonal_of_conditionallyComplete {X : Type*} [AddCommGroup X]
    [ConditionallyCompleteLattice X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [Nontrivial X] (P : X →ₗ[ℝ] X) (hP_pos : ∀ x : X, 0 ≤ x → 0 ≤ P x)
    (hP_idem : ∀ x : X, P (P x) = P x) {α : ℝ} (hP_diag : HasConstantDiagonal P α) :
    α = 0 ∨ ∃ n : ℕ, 0 < n ∧ α = 1 / (n : ℝ) := by
  by_cases hα_eq : α = 0
  · exact Or.inl hα_eq
  have hα_pos : 0 < α := lt_of_le_of_ne hP_diag.1 (Ne.symm hα_eq)
  obtain ⟨z, hz0⟩ := exists_ne (0 : X); let u : X := |z|
  have hu_ne : u ≠ 0 := fun h0 ↦ hz0 <| le_antisymm ((le_abs_self z).trans_eq h0)
    (neg_nonpos.mp ((neg_le_abs z).trans_eq h0))
  have hαu_pos : 0 < α • u := lt_of_le_of_ne (smul_nonneg hα_pos.le (abs_nonneg z)) fun h0 ↦ hu_ne
    (by simpa [smul_smul, hα_pos.ne'] using congrArg (α⁻¹ • ·) h0.symm)
  let v : X := P u
  have hv : 0 ≤ v := hαu_pos.le.trans (hP_diag.2.1 u (abs_nonneg z))
  have hv0 : v ≠ 0 := (hαu_pos.trans_le (hP_diag.2.1 u (abs_nonneg z))).ne'
  have hPv : P v = v := hP_idem u
  have hP_mono : Monotone P := fun a b hab ↦
    sub_nonneg.mp <| by simpa only [map_sub] using hP_pos (b - a) (sub_nonneg.mpr hab)
  let P_I : VectorLattice.PrincipalIdeal X v hv →ₗ[ℝ] VectorLattice.PrincipalIdeal X v hv :=
    { toFun := fun y ↦ ⟨P y.1, let ⟨c, hc0, hcy⟩ := y.2; ⟨c, hc0, calc
        |P y.1| ≤ P |y.1| := sup_le (hP_mono (le_abs_self y.1))
          (by simpa only [map_neg] using hP_mono (neg_le_abs y.1))
        _ ≤ P (c • v) := hP_mono hcy
        _ = c • v := by rw [map_smul, hPv]⟩⟩
      map_add' := fun y₁ y₂ ↦ VectorLattice.PrincipalIdeal.ext (map_add P y₁.1 y₂.1)
      map_smul' := fun c y ↦ VectorLattice.PrincipalIdeal.ext (map_smul P c y.1) }
  let _ : CompleteSpace (VectorLattice.PrincipalIdeal X v hv) :=
    VectorLattice.completeSpace_principalIdeal_of_conditionallyComplete v hv
  let K := AMCharacter (VectorLattice.PrincipalIdeal X v hv) VectorLattice.PrincipalIdeal.unit
  let _ : Nonempty K := AMCharacter.nonempty_of_unit (VectorLattice.PrincipalIdeal.unit_pos hv0)
    VectorLattice.PrincipalIdeal.abs_le_norm_smul_unit (VectorLattice.PrincipalIdeal.norm_unit hv0)
  let e := principalIdealEquivContinuousMap hv hv0
  have he_le_iff : ∀ x y : VectorLattice.PrincipalIdeal X v hv, e x ≤ e y ↔ x ≤ y := fun x y ↦ by
    rw [← sup_eq_right, ← sup_eq_right, ← principalIdealEquivContinuousMap_map_sup hv hv0 x y]
    exact e.toEquiv.apply_eq_iff_eq
  let P_C : C(K, ℝ) →ₗ[ℝ] C(K, ℝ) :=
    (e.toLinearEquiv.toLinearMap).comp (P_I.comp e.symm.toLinearEquiv.toLinearMap)
  refine constantDiagonal_continuousMap P_C ?_ ?_ ?_ hP_diag.1 ?_ ?_
  · intro g hg0
    simpa [P_C, e] using (he_le_iff 0 (P_I (e.symm g))).mpr
      (hP_pos (e.symm g).1 ((he_le_iff 0 (e.symm g)).mp (by simpa [e] using hg0)))
  · intro g; change e (P_I (e.symm (e (P_I (e.symm g))))) = e (P_I (e.symm g))
    rw [e.symm_apply_apply]; congr 1; ext; exact hP_idem (e.symm g).1
  · change e (P_I (e.symm 1)) = 1
    have hu1 : e.symm (1 : C(K, ℝ)) = VectorLattice.PrincipalIdeal.unit :=
      e.injective (by simp [e])
    rw [hu1, show P_I VectorLattice.PrincipalIdeal.unit = VectorLattice.PrincipalIdeal.unit from
      by ext; exact hPv]
    simp [e]
  · intro g hg0
    simpa [P_C, e] using (he_le_iff (α • e.symm g) (P_I (e.symm g))).mpr
      (hP_diag.2.1 (e.symm g).1 ((he_le_iff 0 (e.symm g)).mp (by simpa [e] using hg0)))
  · intro f hf_le
    obtain ⟨T, hT_pos, hT_norm, hT_P, hT_eq⟩ :=
      exists_extension_of_mult_le_proj hP_pos hv hv0 P_I (fun _ ↦ rfl) f hf_le
    have hunit_le : e.symm (f * e VectorLattice.PrincipalIdeal.unit) ≤
        α • VectorLattice.PrincipalIdeal.unit := by
      change (e.symm (f * e VectorLattice.PrincipalIdeal.unit)).1 ≤
        (α • VectorLattice.PrincipalIdeal.unit).1
      rw [← hT_eq VectorLattice.PrincipalIdeal.unit VectorLattice.PrincipalIdeal.unit_nonneg]
      exact hP_diag.2.2 T hT_pos ⟨‖f‖, norm_nonneg f, hT_norm⟩ hT_P v hv
    have hf_le_α : f ≤ α • (1 : C(K, ℝ)) := by simpa [e] using (he_le_iff _ _).mpr hunit_le
    have hf_nonneg : 0 ≤ f := by simpa using (hf_le 1 (fun _ ↦ zero_le_one)).1
    refine (ContinuousMap.norm_le f hα_pos.le).mpr fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f s from hf_nonneg s)]; simpa using hf_le_α s

end ConstantDiagonal


end BanachLattice

end Papers.arxiv_2608_07388
