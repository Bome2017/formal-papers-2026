module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "Topological entropy,
   mean dimension, and weakly equivalent flows", arXiv:2602.22643 (v1),
   https://arxiv.org/abs/2602.22643. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22643.FixedPointExampleEntropy
public import Papers.arxiv_2602_22643.TimeReparameterization
public import Papers.arxiv_2602_22643.FlowPartitionEntropy
public import Papers.arxiv_2602_22643.FlowMeanDimension
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# Countable Bouquet Compactification and Main Theorem 6.1

This module formalizes the countable bouquet one-point compactification reduction and main
Theorem 6.1 from Section 6 of Lei Jin and Yixiao Qiao, *Topological entropy, mean dimension, and
weakly equivalent flows* (`arXiv:2602.22643v1`), under standard Lean axioms.

Given a topological space $X$ and a continuous $\mathbb{R}$-flow $\varphi$ on $X$, we form the
one-point compactification $\widehat{X} = (\mathbb{N} \times X) \cup \{\infty\}$ (with discrete
$\mathbb{N}$) and the continuous flow $\widehat{\varphi}$ fixing $\infty$ and acting on the
$N$-th copy by the time-rescaled flow $\varphi_{(N + 1) t}$. For compact metrizable spaces, we
establish Hausdorffness, second-countability, and metrizability of $\widehat{X}$, preservation of
orientation-preserving weak equivalence, amplification of positive flow mean dimension to $+\infty$,
preservation of zero topological entropy, and finally instantiate the reduction on `(ExampleSpaceX,
exampleFlowX)` and `(ExampleSpaceY, exampleFlowY)` to obtain Theorem 6.1.

## Main declarations

* `Papers.«arxiv-2602.22643».CountableBouquet`: one-point compactification
  `OnePoint (ℕ × X)` of the countable disjoint union $\bigsqcup_{N \in \mathbb{N}} X$.
* `Papers.«arxiv-2602.22643».t2Space_countableBouquet`,
  `Papers.«arxiv-2602.22643».secondCountableTopology_countableBouquet`,
  `Papers.«arxiv-2602.22643».metrizableSpace_countableBouquet`: topological separation,
  second-countability, and metrizability of `CountableBouquet X` for compact metrizable $X$.
* `Papers.«arxiv-2602.22643».fiberwiseRescaledFlow`,
  `Papers.«arxiv-2602.22643».countableBouquetFlow`,
  `Papers.«arxiv-2602.22643».bouquetSlice`: continuous flow on `CountableBouquet X` acting on
  slice $N$ by `rescaledFlow ϕ (N + 1)` and fixing `OnePoint.infty`, together with slice
  embeddings.
* `Papers.«arxiv-2602.22643».areWeaklyEquivalent_countableBouquetFlow`: weak equivalence
  preservation under the countable bouquet compactification.
* `Papers.«arxiv-2602.22643».flowMeanDim_countableBouquetFlow_eq_top`: amplification of positive
  flow mean dimension $0 < \mathrm{mdim}(\psi)$ to $\mathrm{mdim}(\widehat{\psi}) = \infty$.
* `Papers.«arxiv-2602.22643».topEntropyFlow_countableBouquetFlow_eq_zero`: preservation of zero
  flow topological entropy $h_{\mathrm{top}}(\varphi) = 0 \implies
  h_{\mathrm{top}}(\widehat{\varphi}) = 0$.
* `Papers.«arxiv-2602.22643».BouquetExampleSpaceX`,
  `Papers.«arxiv-2602.22643».BouquetExampleSpaceY`,
  `Papers.«arxiv-2602.22643».bouquetExampleFlowX`,
  `Papers.«arxiv-2602.22643».bouquetExampleFlowY`,
  `Papers.«arxiv-2602.22643».exists_weaklyEquivalent_flows_pos_meanDim_zero_entropy`,
  `Papers.«arxiv-2602.22643».exists_weaklyEquivalent_flows_infinite_meanDim_zero_entropy`:
  the reduced positive-mean-dimension / zero-entropy pair and full Theorem 6.1.

## Source correspondence

* Section 6 (Theorem 6.1, reduced statement, and countable bouquet reduction):
  `CountableBouquet`, `t2Space_countableBouquet`, `secondCountableTopology_countableBouquet`,
  `metrizableSpace_countableBouquet`, `countableBouquetFlow`,
  `areWeaklyEquivalent_countableBouquetFlow`, `flowMeanDim_countableBouquetFlow_eq_top`,
  `topEntropyFlow_countableBouquetFlow_eq_zero`,
  `exists_weaklyEquivalent_flows_pos_meanDim_zero_entropy`,
  `exists_weaklyEquivalent_flows_infinite_meanDim_zero_entropy`.

-/

public section

open Filter Function Set Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2602_22643

universe u v

/-! ### 1. Countable bouquet compactification: topology and metrizability -/

section CountableBouquetTopology

/-- One-point compactification $(\mathbb{N} \times X) \cup \{\infty\}$ of the countable disjoint
union $\bigsqcup_{N \in \mathbb{N}} X$ (with discrete $\mathbb{N}$). -/
abbrev CountableBouquet (X : Type u) : Type u :=
  OnePoint (ℕ × X)

/-- For a compact Hausdorff space $X$, `CountableBouquet X` is Hausdorff (`T2Space`). -/
theorem t2Space_countableBouquet {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    T2Space (CountableBouquet X) :=
  inferInstance

private def bouquetSlab (X : Type u) (M : ℕ) : Set (ℕ × X) :=
  Set.Iic M ×ˢ Set.univ

private lemma isClosed_bouquetSlab {X : Type u} [TopologicalSpace X] (M : ℕ) :
    IsClosed (bouquetSlab X M) :=
  (Set.finite_Iic M).isClosed.prod isClosed_univ

private lemma isCompact_bouquetSlab {X : Type u} [TopologicalSpace X] [CompactSpace X] (M : ℕ) :
    IsCompact (bouquetSlab X M) :=
  (Set.finite_Iic M).isCompact.prod isCompact_univ

private lemma exists_subset_bouquetSlab {X : Type u} [TopologicalSpace X] {K : Set (ℕ × X)}
    (hK : IsCompact K) : ∃ M : ℕ, K ⊆ bouquetSlab X M := by
  have hfin : (Prod.fst '' K).Finite := (hK.image continuous_fst).finite_of_discrete
  refine ⟨hfin.toFinset.sup id, fun p hp ↦ ⟨?_, mem_univ _⟩⟩
  exact Finset.le_sup (f := id) (hfin.mem_toFinset.mpr (mem_image_of_mem Prod.fst hp))

private lemma exists_mem_nhds_infty_compl_bouquetSlab {X : Type u} [TopologicalSpace X]
    {W : Set (CountableBouquet X)} (hW : W ∈ 𝓝 (OnePoint.infty : CountableBouquet X)) :
    ∃ M : ℕ, ∀ N : ℕ, M < N → ∀ x : X, (((N, x) : ℕ × X) : CountableBouquet X) ∈ W := by
  obtain ⟨K, ⟨_, hK_comp⟩, hKW⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hW
  obtain ⟨M, hM⟩ := exists_subset_bouquetSlab hK_comp
  refine ⟨M, fun N hN x ↦ hKW (Or.inl ⟨(N, x), fun hmem ↦ ?_, rfl⟩)⟩
  exact Nat.not_le_of_gt hN (hM hmem).1

/-- For a compact metrizable space $X$, `CountableBouquet X` is second-countable. -/
theorem secondCountableTopology_countableBouquet {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] :
    SecondCountableTopology (CountableBouquet X) := by
  let B₁ := TopologicalSpace.countableBasis X
  have hB₁_cnt : B₁.Countable := TopologicalSpace.countable_countableBasis X
  have hB₁_basis : TopologicalSpace.IsTopologicalBasis B₁ :=
    TopologicalSpace.isBasis_countableBasis X
  let V : ℕ → Set (CountableBouquet X) :=
    fun M ↦ ((↑) '' bouquetSlab X M : Set (CountableBouquet X))ᶜ
  let U_slice : ℕ × Set X → Set (CountableBouquet X) :=
    fun p ↦ (↑) '' ({p.1} ×ˢ p.2)
  let B : Set (Set (CountableBouquet X)) :=
    U_slice '' (Set.univ ×ˢ B₁) ∪ Set.range V
  have hB_basis : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun u hu ↦ ?_) ?_
    · rcases hu with ⟨⟨N, W⟩, ⟨_, hW⟩, rfl⟩ | ⟨M, rfl⟩
      · exact OnePoint.isOpen_image_coe.mpr ((isOpen_discrete {N}).prod (hB₁_basis.isOpen hW))
      · exact OnePoint.isOpen_compl_image_coe.mpr
          ⟨isClosed_bouquetSlab M, isCompact_bouquetSlab M⟩
    · intro z U hz hU
      induction z using OnePoint.rec with
      | infty =>
        have hK := (OnePoint.isOpen_iff_of_mem hz).mp hU
        obtain ⟨M, hM⟩ := exists_subset_bouquetSlab hK.2
        refine ⟨V M, Or.inr ⟨M, rfl⟩, mem_compl OnePoint.infty_notMem_image_coe, fun w hw ↦ ?_⟩
        induction w using OnePoint.rec with
        | infty => exact hz
        | coe p => by_contra hpU; exact hw ⟨p, hM hpU, rfl⟩
      | coe p =>
        rcases p with ⟨N, x⟩
        have hOpenX : IsOpen {y : X | (((N, y) : ℕ × X) : CountableBouquet X) ∈ U} :=
          (hU.preimage OnePoint.continuous_coe).preimage (continuous_const.prodMk continuous_id)
        obtain ⟨W, hWB, hxW, hWU⟩ := hB₁_basis.exists_subset_of_mem_open (a := x) hz hOpenX
        refine ⟨U_slice (N, W), Or.inl ⟨(N, W), ⟨mem_univ N, hWB⟩, rfl⟩,
          ⟨(N, x), ⟨mem_singleton N, hxW⟩, rfl⟩, ?_⟩
        rintro _ ⟨⟨n, y⟩, ⟨hn, hy⟩, rfl⟩
        rw [mem_singleton_iff] at hn
        subst hn
        exact hWU hy
  exact hB_basis.secondCountableTopology
    (((Set.countable_univ.prod hB₁_cnt).image U_slice).union (Set.countable_range V))

/-- For a compact metrizable space $X$, `CountableBouquet X` is metrizable. -/
theorem metrizableSpace_countableBouquet {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] :
    TopologicalSpace.MetrizableSpace (CountableBouquet X) := by
  let _ := t2Space_countableBouquet (X := X)
  let _ := secondCountableTopology_countableBouquet (X := X)
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable (CountableBouquet X)

end CountableBouquetTopology

/-! ### 2. Countable bouquet flow and slice embeddings -/

section CountableBouquetFlow

/-- Fiberwise rescaled continuous $\mathbb{R}$-flow $(t, (N, x)) \mapsto (N, \varphi_{(N+1)t}(x))$
on $\mathbb{N} \times X$. -/
@[expose] def fiberwiseRescaledFlow {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X) :
    Flow ℝ (ℕ × X) where
  toFun t p := (p.1, rescaledFlow ϕ ((p.1 : ℝ) + 1) t p.2)
  cont' := by
    refine continuous_iff_continuousAt.mpr fun ⟨t₀, N₀, x₀⟩ ↦ ?_
    have hOpen : IsOpen (Set.univ ×ˢ ({N₀} ×ˢ Set.univ) : Set (ℝ × ℕ × X)) :=
      isOpen_univ.prod ((isOpen_discrete {N₀}).prod isOpen_univ)
    have hEq : (fun q : ℝ × ℕ × X ↦ (q.2.1, rescaledFlow ϕ ((q.2.1 : ℝ) + 1) q.1 q.2.2)) =ᶠ[
        𝓝 (t₀, N₀, x₀)]
        fun q : ℝ × ℕ × X ↦ (N₀, rescaledFlow ϕ ((N₀ : ℝ) + 1) q.1 q.2.2) := by
      filter_upwards [hOpen.mem_nhds ⟨mem_univ _, mem_singleton _, mem_univ _⟩] with q hq
      have hN : q.2.1 = N₀ := mem_singleton_iff.mp hq.2.1
      simp [hN]
    refine ContinuousAt.congr ?_ hEq.symm
    exact (continuous_const.prodMk
      ((rescaledFlow ϕ ((N₀ : ℝ) + 1)).continuous continuous_fst
        (continuous_snd.comp continuous_snd))).continuousAt
  map_add' t₁ t₂ p := by
    ext
    · rfl
    · exact (rescaledFlow ϕ ((p.1 : ℝ) + 1)).map_add t₁ t₂ p.2
  map_zero' p := by
    ext
    · rfl
    · exact (rescaledFlow ϕ ((p.1 : ℝ) + 1)).map_zero_apply p.2

/-- Definitional formula for `fiberwiseRescaledFlow`. -/
lemma fiberwiseRescaledFlow_def {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X) :
    fiberwiseRescaledFlow ϕ =
      { toFun := fun t p ↦ (p.1, rescaledFlow ϕ ((p.1 : ℝ) + 1) t p.2)
        cont' := (fiberwiseRescaledFlow ϕ).cont'
        map_add' := fun t₁ t₂ p ↦ by
          ext
          · rfl
          · exact (rescaledFlow ϕ ((p.1 : ℝ) + 1)).map_add t₁ t₂ p.2
        map_zero' := fun p ↦ by
          ext
          · rfl
          · exact (rescaledFlow ϕ ((p.1 : ℝ) + 1)).map_zero_apply p.2 } := rfl

/-- Pointwise evaluation of `fiberwiseRescaledFlow`. -/
@[simp, grind =]
lemma fiberwiseRescaledFlow_apply {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    (t : ℝ) (p : ℕ × X) :
    fiberwiseRescaledFlow ϕ t p = (p.1, rescaledFlow ϕ ((p.1 : ℝ) + 1) t p.2) := rfl

/-- Continuous extension of `fiberwiseRescaledFlow ϕ` to `CountableBouquet X` fixing
`OnePoint.infty`. -/
@[expose] noncomputable def countableBouquetFlow {X : Type u} [TopologicalSpace X]
    (ϕ : Flow ℝ X) : Flow ℝ (CountableBouquet X) where
  toFun t := OnePoint.map (fiberwiseRescaledFlow ϕ t)
  cont' := by
    let ψ := fiberwiseRescaledFlow ϕ
    rw [continuous_iff_continuousAt]
    rintro ⟨r₀, z₀⟩
    induction z₀ using OnePoint.rec with
    | infty =>
      change Tendsto (fun q : ℝ × CountableBouquet X ↦ OnePoint.map (ψ q.1) q.2)
        (𝓝 (r₀, OnePoint.infty)) (𝓝 (OnePoint.map (ψ r₀) OnePoint.infty))
      rw [OnePoint.map_infty, nhds_prod_eq]
      refine Filter.tendsto_iff_forall_eventually_mem.mpr fun W hW ↦ ?_
      obtain ⟨K, ⟨hK_closed, hK_comp⟩, hKW⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hW
      let K' : Set (ℕ × X) :=
        (fun q : ℝ × ℕ × X ↦ ψ q.1 q.2) '' (Icc (-r₀ - 1) (-r₀ + 1) ×ˢ K)
      have hK'_comp : IsCompact K' :=
        (isCompact_Icc.prod hK_comp).image (ψ.continuous continuous_fst continuous_snd)
      have hK'_closed : IsClosed K' := by
        let e : (ℝ × ℕ × X) ≃ₜ (ℝ × ℕ × X) :=
          { toFun := fun q ↦ (q.1, ψ q.1 q.2)
            invFun := fun q ↦ (q.1, ψ (-q.1) q.2)
            left_inv := fun q ↦ by
              ext
              · rfl
              · rfl
              · simp [ψ, ← Flow.map_add]
            right_inv := fun q ↦ by
              ext
              · rfl
              · rfl
              · simp [ψ, ← Flow.map_add]
            continuous_toFun := continuous_fst.prodMk (ψ.continuous continuous_fst continuous_snd)
            continuous_invFun :=
              continuous_fst.prodMk (ψ.continuous continuous_fst.neg continuous_snd) }
        have hClosedProd : IsClosed (e '' (Icc (-r₀ - 1) (-r₀ + 1) ×ˢ K)) :=
          (e.isClosed_image).mpr (isClosed_Icc.prod hK_closed)
        let subIncl : Icc (-r₀ - 1) (-r₀ + 1) × (ℕ × X) → ℝ × ℕ × X :=
          fun q ↦ (q.1.1, q.2)
        have hSubClosed : IsClosed (subIncl ⁻¹' (e '' (Icc (-r₀ - 1) (-r₀ + 1) ×ˢ K))) :=
          hClosedProd.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        have hImgEq : Prod.snd '' (subIncl ⁻¹' (e '' (Icc (-r₀ - 1) (-r₀ + 1) ×ˢ K))) = K' := by
          ext p
          simp only [mem_image, mem_preimage, subIncl, e,
            Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, mem_prod]
          constructor
          · rintro ⟨q, ⟨q', ⟨hr, hp'⟩, heq⟩, rfl⟩
            exact ⟨q', ⟨hr, hp'⟩, (Prod.mk.inj heq).2⟩
          · rintro ⟨q', ⟨ha, hb⟩, rfl⟩
            exact ⟨(⟨q'.1, ha⟩, ψ q'.1 q'.2), ⟨q', ⟨ha, hb⟩, rfl⟩, rfl⟩
        rw [← hImgEq]
        exact isClosedMap_snd_of_compactSpace _ hSubClosed
      let V : Set (CountableBouquet X) := ((↑) '' K'ᶜ : Set _) ∪ {OnePoint.infty}
      have hV_nhds : V ∈ 𝓝 (OnePoint.infty : CountableBouquet X) :=
        OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨hK'_closed, hK'_comp⟩
      filter_upwards [Filter.prod_mem_prod (isOpen_Ioo.mem_nhds
        (⟨by linarith, by linarith⟩ : r₀ ∈ Ioo (r₀ - 1) (r₀ + 1))) hV_nhds]
        with ⟨r, z⟩ ⟨hr, hz⟩
      induction z using OnePoint.rec with
      | infty => exact hKW (Or.inr rfl)
      | coe p =>
        rw [OnePoint.map_some]
        refine hKW (Or.inl ⟨ψ r p, fun hmem ↦ ?_, rfl⟩)
        have hpK' : p ∈ K' :=
          ⟨(-r, ψ r p), ⟨⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩, hmem⟩,
            by simp [ψ, ← Flow.map_add]⟩
        rcases hz with ⟨p', hp'c, heqp⟩ | hinf
        · exact hp'c (OnePoint.coe_injective heqp ▸ hpK')
        · exact OnePoint.coe_ne_infty _ hinf
    | coe p₀ =>
      have hcont : ContinuousAt
          (fun q : ℝ × ℕ × X ↦ (ψ q.1 q.2 : CountableBouquet X)) (r₀, p₀) :=
        (OnePoint.continuous_coe.comp (ψ.continuous continuous_fst continuous_snd)).continuousAt
      have hEmb : Topology.IsOpenEmbedding
          (Prod.map (@id ℝ) ((↑) : ℕ × X → CountableBouquet X)) :=
        Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
      exact (hEmb.continuousAt_iff
        (g := fun q : ℝ × CountableBouquet X ↦ OnePoint.map (ψ q.1) q.2)).mp hcont
  map_add' t₁ t₂ z := by
    induction z using OnePoint.rec with
    | infty => simp
    | coe p =>
      change ((p.1, rescaledFlow ϕ ((p.1 : ℝ) + 1) (t₁ + t₂) p.2) : CountableBouquet X) =
        ((p.1, rescaledFlow ϕ ((p.1 : ℝ) + 1) t₁
          (rescaledFlow ϕ ((p.1 : ℝ) + 1) t₂ p.2)) : CountableBouquet X)
      rw [Flow.map_add]
  map_zero' z := by
    induction z using OnePoint.rec with
    | infty => simp
    | coe p => simp

/-- Pointwise action of `(countableBouquetFlow ϕ).toFun`. -/
lemma countableBouquetFlow_toFun {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X) (t : ℝ) :
    (countableBouquetFlow ϕ).toFun t = OnePoint.map (fiberwiseRescaledFlow ϕ t) := by
  rfl

/-- `countableBouquetFlow` fixes the point at infinity `OnePoint.infty`. -/
@[simp, grind =]
theorem countableBouquetFlow_infty {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X) (t : ℝ) :
    countableBouquetFlow ϕ t OnePoint.infty = OnePoint.infty := by
  change OnePoint.map (fiberwiseRescaledFlow ϕ t) OnePoint.infty = OnePoint.infty
  exact OnePoint.map_infty _

/-- Action of `countableBouquetFlow` on finite points `((N, x) : ℕ × X)`. -/
@[simp, grind =]
theorem countableBouquetFlow_coe {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X)
    (t : ℝ) (p : ℕ × X) :
    countableBouquetFlow ϕ t (p : CountableBouquet X) =
      ((p.1, rescaledFlow ϕ ((p.1 : ℝ) + 1) t p.2) : CountableBouquet X) := by
  change OnePoint.map (fiberwiseRescaledFlow ϕ t) (p : CountableBouquet X) = _
  rw [OnePoint.map_some]
  rfl

/-- Canonical embedding $x \mapsto (N, x)$ of $X$ onto the $N$-th slice of `CountableBouquet X`.
-/
@[expose] def bouquetSlice (X : Type u) (N : ℕ) (x : X) :
    CountableBouquet X :=
  (((N, x) : ℕ × X) : CountableBouquet X)

/-- Definitional formula for `bouquetSlice`. -/
lemma bouquetSlice_def (X : Type u) (N : ℕ) (x : X) :
    bouquetSlice X N x = (((N, x) : ℕ × X) : CountableBouquet X) := rfl

/-- Pointwise evaluation of `bouquetSlice`. -/
@[simp, grind =]
lemma bouquetSlice_apply (X : Type u) (N : ℕ) (x : X) :
    bouquetSlice X N x = (((N, x) : ℕ × X) : CountableBouquet X) := rfl

/-- Each slice embedding `bouquetSlice X N` is continuous. -/
theorem continuous_bouquetSlice (X : Type u) [TopologicalSpace X] (N : ℕ) :
    Continuous (bouquetSlice X N) :=
  OnePoint.continuous_coe.comp (continuous_const.prodMk continuous_id)

/-- Each slice embedding `bouquetSlice X N` is injective. -/
theorem injective_bouquetSlice (X : Type u) (N : ℕ) :
    Injective (bouquetSlice X N) := fun _ _ h ↦
  (Prod.mk.inj (OnePoint.coe_injective h)).2

/-- `bouquetSlice X N` semiconjugates `rescaledFlow ϕ (N + 1)` to `countableBouquetFlow ϕ`. -/
theorem semiconj_bouquetSlice {X : Type u} [TopologicalSpace X] (ϕ : Flow ℝ X) (N : ℕ) (t : ℝ) :
    Semiconj (bouquetSlice X N) (rescaledFlow ϕ ((N : ℝ) + 1) t)
      (countableBouquetFlow ϕ t) := fun x ↦ by
  simp [bouquetSlice_apply, countableBouquetFlow_coe]

end CountableBouquetFlow

/-! ### 3. Weak equivalence preservation -/

section WeakEquivalenceBouquet

/-- Weak equivalence is preserved by the countable bouquet compactification: if $\varphi$ and
$\psi$ are weakly equivalent, then so are `countableBouquetFlow ϕ` and `countableBouquetFlow ψ`.
-/
theorem areWeaklyEquivalent_countableBouquetFlow {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hweq : AreWeaklyEquivalent ϕ ψ) :
    AreWeaklyEquivalent (countableBouquetFlow ϕ) (countableBouquetFlow ψ) := by
  rcases hweq with ⟨π, θ, hmono, hsurj, hflow⟩
  let πHat : CountableBouquet X ≃ₜ CountableBouquet Y :=
    Homeomorph.onePointCongr (Homeomorph.prodCongr (Homeomorph.refl ℕ) π)
  let θHat : ℝ → CountableBouquet X → ℝ := fun t z ↦
    z.elim t fun p ↦ (1 / ((p.1 : ℝ) + 1)) * θ (((p.1 : ℝ) + 1) * t) p.2
  refine ⟨πHat, θHat, fun z ↦ ?_, fun z ↦ ?_, fun t z ↦ ?_⟩
  · induction z using OnePoint.rec with
    | infty => exact strictMono_id
    | coe p =>
      intro a b hab
      dsimp only [θHat, OnePoint.elim_some]
      have hc : 0 < (p.1 : ℝ) + 1 := by positivity
      have h1 : θ (((p.1 : ℝ) + 1) * a) p.2 < θ (((p.1 : ℝ) + 1) * b) p.2 :=
        hmono p.2 (mul_lt_mul_of_pos_left hab hc)
      exact mul_lt_mul_of_pos_left h1 (one_div_pos.mpr hc)
  · induction z using OnePoint.rec with
    | infty => exact surjective_id
    | coe p =>
      intro s
      have hc : 0 < (p.1 : ℝ) + 1 := by positivity
      obtain ⟨u, hu⟩ := hsurj p.2 (((p.1 : ℝ) + 1) * s)
      dsimp only at hu
      refine ⟨u / ((p.1 : ℝ) + 1), ?_⟩
      dsimp only [θHat, OnePoint.elim_some]
      rw [mul_div_cancel₀ u hc.ne', hu, ← mul_assoc, one_div_mul_cancel hc.ne', one_mul]
  · induction z using OnePoint.rec with
    | infty => simp [πHat, θHat]
    | coe p =>
      simp only [πHat, θHat, Homeomorph.onePointCongr_apply, OnePoint.map_some,
        Homeomorph.coe_prodCongr, Prod.map_apply, OnePoint.elim_some,
        countableBouquetFlow_coe, rescaledFlow_apply]
      congr 2
      have hc : 0 < (p.1 : ℝ) + 1 := by positivity
      change π (ϕ.toFun (((p.1 : ℝ) + 1) * t) p.2) =
        ψ.toFun (((p.1 : ℝ) + 1) * (1 / ((p.1 : ℝ) + 1) * θ (((p.1 : ℝ) + 1) * t) p.2)) (π p.2)
      rw [← mul_assoc, mul_one_div_cancel hc.ne', one_mul, ← hflow]

end WeakEquivalenceBouquet

/-! ### 4. Infinite mean dimension amplification -/

section InfiniteMeanDimension

/-- If $\psi$ is a continuous flow on a compact metrizable space $Y$ with positive mean dimension
$0 < \mathrm{mdim}(\psi)$, then `countableBouquetFlow ψ` has infinite mean dimension $\top$. -/
theorem flowMeanDim_countableBouquetFlow_eq_top {Y : Type u} [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y] {ψ : Flow ℝ Y}
    (hpos : 0 < flowMeanDim ψ) :
    flowMeanDim (countableBouquetFlow ψ) = ⊤ := by
  let _ := metrizableSpace_countableBouquet (X := Y)
  have hslice : ∀ N : ℕ,
      ENNReal.ofReal ((N : ℝ) + 1) * flowMeanDim ψ ≤ flowMeanDim (countableBouquetFlow ψ) := by
    intro N
    have hle := flowMeanDim_le_of_semiconj_injective
      (continuous_bouquetSlice Y N) (injective_bouquetSlice Y N) (semiconj_bouquetSlice ψ N)
    rw [flowMeanDim_rescaled_eq ψ (rescaledFlow ψ ((N : ℝ) + 1)) (fun _ _ ↦ rfl),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)] at hle
    exact hle
  by_cases htop : flowMeanDim ψ = ⊤
  · have h0 := hslice 0
    rw [htop, Nat.cast_zero, zero_add, ENNReal.ofReal_one, one_mul] at h0
    exact top_le_iff.mp h0
  · refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
    have ha_pos : 0 < (flowMeanDim ψ).toReal := ENNReal.toReal_pos hpos.ne' htop
    have ha_eq : ENNReal.ofReal (flowMeanDim ψ).toReal = flowMeanDim ψ :=
      ENNReal.ofReal_toReal htop
    obtain ⟨N, hN⟩ := exists_nat_gt (c.toReal / (flowMeanDim ψ).toReal)
    have hlt_real : c.toReal < ((N : ℝ) + 1) * (flowMeanDim ψ).toReal := by
      have h1 : c.toReal < (N : ℝ) * (flowMeanDim ψ).toReal := (div_lt_iff₀ ha_pos).mp hN
      nlinarith
    calc (c : ℝ≥0∞)
        = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc.ne).symm
      _ < ENNReal.ofReal (((N : ℝ) + 1) * (flowMeanDim ψ).toReal) :=
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hlt_real
      _ = ENNReal.ofReal ((N : ℝ) + 1) * flowMeanDim ψ := by
          rw [ENNReal.ofReal_mul (by positivity), ha_eq]
      _ ≤ flowMeanDim (countableBouquetFlow ψ) := hslice N

end InfiniteMeanDimension

/-! ### 5. Zero topological entropy preservation -/

section ZeroEntropyPreservation

private lemma partEps_countableBouquetFlow_le {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (ϕ : Flow ℝ X) {dHat : CountableBouquet X → CountableBouquet X → ℝ}
    (hdHat : TopologicalSpace.IsCompatibleMetric dHat) {dX : X → X → ℝ}
    (hdX : TopologicalSpace.IsCompatibleMetric dX) {ε : ℝ} (hε : 0 < ε) {M : ℕ}
    (hTail : ∀ N : ℕ, M < N → ∀ x : X, dHat OnePoint.infty (bouquetSlice X N x) < ε / 2)
    {δ : ℕ → ℝ} (hδ_pos : ∀ N : ℕ, 0 < δ N)
    (hSlice : ∀ N : ℕ, ∀ x x' : X, dX x x' ≤ δ N →
      dHat (bouquetSlice X N x) (bouquetSlice X N x') ≤ ε)
    {T : ℝ} :
    partEps (flowBowenDistIcc (countableBouquetFlow ϕ) dHat T) ε ≤
      1 + ∑ N ∈ Finset.range (M + 1),
        partEps (flowBowenDistIcc (rescaledFlow ϕ ((N : ℝ) + 1)) dX T) (δ N) := by
  classical
  let k : Fin (M + 1) → ℕ := fun i ↦
    partEps (flowBowenDistIcc (rescaledFlow ϕ ((i.1 : ℝ) + 1)) dX T) (δ i.1)
  have hf_ex : ∀ i : Fin (M + 1),
      ∃ f : X → Fin (k i),
        IsEpsPartition (flowBowenDistIcc (rescaledFlow ϕ ((i.1 : ℝ) + 1)) dX T) (δ i.1) f :=
    fun i ↦ exists_isEpsPartition_fin_partEps
      (isCompatibleMetric_flowBowenDistIcc (rescaledFlow ϕ ((i.1 : ℝ) + 1)) hdX T) (hδ_pos i.1)
  choose f hf using hf_ex
  let g : CountableBouquet X → Option (Σ i : Fin (M + 1), Fin (k i)) := fun z ↦
    z.elim none fun p ↦ if hN : p.1 < M + 1 then some ⟨⟨p.1, hN⟩, f ⟨p.1, hN⟩ p.2⟩ else none
  have hTailBowen : ∀ z₁ z₂ : CountableBouquet X,
      (z₁ = OnePoint.infty ∨ ∃ N > M, ∃ x : X, z₁ = bouquetSlice X N x) →
      (z₂ = OnePoint.infty ∨ ∃ N > M, ∃ x : X, z₂ = bouquetSlice X N x) →
      flowBowenDistIcc (countableBouquetFlow ϕ) dHat T z₁ z₂ ≤ ε := by
    intro z₁ z₂ hz₁ hz₂
    refine (flowBowenDistIcc_le_iff (countableBouquetFlow ϕ) hdHat).mpr fun t _ ↦ ?_
    have hHalf : ∀ z : CountableBouquet X,
        (z = OnePoint.infty ∨ ∃ N > M, ∃ x : X, z = bouquetSlice X N x) →
        dHat OnePoint.infty (countableBouquetFlow ϕ t z) ≤ ε / 2 := by
      intro z hz
      rcases hz with rfl | ⟨N, hN, x, rfl⟩
      · rw [countableBouquetFlow_infty, hdHat.dist_self]
        exact (half_pos hε).le
      · rw [bouquetSlice_apply, countableBouquetFlow_coe]
        exact (hTail N hN (rescaledFlow ϕ ((N : ℝ) + 1) t x)).le
    have h1 : dHat (countableBouquetFlow ϕ t z₁) OnePoint.infty ≤ ε / 2 := by
      rw [hdHat.dist_comm]; exact hHalf z₁ hz₁
    have h2 : dHat OnePoint.infty (countableBouquetFlow ϕ t z₂) ≤ ε / 2 := hHalf z₂ hz₂
    linarith [hdHat.dist_triangle
      (countableBouquetFlow ϕ t z₁) OnePoint.infty (countableBouquetFlow ϕ t z₂)]
  have hg : IsEpsPartition (flowBowenDistIcc (countableBouquetFlow ϕ) dHat T) ε g := by
    intro z₁ z₂ hgeq
    induction z₁ using OnePoint.rec with
    | infty =>
      induction z₂ using OnePoint.rec with
      | infty =>
        exact hTailBowen OnePoint.infty OnePoint.infty (Or.inl rfl) (Or.inl rfl)
      | coe p₂ =>
        have hN₂ : M < p₂.1 := by
          by_contra hle
          dsimp only [g, OnePoint.elim_infty, OnePoint.elim_some] at hgeq
          have hlt : p₂.1 < M + 1 := by omega
          rw [dite_eq_left hlt] at hgeq
          cases hgeq
        exact hTailBowen OnePoint.infty (p₂ : CountableBouquet X) (Or.inl rfl)
          (Or.inr ⟨p₂.1, hN₂, p₂.2, rfl⟩)
    | coe p₁ =>
      induction z₂ using OnePoint.rec with
      | infty =>
        have hN₁ : M < p₁.1 := by
          by_contra hle
          dsimp only [g, OnePoint.elim_infty, OnePoint.elim_some] at hgeq
          have hlt : p₁.1 < M + 1 := by omega
          rw [dite_eq_left hlt] at hgeq
          cases hgeq
        exact hTailBowen (p₁ : CountableBouquet X) OnePoint.infty
          (Or.inr ⟨p₁.1, hN₁, p₁.2, rfl⟩) (Or.inl rfl)
      | coe p₂ =>
        dsimp only [g, OnePoint.elim_some] at hgeq
        by_cases hlt₁ : p₁.1 < M + 1
        · rw [dite_eq_left hlt₁] at hgeq
          by_cases hlt₂ : p₂.1 < M + 1
          · rw [dite_eq_left hlt₂, Option.some.injEq] at hgeq
            have hidx : (⟨p₁.1, hlt₁⟩ : Fin (M + 1)) = ⟨p₂.1, hlt₂⟩ := congr_arg Sigma.fst hgeq
            have hp12 : p₁.1 = p₂.1 := congr_arg Fin.val hidx
            rcases p₁ with ⟨N, x₁⟩
            rcases p₂ with ⟨N₂, x₂⟩
            dsimp only at hp12 hlt₁ hlt₂ hgeq
            subst hp12
            have hval : f ⟨N, hlt₁⟩ x₁ = f ⟨N, hlt₁⟩ x₂ :=
              eq_of_heq (Sigma.mk.inj_iff.mp hgeq).2
            have hbow : flowBowenDistIcc (rescaledFlow ϕ ((N : ℝ) + 1)) dX T x₁ x₂ ≤ δ N :=
              hf ⟨N, hlt₁⟩ x₁ x₂ hval
            refine (flowBowenDistIcc_le_iff (countableBouquetFlow ϕ) hdHat).mpr fun t ht ↦ ?_
            rw [countableBouquetFlow_coe, countableBouquetFlow_coe]
            exact hSlice N _ _ ((flowBowenDistIcc_le_iff _ hdX).mp hbow t ht)
          · rw [dite_eq_right hlt₂] at hgeq
            cases hgeq
        · rw [dite_eq_right hlt₁] at hgeq
          by_cases hlt₂ : p₂.1 < M + 1
          · rw [dite_eq_left hlt₂] at hgeq
            cases hgeq
          · exact hTailBowen (p₁ : CountableBouquet X) (p₂ : CountableBouquet X)
              (Or.inr ⟨p₁.1, Nat.lt_of_succ_le (Nat.not_lt.mp hlt₁), p₁.2, rfl⟩)
              (Or.inr ⟨p₂.1, Nat.lt_of_succ_le (Nat.not_lt.mp hlt₂), p₂.2, rfl⟩)
  refine (partEps_le_card_of_isEpsPartition hg).trans_eq ?_
  simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin, k]
  rw [Fin.sum_univ_eq_sum_range
    (fun N ↦ partEps (flowBowenDistIcc (rescaledFlow ϕ ((N : ℝ) + 1)) dX T) (δ N)), add_comm]

private lemma flowPartScaleEntropy_countableBouquetFlow_nonpos {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] {ϕ : Flow ℝ X}
    (hzero : topEntropyFlow ϕ = 0) {dHat : CountableBouquet X → CountableBouquet X → ℝ}
    (hdHat : TopologicalSpace.IsCompatibleMetric dHat) {ε : ℝ} (hε : 0 < ε) :
    flowPartScaleEntropy (countableBouquetFlow ϕ) dHat ε ≤ 0 := by
  let _ := metrizableSpace_countableBouquet (X := X)
  rcases isEmpty_or_nonempty X with _ | _
  · refine (flowPartScaleEntropy_le_div (countableBouquetFlow ϕ) dHat ε zero_lt_one).trans ?_
    have hpart1 : partEps (flowBowenDistIcc (countableBouquetFlow ϕ) dHat 1) ε ≤ 1 := by
      refine (partEps_le_card_of_isEpsPartition (f := fun _ : CountableBouquet X ↦ (0 : Fin 1))
        fun z₁ z₂ _ ↦ ?_).trans_eq (Fintype.card_fin 1)
      induction z₁ using OnePoint.rec with
      | infty =>
        induction z₂ using OnePoint.rec with
        | infty =>
          refine (flowBowenDistIcc_le_iff (countableBouquetFlow ϕ) hdHat).mpr fun t _ ↦ ?_
          rw [countableBouquetFlow_infty, hdHat.dist_self]
          exact hε.le
        | coe p => exact (IsEmpty.false p.2).elim
      | coe p => exact (IsEmpty.false p.2).elim
    have hcast : (partEps (flowBowenDistIcc (countableBouquetFlow ϕ) dHat 1) ε : ℝ) ≤ 1 := by
      exact_mod_cast hpart1
    have hpos : (0 : ℝ) < partEps (flowBowenDistIcc (countableBouquetFlow ϕ) dHat 1) ε :=
      Nat.cast_pos.mpr
        (partEps_pos (isCompatibleMetric_flowBowenDistIcc (countableBouquetFlow ϕ) hdHat 1) hε)
    rw [div_one, ← Real.log_one]
    exact Real.log_le_log hpos hcast
  · obtain ⟨dX, hdX⟩ := TopologicalSpace.exists_isCompatibleMetric X
    have hW_nhds : {z : CountableBouquet X | dHat OnePoint.infty z < ε / 2} ∈
        𝓝 (OnePoint.infty : CountableBouquet X) :=
      (isOpen_lt (hdHat.continuous.comp (continuous_const.prodMk continuous_id))
        continuous_const).mem_nhds
        (by change dHat OnePoint.infty OnePoint.infty < ε / 2; rw [hdHat.dist_self]; linarith)
    obtain ⟨M, hTail⟩ := exists_mem_nhds_infty_compl_bouquetSlab hW_nhds
    have hδ_ex : ∀ N : ℕ, ∃ δ₀ > 0, ∀ x x' : X, dX x x' < δ₀ →
        dHat (bouquetSlice X N x) (bouquetSlice X N x') < ε := by
      intro N
      refine exists_pos_forall_lt_of_compact_continuous
        (f := fun x x' : X ↦ dHat (bouquetSlice X N x) (bouquetSlice X N x')) (g := dX) (ε := ε)
        (hdHat.continuous.comp
          (((continuous_bouquetSlice X N).comp continuous_fst).prodMk
            ((continuous_bouquetSlice X N).comp continuous_snd)))
        hdX.continuous fun x x' hge ↦ hdX.dist_pos.mpr fun heq ↦ by
          rw [heq, hdHat.dist_self] at hge
          linarith
    choose δ₀ hδ₀_pos hδ₀_lt using hδ_ex
    let δ : ℕ → ℝ := fun N ↦ δ₀ N / 2
    have hδ_pos : ∀ N : ℕ, 0 < δ N := fun N ↦ half_pos (hδ₀_pos N)
    have hSlice : ∀ N : ℕ, ∀ x x' : X, dX x x' ≤ δ N →
        dHat (bouquetSlice X N x) (bouquetSlice X N x') ≤ ε :=
      fun N x x' hle ↦ (hδ₀_lt N x x' (hle.trans_lt (half_lt_self (hδ₀_pos N)))).le
    have hScaleZero : ∀ N : ℕ,
        flowPartScaleEntropy (rescaledFlow ϕ ((N : ℝ) + 1)) dX (δ N) ≤ 0 := by
      intro N
      have hϕ_scale : flowPartScaleEntropy ϕ dX (δ N) ≤ 0 := by
        have hle : ENNReal.ofReal (flowPartScaleEntropy ϕ dX (δ N)) ≤ topEntropyFlow ϕ := by
          rw [topEntropyFlow_def]
          exact le_sSup ⟨dX, hdX, δ N, hδ_pos N, rfl⟩
        rw [hzero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
        exact hle
      rw [flowPartScaleEntropy_rescaled_eq ϕ (rescaledFlow ϕ ((N : ℝ) + 1)) (fun _ _ ↦ rfl)
        hdX (hδ_pos N)]
      exact mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) hϕ_scale
    refine le_of_forall_gt_imp_ge_of_dense fun η hη ↦ ?_
    have hev_N : ∀ N ∈ Finset.range (M + 1), ∀ᶠ T : ℝ in atTop,
        Real.log (partEps (flowBowenDistIcc (rescaledFlow ϕ ((N : ℝ) + 1)) dX T) (δ N) : ℝ) / T <
          η := by
      intro N _
      exact (tendsto_log_partEps_flowBowenDistIcc_div_atTop
        (rescaledFlow ϕ ((N : ℝ) + 1)) hdX (hδ_pos N)).eventually
        (gt_mem_nhds ((hScaleZero N).trans_lt hη))
    have hev_all := (Filter.eventually_all_finset (Finset.range (M + 1))).mpr hev_N
    have hlim_rhs : Tendsto (fun T : ℝ ↦ Real.log ((M : ℝ) + 2) / T + η) atTop (𝓝 (0 + η)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    rw [zero_add] at hlim_rhs
    refine le_of_tendsto_of_tendsto
      (tendsto_log_partEps_flowBowenDistIcc_div_atTop (countableBouquetFlow ϕ) hdHat hε)
      hlim_rhs ?_
    filter_upwards [eventually_gt_atTop 0, hev_all] with T hT hT_N
    have hpart_le :
        (partEps (flowBowenDistIcc (countableBouquetFlow ϕ) dHat T) ε : ℝ) ≤
          ((M : ℝ) + 2) * Real.exp (η * T) := by
      have hnat := partEps_countableBouquetFlow_le ϕ hdHat hdX hε hTail hδ_pos hSlice (T := T)
      have hcast : (partEps (flowBowenDistIcc (countableBouquetFlow ϕ) dHat T) ε : ℝ) ≤
          1 + ∑ N ∈ Finset.range (M + 1),
            (partEps (flowBowenDistIcc (rescaledFlow ϕ ((N : ℝ) + 1)) dX T) (δ N) : ℝ) := by
        exact_mod_cast hnat
      have h1_le : (1 : ℝ) ≤ Real.exp (η * T) := Real.one_le_exp (mul_nonneg hη.le hT.le)
      have hsum_le : ∑ N ∈ Finset.range (M + 1),
          (partEps (flowBowenDistIcc (rescaledFlow ϕ ((N : ℝ) + 1)) dX T) (δ N) : ℝ) ≤
          ((M : ℝ) + 1) * Real.exp (η * T) := by
        calc ∑ N ∈ Finset.range (M + 1),
              (partEps (flowBowenDistIcc (rescaledFlow ϕ ((N : ℝ) + 1)) dX T) (δ N) : ℝ)
            ≤ ∑ _ ∈ Finset.range (M + 1), Real.exp (η * T) := by
              refine Finset.sum_le_sum fun N hN ↦ ?_
              have hlog_lt := (div_lt_iff₀ hT).mp (hT_N N hN)
              have hpos_N : (0 : ℝ) <
                  partEps (flowBowenDistIcc (rescaledFlow ϕ ((N : ℝ) + 1)) dX T) (δ N) :=
                Nat.cast_pos.mpr
                  (partEps_pos (isCompatibleMetric_flowBowenDistIcc _ hdX T) (hδ_pos N))
              rw [← Real.exp_log hpos_N]
              exact Real.exp_le_exp.mpr hlog_lt.le
          _ = ((M : ℝ) + 1) * Real.exp (η * T) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      linarith
    have hpos_bouquet :
        (0 : ℝ) < partEps (flowBowenDistIcc (countableBouquetFlow ϕ) dHat T) ε :=
      Nat.cast_pos.mpr
        (partEps_pos (isCompatibleMetric_flowBowenDistIcc (countableBouquetFlow ϕ) hdHat T) hε)
    have hlog_le :
        Real.log (partEps (flowBowenDistIcc (countableBouquetFlow ϕ) dHat T) ε : ℝ) ≤
          Real.log ((M : ℝ) + 2) + η * T := by
      calc Real.log (partEps (flowBowenDistIcc (countableBouquetFlow ϕ) dHat T) ε : ℝ)
          ≤ Real.log (((M : ℝ) + 2) * Real.exp (η * T)) := Real.log_le_log hpos_bouquet hpart_le
        _ = Real.log ((M : ℝ) + 2) + Real.log (Real.exp (η * T)) :=
            Real.log_mul (by positivity) (Real.exp_ne_zero _)
        _ = Real.log ((M : ℝ) + 2) + η * T := by rw [Real.log_exp]
    calc Real.log (partEps (flowBowenDistIcc (countableBouquetFlow ϕ) dHat T) ε : ℝ) / T
        ≤ (Real.log ((M : ℝ) + 2) + η * T) / T := div_le_div_of_nonneg_right hlog_le hT.le
      _ = Real.log ((M : ℝ) + 2) / T + η := by
          rw [add_div, mul_div_cancel_right₀ η hT.ne']

/-- If $\varphi$ is a continuous flow on a compact metrizable space $X$ with zero topological
entropy $h_{\mathrm{top}}(\varphi) = 0$, then `countableBouquetFlow ϕ` also has zero topological
entropy $h_{\mathrm{top}}(\widehat{\varphi}) = 0$. -/
theorem topEntropyFlow_countableBouquetFlow_eq_zero {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] {ϕ : Flow ℝ X}
    (hzero : topEntropyFlow ϕ = 0) :
    topEntropyFlow (countableBouquetFlow ϕ) = 0 := by
  let _ := metrizableSpace_countableBouquet (X := X)
  obtain ⟨dHat, hdHat⟩ := TopologicalSpace.exists_isCompatibleMetric (CountableBouquet X)
  rw [topEntropyFlow_eq_sSup_flowPartScaleEntropy (countableBouquetFlow ϕ) hdHat]
  refine nonpos_iff_eq_zero.mp <| sSup_le ?_
  rintro _ ⟨ε, hε, rfl⟩
  dsimp only
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
  exact flowPartScaleEntropy_countableBouquetFlow_nonpos hzero hdHat hε

end ZeroEntropyPreservation

/-! ### 6. Section 6 Main Theorem: Weakly equivalent flows with fixed points -/

section Theorem61

/-- The countable bouquet compactification $X_{\infty} = (\mathbb{N} \times A^{\gamma_0}) \cup
\{\infty\}$ of the unbounded-roof flow space $X$. -/
abbrev BouquetExampleSpaceX : Type :=
  CountableBouquet ExampleSpaceX

/-- The countable bouquet compactification $Y_{\infty} = (\mathbb{N} \times A^{\gamma_1}) \cup
\{\infty\}$ of the constant-roof flow space $Y$. -/
abbrev BouquetExampleSpaceY : Type :=
  CountableBouquet ExampleSpaceY

/-- The countable bouquet flow $\widehat{\phi}$ on `BouquetExampleSpaceX`. -/
noncomputable def bouquetExampleFlowX : Flow ℝ BouquetExampleSpaceX :=
  countableBouquetFlow exampleFlowX

/-- Definitional formula for `bouquetExampleFlowX`. -/
theorem bouquetExampleFlowX_def :
    bouquetExampleFlowX = countableBouquetFlow exampleFlowX := by
  rfl

/-- The countable bouquet flow $\widehat{\psi}$ on `BouquetExampleSpaceY`. -/
noncomputable def bouquetExampleFlowY : Flow ℝ BouquetExampleSpaceY :=
  countableBouquetFlow exampleFlowY

/-- Definitional formula for `bouquetExampleFlowY`. -/
theorem bouquetExampleFlowY_def :
    bouquetExampleFlowY = countableBouquetFlow exampleFlowY := by
  rfl

/-- The point at infinity is fixed by `bouquetExampleFlowX`. -/
theorem bouquetExampleFlowX_infty (t : ℝ) :
    bouquetExampleFlowX t (OnePoint.infty : BouquetExampleSpaceX) = OnePoint.infty :=
  countableBouquetFlow_infty exampleFlowX t

/-- The point at infinity is fixed by `bouquetExampleFlowY`. -/
theorem bouquetExampleFlowY_infty (s : ℝ) :
    bouquetExampleFlowY s (OnePoint.infty : BouquetExampleSpaceY) = OnePoint.infty :=
  countableBouquetFlow_infty exampleFlowY s

/-- Weak equivalence between `bouquetExampleFlowX` and `bouquetExampleFlowY`. -/
theorem areWeaklyEquivalent_bouquetExampleFlow :
    AreWeaklyEquivalent bouquetExampleFlowX bouquetExampleFlowY :=
  areWeaklyEquivalent_countableBouquetFlow areWeaklyEquivalent_exampleFlowX_exampleFlowY

/-- Infinite flow mean dimension of `bouquetExampleFlowY`. -/
theorem flowMeanDim_bouquetExampleFlowY_eq_top :
    flowMeanDim bouquetExampleFlowY = ⊤ := by
  let _ : TopologicalSpace.MetrizableSpace ExampleSpaceY :=
    metrizableSpace_compactifiedSuspension continuous_roofOne zero_lt_one one_le_roofOne
  exact flowMeanDim_countableBouquetFlow_eq_top pos_flowMeanDim_exampleFlowY

/-- Zero flow topological entropy of `bouquetExampleFlowX`. -/
theorem topEntropyFlow_bouquetExampleFlowX_eq_zero :
    topEntropyFlow bouquetExampleFlowX = 0 := by
  let _ : TopologicalSpace.MetrizableSpace ExampleSpaceX :=
    metrizableSpace_compactifiedSuspension continuous_roofZero zero_lt_one one_le_roofZero
  exact topEntropyFlow_countableBouquetFlow_eq_zero topEntropyFlow_exampleFlowX_eq_zero

/-- **Reduced Section 6 statement**: there exist weakly equivalent continuous $\mathbb{R}$-flows on
compact metrizable spaces (with fixed points) such that one has strictly positive mean dimension
and the other has zero topological entropy. -/
theorem exists_weaklyEquivalent_flows_pos_meanDim_zero_entropy :
    ∃ (X : Type) (_ : TopologicalSpace X) (Y : Type) (_ : TopologicalSpace Y),
      CompactSpace X ∧ TopologicalSpace.MetrizableSpace X ∧ Nonempty X ∧
      CompactSpace Y ∧ TopologicalSpace.MetrizableSpace Y ∧ Nonempty Y ∧
      ∃ (ϕ : Flow ℝ X) (ψ : Flow ℝ Y),
        AreWeaklyEquivalent ϕ ψ ∧ 0 < flowMeanDim ψ ∧ topEntropyFlow ϕ = 0 ∧
        (∃ x₀ : X, ∀ t : ℝ, ϕ t x₀ = x₀) ∧ (∃ y₀ : Y, ∀ s : ℝ, ψ s y₀ = y₀) := by
  let _ : TopologicalSpace.MetrizableSpace ExampleSpaceX :=
    metrizableSpace_compactifiedSuspension continuous_roofZero zero_lt_one one_le_roofZero
  let _ : TopologicalSpace.MetrizableSpace ExampleSpaceY :=
    metrizableSpace_compactifiedSuspension continuous_roofOne zero_lt_one one_le_roofOne
  refine ⟨ExampleSpaceX, inferInstance, ExampleSpaceY, inferInstance,
    inferInstance, inferInstance, ⟨(OnePoint.infty : ExampleSpaceX)⟩,
    inferInstance, inferInstance, ⟨(OnePoint.infty : ExampleSpaceY)⟩,
    exampleFlowX, exampleFlowY,
    areWeaklyEquivalent_exampleFlowX_exampleFlowY,
    pos_flowMeanDim_exampleFlowY, topEntropyFlow_exampleFlowX_eq_zero,
    ⟨(OnePoint.infty : ExampleSpaceX), fun t ↦ by
      rw [exampleFlowX_def]; exact compactifiedFlow_infty _ _ _ _ t⟩,
    ⟨(OnePoint.infty : ExampleSpaceY), fun s ↦ by
      rw [exampleFlowY_def]; exact compactifiedFlow_infty _ _ _ _ s⟩⟩

/-- **Theorem 6.1 of `arXiv:2602.22643v1`**: there exists a pair of weakly equivalent continuous
$\mathbb{R}$-flows on compact metrizable spaces (each admitting a fixed point) such that one has
infinite mean topological dimension (`⊤`) and the other has zero topological entropy (`0`). -/
theorem exists_weaklyEquivalent_flows_infinite_meanDim_zero_entropy :
    ∃ (X : Type) (_ : TopologicalSpace X) (Y : Type) (_ : TopologicalSpace Y),
      CompactSpace X ∧ TopologicalSpace.MetrizableSpace X ∧ Nonempty X ∧
      CompactSpace Y ∧ TopologicalSpace.MetrizableSpace Y ∧ Nonempty Y ∧
      ∃ (ϕ : Flow ℝ X) (ψ : Flow ℝ Y),
        AreWeaklyEquivalent ϕ ψ ∧ flowMeanDim ψ = ⊤ ∧ topEntropyFlow ϕ = 0 ∧
        (∃ x₀ : X, ∀ t : ℝ, ϕ t x₀ = x₀) ∧ (∃ y₀ : Y, ∀ s : ℝ, ψ s y₀ = y₀) := by
  let _ : TopologicalSpace.MetrizableSpace ExampleSpaceX :=
    metrizableSpace_compactifiedSuspension continuous_roofZero zero_lt_one one_le_roofZero
  let _ : TopologicalSpace.MetrizableSpace ExampleSpaceY :=
    metrizableSpace_compactifiedSuspension continuous_roofOne zero_lt_one one_le_roofOne
  let _ : TopologicalSpace.MetrizableSpace BouquetExampleSpaceX :=
    metrizableSpace_countableBouquet (X := ExampleSpaceX)
  let _ : TopologicalSpace.MetrizableSpace BouquetExampleSpaceY :=
    metrizableSpace_countableBouquet (X := ExampleSpaceY)
  refine ⟨BouquetExampleSpaceX, inferInstance, BouquetExampleSpaceY, inferInstance,
    inferInstance, inferInstance, ⟨(OnePoint.infty : BouquetExampleSpaceX)⟩,
    inferInstance, inferInstance, ⟨(OnePoint.infty : BouquetExampleSpaceY)⟩,
    bouquetExampleFlowX, bouquetExampleFlowY,
    areWeaklyEquivalent_bouquetExampleFlow,
    flowMeanDim_bouquetExampleFlowY_eq_top, topEntropyFlow_bouquetExampleFlowX_eq_zero,
    ⟨OnePoint.infty, bouquetExampleFlowX_infty⟩,
    ⟨OnePoint.infty, bouquetExampleFlowY_infty⟩⟩

end Theorem61

end Papers.arxiv_2602_22643
