module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bartmann, Matthias Keller, "The
   complex property of the boundary operator on simplicial complexes", arXiv:2605.21069,
   https://arxiv.org/abs/2605.21069v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21069.SimplicialComplex
public import Papers.arxiv_2605_21069.FormSpaces
public import Papers.arxiv_2605_21069.WeightedGraph

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Link Graphs and the Localization Lemma

This module formalizes Section 3 of Bartmann and Keller, *The complex property of the boundary
operator on simplicial complexes* (`arXiv:2605.21069`):

- The link `LinkVertex W ρ` of an active simplex `ρ ∈ Σ`, its natural identification
  `linkSimplex W ρ : LinkVertex W ρ → W.Simplex` with cofaces `τ ≻ ρ`, and the weighted link
  graph `linkGraph W ρ` with vertex weights `m_ρ(v) = m(vρ)` and edge weights
  `b_ρ(v, v') = m(vv'ρ)`.
- The localization operators `piUp W δ ρ : (LinkVertex W ρ → ℂ) →ₗ[ℂ] (W.Simplex → ℂ)` (`π^ρ`)
  and `piDown W δ ρ : (W.Simplex → ℂ) →ₗ[ℂ] (LinkVertex W ρ → ℂ)` (`π_ρ`), their finiteness
  and pairing properties, and all five parts `(a)`–`(e)` of the **Localization Lemma**
  (Lemma 3.1).

## Main declarations

- `Papers.arxiv_2605_21069.LinkVertex`, `Papers.arxiv_2605_21069.linkSimplex`,
  `Papers.arxiv_2605_21069.cofaceToLinkVertex`, `Papers.arxiv_2605_21069.linkGraph`.
- `Papers.arxiv_2605_21069.piUp`, `Papers.arxiv_2605_21069.piDown`,
  `Papers.arxiv_2605_21069.sum_link_piDown_mul_eq_sum_piUp`.
- `Papers.arxiv_2605_21069.localization_lemma_a`,
  `Papers.arxiv_2605_21069.localization_lemma_b`,
  `Papers.arxiv_2605_21069.localization_lemma_c`,
  `Papers.arxiv_2605_21069.localization_lemma_d`,
  `Papers.arxiv_2605_21069.localization_lemma_e`.

## Source correspondence

- `Recurrence_26_05_19.tex`, Section 3 (lines 156–217), Lemma 3.1.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace Papers.arxiv_2605_21069

open scoped Papers.arxiv_2605_21069

private theorem abs_sign_of_isFace {X : Type*} {K : PreAbstractSimplicialComplex X}
    {W : WeightedSimplicialComplex K} (δ : CoboundaryOperator W)
    {τ σ : W.Simplex} (hf : IsFace τ.1 σ.1) : |δ.sign τ σ| = 1 := by
  have hsq : |δ.sign τ σ| ^ 2 = 1 := by
    rw [sq_abs]
    exact δ.sign_sq_of_isFace hf
  nlinarith [abs_nonneg (δ.sign τ σ)]

section LinkGraph

variable {X : Type*} [DecidableEq X] {K : PreAbstractSimplicialComplex X}
  (W : WeightedSimplicialComplex K) (ρ : W.Simplex)

/-- Vertices of the link `lk(ρ) = {v ∈ X | v ∉ ρ ∧ insert v ρ ∈ Σ}` of an active simplex `ρ`. -/
@[ext]
structure LinkVertex where
  /-- Underlying vertex of `X`. -/
  val : X
  /-- Witness that `val ∉ ρ` and `insert val ρ` is an active simplex. -/
  prop : val ∉ ρ.1 ∧ insert val ρ.1 ∈ activeSimplices K W.weight

/-- Coface `vρ = insert v ρ ∈ Σ` associated to a link vertex `v ∈ lk(ρ)`. -/
def linkSimplex (v : LinkVertex W ρ) : W.Simplex :=
  ⟨insert v.1 ρ.1, v.2.2⟩

/-- Every `linkSimplex W ρ v` is a codimension-one coface of `ρ`. -/
theorem isFace_linkSimplex (v : LinkVertex W ρ) : IsFace ρ.1 (linkSimplex W ρ v).1 :=
  isFace_iff_exists_insert.mpr ⟨v.1, v.2.1, rfl⟩

/-- `linkSimplex W ρ` is injective. -/
theorem linkSimplex_injective : Function.Injective (linkSimplex W ρ) := by
  intro v₁ v₂ h
  have hset : insert v₁.1 ρ.1 = insert v₂.1 ρ.1 := congrArg Subtype.val h
  have hsdiff : (insert v₁.1 ρ.1) \ ρ.1 = (insert v₂.1 ρ.1) \ ρ.1 := congrArg (· \ ρ.1) hset
  rw [Finset.insert_sdiff_of_notMem _ v₁.2.1, Finset.insert_sdiff_of_notMem _ v₂.2.1,
    Finset.sdiff_self, Finset.insert_empty, Finset.insert_empty] at hsdiff
  exact LinkVertex.ext (Finset.singleton_injective hsdiff)

/-- Link vertex `v = τ \ ρ` corresponding to a coface `τ ≻ ρ`. -/
def cofaceToLinkVertex (τ : W.Simplex) (hf : IsFace ρ.1 τ.1) : LinkVertex W ρ :=
  let hex := isFace_iff_exists_insert.mp hf
  ⟨Classical.choose hex, (Classical.choose_spec hex).1, by
    rw [← (Classical.choose_spec hex).2]
    exact τ.2⟩

/-- `linkSimplex W ρ (cofaceToLinkVertex W ρ τ hf) = τ`. -/
@[simp]
theorem linkSimplex_cofaceToLinkVertex (τ : W.Simplex) (hf : IsFace ρ.1 τ.1) :
    linkSimplex W ρ (cofaceToLinkVertex W ρ τ hf) = τ := by
  ext1
  exact (Classical.choose_spec (isFace_iff_exists_insert.mp hf)).2.symm

/-- `cofaceToLinkVertex W ρ (linkSimplex W ρ v) hf = v`. -/
@[simp]
theorem cofaceToLinkVertex_linkSimplex (v : LinkVertex W ρ)
    (hf : IsFace ρ.1 (linkSimplex W ρ v).1) :
    cofaceToLinkVertex W ρ (linkSimplex W ρ v) hf = v :=
  linkSimplex_injective W ρ (linkSimplex_cofaceToLinkVertex W ρ (linkSimplex W ρ v) hf)

/-- Weighted link graph `(lk(ρ), b_ρ, m_ρ)` with `m_ρ(v) = m(vρ)` and `b_ρ(v, v') = m(vv'ρ)`. -/
def linkGraph : WeightedGraph (LinkVertex W ρ) where
  b v v' := by
    classical
    exact if h : v ≠ v' ∧ insert v.1 (insert v'.1 ρ.1) ∈ activeSimplices K W.weight then
      W.weight (insert v.1 (insert v'.1 ρ.1))
    else 0
  b_nonneg v v' := by
    classical
    split_ifs with h
    · exact (W.weight_pos _ (activeSimplices_subset_fullSimplices K W.weight h.2)).le
    · exact le_rfl
  b_symm v v' := by
    classical
    have hcomm : insert v.1 (insert v'.1 ρ.1) = insert v'.1 (insert v.1 ρ.1) :=
      Finset.insert_comm v.1 v'.1 ρ.1
    by_cases h : v ≠ v' ∧ insert v.1 (insert v'.1 ρ.1) ∈ activeSimplices K W.weight
    · have h' : v' ≠ v ∧ insert v'.1 (insert v.1 ρ.1) ∈ activeSimplices K W.weight :=
        ⟨h.1.symm, hcomm ▸ h.2⟩
      simp [h, h', hcomm]
    · have h' : ¬ (v' ≠ v ∧ insert v'.1 (insert v.1 ρ.1) ∈ activeSimplices K W.weight) :=
        fun ⟨hne, hm⟩ ↦ h ⟨hne.symm, hcomm ▸ hm⟩
      simp [h, h']
  b_diag v := by
    classical
    simp
  b_summable v := by
    classical
    let f : LinkVertex W ρ → W.Simplex := fun v' ↦
      if h : v ≠ v' ∧ insert v.1 (insert v'.1 ρ.1) ∈ activeSimplices K W.weight then
        ⟨insert v.1 (insert v'.1 ρ.1), h.2⟩
      else linkSimplex W ρ v
    have hle : ∀ v' : LinkVertex W ρ,
        (if h : v ≠ v' ∧ insert v.1 (insert v'.1 ρ.1) ∈ activeSimplices K W.weight then
          W.weight (insert v.1 (insert v'.1 ρ.1)) else 0) ≤
        if IsFace (linkSimplex W ρ v).1 (f v').1 then W.weight (f v').1 else 0 := by
      intro v'
      by_cases h : v ≠ v' ∧ insert v.1 (insert v'.1 ρ.1) ∈ activeSimplices K W.weight
      · have hf_eq : f v' = ⟨insert v.1 (insert v'.1 ρ.1), h.2⟩ := dite_eq_left h
        have hv'ne : v' ≠ v := h.1.symm
        have hv'not : v'.1 ∉ insert v.1 ρ.1 := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun heq ↦ hv'ne (LinkVertex.ext heq), v'.2.1⟩
        have hf : IsFace (linkSimplex W ρ v).1 (insert v.1 (insert v'.1 ρ.1)) := by
          rw [Finset.insert_comm]
          exact isFace_iff_exists_insert.mpr ⟨v'.1, hv'not, rfl⟩
        rw [dite_eq_left h, hf_eq, ite_eq_left hf]
      · have hf_eq : f v' = linkSimplex W ρ v := dite_eq_right h
        rw [dite_eq_right h, hf_eq]
        have hnotf : ¬ IsFace (linkSimplex W ρ v).1 (linkSimplex W ρ v).1 := fun ⟨_, hc⟩ ↦ by omega
        rw [ite_eq_right hnotf]
    have hcomp : Summable (fun v' : LinkVertex W ρ ↦
        if IsFace (linkSimplex W ρ v).1 (f v').1 then W.weight (f v').1 else 0) := by
      refine Summable.of_nonneg_of_le
        (fun v' ↦ by split_ifs <;> [exact (W.weight_pos_simplex (f v')).le; exact le_rfl])
        (fun v' ↦ le_rfl) ?_
      let S : Set (LinkVertex W ρ) :=
        {v' | v ≠ v' ∧ insert v.1 (insert v'.1 ρ.1) ∈ activeSimplices K W.weight}
      have hinjS : Set.InjOn f S := by
        intro a ha b hb hab
        simp only [S, Set.mem_ofPred_eq] at ha hb
        dsimp only [f] at hab
        rw [dite_eq_left ha, dite_eq_left hb] at hab
        have hab' : insert v.1 (insert a.1 ρ.1) = insert v.1 (insert b.1 ρ.1) :=
          congrArg Subtype.val hab
        have ha_not : a.1 ∉ insert v.1 ρ.1 := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun heq ↦ ha.1 (LinkVertex.ext heq.symm), a.2.1⟩
        have hb_not : b.1 ∉ insert v.1 ρ.1 := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun heq ↦ hb.1 (LinkVertex.ext heq.symm), b.2.1⟩
        have hcomm_a : insert v.1 (insert a.1 ρ.1) = insert a.1 (insert v.1 ρ.1) :=
          Finset.insert_comm _ _ _
        have hcomm_b : insert v.1 (insert b.1 ρ.1) = insert b.1 (insert v.1 ρ.1) :=
          Finset.insert_comm _ _ _
        rw [hcomm_a, hcomm_b] at hab'
        have hsdiff := congrArg (· \ insert v.1 ρ.1) hab'
        rw [Finset.insert_sdiff_of_notMem _ ha_not, Finset.insert_sdiff_of_notMem _ hb_not,
          Finset.sdiff_self, Finset.insert_empty, Finset.insert_empty] at hsdiff
        exact LinkVertex.ext (Finset.singleton_injective hsdiff)
      have hindS : (fun v' : LinkVertex W ρ ↦
          if IsFace (linkSimplex W ρ v).1 (f v').1 then W.weight (f v').1 else 0) =
        S.indicator (fun v' ↦
          if IsFace (linkSimplex W ρ v).1 (f v').1 then W.weight (f v').1 else 0) := by
        ext v'
        by_cases hv' : v' ∈ S
        · simp [Set.indicator_of_mem hv']
        · rw [Set.indicator_of_notMem hv']
          have hv'_not :
              ¬ (v ≠ v' ∧ insert v.1 (insert v'.1 ρ.1) ∈ activeSimplices K W.weight) := hv'
          have hf_eq : f v' = linkSimplex W ρ v := dite_eq_right hv'_not
          rw [hf_eq]
          have hnotf : ¬ IsFace (linkSimplex W ρ v).1 (linkSimplex W ρ v).1 :=
            fun ⟨_, hc⟩ ↦ by omega
          rw [ite_eq_right hnotf]
      rw [hindS, ← summable_subtype_iff_indicator (s := S)]
      have hinjS' : Function.Injective (fun v' : S ↦ f v'.1) :=
        fun a b hab ↦ Subtype.ext (hinjS a.2 b.2 hab)
      exact (W.summable_cofaces (linkSimplex W ρ v)).comp_injective hinjS'
    exact Summable.of_nonneg_of_le
      (fun v' ↦ by
        split_ifs with h
        · exact (W.weight_pos _ (activeSimplices_subset_fullSimplices K W.weight h.2)).le
        · exact le_rfl)
      hle hcomp
  m v := W.weight (insert v.1 ρ.1)
  m_pos v := W.weight_pos_simplex (linkSimplex W ρ v)

/-- Definitional formula for vertex weights of `linkGraph W ρ`. -/
theorem linkGraph_m_apply (v : LinkVertex W ρ) :
    (linkGraph W ρ).m v = W.weight (insert v.1 ρ.1) := rfl

/-- Total mass of the link graph is finite (`m_ρ(lk(ρ)) < ∞`) by local summability at `ρ`. -/
theorem summable_linkGraph_m : Summable (linkGraph W ρ).m := by
  classical
  have hcomp := (W.summable_cofaces ρ).comp_injective (linkSimplex_injective W ρ)
  refine hcomp.congr fun v ↦ ?_
  have hf := isFace_linkSimplex W ρ v
  dsimp only [Function.comp_apply]
  rw [ite_eq_left hf]
  rfl

end LinkGraph

/-! ### Localization maps `π^ρ` and `π_ρ` and the Localization Lemma (Lemma 3.1) -/

section LocalizationMaps

variable {X : Type*} [DecidableEq X] {K : PreAbstractSimplicialComplex X}
  (W : WeightedSimplicialComplex K) (δ : CoboundaryOperator W) (ρ : W.Simplex)

/-- Extension map `π^ρ : C(lk(ρ)) → C(Σ)` given by
`π^ρ u(τ) = 1_{τ ≻ ρ} u(τ \ ρ) θ(ρ, τ)`. -/
def piUp : (LinkVertex W ρ → ℂ) →ₗ[ℂ] (W.Simplex → ℂ) where
  toFun u τ := by
    classical
    exact if hf : IsFace ρ.1 τ.1 then u (cofaceToLinkVertex W ρ τ hf) * (δ.sign ρ τ : ℂ) else 0
  map_add' u₁ u₂ := by
    classical
    ext τ
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c u := by
    classical
    ext τ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Pointwise evaluation of `piUp W δ ρ u`. -/
theorem piUp_apply (u : LinkVertex W ρ → ℂ) (τ : W.Simplex) :
    piUp W δ ρ u τ =
      by classical exact
        if hf : IsFace ρ.1 τ.1 then u (cofaceToLinkVertex W ρ τ hf) * (δ.sign ρ τ : ℂ) else 0 :=
  rfl

/-- Evaluation of `piUp W δ ρ u` on a coface `linkSimplex W ρ v`. -/
@[simp]
theorem piUp_linkSimplex (u : LinkVertex W ρ → ℂ) (v : LinkVertex W ρ) :
    piUp W δ ρ u (linkSimplex W ρ v) = u v * (δ.sign ρ (linkSimplex W ρ v) : ℂ) := by
  classical
  have hf := isFace_linkSimplex W ρ v
  simp [piUp, hf]

/-- Evaluation of `piUp W δ ρ u` when `¬ IsFace ρ.1 τ.1`. -/
@[simp]
theorem piUp_of_not_isFace (u : LinkVertex W ρ → ℂ) {τ : W.Simplex} (hf : ¬ IsFace ρ.1 τ.1) :
    piUp W δ ρ u τ = 0 := by
  classical
  simp [piUp, hf]

/-- Restriction map `π_ρ : C(Σ) → C(lk(ρ))` given by `π_ρ ω(v) = θ(ρ, vρ) ω(vρ)`. -/
def piDown : (W.Simplex → ℂ) →ₗ[ℂ] (LinkVertex W ρ → ℂ) where
  toFun ω v := (δ.sign ρ (linkSimplex W ρ v) : ℂ) * ω (linkSimplex W ρ v)
  map_add' ω₁ ω₂ := by
    ext v
    simp only [Pi.add_apply]
    ring
  map_smul' c ω := by
    ext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Definitional evaluation of `piDown W δ ρ ω`. -/
@[simp]
theorem piDown_apply (ω : W.Simplex → ℂ) (v : LinkVertex W ρ) :
    piDown W δ ρ ω v = (δ.sign ρ (linkSimplex W ρ v) : ℂ) * ω (linkSimplex W ρ v) := rfl

/-- `π^ρ` maps finitely supported functions on `lk(ρ)` to finitely supported functions on `Σ`. -/
def piUpFinsupp (φ : LinkVertex W ρ →₀ ℂ) : W.Simplex →₀ ℂ where
  support := φ.support.image (linkSimplex W ρ)
  toFun := piUp W δ ρ φ
  mem_support_toFun := fun τ ↦ by
    classical
    simp only [Finset.mem_image, Finsupp.mem_support_iff, ne_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [piUp_linkSimplex]
      exact mul_ne_zero hv (Complex.ofReal_ne_zero.mpr
        ((δ.sign_ne_zero_iff ρ (linkSimplex W ρ v)).mpr (isFace_linkSimplex W ρ v)))
    · intro hne
      by_cases hf : IsFace ρ.1 τ.1
      · refine ⟨cofaceToLinkVertex W ρ τ hf, fun h0 ↦ hne ?_,
          linkSimplex_cofaceToLinkVertex W ρ τ hf⟩
        simp [piUp, hf, h0]
      · exact absurd (piUp_of_not_isFace W δ ρ φ hf) hne

/-- Pointwise evaluation of `piUpFinsupp`. -/
@[simp]
theorem piUpFinsupp_apply (φ : LinkVertex W ρ →₀ ℂ) (τ : W.Simplex) :
    piUpFinsupp W δ ρ φ τ = piUp W δ ρ φ τ := rfl

/-- Pairing identity `∑_{lk(ρ)} m_ρ (π_ρ ω) φ = ∑_Σ m ω (π^ρ φ)` for `φ ∈ C_c(lk(ρ))`. -/
theorem sum_link_piDown_mul_eq_sum_piUp (ω : W.Simplex → ℂ) (φ : LinkVertex W ρ →₀ ℂ) :
    (∑' v : LinkVertex W ρ, ((linkGraph W ρ).m v : ℂ) * piDown W δ ρ ω v * φ v) =
      ∑' τ : W.Simplex, (W.weight τ.1 : ℂ) * ω τ * piUp W δ ρ φ τ := by
  have h1 : (∑' v : LinkVertex W ρ, ((linkGraph W ρ).m v : ℂ) * piDown W δ ρ ω v * φ v) =
      ∑ v ∈ φ.support, ((linkGraph W ρ).m v : ℂ) * piDown W δ ρ ω v * φ v := by
    refine tsum_eq_sum fun v hv ↦ ?_
    simp [Finsupp.notMem_support_iff.mp hv]
  have h2 : (∑' τ : W.Simplex, (W.weight τ.1 : ℂ) * ω τ * piUp W δ ρ φ τ) =
      ∑ τ ∈ (piUpFinsupp W δ ρ φ).support, (W.weight τ.1 : ℂ) * ω τ * piUp W δ ρ φ τ := by
    refine tsum_eq_sum fun τ hτ ↦ ?_
    have h0 : piUpFinsupp W δ ρ φ τ = 0 := Finsupp.notMem_support_iff.mp hτ
    rw [piUpFinsupp_apply] at h0
    simp [h0]
  rw [h1, h2]
  dsimp [piUpFinsupp]
  rw [Finset.sum_image (fun a _ b _ h ↦ linkSimplex_injective W ρ h)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change ((linkGraph W ρ).m v : ℂ) * piDown W δ ρ ω v * (φ : LinkVertex W ρ → ℂ) v =
    (W.weight (linkSimplex W ρ v).1 : ℂ) * ω (linkSimplex W ρ v) *
      piUp W δ ρ (φ : LinkVertex W ρ → ℂ) (linkSimplex W ρ v)
  rw [piDown_apply, piUp_linkSimplex]
  simp only [linkGraph_m_apply, linkSimplex]
  ring

/-- **Lemma 3.1(a)**: if `ω ∈ D(∂)`, then `π_ρ ω ∈ ℓ¹_ρ` and
`m(ρ) ∂ω(ρ) = ∑_{lk(ρ)} m_ρ π_ρ ω`. -/
theorem localization_lemma_a {ω : W.Simplex → ℂ} (hω : ω ∈ boundaryDom W) :
    Summable (fun v : LinkVertex W ρ ↦ (linkGraph W ρ).m v * ‖piDown W δ ρ ω v‖) ∧
      (W.weight ρ.1 : ℂ) * boundary W δ ω ρ =
        ∑' v : LinkVertex W ρ, ((linkGraph W ρ).m v : ℂ) * piDown W δ ρ ω v := by
  classical
  have hsum_dom := hω ρ
  have hinj := linkSimplex_injective W ρ
  have hs_pull : Summable (fun v : LinkVertex W ρ ↦
      if IsFace ρ.1 (linkSimplex W ρ v).1 then
        W.weight (linkSimplex W ρ v).1 * ‖ω (linkSimplex W ρ v)‖
      else 0) :=
    hsum_dom.comp_injective hinj
  have hs_link : Summable (fun v : LinkVertex W ρ ↦
      (linkGraph W ρ).m v * ‖piDown W δ ρ ω v‖) := by
    refine hs_pull.congr fun v ↦ ?_
    have hf := isFace_linkSimplex W ρ v
    have hsign_norm : ‖(δ.sign ρ (linkSimplex W ρ v) : ℂ)‖ = 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_sign_of_isFace δ hf]
    rw [ite_eq_left hf, piDown_apply, norm_mul, hsign_norm, one_mul]
    simp only [linkGraph_m_apply, linkSimplex]
  refine ⟨hs_link, ?_⟩
  rw [boundary_def, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (W.weight_ne_zero ρ)),
    one_mul]
  have hs_c : Summable (fun τ : W.Simplex ↦
      (W.weight τ.1 : ℂ) * (δ.sign ρ τ : ℂ) * ω τ) := by
    refine Summable.of_norm_bounded hsum_dom fun τ ↦ ?_
    by_cases hf : IsFace ρ.1 τ.1
    · have hsign_norm : ‖(δ.sign ρ τ : ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_sign_of_isFace δ hf]
      simp only [hf, ↓reduceIte]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (W.weight_pos_simplex τ).le, hsign_norm, mul_one]
    · simp [hf, δ.sign_eq_zero_of_not_isFace hf]
  have hs_link_c : Summable (fun v : LinkVertex W ρ ↦
      ((linkGraph W ρ).m v : ℂ) * piDown W δ ρ ω v) := by
    refine Summable.of_norm_bounded hs_link fun v ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ((linkGraph W ρ).m_pos v).le]
  let R : Set W.Simplex := Set.range (linkSimplex W ρ)
  rw [← Summable.tsum_subtype_add_tsum_subtype_compl hs_c (s := R)]
  have hcompl0 : (∑' τ : (Rᶜ : Set W.Simplex),
      (W.weight τ.1.1 : ℂ) * (δ.sign ρ τ.1 : ℂ) * ω τ.1) = 0 := by
    have hzero : ∀ τ : (Rᶜ : Set W.Simplex),
        (W.weight τ.1.1 : ℂ) * (δ.sign ρ τ.1 : ℂ) * ω τ.1 = 0 := by
      rintro ⟨τ, hτ⟩
      have hnotf : ¬ IsFace ρ.1 τ.1 := fun hf ↦
        hτ ⟨cofaceToLinkVertex W ρ τ hf, linkSimplex_cofaceToLinkVertex W ρ τ hf⟩
      simp [δ.sign_eq_zero_of_not_isFace hnotf]
    simp [hzero]
  rw [hcompl0, add_zero, ← (Equiv.ofInjective (linkSimplex W ρ) hinj).tsum_eq
    (fun x : R ↦ (W.weight x.1.1 : ℂ) * (δ.sign ρ x.1 : ℂ) * ω x.1)]
  refine tsum_congr fun v ↦ ?_
  simp only [Equiv.ofInjective_apply, linkGraph_m_apply, piDown_apply, linkSimplex]
  ring

/-- **Lemma 3.1(b)**: if `u ∈ ℓ¹_ρ`, then `π^ρ u ∈ D(∂)` and
`∑_{lk(ρ)} m_ρ u = m(ρ) ∂(π^ρ u)(ρ)`. -/
theorem localization_lemma_b {u : LinkVertex W ρ → ℂ}
    (hu : Summable (fun v : LinkVertex W ρ ↦ (linkGraph W ρ).m v * ‖u v‖)) :
    piUp W δ ρ u ∈ boundaryDom W ∧
      (∑' v : LinkVertex W ρ, ((linkGraph W ρ).m v : ℂ) * u v) =
        (W.weight ρ.1 : ℂ) * boundary W δ (piUp W δ ρ u) ρ := by
  classical
  have hdom : piUp W δ ρ u ∈ boundaryDom W := by
    intro ρ'
    by_cases hρ : ρ' = ρ
    · subst ρ'
      have hinj := linkSimplex_injective W ρ
      let R : Set W.Simplex := Set.range (linkSimplex W ρ)
      have hind : (fun τ : W.Simplex ↦
          if IsFace ρ.1 τ.1 then W.weight τ.1 * ‖piUp W δ ρ u τ‖ else 0) =
        R.indicator (fun τ ↦
          if IsFace ρ.1 τ.1 then W.weight τ.1 * ‖piUp W δ ρ u τ‖ else 0) := by
        ext τ
        by_cases hf : IsFace ρ.1 τ.1
        · have hmem : τ ∈ R :=
            ⟨cofaceToLinkVertex W ρ τ hf, linkSimplex_cofaceToLinkVertex W ρ τ hf⟩
          simp [Set.indicator_of_mem hmem]
        · have hnot : τ ∉ R := by
            rintro ⟨v, rfl⟩
            exact hf (isFace_linkSimplex W ρ v)
          simp [hf, Set.indicator_of_notMem hnot]
      rw [hind, ← summable_subtype_iff_indicator (s := R)]
      have hcomp_eq : ((fun τ : W.Simplex ↦
            if IsFace ρ.1 τ.1 then W.weight τ.1 * ‖piUp W δ ρ u τ‖ else 0) ∘
          Subtype.val : R → ℝ) ∘ Equiv.ofInjective (linkSimplex W ρ) hinj =
        fun v : LinkVertex W ρ ↦
          if IsFace ρ.1 (linkSimplex W ρ v).1 then
            W.weight (linkSimplex W ρ v).1 * ‖piUp W δ ρ u (linkSimplex W ρ v)‖
          else 0 := rfl
      rw [← (Equiv.ofInjective (linkSimplex W ρ) hinj).summable_iff, hcomp_eq]
      refine hu.congr fun v ↦ ?_
      have hf := isFace_linkSimplex W ρ v
      have hsign_norm : ‖(δ.sign ρ (linkSimplex W ρ v) : ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_sign_of_isFace δ hf]
      rw [ite_eq_left hf, piUp_linkSimplex, norm_mul, hsign_norm, mul_one]
      simp only [linkGraph_m_apply, linkSimplex]
    · -- For `ρ' ≠ ρ`, at most one simplex `τ` satisfies both `IsFace ρ'.1 τ.1` and
      -- `IsFace ρ.1 τ.1`, namely `τ = ρ.1 ∪ ρ'.1`!
      refine summable_of_ne_finset_zero (s :=
        if h : ρ.1 ∪ ρ'.1 ∈ activeSimplices K W.weight then {⟨ρ.1 ∪ ρ'.1, h⟩} else ∅)
        fun τ hτ ↦ ?_
      split_ifs with hf'
      · by_cases hf : IsFace ρ.1 τ.1
        · exfalso
          apply hτ
          have hsub : ρ.1 ∪ ρ'.1 ⊆ τ.1 := Finset.union_subset hf.1 hf'.1
          have hne_card : (ρ.1 ∪ ρ'.1).card ≠ ρ.1.card := by
            intro hcard_eq
            have heq_set : ρ.1 ∪ ρ'.1 = ρ.1 :=
              (Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).symm
            have hρ'sub : ρ'.1 ⊆ ρ.1 := heq_set ▸ Finset.subset_union_right
            have hρ'eq : ρ'.1 = ρ.1 :=
              Finset.eq_of_subset_of_card_le hρ'sub (by have := hf.2; have := hf'.2; omega)
            exact hρ (Subtype.ext hρ'eq)
          have hgt : ρ.1.card < (ρ.1 ∪ ρ'.1).card :=
            lt_of_le_of_ne (Finset.card_le_card Finset.subset_union_left) (Ne.symm hne_card)
          have hle : (ρ.1 ∪ ρ'.1).card ≤ τ.1.card := Finset.card_le_card hsub
          have hcard_eq : (ρ.1 ∪ ρ'.1).card = τ.1.card := by have := hf.2; omega
          have hunion_eq : τ.1 = ρ.1 ∪ ρ'.1 :=
            (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hunion_mem : ρ.1 ∪ ρ'.1 ∈ activeSimplices K W.weight := hunion_eq ▸ τ.2
          simp [hunion_mem, (Subtype.ext hunion_eq : τ = ⟨ρ.1 ∪ ρ'.1, hunion_mem⟩)]
        · simp [hf]
      · rfl
  refine ⟨hdom, ?_⟩
  have ha := (localization_lemma_a W δ ρ hdom).2
  rw [ha]
  refine tsum_congr fun v ↦ ?_
  have hf := isFace_linkSimplex W ρ v
  have hsq : (δ.sign ρ (linkSimplex W ρ v) : ℂ) * (δ.sign ρ (linkSimplex W ρ v) : ℂ) = 1 := by
    have h1 : δ.sign ρ (linkSimplex W ρ v) * δ.sign ρ (linkSimplex W ρ v) = 1 := by
      linarith [sq (δ.sign ρ (linkSimplex W ρ v)), δ.sign_sq_of_isFace hf]
    exact_mod_cast h1
  simp only [piDown_apply, piUp_linkSimplex]
  calc
    ((linkGraph W ρ).m v : ℂ) * u v =
        ((linkGraph W ρ).m v : ℂ) *
          (((δ.sign ρ (linkSimplex W ρ v) : ℂ) * (δ.sign ρ (linkSimplex W ρ v) : ℂ)) * u v) := by
      rw [hsq, one_mul]
    _ = ((linkGraph W ρ).m v : ℂ) *
          ((δ.sign ρ (linkSimplex W ρ v) : ℂ) * (u v * (δ.sign ρ (linkSimplex W ρ v) : ℂ))) := by
      ring

private theorem coboundary_piUp_eq_zero_of_not_diamond (u : LinkVertex W ρ → ℂ) (σ : W.Simplex)
    (hnot : ¬ (ρ.1 ⊆ σ.1 ∧ σ.1.card = ρ.1.card + 2)) :
    δ.toLinearMap (piUp W δ ρ u) σ = 0 := by
  classical
  rw [δ.apply_eq_tsum]
  have hzero : ∀ τ : W.Simplex, (δ.sign τ σ : ℂ) * piUp W δ ρ u τ = 0 := by
    intro τ
    by_cases hf1 : IsFace τ.1 σ.1
    · by_cases hf2 : IsFace ρ.1 τ.1
      · exfalso
        apply hnot
        exact ⟨hf2.1.trans hf1.1, by have := hf1.2; have := hf2.2; omega⟩
      · simp [piUp_of_not_isFace W δ ρ u hf2]
    · simp [δ.sign_eq_zero_of_not_isFace hf1]
  simp [hzero]

private theorem coboundary_piUp_of_two_vertices (u : LinkVertex W ρ → ℂ)
    (σ : W.Simplex) (v₁ v₂ : LinkVertex W ρ) (hv₁₂ : v₁ ≠ v₂)
    (hsd : σ.1 \ ρ.1 = {v₁.1, v₂.1}) (hsub : ρ.1 ⊆ σ.1) :
    δ.toLinearMap (piUp W δ ρ u) σ =
      (δ.sign ρ (linkSimplex W ρ v₁) : ℂ) * (δ.sign (linkSimplex W ρ v₁) σ : ℂ) *
        (u v₁ - u v₂) := by
  classical
  have hv₁_mem : v₁.1 ∈ σ.1 \ ρ.1 := by rw [hsd]; exact Finset.mem_insert_self _ _
  have hv₂_mem : v₂.1 ∈ σ.1 \ ρ.1 := by
    rw [hsd]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hcard : (σ.1 \ ρ.1).card = 2 := by
    rw [hsd, Finset.card_pair fun h ↦ hv₁₂ (LinkVertex.ext h)]
  rw [δ.apply_eq_sum_powerset]
  let S := σ.1.powerset.subtype (fun s ↦ s ∈ activeSimplices K W.weight)
  let t₁ : W.Simplex := linkSimplex W ρ v₁
  let t₂ : W.Simplex := linkSimplex W ρ v₂
  have hc₁ : IsFace t₁.1 σ.1 := by
    refine isFace_iff_exists_insert.mpr ⟨v₂.1, ?_, ?_⟩
    · intro hmem
      rcases Finset.mem_insert.mp hmem with heq | hmemρ
      · exact hv₁₂ (LinkVertex.ext heq.symm)
      · exact v₂.2.1 hmemρ
    · ext x
      simp only [t₁, linkSimplex, Finset.mem_insert]
      constructor
      · intro hx
        by_cases hxr : x ∈ ρ.1
        · exact Or.inr (Or.inr hxr)
        · have : x ∈ ({v₁.1, v₂.1} : Finset X) := hsd ▸ Finset.mem_sdiff.mpr ⟨hx, hxr⟩
          rcases Finset.mem_insert.mp this with rfl | hx'
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Finset.mem_singleton.mp hx')
      · rintro (rfl | rfl | hx)
        · exact (Finset.mem_sdiff.mp hv₂_mem).1
        · exact (Finset.mem_sdiff.mp hv₁_mem).1
        · exact hsub hx
  have hc₂ : IsFace t₂.1 σ.1 := by
    refine isFace_iff_exists_insert.mpr ⟨v₁.1, ?_, ?_⟩
    · intro hmem
      rcases Finset.mem_insert.mp hmem with heq | hmemρ
      · exact hv₁₂ (LinkVertex.ext heq)
      · exact v₁.2.1 hmemρ
    · ext x
      simp only [t₂, linkSimplex, Finset.mem_insert]
      constructor
      · intro hx
        by_cases hxr : x ∈ ρ.1
        · exact Or.inr (Or.inr hxr)
        · have : x ∈ ({v₁.1, v₂.1} : Finset X) := hsd ▸ Finset.mem_sdiff.mpr ⟨hx, hxr⟩
          rcases Finset.mem_insert.mp this with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Finset.mem_singleton.mp hx'))
      · rintro (rfl | rfl | hx)
        · exact (Finset.mem_sdiff.mp hv₁_mem).1
        · exact (Finset.mem_sdiff.mp hv₂_mem).1
        · exact hsub hx
  have ht₁ : t₁ ∈ S := Finset.mem_subtype.mpr (Finset.mem_powerset.mpr hc₁.1)
  have ht₂ : t₂ ∈ S := Finset.mem_subtype.mpr (Finset.mem_powerset.mpr hc₂.1)
  have ht₁₂ : t₁ ≠ t₂ := fun h ↦ hv₁₂ (linkSimplex_injective W ρ h)
  rw [← Finset.add_sum_erase S _ ht₁,
    ← Finset.add_sum_erase (S.erase t₁) _ (Finset.mem_erase.mpr ⟨ht₁₂.symm, ht₂⟩)]
  have hrest :
      (∑ x ∈ (S.erase t₁).erase t₂, (δ.sign x σ : ℂ) * piUp W δ ρ u x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_subtype, Finset.mem_powerset] at hx
    have hnotface : ¬ IsFace ρ.1 x.1 := by
      intro hfx
      obtain ⟨w, hw_not, hxw⟩ := isFace_iff_exists_insert.mp hfx
      have hw_mem_σ : w ∈ σ.1 := hx.2.2 (hxw ▸ Finset.mem_insert_self w ρ.1)
      have hw_sd : w ∈ ({v₁.1, v₂.1} : Finset X) := hsd ▸ Finset.mem_sdiff.mpr ⟨hw_mem_σ, hw_not⟩
      rcases Finset.mem_insert.mp hw_sd with rfl | hw'
      · exact hx.2.1 (Subtype.ext hxw)
      · rw [Finset.mem_singleton.mp hw'] at hxw
        exact hx.1 (Subtype.ext hxw)
    simp [piUp_of_not_isFace W δ ρ u hnotface]
  rw [hrest, add_zero]
  simp only [t₁, t₂, piUp_linkSimplex]
  have hdiam := δ.diamond_sign_mul_add_eq_zero hsub hcard hv₁_mem hv₂_mem
    (fun h ↦ hv₁₂ (LinkVertex.ext h)) v₁.2.2 v₂.2.2
  have hdiam_c : (δ.sign ρ (linkSimplex W ρ v₂) : ℂ) * (δ.sign (linkSimplex W ρ v₂) σ : ℂ) =
      -((δ.sign ρ (linkSimplex W ρ v₁) : ℂ) * (δ.sign (linkSimplex W ρ v₁) σ : ℂ)) := by
    have h1 : ((δ.sign ρ (linkSimplex W ρ v₁) * δ.sign (linkSimplex W ρ v₁) σ +
        δ.sign ρ (linkSimplex W ρ v₂) * δ.sign (linkSimplex W ρ v₂) σ : ℝ) : ℂ) = 0 := by
      exact_mod_cast hdiam
    push_cast at h1
    linear_combination h1
  calc
    (δ.sign (linkSimplex W ρ v₁) σ : ℂ) * (u v₁ * (δ.sign ρ (linkSimplex W ρ v₁) : ℂ)) +
        (δ.sign (linkSimplex W ρ v₂) σ : ℂ) * (u v₂ * (δ.sign ρ (linkSimplex W ρ v₂) : ℂ))
      = ((δ.sign ρ (linkSimplex W ρ v₁) : ℂ) * (δ.sign (linkSimplex W ρ v₁) σ : ℂ)) * u v₁ +
          ((δ.sign ρ (linkSimplex W ρ v₂) : ℂ) * (δ.sign (linkSimplex W ρ v₂) σ : ℂ)) * u v₂ := by
        ring
    _ = ((δ.sign ρ (linkSimplex W ρ v₁) : ℂ) * (δ.sign (linkSimplex W ρ v₁) σ : ℂ)) * u v₁ +
          (-((δ.sign ρ (linkSimplex W ρ v₁) : ℂ) * (δ.sign (linkSimplex W ρ v₁) σ : ℂ))) *
            u v₂ := by
        rw [hdiam_c]
    _ = (δ.sign ρ (linkSimplex W ρ v₁) : ℂ) * (δ.sign (linkSimplex W ρ v₁) σ : ℂ) *
          (u v₁ - u v₂) := by
        ring

/-- **Lemma 3.1(c)**: if `u ∈ 𝒟_ρ`, then `δ π^ρ u ∈ ℓ²` and
`𝒬_ρ(u) = 𝒬⁺(π^ρ u)`. -/
theorem localization_lemma_c {u : LinkVertex W ρ → ℂ}
    (hu : u ∈ (linkGraph W ρ).finiteEnergySpace) :
    Summable (fun σ : W.Simplex ↦ W.weight σ.1 * ‖δ.toLinearMap (piUp W δ ρ u) σ‖ ^ 2) ∧
      (linkGraph W ρ).graphEnergy u = energyPlus W δ (piUp W δ ρ u) := by
  classical
  let E := {p : LinkVertex W ρ × LinkVertex W ρ //
    p.1 ≠ p.2 ∧ insert p.1.1 (insert p.2.1 ρ.1) ∈ activeSimplices K W.weight}
  let S := {σ : W.Simplex // ρ.1 ⊆ σ.1 ∧ σ.1.card = ρ.1.card + 2}
  let f : E → S := fun p ↦
    ⟨⟨insert p.1.1.1 (insert p.1.2.1 ρ.1), p.2.2⟩,
      Finset.subset_insert _ _ |>.trans' (Finset.subset_insert _ _), by
        dsimp only
        have h1 : p.1.1.1 ∉ insert p.1.2.1 ρ.1 := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h ↦ p.2.1 (LinkVertex.ext h), p.1.1.2.1⟩
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem p.1.2.2.1]⟩
  have hfiber_val : ∀ σ : S,
      (∑' p : {p : E // f p = σ},
        ENNReal.ofReal ((linkGraph W ρ).b p.1.1.1 p.1.1.2 * ‖u p.1.1.1 - u p.1.1.2‖ ^ 2)) =
      2 * ENNReal.ofReal (W.weight σ.1.1 * ‖δ.toLinearMap (piUp W δ ρ u) σ.1‖ ^ 2) := by
    intro ⟨σ, hsub, hcard⟩
    have hsd_card : (σ.1 \ ρ.1).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub]; omega
    obtain ⟨x₁, x₂, hx₁₂, hsd⟩ := Finset.card_eq_two.mp hsd_card
    have hx₁_mem : x₁ ∈ σ.1 \ ρ.1 := by rw [hsd]; exact Finset.mem_insert_self _ _
    have hx₂_mem : x₂ ∈ σ.1 \ ρ.1 := by
      rw [hsd]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hx₁ρ : insert x₁ ρ.1 ∈ activeSimplices K W.weight :=
      nonempty_subset_mem_activeSimplices σ.2
        (Finset.insert_subset (Finset.mem_sdiff.mp hx₁_mem).1 hsub)
        (Finset.insert_nonempty _ _)
    have hx₂ρ : insert x₂ ρ.1 ∈ activeSimplices K W.weight :=
      nonempty_subset_mem_activeSimplices σ.2
        (Finset.insert_subset (Finset.mem_sdiff.mp hx₂_mem).1 hsub)
        (Finset.insert_nonempty _ _)
    let v₁ : LinkVertex W ρ := ⟨x₁, (Finset.mem_sdiff.mp hx₁_mem).2, hx₁ρ⟩
    let v₂ : LinkVertex W ρ := ⟨x₂, (Finset.mem_sdiff.mp hx₂_mem).2, hx₂ρ⟩
    have hv₁₂ : v₁ ≠ v₂ := fun h ↦ hx₁₂ (congrArg LinkVertex.val h)
    have hins₁₂ : insert v₁.1 (insert v₂.1 ρ.1) = σ.1 := by
      ext y
      simp only [v₁, v₂, Finset.mem_insert]
      constructor
      · rintro (rfl | rfl | hy)
        · exact (Finset.mem_sdiff.mp hx₁_mem).1
        · exact (Finset.mem_sdiff.mp hx₂_mem).1
        · exact hsub hy
      · intro hy
        by_cases hyr : y ∈ ρ.1
        · exact Or.inr (Or.inr hyr)
        · have : y ∈ ({x₁, x₂} : Finset X) := hsd ▸ Finset.mem_sdiff.mpr ⟨hy, hyr⟩
          rcases Finset.mem_insert.mp this with rfl | hy'
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Finset.mem_singleton.mp hy'))
    have hins₂₁ : insert v₂.1 (insert v₁.1 ρ.1) = σ.1 := by
      rw [Finset.insert_comm]; exact hins₁₂
    let p₁ : E := ⟨(v₁, v₂), hv₁₂, hins₁₂.symm ▸ σ.2⟩
    let p₂ : E := ⟨(v₂, v₁), hv₁₂.symm, hins₂₁.symm ▸ σ.2⟩
    have hp₁f : f p₁ = ⟨σ, hsub, hcard⟩ := Subtype.ext (Subtype.ext hins₁₂)
    have hp₂f : f p₂ = ⟨σ, hsub, hcard⟩ := Subtype.ext (Subtype.ext hins₂₁)
    have hp₁₂ : (⟨p₁, hp₁f⟩ : {p : E // f p = ⟨σ, hsub, hcard⟩}) ≠ ⟨p₂, hp₂f⟩ := by
      intro heq
      have : v₁ = v₂ := congrArg (fun q : {p : E // f p = ⟨σ, hsub, hcard⟩} ↦ q.1.1.1) heq
      exact hv₁₂ this
    have huniv : ∀ q : {p : E // f p = ⟨σ, hsub, hcard⟩},
        q = ⟨p₁, hp₁f⟩ ∨ q = ⟨p₂, hp₂f⟩ := by
      rintro ⟨⟨⟨a, b⟩, hab, habσ⟩, hfq⟩
      have hset : insert a.1 (insert b.1 ρ.1) = σ.1 :=
        congrArg (fun s : S ↦ s.1.1) hfq
      have ha_sd : a.1 ∈ ({x₁, x₂} : Finset X) := by
        rw [← hsd, Finset.mem_sdiff, ← hset]
        exact ⟨Finset.mem_insert_self _ _, a.2.1⟩
      have hb_sd : b.1 ∈ ({x₁, x₂} : Finset X) := by
        rw [← hsd, Finset.mem_sdiff, ← hset]
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), b.2.1⟩
      rcases Finset.mem_insert.mp ha_sd with ha1 | ha2 <;>
        rcases Finset.mem_insert.mp hb_sd with hb1 | hb2
      · exfalso; exact hab (LinkVertex.ext (ha1.trans hb1.symm))
      · left; ext1; ext1; ext1
        · exact LinkVertex.ext ha1
        · exact LinkVertex.ext (Finset.mem_singleton.mp hb2)
      · right; ext1; ext1; ext1
        · exact LinkVertex.ext (Finset.mem_singleton.mp ha2)
        · exact LinkVertex.ext hb1
      · exfalso
        exact hab (LinkVertex.ext ((Finset.mem_singleton.mp ha2).trans
          (Finset.mem_singleton.mp hb2).symm))
    rw [tsum_eq_add_tsum_ite (⟨p₁, hp₁f⟩ : {p : E // f p = ⟨σ, hsub, hcard⟩})]
    have hrest0 : (∑' q : {p : E // f p = ⟨σ, hsub, hcard⟩},
        if q = ⟨p₁, hp₁f⟩ then 0 else
          ENNReal.ofReal ((linkGraph W ρ).b q.1.1.1 q.1.1.2 * ‖u q.1.1.1 - u q.1.1.2‖ ^ 2)) =
        ENNReal.ofReal ((linkGraph W ρ).b p₂.1.1 p₂.1.2 * ‖u p₂.1.1 - u p₂.1.2‖ ^ 2) := by
      rw [tsum_eq_single (⟨p₂, hp₂f⟩ : {p : E // f p = ⟨σ, hsub, hcard⟩})]
      · simp [hp₁₂.symm]
      · intro q hq
        rcases huniv q with rfl | rfl
        · simp
        · exact absurd rfl hq
    have hadd_eq :
        (ENNReal.ofReal ((linkGraph W ρ).b p₁.1.1 p₁.1.2 * ‖u p₁.1.1 - u p₁.1.2‖ ^ 2) +
          ∑' x : {p : E // f p = ⟨σ, hsub, hcard⟩},
            if x = ⟨p₁, hp₁f⟩ then 0
            else ENNReal.ofReal ((linkGraph W ρ).b x.1.1.1 x.1.1.2 * ‖u x.1.1.1 - u x.1.1.2‖ ^ 2)) =
        ENNReal.ofReal ((linkGraph W ρ).b p₁.1.1 p₁.1.2 * ‖u p₁.1.1 - u p₁.1.2‖ ^ 2) +
          ENNReal.ofReal ((linkGraph W ρ).b p₂.1.1 p₂.1.2 * ‖u p₂.1.1 - u p₂.1.2‖ ^ 2) := by
      convert congrArg
        (ENNReal.ofReal ((linkGraph W ρ).b p₁.1.1 p₁.1.2 * ‖u p₁.1.1 - u p₁.1.2‖ ^ 2) + ·)
        hrest0
    have hgoal_lhs :
        (ENNReal.ofReal ((linkGraph W ρ).b p₁.1.1 p₁.1.2 * ‖u p₁.1.1 - u p₁.1.2‖ ^ 2) +
          ∑' x : {p : E // f p = ⟨σ, hsub, hcard⟩},
            @ite ℝ≥0∞ (x = ⟨p₁, hp₁f⟩) (Classical.propDecidable _) 0
              (ENNReal.ofReal ((linkGraph W ρ).b x.1.1.1 x.1.1.2 * ‖u x.1.1.1 - u x.1.1.2‖ ^ 2))) =
        ENNReal.ofReal ((linkGraph W ρ).b p₁.1.1 p₁.1.2 * ‖u p₁.1.1 - u p₁.1.2‖ ^ 2) +
          ENNReal.ofReal ((linkGraph W ρ).b p₂.1.1 p₂.1.2 * ‖u p₂.1.1 - u p₂.1.2‖ ^ 2) := by
      convert hadd_eq using 4
      congr 1
    rw [hgoal_lhs]
    have hnorm_sq : ‖δ.toLinearMap (piUp W δ ρ u) σ‖ ^ 2 = ‖u v₁ - u v₂‖ ^ 2 := by
      rw [coboundary_piUp_of_two_vertices W δ ρ u σ v₁ v₂ hv₁₂ hsd hsub]
      have hf1 : IsFace ρ.1 (linkSimplex W ρ v₁).1 := isFace_linkSimplex W ρ v₁
      have hf2 : IsFace (linkSimplex W ρ v₁).1 σ.1 := by
        refine isFace_iff_exists_insert.mpr ⟨v₂.1, ?_, ?_⟩
        · intro hmem
          rcases Finset.mem_insert.mp hmem with heq | hmemρ
          · exact hv₁₂ (LinkVertex.ext heq.symm)
          · exact v₂.2.1 hmemρ
        · dsimp only [linkSimplex]; rw [Finset.insert_comm]; exact hins₁₂.symm
      have hs1 : ‖(δ.sign ρ (linkSimplex W ρ v₁) : ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_sign_of_isFace δ hf1]
      have hs2 : ‖(δ.sign (linkSimplex W ρ v₁) σ : ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_sign_of_isFace δ hf2]
      rw [norm_mul, norm_mul, hs1, hs2, one_mul, one_mul]
    have hb1 : (linkGraph W ρ).b p₁.1.1 p₁.1.2 = W.weight σ.1 := by
      simp [p₁, linkGraph, hv₁₂, hins₁₂]
    have hb2 : (linkGraph W ρ).b p₂.1.1 p₂.1.2 = W.weight σ.1 := by
      simp [p₂, linkGraph, hv₁₂.symm, hins₂₁]
    simp only [p₁, p₂, hb1, hb2, hnorm_sq, norm_sub_rev (u v₂) (u v₁)]
    rw [← two_mul]
  have henergy : (linkGraph W ρ).graphEnergy u = energyPlus W δ (piUp W δ ρ u) := by
    rw [WeightedGraph.graphEnergy_def, energyPlus_def]
    let E_set : Set (LinkVertex W ρ × LinkVertex W ρ) :=
      {p | p.1 ≠ p.2 ∧ insert p.1.1 (insert p.2.1 ρ.1) ∈ activeSimplices K W.weight}
    have hE_eq : (∑' p : LinkVertex W ρ × LinkVertex W ρ,
        ENNReal.ofReal ((linkGraph W ρ).b p.1 p.2 * ‖u p.1 - u p.2‖ ^ 2)) =
        ∑' p : E, ENNReal.ofReal ((linkGraph W ρ).b p.1.1 p.1.2 * ‖u p.1.1 - u p.1.2‖ ^ 2) := by
      have hE_ind : (fun p : LinkVertex W ρ × LinkVertex W ρ ↦
          ENNReal.ofReal ((linkGraph W ρ).b p.1 p.2 * ‖u p.1 - u p.2‖ ^ 2)) =
        E_set.indicator
          (fun p ↦ ENNReal.ofReal ((linkGraph W ρ).b p.1 p.2 * ‖u p.1 - u p.2‖ ^ 2)) := by
        ext p
        by_cases hp : p ∈ E_set
        · simp [Set.indicator_of_mem hp]
        · have hp' :
              ¬ (p.1 ≠ p.2 ∧ insert p.1.1 (insert p.2.1 ρ.1) ∈ activeSimplices K W.weight) := hp
          simp [Set.indicator_of_notMem hp, linkGraph, hp']
      rw [hE_ind, ← tsum_subtype (s := E_set)]
      rfl
    let S_set : Set W.Simplex := {σ : W.Simplex | ρ.1 ⊆ σ.1 ∧ σ.1.card = ρ.1.card + 2}
    have hS_eq : (∑' σ : W.Simplex,
        ENNReal.ofReal (W.weight σ.1 * ‖δ.toLinearMap (piUp W δ ρ u) σ‖ ^ 2)) =
        ∑' σ : S, ENNReal.ofReal (W.weight σ.1.1 * ‖δ.toLinearMap (piUp W δ ρ u) σ.1‖ ^ 2) := by
      have hS_ind : (fun σ : W.Simplex ↦
          ENNReal.ofReal (W.weight σ.1 * ‖δ.toLinearMap (piUp W δ ρ u) σ‖ ^ 2)) =
        S_set.indicator
          (fun σ ↦ ENNReal.ofReal (W.weight σ.1 * ‖δ.toLinearMap (piUp W δ ρ u) σ‖ ^ 2)) := by
        ext σ
        by_cases hσ : σ ∈ S_set
        · simp [Set.indicator_of_mem hσ]
        · simp [Set.indicator_of_notMem hσ,
            coboundary_piUp_eq_zero_of_not_diamond W δ ρ u σ hσ]
      rw [hS_ind, ← tsum_subtype (s := S_set)]
      rfl
    rw [hE_eq, hS_eq, ← (Equiv.sigmaFiberEquiv f).tsum_eq]
    simp_rw [Equiv.sigmaFiberEquiv_apply]
    rw [tsum_sigma (fun (y : S) (p : { x // f x = y }) ↦
      ENNReal.ofReal ((linkGraph W ρ).b p.1.1.1 p.1.1.2 * ‖u p.1.1.1 - u p.1.1.2‖ ^ 2))]
    simp_rw [hfiber_val, ENNReal.tsum_mul_left, ← mul_assoc]
    have h2 : ENNReal.ofReal (1 / 2) * 2 = 1 := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [h2, one_mul]
  refine ⟨?_, henergy⟩
  rw [← energyPlus_lt_top_iff, ← henergy, WeightedGraph.graphEnergy_def,
    ENNReal.mul_lt_top_iff]
  left
  refine ⟨ENNReal.ofReal_lt_top, ?_⟩
  rw [tsum_ofReal_lt_top_iff_summable
    (fun p ↦ mul_nonneg ((linkGraph W ρ).b_nonneg _ _) (sq_nonneg _))]
  exact hu

/-- **Lemma 3.1(d)**: if `u ∈ 𝒟_ρ` and `τ ≻ ρ`, then
`π^ρ ℒ_ρ u(τ) = ∂ δ π^ρ u(τ)`. -/
theorem localization_lemma_d {u : LinkVertex W ρ → ℂ}
    (_hu : u ∈ (linkGraph W ρ).finiteEnergySpace) {τ : W.Simplex} (hτ : IsFace ρ.1 τ.1) :
    piUp W δ ρ ((linkGraph W ρ).formalLaplacian u) τ =
      boundary W δ (δ.toLinearMap (piUp W δ ρ u)) τ := by
  classical
  let v : LinkVertex W ρ := cofaceToLinkVertex W ρ τ hτ
  have hτ_eq : linkSimplex W ρ v = τ := linkSimplex_cofaceToLinkVertex W ρ τ hτ
  have hwτ : (W.weight τ.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (W.weight_ne_zero τ)
  apply mul_left_cancel₀ hwτ
  rw [boundary_def, ← mul_assoc, mul_inv_cancel₀ hwτ, one_mul]
  have hp1 : piUp W δ ρ ((linkGraph W ρ).formalLaplacian u) τ =
      ((linkGraph W ρ).formalLaplacian u v) * (δ.sign ρ τ : ℂ) := by
    dsimp [piUp]
    exact dite_eq_left hτ
  rw [hp1, WeightedGraph.formalLaplacian_def]
  have hm_eq : (linkGraph W ρ).m v = W.weight τ.1 := by
    rw [linkGraph_m_apply, ← hτ_eq]; rfl
  rw [hm_eq]
  have hcancel : (W.weight τ.1 : ℂ) *
      (((W.weight τ.1 : ℂ))⁻¹ *
        (∑' v' : LinkVertex W ρ, ((linkGraph W ρ).b v v' : ℂ) * (u v - u v')) *
          (δ.sign ρ τ : ℂ)) =
      (δ.sign ρ τ : ℂ) *
        ∑' v' : LinkVertex W ρ, ((linkGraph W ρ).b v v' : ℂ) * (u v - u v') := by
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hwτ, one_mul, mul_comm]
  rw [hcancel, ← tsum_mul_left]
  let g : LinkVertex W ρ → W.Simplex := fun v' ↦
    if h : v ≠ v' ∧ insert v.1 (insert v'.1 ρ.1) ∈ activeSimplices K W.weight then
      ⟨insert v.1 (insert v'.1 ρ.1), h.2⟩
    else τ
  let E₀ : Set (LinkVertex W ρ) :=
    {v' | v ≠ v' ∧ insert v.1 (insert v'.1 ρ.1) ∈ activeSimplices K W.weight}
  have hg_mem : ∀ {v' : LinkVertex W ρ} (hv' : v' ∈ E₀),
      g v' = ⟨insert v.1 (insert v'.1 ρ.1), hv'.2⟩ := by
    intro v' hv'
    dsimp [g]
    exact dite_eq_left hv'
  have hinj : Set.InjOn g E₀ := by
    intro a ha b hb hab
    rw [hg_mem ha, hg_mem hb] at hab
    have hab' : insert v.1 (insert a.1 ρ.1) = insert v.1 (insert b.1 ρ.1) :=
      congrArg Subtype.val hab
    have ha_not : a.1 ∉ insert v.1 ρ.1 := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun heq ↦ ha.1 (LinkVertex.ext heq.symm), a.2.1⟩
    have hb_not : b.1 ∉ insert v.1 ρ.1 := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun heq ↦ hb.1 (LinkVertex.ext heq.symm), b.2.1⟩
    rw [Finset.insert_comm v.1 a.1 ρ.1, Finset.insert_comm v.1 b.1 ρ.1] at hab'
    have hsdiff := congrArg (· \ insert v.1 ρ.1) hab'
    rw [Finset.insert_sdiff_of_notMem _ ha_not, Finset.insert_sdiff_of_notMem _ hb_not,
      Finset.sdiff_self] at hsdiff
    exact LinkVertex.ext (Finset.singleton_injective (by simpa using hsdiff))
  have hterm_eq : ∀ v' : LinkVertex W ρ,
      (δ.sign ρ τ : ℂ) * (((linkGraph W ρ).b v v' : ℂ) * (u v - u v')) =
        if v' ∈ E₀ then
          (W.weight (g v').1 : ℂ) * (δ.sign τ (g v') : ℂ) *
            δ.toLinearMap (piUp W δ ρ u) (g v')
        else 0 := by
    intro v'
    by_cases h : v' ∈ E₀
    · simp only [h, ↓reduceIte]
      rw [hg_mem h]
      have hv'not : v'.1 ∉ insert v.1 ρ.1 := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun heq ↦ h.1 (LinkVertex.ext heq.symm), v'.2.1⟩
      have hsd : (insert v.1 (insert v'.1 ρ.1)) \ ρ.1 = {v.1, v'.1} := by
        rw [Finset.insert_comm]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | hxr, hnot⟩
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact absurd hxr hnot
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), v.2.1⟩
          · exact ⟨Or.inl rfl, v'.2.1⟩
      have hsub : ρ.1 ⊆ insert v.1 (insert v'.1 ρ.1) :=
        (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
      rw [coboundary_piUp_of_two_vertices W δ ρ u ⟨insert v.1 (insert v'.1 ρ.1), h.2⟩
        v v' h.1 hsd hsub]
      have hb : (linkGraph W ρ).b v v' = W.weight (insert v.1 (insert v'.1 ρ.1)) := by
        have h' : v ≠ v' ∧ insert v.1 (insert v'.1 ρ.1) ∈ activeSimplices K W.weight := h
        simp [linkGraph, h']
      have hfτ : IsFace τ.1 (insert v.1 (insert v'.1 ρ.1)) := by
        rw [← hτ_eq, linkSimplex, Finset.insert_comm]
        exact isFace_iff_exists_insert.mpr ⟨v'.1, hv'not, rfl⟩
      have hsq : (δ.sign τ ⟨insert v.1 (insert v'.1 ρ.1), h.2⟩ : ℂ) *
          (δ.sign τ ⟨insert v.1 (insert v'.1 ρ.1), h.2⟩ : ℂ) = 1 := by
        have h1 : δ.sign τ ⟨insert v.1 (insert v'.1 ρ.1), h.2⟩ *
            δ.sign τ ⟨insert v.1 (insert v'.1 ρ.1), h.2⟩ = 1 := by
          have hsq' := δ.sign_sq_of_isFace (σ := ⟨insert v.1 (insert v'.1 ρ.1), h.2⟩) hfτ
          linarith [sq (δ.sign τ ⟨insert v.1 (insert v'.1 ρ.1), h.2⟩)]
        exact_mod_cast h1
      have hlink_eq : linkSimplex W ρ v = τ := hτ_eq
      simp only [hb, hlink_eq]
      calc
        (δ.sign ρ τ : ℂ) *
            ((W.weight (insert v.1 (insert v'.1 ρ.1)) : ℂ) * (u v - u v'))
          = (W.weight (insert v.1 (insert v'.1 ρ.1)) : ℂ) *
              (((δ.sign τ ⟨insert v.1 (insert v'.1 ρ.1), h.2⟩ : ℂ) *
                (δ.sign τ ⟨insert v.1 (insert v'.1 ρ.1), h.2⟩ : ℂ)) *
                (δ.sign ρ τ : ℂ)) * (u v - u v') := by
            rw [hsq, one_mul]; ring
        _ = (W.weight (insert v.1 (insert v'.1 ρ.1)) : ℂ) *
              (δ.sign τ ⟨insert v.1 (insert v'.1 ρ.1), h.2⟩ : ℂ) *
              ((δ.sign ρ τ : ℂ) * (δ.sign τ ⟨insert v.1 (insert v'.1 ρ.1), h.2⟩ : ℂ) *
                (u v - u v')) := by
            ring
    · have h' : ¬ (v ≠ v' ∧ insert v.1 (insert v'.1 ρ.1) ∈ activeSimplices K W.weight) := h
      simp [h, h', linkGraph]
  simp_rw [hterm_eq]
  have hE₀_ind : (fun v' : LinkVertex W ρ ↦
      if v' ∈ E₀ then
        (W.weight (g v').1 : ℂ) * (δ.sign τ (g v') : ℂ) *
          δ.toLinearMap (piUp W δ ρ u) (g v')
      else 0) =
    E₀.indicator (fun v' ↦
      (W.weight (g v').1 : ℂ) * (δ.sign τ (g v') : ℂ) *
        δ.toLinearMap (piUp W δ ρ u) (g v')) := by
    ext v'
    by_cases hv' : v' ∈ E₀
    · rw [Set.indicator_of_mem hv', ite_eq_left hv']
    · rw [Set.indicator_of_notMem hv', ite_eq_right hv']
  rw [hE₀_ind, ← tsum_subtype (s := E₀)]
  have hrange_eq : (∑' v' : E₀,
      (W.weight (g v'.1).1 : ℂ) * (δ.sign τ (g v'.1) : ℂ) *
        δ.toLinearMap (piUp W δ ρ u) (g v'.1)) =
      ∑' σ : Set.range (fun v' : E₀ ↦ g v'.1),
        (W.weight σ.1.1 : ℂ) * (δ.sign τ σ.1 : ℂ) *
          δ.toLinearMap (piUp W δ ρ u) σ.1 := by
    rw [← (Equiv.ofInjective (fun v' : E₀ ↦ g v'.1)
      (fun a b hab ↦ Subtype.ext (hinj a.2 b.2 hab))).tsum_eq
      (fun σ : Set.range (fun v' : E₀ ↦ g v'.1) ↦
        (W.weight σ.1.1 : ℂ) * (δ.sign τ σ.1 : ℂ) *
          δ.toLinearMap (piUp W δ ρ u) σ.1)]
    rfl
  rw [hrange_eq, tsum_subtype (s := Set.range (fun v' : E₀ ↦ g v'.1))
    (fun σ : W.Simplex ↦
      (W.weight σ.1 : ℂ) * (δ.sign τ σ : ℂ) * δ.toLinearMap (piUp W δ ρ u) σ)]
  refine tsum_congr fun σ ↦ ?_
  by_cases hσ : σ ∈ Set.range (fun v' : E₀ ↦ g v'.1)
  · simp [Set.indicator_of_mem hσ]
  · simp only [Set.indicator_of_notMem hσ]
    by_cases hf : IsFace τ.1 σ.1
    · exfalso
      apply hσ
      obtain ⟨w, hw_not, hσ_eq⟩ := isFace_iff_exists_insert.mp hf
      rw [← hτ_eq, linkSimplex] at hw_not hσ_eq
      have hwρ : w ∉ ρ.1 := fun h ↦ hw_not (Finset.mem_insert_of_mem h)
      have hw_sim : insert w ρ.1 ∈ activeSimplices K W.weight :=
        nonempty_subset_mem_activeSimplices σ.2
          (Finset.insert_subset (hσ_eq ▸ Finset.mem_insert_self w _)
            ((Finset.subset_insert v.1 ρ.1).trans (hσ_eq ▸ Finset.subset_insert w _)))
          (Finset.insert_nonempty _ _)
      let v' : LinkVertex W ρ := ⟨w, hwρ, hw_sim⟩
      have hvv' : v ≠ v' := fun h ↦ hw_not (by
        have : w = v.1 := (congrArg LinkVertex.val h).symm
        simp [this])
      have hins : insert v.1 (insert v'.1 ρ.1) = σ.1 := by
        rw [Finset.insert_comm]; exact hσ_eq.symm
      have hv'E₀ : v' ∈ E₀ := ⟨hvv', hins.symm ▸ σ.2⟩
      refine ⟨⟨v', hv'E₀⟩, ?_⟩
      dsimp
      rw [hg_mem hv'E₀]
      exact Subtype.ext hins
    · simp [δ.sign_eq_zero_of_not_isFace hf]

/-- **Lemma 3.1(e)**: if `u ∈ 𝒟_ρ` and `ℒ_ρ u ∈ ℓ¹_ρ`, then
`∂ δ π^ρ u ∈ D(∂)`. -/
theorem localization_lemma_e {u : LinkVertex W ρ → ℂ}
    (hu : u ∈ (linkGraph W ρ).finiteEnergySpace)
    (hLu : Summable (fun v : LinkVertex W ρ ↦
      (linkGraph W ρ).m v * ‖(linkGraph W ρ).formalLaplacian u v‖)) :
    boundary W δ (δ.toLinearMap (piUp W δ ρ u)) ∈ boundaryDom W := by
  classical
  intro ρ'
  let ω := δ.toLinearMap (piUp W δ ρ u)
  have hω_l2 : Summable (fun σ : W.Simplex ↦ W.weight σ.1 * ‖ω σ‖ ^ 2) :=
    (localization_lemma_c W δ ρ hu).1
  have hpart1 : Summable (fun τ : W.Simplex ↦
      if IsFace ρ.1 τ.1 ∧ IsFace ρ'.1 τ.1 then W.weight τ.1 * ‖boundary W δ ω τ‖ else 0) := by
    have hinj := linkSimplex_injective W ρ
    let R : Set W.Simplex := Set.range (linkSimplex W ρ)
    have heq : (fun τ : W.Simplex ↦
        if IsFace ρ.1 τ.1 ∧ IsFace ρ'.1 τ.1 then W.weight τ.1 * ‖boundary W δ ω τ‖ else 0) =
      R.indicator (fun τ ↦
        if IsFace ρ'.1 τ.1 then W.weight τ.1 * ‖boundary W δ ω τ‖ else 0) := by
      ext τ
      by_cases hf : IsFace ρ.1 τ.1
      · have hmem : τ ∈ R :=
          ⟨cofaceToLinkVertex W ρ τ hf, linkSimplex_cofaceToLinkVertex W ρ τ hf⟩
        rw [Set.indicator_of_mem hmem]
        simp [hf]
      · have hnot : τ ∉ R := by
          rintro ⟨v, rfl⟩
          exact hf (isFace_linkSimplex W ρ v)
        rw [Set.indicator_of_notMem hnot]
        simp [hf]
    rw [heq, ← summable_subtype_iff_indicator (s := R)]
    have hcomp_eq : ((fun τ : W.Simplex ↦
          if IsFace ρ'.1 τ.1 then W.weight τ.1 * ‖boundary W δ ω τ‖ else 0) ∘
        Subtype.val : R → ℝ) ∘
        Equiv.ofInjective (linkSimplex W ρ) hinj =
      fun v : LinkVertex W ρ ↦
        if IsFace ρ'.1 (linkSimplex W ρ v).1 then
          W.weight (linkSimplex W ρ v).1 * ‖boundary W δ ω (linkSimplex W ρ v)‖
        else 0 := rfl
    rw [← (Equiv.ofInjective (linkSimplex W ρ) hinj).summable_iff, hcomp_eq]
    refine Summable.of_nonneg_of_le
      (fun _ ↦ by split_ifs <;>
        [exact mul_nonneg (W.weight_pos_simplex _).le (norm_nonneg _); exact le_rfl])
      (fun v ↦ ?_) hLu
    have hf := isFace_linkSimplex W ρ v
    split_ifs with hf'
    · rw [← localization_lemma_d W δ ρ hu hf, piUp_linkSimplex]
      have hsign : ‖(δ.sign ρ (linkSimplex W ρ v) : ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_sign_of_isFace δ hf]
      rw [norm_mul, hsign, mul_one, linkGraph_m_apply]
      exact le_rfl
    · exact mul_nonneg ((linkGraph W ρ).m_pos v).le (norm_nonneg _)
  let S : Set W.Simplex :=
    {σ : W.Simplex | ρ' ≠ ρ ∧ ρ'.1.card = ρ.1.card ∧ ρ.1 ∪ ρ'.1 ⊆ σ.1 ∧ σ.1.card = ρ.1.card + 2}
  have hS_weight : Summable (fun σ : S ↦ W.weight σ.1.1) := by
    by_cases hS_empty : IsEmpty S
    · exact summable_of_ne_finset_zero (s := ∅) fun x _ ↦ False.elim (hS_empty.false x)
    · obtain ⟨σ₀⟩ := not_isEmpty_iff.mp hS_empty
      by_cases hcard_ge : ρ.1.card + 2 ≤ (ρ.1 ∪ ρ'.1).card
      · have hsub_s : Subsingleton S := ⟨fun a b ↦ by
          have ha : a.1.1 = ρ.1 ∪ ρ'.1 :=
            (Finset.eq_of_subset_of_card_le a.2.2.2.1 (by have := a.2.2.2.2; omega)).symm
          have hb : b.1.1 = ρ.1 ∪ ρ'.1 :=
            (Finset.eq_of_subset_of_card_le b.2.2.2.1 (by have := b.2.2.2.2; omega)).symm
          exact Subtype.ext (Subtype.ext (ha.trans hb.symm))⟩
        let _inst : Fintype S := Fintype.ofFinite S
        exact (hasSum_fintype _).summable
      · by_cases hcard_eq : (ρ.1 ∪ ρ'.1).card = ρ.1.card + 1
        · let u₀ : W.Simplex := ⟨ρ.1 ∪ ρ'.1,
            nonempty_subset_mem_activeSimplices σ₀.1.2 σ₀.2.2.2.1
              (Finset.card_pos.mp (by omega))⟩
          have hcomp := (W.summable_cofaces u₀).comp_injective
            (fun (a b : S) (h : a.1 = b.1) ↦ Subtype.ext h)
          refine Summable.of_nonneg_of_le
            (fun _ ↦ (W.weight_pos_simplex _).le) (fun σ ↦ ?_) hcomp
          have hf_u : IsFace u₀.1 σ.1.1 :=
            ⟨σ.2.2.2.1, by simp [u₀, hcard_eq, σ.2.2.2.2]⟩
          simp [hf_u]
        · exfalso
          have hle : (ρ.1 ∪ ρ'.1).card ≤ ρ.1.card := by omega
          have hunion_eq : ρ.1 ∪ ρ'.1 = ρ.1 :=
            (Finset.eq_of_subset_of_card_le Finset.subset_union_left hle).symm
          have hρ'_sub : ρ'.1 ⊆ ρ.1 := hunion_eq ▸ Finset.subset_union_right
          have hρ'_eq : ρ'.1 = ρ.1 :=
            Finset.eq_of_subset_of_card_le hρ'_sub (by have := σ₀.2.2.1; omega)
          exact σ₀.2.1 (Subtype.ext hρ'_eq)
  have hS_norm : Summable (fun σ : S ↦ W.weight σ.1.1 * ‖ω σ.1‖) := by
    have hS_l2 : Summable (fun σ : S ↦ W.weight σ.1.1 * ‖ω σ.1‖ ^ 2) :=
      hω_l2.comp_injective (fun (a b : S) (h : a.1 = b.1) ↦ Subtype.ext h)
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (W.weight_pos_simplex _).le (norm_nonneg _))
      (fun σ ↦ ?_) ((hS_weight.mul_left (1 / 2)).add (hS_l2.mul_left (1 / 2)))
    have hw := (W.weight_pos_simplex σ.1).le
    have hq : 0 ≤ (‖ω σ.1‖ - 1) ^ 2 := sq_nonneg _
    nlinarith
  let g : W.Simplex → W.Simplex := fun τ ↦
    if hf : ρ.1 ∪ τ.1 ∈ activeSimplices K W.weight then ⟨ρ.1 ∪ τ.1, hf⟩ else τ
  have hbound_τ : ∀ τ : W.Simplex,
      (if ¬ IsFace ρ.1 τ.1 ∧ IsFace ρ'.1 τ.1 then W.weight τ.1 * ‖boundary W δ ω τ‖ else 0) ≤
        ∑ x ∈ ρ.1, if h : g τ ∈ S ∧ τ.1 = (g τ).1.erase x then
          W.weight (g τ).1 * ‖ω (g τ)‖ else 0 := by
    intro τ
    by_cases hτ : ¬ IsFace ρ.1 τ.1 ∧ IsFace ρ'.1 τ.1
    · simp only [hτ]
      have hwτ_pos := W.weight_pos_simplex τ
      have hwτ_ne : (W.weight τ.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwτ_pos.ne'
      have hmul_b : (W.weight τ.1 : ℂ) * boundary W δ ω τ =
          ∑' σ : W.Simplex, (W.weight σ.1 : ℂ) * (δ.sign τ σ : ℂ) * ω σ := by
        rw [boundary_def, ← mul_assoc, mul_inv_cancel₀ hwτ_ne, one_mul]
      have hnorm_b : W.weight τ.1 * ‖boundary W δ ω τ‖ =
          ‖∑' σ : W.Simplex, (W.weight σ.1 : ℂ) * (δ.sign τ σ : ℂ) * ω σ‖ := by
        rw [← hmul_b, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwτ_pos.le]
      rw [hnorm_b]
      by_cases hex : ∃ σ : W.Simplex, IsFace τ.1 σ.1 ∧ ρ.1 ⊆ σ.1 ∧ σ.1.card = ρ.1.card + 2
      · obtain ⟨σ₀, hf_τσ₀, hρσ₀, hcardσ₀⟩ := hex
        obtain ⟨x₀, hx₀_not, hσ₀_eq⟩ := isFace_iff_exists_insert.mp hf_τσ₀
        have hx₀_mem : x₀ ∈ ρ.1 := by
          by_contra hx₀ρ
          apply hτ.1
          refine ⟨fun y hy ↦ ?_, by have := hf_τσ₀.2; omega⟩
          have hyσ := hρσ₀ hy
          rw [hσ₀_eq, Finset.mem_insert] at hyσ
          exact hyσ.resolve_left fun h ↦ hx₀ρ (h ▸ hy)
        have hσ₀_union : σ₀.1 = ρ.1 ∪ τ.1 := by
          ext y
          simp only [hσ₀_eq, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro (rfl | hy)
            · exact Or.inl hx₀_mem
            · exact Or.inr hy
          · rintro (hy | hy)
            · have hyσ := hρσ₀ hy
              rwa [hσ₀_eq, Finset.mem_insert] at hyσ
            · exact Or.inr hy
        have hgτ_eq : g τ = σ₀ := by
          simp [g, hσ₀_union.symm]
        have htsum_single : (∑' σ : W.Simplex, (W.weight σ.1 : ℂ) * (δ.sign τ σ : ℂ) * ω σ) =
            (W.weight σ₀.1 : ℂ) * (δ.sign τ σ₀ : ℂ) * ω σ₀ := by
          rw [tsum_eq_single σ₀]
          intro σ hσσ₀
          by_cases hf_τσ : IsFace τ.1 σ.1
          · by_cases hdiam : ρ.1 ⊆ σ.1 ∧ σ.1.card = ρ.1.card + 2
            · exfalso
              apply hσσ₀
              obtain ⟨x, hx_not, hσ_eq⟩ := isFace_iff_exists_insert.mp hf_τσ
              have hx_mem : x ∈ ρ.1 := by
                by_contra hxρ
                apply hτ.1
                refine ⟨fun y hy ↦ ?_, by have := hf_τσ.2; omega⟩
                have hyσ := hdiam.1 hy
                rw [hσ_eq, Finset.mem_insert] at hyσ
                exact hyσ.resolve_left fun h ↦ hxρ (h ▸ hy)
              have hσ_union : σ.1 = ρ.1 ∪ τ.1 := by
                ext y
                simp only [hσ_eq, Finset.mem_insert, Finset.mem_union]
                constructor
                · rintro (rfl | hy)
                  · exact Or.inl hx_mem
                  · exact Or.inr hy
                · rintro (hy | hy)
                  · have hyσ := hdiam.1 hy; rwa [hσ_eq, Finset.mem_insert] at hyσ
                  · exact Or.inr hy
              exact Subtype.ext (hσ_union.trans hσ₀_union.symm)
            · simp [ω, coboundary_piUp_eq_zero_of_not_diamond W δ ρ u σ hdiam]
          · simp [δ.sign_eq_zero_of_not_isFace hf_τσ]
        rw [htsum_single, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (W.weight_pos_simplex σ₀).le]
        have hsign : ‖(δ.sign τ σ₀ : ℂ)‖ = 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_sign_of_isFace δ hf_τσ₀]
        rw [hsign, mul_one]
        have hgτ_mem_S : g τ ∈ S := by
          rw [hgτ_eq]
          refine ⟨?_, ?_, ?_, hcardσ₀⟩
          · intro hρ'ρ
            apply hτ.1
            simpa [hρ'ρ] using hτ.2
          · have := hτ.2.2; have := hf_τσ₀.2; omega
          · exact Finset.union_subset hρσ₀ (hτ.2.1.trans hf_τσ₀.1)
        have herase : τ.1 = (g τ).1.erase x₀ := by
          rw [hgτ_eq, hσ₀_eq, Finset.erase_insert hx₀_not]
        have hterm_eq : W.weight σ₀.1 * ‖ω σ₀‖ =
            if h : g τ ∈ S ∧ τ.1 = (g τ).1.erase x₀ then
              W.weight (g τ).1 * ‖ω (g τ)‖ else 0 := by
          have hcond : g τ ∈ S ∧ τ.1 = (g τ).1.erase x₀ := ⟨hgτ_mem_S, herase⟩
          rw [dite_eq_left hcond, hgτ_eq]
        rw [hterm_eq]
        exact Finset.single_le_sum (f := fun x : X ↦
            if h : g τ ∈ S ∧ τ.1 = (g τ).1.erase x then
              W.weight (g τ).1 * ‖ω (g τ)‖ else 0)
          (fun x _ ↦ by
            split_ifs
            · exact mul_nonneg (W.weight_pos_simplex _).le (norm_nonneg _)
            · exact le_rfl) hx₀_mem
      · have htsum0 : (∑' σ : W.Simplex, (W.weight σ.1 : ℂ) * (δ.sign τ σ : ℂ) * ω σ) = 0 := by
          have hzero : ∀ σ : W.Simplex, (W.weight σ.1 : ℂ) * (δ.sign τ σ : ℂ) * ω σ = 0 := by
            intro σ
            by_cases hf_τσ : IsFace τ.1 σ.1
            · have hnot_d : ¬ (ρ.1 ⊆ σ.1 ∧ σ.1.card = ρ.1.card + 2) := fun hd ↦
                hex ⟨σ, hf_τσ, hd.1, hd.2⟩
              simp [ω, coboundary_piUp_eq_zero_of_not_diamond W δ ρ u σ hnot_d]
            · simp [δ.sign_eq_zero_of_not_isFace hf_τσ]
          simp [hzero]
        rw [htsum0, norm_zero]
        exact Finset.sum_nonneg fun x _ ↦ by
          split_ifs <;> [exact mul_nonneg (W.weight_pos_simplex _).le (norm_nonneg _); exact le_rfl]
    · simp only [hτ, ↓reduceIte]
      exact Finset.sum_nonneg fun x _ ↦ by
        split_ifs <;> [exact mul_nonneg (W.weight_pos_simplex _).le (norm_nonneg _); exact le_rfl]
  have hpart2 : Summable (fun τ : W.Simplex ↦
      if ¬ IsFace ρ.1 τ.1 ∧ IsFace ρ'.1 τ.1 then W.weight τ.1 * ‖boundary W δ ω τ‖ else 0) := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ by split_ifs <;>
        [exact mul_nonneg (W.weight_pos_simplex _).le (norm_nonneg _); exact le_rfl])
      hbound_τ ?_
    have hx_sum : ∀ x ∈ ρ.1, Summable (fun τ : W.Simplex ↦
        if h : g τ ∈ S ∧ τ.1 = (g τ).1.erase x then W.weight (g τ).1 * ‖ω (g τ)‖ else 0) := by
      intro x _
      let T_x : Set W.Simplex := {τ : W.Simplex | g τ ∈ S ∧ τ.1 = (g τ).1.erase x}
      have hind : (fun τ : W.Simplex ↦
          if h : g τ ∈ S ∧ τ.1 = (g τ).1.erase x then W.weight (g τ).1 * ‖ω (g τ)‖ else 0) =
        T_x.indicator (fun τ ↦ W.weight (g τ).1 * ‖ω (g τ)‖) := by
        ext τ
        by_cases h : g τ ∈ S ∧ τ.1 = (g τ).1.erase x
        · have hmem : τ ∈ T_x := h
          simp [h, Set.indicator_of_mem hmem]
        · have hnot : τ ∉ T_x := h
          simp [h, Set.indicator_of_notMem hnot]
      rw [hind, ← summable_subtype_iff_indicator (s := T_x)]
      let φ_x : T_x → S := fun τ ↦ ⟨g τ.1, τ.2.1⟩
      have hφ_inj : Function.Injective φ_x := by
        intro a b hab
        have hgab : g a.1 = g b.1 := congrArg Subtype.val hab
        have hset : a.1.1 = b.1.1 := by
          rw [a.2.2, b.2.2, hgab]
        exact Subtype.ext (Subtype.ext hset)
      have hcomp := hS_norm.comp_injective hφ_inj
      refine hcomp.congr fun τ ↦ ?_
      simp [φ_x]
    have hρ_sum : ∀ r : Finset X, (∀ x ∈ r, Summable (fun τ : W.Simplex ↦
        if h : g τ ∈ S ∧ τ.1 = (g τ).1.erase x then W.weight (g τ).1 * ‖ω (g τ)‖ else 0)) →
        Summable (fun τ : W.Simplex ↦
          ∑ x ∈ r, if h : g τ ∈ S ∧ τ.1 = (g τ).1.erase x then
            W.weight (g τ).1 * ‖ω (g τ)‖ else 0) := by
      intro r
      induction r using Finset.induction with
      | empty => intro _; simp only [Finset.sum_empty, summable_zero]
      | @insert x r hx ih =>
        intro hr
        simp_rw [Finset.sum_insert hx]
        exact (hr x (Finset.mem_insert_self x r)).add
          (ih fun y hy ↦ hr y (Finset.mem_insert_of_mem hy))
    exact hρ_sum ρ.1 hx_sum
  refine (hpart1.add hpart2).congr fun τ ↦ ?_
  dsimp only [ω]
  by_cases h1 : IsFace ρ.1 τ.1 <;> by_cases h2 : IsFace ρ'.1 τ.1 <;> simp [h1, h2]

end LocalizationMaps

end Papers.arxiv_2605_21069
