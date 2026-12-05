module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2603_11092.NegativeRefraction.FresnelBounds
public import Papers.arxiv_2603_11092.NegativeRefraction.HyperboloidRefractor

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Trace Mapping Topology, σ-Algebra, and Fresnel Convergence for `κ < -1`

Formalizes the Borel measurability of the trace mapping `hyperboloidTraceMap`, convergence of
semi-hyperboloids and unit normals, stability of hyperboloid refractors under uniform convergence,
semicontinuity of trace preimages, sharp Fresnel bounds, continuity on nonsingular sets,
almost-everywhere strong measurability, and pointwise/indicator `limsup`/`liminf` convergence of
Fresnel transmission coefficients in the negative-refraction regime `κ < -1`.

## Main declarations

* **Trace topology & σ-algebra**:
  `Papers.arxiv_2603_11092.isClosed_hyperboloidTraceMap_singleton`,
  `Papers.arxiv_2603_11092.compl_hyperboloidTraceMap_subset`,
  `Papers.arxiv_2603_11092.isCompact_hyperboloidTraceMap_of_isCompact`,
  `Papers.arxiv_2603_11092.isClosed_hyperboloidTraceMap_of_isCompact`,
  `Papers.arxiv_2603_11092.hyperboloidTraceSigmaAlgebra`,
  `Papers.arxiv_2603_11092.borel_le_hyperboloidTraceSigmaAlgebra`,
  `Papers.arxiv_2603_11092.hyperboloidTraceSubtypeSigmaAlgebra`,
  `Papers.arxiv_2603_11092.hyperboloidTraceSubtypeSigmaAlgebra_measurableSet_iff`,
  `Papers.arxiv_2603_11092.borel_le_hyperboloidTraceSubtypeSigmaAlgebra`,
  `Papers.arxiv_2603_11092.measurableSet_hyperboloidTraceMap_of_borel`.
* **Hyperboloid & trace convergence**:
  `Papers.arxiv_2603_11092.tendsto_hyperboloid_and_normal`,
  `Papers.arxiv_2603_11092.tendsto_hyperboloidUnitNormal`,
  `Papers.arxiv_2603_11092.isHyperboloidRefractor_of_tendstoUniformlyOn`,
  `Papers.arxiv_2603_11092.limsup_hyperboloidTraceMap_subset`,
  `Papers.arxiv_2603_11092.hyperboloidTraceMap_subset_liminf_union_singular`,
  `Papers.arxiv_2603_11092.hyperboloidTraceMap_subset_liminf_union_singular_of_isOpen`.
* **Fresnel bounds, continuity & convergence**:
  `Papers.arxiv_2603_11092.hyperboloidFresnelTransmit_mem_Icc`,
  `Papers.arxiv_2603_11092.hyperboloidFresnelTransmit_nonneg`,
  `Papers.arxiv_2603_11092.hyperboloidFresnel_bounds`,
  `Papers.arxiv_2603_11092.continuousOn_hyperboloidDirAt`,
  `Papers.arxiv_2603_11092.continuousOn_hyperboloidFresnelReflect`,
  `Papers.arxiv_2603_11092.continuousOn_hyperboloidFresnelTransmit`,
  `Papers.arxiv_2603_11092.aestronglyMeasurable_hyperboloidFresnelReflect`,
  `Papers.arxiv_2603_11092.aestronglyMeasurable_hyperboloidFresnelTransmit`,
  `Papers.arxiv_2603_11092.tendsto_hyperboloidFresnelTransmit_of_tendsto`,
  `Papers.arxiv_2603_11092.exists_subseq_tendsto_hyperboloidFresnelTransmit`,
  `Papers.arxiv_2603_11092.limsup_indicator_mul_hyperboloidFresnelTransmit`,
  `Papers.arxiv_2603_11092.liminf_indicator_mul_hyperboloidFresnelTransmit`,
  `Papers.arxiv_2603_11092.limsup_indicator_ofReal_hyperboloidFresnelTransmit`,
  `Papers.arxiv_2603_11092.liminf_indicator_ofReal_hyperboloidFresnelTransmit`.

## Source correspondence

Formalizes `manuscript.tex` (`arXiv:2603.11092v1`), Sections
3.1–3.3: `\label{lem3.3}`–`\label{lem3.7}`, and equations `\label{3.4}`–`\label{3.9}`.

## Source notes

In `\label{prop3.1}`, the informal statement writes `C_ε < t_Γ(x) < 1`; as documented in
`FresnelBounds.lean`, this strict inequality admits boundary counterexamples (`σ = 1`, `x · m = 1`
gives `t_Γ = 1`, and small `ε` allows `t_Γ < 1 / 2 < C_ε`). The repaired sharp bounds proved in
`hyperboloidFresnel_bounds` are `0 ≤ C_ε < 1`, `r_Γ(x) ≤ C_ε`, and `0 < 1 - C_ε ≤ t_Γ(x) ≤ 1`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

noncomputable section

namespace Papers.arxiv_2603_11092

/-! ### Trace Mapping Topology, σ-Algebra, and Convergence -/

private lemma isSupportingHyperboloid_of_tendsto {n : ℕ} {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)} (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {xSeq mSeq : ℕ → UnitSphere n} {x₀ m₀ : UnitSphere n}
    (hxSeq : ∀ j, xSeq j ∈ S) (hx₀ : x₀ ∈ S) (hmSeq : ∀ j, mSeq j ∈ Sstar) (hm₀ : m₀ ∈ Sstar)
    (hx_lim : Tendsto xSeq atTop (𝓝 x₀)) (hm_lim : Tendsto mSeq atTop (𝓝 m₀))
    {ρSeq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ} (hρ_pos : 0 < ρ x₀)
    (hρ_at : Tendsto (fun j ↦ ρSeq j (xSeq j)) atTop (𝓝 (ρ x₀)))
    (hρ_pt : ∀ y ∈ S, Tendsto (fun j ↦ ρSeq j y) atTop (𝓝 (ρ y)))
    (hsupp : ∀ j, ∃ b, IsSupportingHyperboloid κ S (ρSeq j) (xSeq j) (mSeq j) b) :
    ∃ b₀, IsSupportingHyperboloid κ S ρ x₀ m₀ b₀ := by
  choose b hb using hsupp
  let b₀ := ρ x₀ * (1 - κ * ⟪(m₀ : EuclideanSpace ℝ (Fin n)), (x₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ)
  have hden₀ := one_sub_mul_inner_pos_of_inv_add_le hκ hε (by
    have h := hsep x₀ hx₀ m₀ hm₀; rwa [real_inner_comm] at h)
  have hb_eq : ∀ j, b j = ρSeq j (xSeq j) * (1 - κ * ⟪(mSeq j : EuclideanSpace ℝ (Fin n)),
      (xSeq j : EuclideanSpace ℝ (Fin n))⟫_ℝ) := fun j ↦ by
    have h := hsep (xSeq j) (hxSeq j) (mSeq j) (hmSeq j); rw [real_inner_comm] at h
    rw [(hb j).2.1, hyperboloidRadius_def,
      div_mul_cancel₀ _ (one_sub_mul_inner_pos_of_inv_add_le hκ hε h).ne']
  have hm_coe := continuous_subtype_val.continuousAt.tendsto.comp hm_lim
  have hx_coe := continuous_subtype_val.continuousAt.tendsto.comp hx_lim
  have hb_lim : Tendsto b atTop (𝓝 b₀) := (hρ_at.mul (tendsto_const_nhds.sub
    (tendsto_const_nhds.mul (hm_coe.inner hx_coe)))).congr fun j ↦ (hb_eq j).symm
  refine ⟨b₀, mul_pos hρ_pos hden₀, ?_, fun y hy ↦ ?_⟩
  · rw [hyperboloidRadius_def, mul_div_cancel_right₀ _ hden₀.ne']
  · have hdeny := one_sub_mul_inner_pos_of_inv_add_le hκ hε (by
      have h := hsep y hy m₀ hm₀; rwa [real_inner_comm] at h)
    have hden_lim := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := κ)).mul
      (hm_coe.inner (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (y : EuclideanSpace ℝ (Fin n)))
        atTop (𝓝 _))))
    exact le_of_tendsto_of_tendsto' (hb_lim.div hden_lim hdeny.ne') (hρ_pt y hy)
      fun j ↦ (hb j).2.2 y hy

/-- For any `m ∈ Sstar`, the trace preimage `hyperboloidTraceMap κ S Sstar ρ {m}` is closed in
`UnitSphere n`. -/
theorem isClosed_hyperboloidTraceMap_singleton {n : ℕ} {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    {m : UnitSphere n} (hm : m ∈ Sstar) : IsClosed (hyperboloidTraceMap κ S Sstar ρ {m}) := by
  refine isSeqClosed_iff_isClosed.mp fun xSeq x₀ hxSeq hx_lim ↦ ?_
  have hxS : ∀ j, xSeq j ∈ S := fun j ↦ (hxSeq j).1
  have hx₀S := hS.mem_of_tendsto hx_lim (Eventually.of_forall hxS)
  have hρ_at : Tendsto (fun j ↦ ρ (xSeq j)) atTop (𝓝 (ρ x₀)) :=
    (hρ.1 x₀ hx₀S).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hx_lim (Eventually.of_forall hxS))
  have hsupp : ∀ j, ∃ b, IsSupportingHyperboloid κ S ρ (xSeq j) m b := fun j ↦ by
    obtain ⟨_, m', hm'sing, _, b, hb⟩ := hxSeq j; rw [mem_singleton_iff] at hm'sing
    exact hm'sing ▸ ⟨b, hb⟩
  obtain ⟨b₀, hb₀⟩ := isSupportingHyperboloid_of_tendsto hκ hε hsep hxS hx₀S (fun _ ↦ hm) hm
    hx_lim tendsto_const_nhds (hρ.pos hκ hε hsep hx₀S) hρ_at (fun _ _ ↦ tendsto_const_nhds) hsupp
  exact ⟨hx₀S, m, rfl, hm, b₀, hb₀⟩

/-- Complement inclusion for the trace mapping: points of `S` outside `T_Γ(F)` lie in
`T_Γ(Sstar \ F)`. -/
theorem compl_hyperboloidTraceMap_subset {n : ℕ} {κ : ℝ} {S Sstar : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) (F : Set (UnitSphere n)) :
    S \ hyperboloidTraceMap κ S Sstar ρ F ⊆ hyperboloidTraceMap κ S Sstar ρ (Sstar \ F) := by
  intro x ⟨hxS, hxnot⟩; obtain ⟨m, hmS, b, hb⟩ := hρ.2 x hxS
  exact ⟨hxS, m, ⟨hmS, fun hmF ↦ hxnot ⟨hxS, m, hmF, hmS, b, hb⟩⟩, hmS, b, hb⟩

/-- Compactness of `hyperboloidTraceMap κ S Sstar ρ K` for any compact subset `K ⊆ Sstar`. -/
theorem isCompact_hyperboloidTraceMap_of_isCompact {n : ℕ} {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    {K : Set (UnitSphere n)} (hK_sub : K ⊆ Sstar) (hK : IsCompact K) :
    IsCompact (hyperboloidTraceMap κ S Sstar ρ K) := by
  refine IsCompact.of_isClosed_subset hS ?_ (hyperboloidTraceMap_subset κ S Sstar ρ K)
  refine isSeqClosed_iff_isClosed.mp fun xSeq x₀ hxSeq hx_lim ↦ ?_
  have hxS : ∀ j, xSeq j ∈ S := fun j ↦ (hxSeq j).1
  have hx₀S := hS.isClosed.mem_of_tendsto hx_lim (Eventually.of_forall hxS)
  choose m hmK hmMap using fun j ↦ (hxSeq j).2
  obtain ⟨m₀, hm₀K, φ, hφ_mono, hm_lim⟩ := hK.tendsto_subseq hmK
  have hx_sub_lim := hx_lim.comp hφ_mono.tendsto_atTop
  have hρ_at : Tendsto (fun j ↦ ρ (xSeq (φ j))) atTop (𝓝 (ρ x₀)) :=
    (hρ.1 x₀ hx₀S).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hx_sub_lim (Eventually.of_forall fun j ↦ hxS (φ j)))
  obtain ⟨b₀, hb₀⟩ := isSupportingHyperboloid_of_tendsto hκ hε hsep (fun j ↦ hxS (φ j)) hx₀S
    (fun j ↦ hK_sub (hmK (φ j))) (hK_sub hm₀K) hx_sub_lim hm_lim (hρ.pos hκ hε hsep hx₀S) hρ_at
    (fun _ _ ↦ tendsto_const_nhds) (fun j ↦ (hmMap (φ j)).2)
  exact ⟨hx₀S, m₀, hm₀K, hK_sub hm₀K, b₀, hb₀⟩

/-- Closedness of `hyperboloidTraceMap κ S Sstar ρ K` for any compact subset `K ⊆ Sstar`. -/
theorem isClosed_hyperboloidTraceMap_of_isCompact {n : ℕ} {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    {K : Set (UnitSphere n)} (hK_sub : K ⊆ Sstar) (hK : IsCompact K) :
    IsClosed (hyperboloidTraceMap κ S Sstar ρ K) :=
  (isCompact_hyperboloidTraceMap_of_isCompact hκ hε hS hsep hρ hK_sub hK).isClosed

/-- The σ-algebra on `UnitSphere n` consisting of subsets whose trace preimage under `ρ` is
`sphereMeasure n`-null-measurable. -/
@[instance_reducible]
def hyperboloidTraceSigmaAlgebra {n : ℕ} {κ ε : ℝ} (hκ : κ < -1) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S)
    (hS_null : sphereMeasure n (S \ interior S) = 0) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) :
    MeasurableSpace (UnitSphere n) where
  MeasurableSet' F := NullMeasurableSet (hyperboloidTraceMap κ S Sstar ρ F) (sphereMeasure n)
  measurableSet_empty := by rw [hyperboloidTraceMap_empty]; exact nullMeasurableSet_empty
  measurableSet_compl F hF := by
    have hcompl : hyperboloidTraceMap κ S Sstar ρ Fᶜ =
        hyperboloidTraceMap κ S Sstar ρ (Sstar \ F) := by
      rw [← hyperboloidTraceMap_inter_sstar, Set.compl_eq_univ_sdiff,
        show (Set.univ \ F) ∩ Sstar = Sstar \ F by ext x; simp [and_comm]]
    let T := hyperboloidTraceMap κ S Sstar ρ F
    let T' := hyperboloidTraceMap κ S Sstar ρ (Sstar \ F)
    have hsplit : T' = (S \ T) ∪ (T ∩ T') := by
      classical
      exact Subset.antisymm
        (fun x hx ↦ if hxT : x ∈ T then Or.inr ⟨hxT, hx⟩ else Or.inl ⟨hx.1, hxT⟩)
        (fun x hx ↦ hx.elim (fun h ↦ compl_hyperboloidTraceMap_subset hρ F h) fun h ↦ h.2)
    have hinter : sphereMeasure n (T ∩ T') = 0 := measure_mono_null
      (hyperboloidTraceMap_inter_subset_singular κ S Sstar ρ disjoint_sdiff_self_right)
      (sphereMeasure_hyperboloidSingularSet_eq_zero hκ hε hS hS_null hsep hρ)
    rw [hcompl]; change NullMeasurableSet T' (sphereMeasure n); rw [hsplit]
    exact (hS.isClosed.measurableSet.nullMeasurableSet.diff hF).union
      (NullMeasurableSet.of_null hinter)
  measurableSet_iUnion f hf := by rw [hyperboloidTraceMap_iUnion]; exact NullMeasurableSet.iUnion hf

/-- Every Borel subset of `UnitSphere n` is measurable for `hyperboloidTraceSigmaAlgebra`. -/
theorem borel_le_hyperboloidTraceSigmaAlgebra {n : ℕ} {κ ε : ℝ} (hκ : κ < -1) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hSstar : IsClosed Sstar)
    (hS_null : sphereMeasure n (S \ interior S) = 0) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) :
    (inferInstance : MeasurableSpace (UnitSphere n)) ≤
      hyperboloidTraceSigmaAlgebra hκ hε hS hS_null hsep hρ := by
  have : BorelSpace (EuclideanSpace ℝ (Fin n)) := inferInstance
  have : BorelSpace (UnitSphere n) := Subtype.borelSpace _
  rw [BorelSpace.measurable_eq (α := UnitSphere n), borel_eq_generateFrom_isClosed]
  refine MeasurableSpace.generateFrom_le fun K hK ↦ ?_
  have hK_trace := isClosed_hyperboloidTraceMap_of_isCompact (by linarith) hε hS hsep hρ
    inter_subset_right (hK.inter hSstar).isCompact
  change NullMeasurableSet (hyperboloidTraceMap κ S Sstar ρ K) (sphereMeasure n)
  rw [← hyperboloidTraceMap_inter_sstar]; exact hK_trace.measurableSet.nullMeasurableSet

/-- The σ-algebra on `Sstar` consisting of subsets `F ⊆ Sstar` whose trace preimage
`hyperboloidTraceMap κ S Sstar ρ (Subtype.val '' F)` is `sphereMeasure n`-null-measurable. -/
@[instance_reducible]
def hyperboloidTraceSubtypeSigmaAlgebra {n : ℕ} {κ ε : ℝ} (hκ : κ < -1) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S)
    (hS_null : sphereMeasure n (S \ interior S) = 0) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) :
    MeasurableSpace Sstar where
  MeasurableSet' F :=
    NullMeasurableSet (hyperboloidTraceMap κ S Sstar ρ (Subtype.val '' F)) (sphereMeasure n)
  measurableSet_empty := by simp
  measurableSet_compl F hF := by
    have him : Subtype.val '' Fᶜ = (Subtype.val '' F)ᶜ ∩ Sstar := by
      ext m
      exact ⟨by rintro ⟨⟨m, hmS⟩, hmF, rfl⟩; exact ⟨fun ⟨⟨_, _⟩, h1, h2⟩ ↦
          hmF (by cases Subtype.ext h2; exact h1), hmS⟩,
        by rintro ⟨hmF, hmS⟩; exact ⟨⟨m, hmS⟩, fun hm' ↦ hmF ⟨⟨m, hmS⟩, hm', rfl⟩, rfl⟩⟩
    rw [him, hyperboloidTraceMap_inter_sstar]
    exact (hyperboloidTraceSigmaAlgebra hκ hε hS hS_null hsep hρ).measurableSet_compl _ hF
  measurableSet_iUnion f hf := by
    rw [Set.image_iUnion, hyperboloidTraceMap_iUnion]
    exact NullMeasurableSet.iUnion hf

/-- Characterization of measurable sets in `hyperboloidTraceSubtypeSigmaAlgebra`. -/
theorem hyperboloidTraceSubtypeSigmaAlgebra_measurableSet_iff {n : ℕ} {κ ε : ℝ} (hκ : κ < -1)
    (hε : 0 < ε) {S Sstar : Set (UnitSphere n)} (hS : IsCompact S)
    (hS_null : sphereMeasure n (S \ interior S) = 0) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) (F : Set Sstar) :
    @MeasurableSet Sstar (hyperboloidTraceSubtypeSigmaAlgebra hκ hε hS hS_null hsep hρ) F ↔
      NullMeasurableSet (hyperboloidTraceMap κ S Sstar ρ (Subtype.val '' F)) (sphereMeasure n) :=
  Iff.rfl

/-- Every Borel subset of `Sstar` is measurable for `hyperboloidTraceSubtypeSigmaAlgebra`. -/
theorem borel_le_hyperboloidTraceSubtypeSigmaAlgebra {n : ℕ} {κ ε : ℝ} (hκ : κ < -1)
    (hε : 0 < ε) {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hSstar : IsClosed Sstar)
    (hS_null : sphereMeasure n (S \ interior S) = 0) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) :
    borel Sstar ≤ hyperboloidTraceSubtypeSigmaAlgebra hκ hε hS hS_null hsep hρ := by
  rw [borel_eq_generateFrom_isClosed]
  refine MeasurableSpace.generateFrom_le fun K hK ↦ ?_
  rw [hyperboloidTraceSubtypeSigmaAlgebra_measurableSet_iff]
  have him := hSstar.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hK
  exact (isClosed_hyperboloidTraceMap_of_isCompact (by linarith) hε hS hsep hρ
    (Subtype.coe_image_subset Sstar K) him.isCompact).measurableSet.nullMeasurableSet

/-- For every Borel measurable set `F`, the trace image `hyperboloidTraceMap κ S Sstar ρ F` is
`sphereMeasure n`-null-measurable. -/
theorem measurableSet_hyperboloidTraceMap_of_borel {n : ℕ} {κ ε : ℝ} (hκ : κ < -1) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hSstar : IsClosed Sstar)
    (hS_null : sphereMeasure n (S \ interior S) = 0) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    {F : Set (UnitSphere n)} (hF : MeasurableSet F) :
    NullMeasurableSet (hyperboloidTraceMap κ S Sstar ρ F) (sphereMeasure n) :=
  borel_le_hyperboloidTraceSigmaAlgebra hκ hε hS hSstar hS_null hsep hρ F hF

/-- Convergence of semi-hyperboloids `semiHyperboloid κ (m k) (b k)` and their unnormalized
outward normals under convergence of directions, positive focal parameters, and points. -/
theorem tendsto_hyperboloid_and_normal {n : ℕ} {κ : ℝ} {m : ℕ → UnitSphere n}
    {m₀ : UnitSphere n} {b : ℕ → ℝ} {b₀ : ℝ} (hb₀ : 0 < b₀) {z : ℕ → EuclideanSpace ℝ (Fin n)}
    {z₀ : EuclideanSpace ℝ (Fin n)} (hm_lim : Tendsto m atTop (𝓝 m₀))
    (hb_lim : Tendsto b atTop (𝓝 b₀)) (hz_lim : Tendsto z atTop (𝓝 z₀))
    (hz_mem : ∀ k, z k ∈ semiHyperboloid κ (m k) (b k)) : z₀ ∈ semiHyperboloid κ m₀ b₀ ∧
      Tendsto (fun k ↦ hyperboloidNormal κ (m k) (z k)) atTop
        (𝓝 (hyperboloidNormal κ m₀ z₀)) := by
  have hb_le : ∀ k, b k ≤ (1 + |κ|) * ‖z k‖ := fun k ↦ by
    have hcs : |⟪(m k : EuclideanSpace ℝ (Fin n)), z k⟫_ℝ| ≤ ‖z k‖ := by
      have h := abs_real_inner_le_norm (m k : EuclideanSpace ℝ (Fin n)) (z k)
      rwa [norm_eq_of_mem_sphere, one_mul] at h
    calc b k = ‖z k‖ + -κ * ⟪(m k : EuclideanSpace ℝ (Fin n)), z k⟫_ℝ := by
          linarith [(hz_mem k).2.1]
      _ ≤ ‖z k‖ + |-κ * ⟪(m k : EuclideanSpace ℝ (Fin n)), z k⟫_ℝ| :=
          add_le_add_right (le_abs_self _) _
      _ = ‖z k‖ + |κ| * |⟪(m k : EuclideanSpace ℝ (Fin n)), z k⟫_ℝ| := by rw [abs_mul, abs_neg]
      _ ≤ ‖z k‖ + |κ| * ‖z k‖ := add_le_add_right (mul_le_mul_of_nonneg_left hcs (abs_nonneg κ)) _
      _ = (1 + |κ|) * ‖z k‖ := by ring
  have hnorm_lim := hz_lim.norm
  have hb₀_le := le_of_tendsto_of_tendsto' hb_lim (tendsto_const_nhds.mul hnorm_lim) hb_le
  have hz₀_ne : z₀ ≠ 0 := by intro h0; rw [h0, norm_zero, mul_zero] at hb₀_le; linarith
  have hm_coe := continuous_subtype_val.continuousAt.tendsto.comp hm_lim
  have hz₀_eq : ‖z₀‖ - κ * ⟪(m₀ : EuclideanSpace ℝ (Fin n)), z₀⟫_ℝ = b₀ :=
    tendsto_nhds_unique (hnorm_lim.sub ((tendsto_const_nhds (x := κ)).mul (hm_coe.inner hz_lim)))
      (hb_lim.congr fun k ↦ (hz_mem k).2.1.symm)
  have hunit_lim := (hnorm_lim.inv₀ (norm_ne_zero_iff.mpr hz₀_ne)).smul hz_lim
  have hz₀_ineq : 1 / κ ≤ ⟪‖z₀‖⁻¹ • z₀, (m₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hunit_lim.inner hm_coe) fun k ↦ (hz_mem k).2.2
  exact ⟨⟨hz₀_ne, hz₀_eq, hz₀_ineq⟩, hunit_lim.sub (tendsto_const_nhds.smul hm_coe)⟩

/-- Convergence of unit normals `hyperboloidUnitNormal κ (m k) (z k)` when `κ < -1`. -/
theorem tendsto_hyperboloidUnitNormal {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {m : ℕ → UnitSphere n} {m₀ : UnitSphere n} {b : ℕ → ℝ} {b₀ : ℝ} (hb₀ : 0 < b₀)
    {z : ℕ → EuclideanSpace ℝ (Fin n)} {z₀ : EuclideanSpace ℝ (Fin n)}
    (hm_lim : Tendsto m atTop (𝓝 m₀)) (hb_lim : Tendsto b atTop (𝓝 b₀))
    (hz_lim : Tendsto z atTop (𝓝 z₀)) (hz_mem : ∀ k, z k ∈ semiHyperboloid κ (m k) (b k)) :
    Tendsto (fun k ↦ hyperboloidUnitNormal κ (m k) (z k)) atTop
      (𝓝 (hyperboloidUnitNormal κ m₀ z₀)) := by
  obtain ⟨hz₀_mem, hvec_lim⟩ := tendsto_hyperboloid_and_normal hb₀ hm_lim hb_lim hz_lim hz_mem
  have hν₀_ne : hyperboloidNormal κ m₀ z₀ ≠ 0 := by
    intro h0; rw [hyperboloidNormal_def, sub_eq_zero] at h0; have hn := congrArg norm h0
    have hunit : ‖‖z₀‖⁻¹ • z₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz₀_mem.1)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₀_mem.1)]
    rw [hunit, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one,
      abs_of_neg (by linarith)] at hn; linarith
  exact (hvec_lim.norm.inv₀ (norm_ne_zero_iff.mpr hν₀_ne)).smul hvec_lim

/-- Uniform limit on `S` of uniformly positive-lower-bounded hyperboloid refractors is a
hyperboloid refractor. -/
theorem isHyperboloidRefractor_of_tendstoUniformlyOn {n : ℕ} {κ ε a₁ : ℝ}
    (hκ : κ < 0) (hε : 0 < ε) (ha₁ : 0 < a₁) {S Sstar : Set (UnitSphere n)}
    (hSstar : IsClosed Sstar) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρSeq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    (hρSeq : ∀ k, IsHyperboloidRefractor κ S Sstar (ρSeq k))
    (hlo : ∀ k, ∀ x ∈ S, a₁ ≤ ρSeq k x) (hunif : TendstoUniformlyOn ρSeq ρ atTop S) :
    IsHyperboloidRefractor κ S Sstar ρ := by
  refine ⟨hunif.continuousOn (Eventually.of_forall fun k ↦ (hρSeq k).1).frequently, fun x₀ hx₀ ↦ ?_⟩
  have hρ_pt : ∀ y ∈ S, Tendsto (fun k ↦ ρSeq k y) atTop (𝓝 (ρ y)) := fun y hy ↦ hunif.tendsto_at hy
  have hρ_pos := lt_of_lt_of_le ha₁
    (le_of_tendsto_of_tendsto' tendsto_const_nhds (hρ_pt x₀ hx₀) fun k ↦ hlo k x₀ hx₀)
  choose m hmSstar hm_supp using fun k ↦ (hρSeq k).2 x₀ hx₀
  obtain ⟨m₀, hm₀S, φ, hφ_mono, hm_lim⟩ := hSstar.isCompact.tendsto_subseq hmSstar
  obtain ⟨b₀, hb₀⟩ := isSupportingHyperboloid_of_tendsto hκ hε hsep (fun _ ↦ hx₀) hx₀
    (fun j ↦ hmSstar (φ j)) hm₀S tendsto_const_nhds hm_lim hρ_pos
    ((hρ_pt x₀ hx₀).comp hφ_mono.tendsto_atTop)
    (fun y hy ↦ (hρ_pt y hy).comp hφ_mono.tendsto_atTop) (fun j ↦ hm_supp (φ j))
  exact ⟨m₀, hm₀S, b₀, hb₀⟩

/-- `limsup` of trace maps of a compact subset `K ⊆ Sstar` along a pointwise convergent sequence
of refractors is contained in the limit trace map. -/
theorem limsup_hyperboloidTraceMap_subset {n : ℕ} {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)} (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρSeq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ} (hρ_pos : ∀ x ∈ S, 0 < ρ x)
    (hρ_pt : ∀ x ∈ S, Tendsto (fun k ↦ ρSeq k x) atTop (𝓝 (ρ x)))
    {K : Set (UnitSphere n)} (hK_sub : K ⊆ Sstar) (hK : IsCompact K) :
    Filter.limsup (fun k ↦ hyperboloidTraceMap κ S Sstar (ρSeq k) K) atTop ⊆
      hyperboloidTraceMap κ S Sstar ρ K := by
  intro x₀ hx₀; rw [Filter.mem_limsup_iff_frequently_mem] at hx₀
  obtain ⟨φ, hφ_mono, hmem⟩ := extraction_of_frequently_atTop hx₀
  have hx₀S : x₀ ∈ S := (hmem 0).1
  choose m hmK hm_map using fun j ↦ (hmem j).2
  obtain ⟨m₀, hm₀K, ψ, hψ_mono, hm_lim⟩ := hK.tendsto_subseq hmK
  have hcomp_mono := hφ_mono.comp hψ_mono
  obtain ⟨b₀, hb₀⟩ := isSupportingHyperboloid_of_tendsto hκ hε hsep (fun _ ↦ hx₀S) hx₀S
    (fun j ↦ hK_sub (hmK (ψ j))) (hK_sub hm₀K) tendsto_const_nhds hm_lim (hρ_pos x₀ hx₀S)
    ((hρ_pt x₀ hx₀S).comp hcomp_mono.tendsto_atTop)
    (fun y hy ↦ (hρ_pt y hy).comp hcomp_mono.tendsto_atTop) (fun j ↦ (hm_map (ψ j)).2)
  exact ⟨hx₀S, m₀, hm₀K, hK_sub hm₀K, b₀, hb₀⟩

/-- For any set `G` with `IsCompact (Sstar \ G)`, the limit trace map `T_Γ(G)` is contained in
the union of `liminf T_{Γ_k}(G)` and the singular set `hyperboloidSingularSet κ S Sstar ρ`. -/
theorem hyperboloidTraceMap_subset_liminf_union_singular {n : ℕ} {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)} (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρSeq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    (hρSeq : ∀ k, IsHyperboloidRefractor κ S Sstar (ρSeq k))
    (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    (hρ_pt : ∀ x ∈ S, Tendsto (fun k ↦ ρSeq k x) atTop (𝓝 (ρ x)))
    {G : Set (UnitSphere n)} (hG : IsCompact (Sstar \ G)) :
    hyperboloidTraceMap κ S Sstar ρ G ⊆
      Filter.liminf (fun k ↦ hyperboloidTraceMap κ S Sstar (ρSeq k) G) atTop ∪
        hyperboloidSingularSet κ S Sstar ρ := by
  intro x₀ hx₀; by_cases hxE : x₀ ∈ hyperboloidSingularSet κ S Sstar ρ
  · exact Or.inr hxE
  · left; rw [Filter.mem_liminf_iff_eventually_mem]; by_contra hnot
    have hfreq_compl : ∃ᶠ k in atTop, x₀ ∈ hyperboloidTraceMap κ S Sstar (ρSeq k) (Sstar \ G) :=
      (Filter.not_eventually.mp hnot).mono fun k hk ↦
        compl_hyperboloidTraceMap_subset (hρSeq k) G ⟨hx₀.1, hk⟩
    have hx_diff := limsup_hyperboloidTraceMap_subset hκ hε hsep
      (fun x hx ↦ hρ.pos hκ hε hsep hx) hρ_pt sdiff_subset hG
      (Filter.mem_limsup_iff_frequently_mem.mpr hfreq_compl)
    obtain ⟨hxS, m₁, hm₁G, hm₁⟩ := hx₀; obtain ⟨_, m₂, hm₂_diff, hm₂⟩ := hx_diff
    exact hxE ⟨hxS, m₁, hm₁, m₂, hm₂, fun hEq ↦ hm₂_diff.2 (hEq ▸ hm₁G)⟩

/-- For any subset `G` relatively open in `Sstar` (`IsOpen (Subtype.val ⁻¹' G : Set Sstar)`) when
`Sstar` is closed, `T_Γ(G)` is contained in `liminf T_{Γ_k}(G) ∪ E`. -/
theorem hyperboloidTraceMap_subset_liminf_union_singular_of_isOpen {n : ℕ} {κ ε : ℝ} (hκ : κ < 0)
    (hε : 0 < ε) {S Sstar : Set (UnitSphere n)} (hSstar : IsClosed Sstar)
    (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρSeq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    (hρSeq : ∀ k, IsHyperboloidRefractor κ S Sstar (ρSeq k))
    (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    (hρ_pt : ∀ x ∈ S, Tendsto (fun k ↦ ρSeq k x) atTop (𝓝 (ρ x)))
    {G : Set (UnitSphere n)} (hG_open : IsOpen (Subtype.val ⁻¹' G : Set Sstar)) :
    hyperboloidTraceMap κ S Sstar ρ G ⊆
      Filter.liminf (fun k ↦ hyperboloidTraceMap κ S Sstar (ρSeq k) G) atTop ∪
        hyperboloidSingularSet κ S Sstar ρ := by
  have hK_closed : IsClosed (Sstar \ G) := by
    have h1 : IsClosed (Subtype.val ⁻¹' (Sstar \ G) : Set Sstar) :=
      (show (Subtype.val ⁻¹' (Sstar \ G) : Set Sstar) = (Subtype.val ⁻¹' G : Set Sstar)ᶜ by
        ext m; simp) ▸ hG_open.isClosed_compl
    have h2 : Subtype.val '' (Subtype.val ⁻¹' (Sstar \ G) : Set Sstar) = Sstar \ G := by
      rw [Subtype.image_preimage_coe]
      exact Set.inter_eq_right.mpr Set.sdiff_subset
    exact h2 ▸ hSstar.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp h1
  exact hyperboloidTraceMap_subset_liminf_union_singular hκ hε hsep hρSeq hρ hρ_pt
    hK_closed.isCompact

/-! ### Fresnel Bounds, Continuity, Measurability, and Convergence -/

/-- Two-sided interval bounds `1 - fresnelBoundLtNegOne κ σ ε ≤ t_Γ(x) ≤ 1` for `x ∈ S`. -/
theorem hyperboloidFresnelTransmit_mem_Icc {n : ℕ} {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    {x : UnitSphere n} (hx : x ∈ S) :
    hyperboloidFresnelTransmit κ σ α β S Sstar ρ x ∈
      Set.Icc (1 - fresnelBoundLtNegOne κ σ ε) 1 :=
  ⟨one_sub_fresnelBoundLtNegOne_le_fresnelTransmit hκ hσ hε hα hβ hαβ ⟨hsep x hx _
    (hyperboloidDirAt_mem_sstar hρ hx), real_inner_le_one_of_norm_eq_one
      (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere _)⟩, fresnelTransmit_le_one hα hβ⟩

/-- Nonnegativity of `hyperboloidFresnelTransmit` at every `x ∈ S`. -/
theorem hyperboloidFresnelTransmit_nonneg {n : ℕ} {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    {x : UnitSphere n} (hx : x ∈ S) : 0 ≤ hyperboloidFresnelTransmit κ σ α β S Sstar ρ x :=
  (fresnelTransmit_pos_of_lt_neg_one hκ hσ hε hα hβ hαβ ⟨hsep x hx _
    (hyperboloidDirAt_mem_sstar hρ hx), real_inner_le_one_of_norm_eq_one
      (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere _)⟩).le

/-- Uniform reflection and transmission bounds on a nonempty domain `S` satisfying the
separation condition: `0 ≤ C < 1`, `r_Γ(x) ≤ C`, and `0 < 1 - C ≤ t_Γ(x) ≤ 1`. -/
theorem hyperboloidFresnel_bounds {n : ℕ} {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hSne : S.Nonempty) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) :
    let C := fresnelBoundLtNegOne κ σ ε
    0 ≤ C ∧ C < 1 ∧ ∀ x ∈ S, hyperboloidFresnelReflect κ σ α β S Sstar ρ x ≤ C ∧
      1 - C ≤ hyperboloidFresnelTransmit κ σ α β S Sstar ρ x ∧
      0 < hyperboloidFresnelTransmit κ σ α β S Sstar ρ x ∧
      hyperboloidFresnelTransmit κ σ α β S Sstar ρ x ≤ 1 := by
  intro C; obtain ⟨x₀, hx₀⟩ := hSne
  have hε_le : 1 / κ + ε ≤ 1 := (hsep x₀ hx₀ _ (hyperboloidDirAt_mem_sstar hρ hx₀)).trans
    (real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere x₀)
      (norm_eq_of_mem_sphere (hyperboloidDirAt κ S Sstar ρ x₀)))
  refine ⟨fresnelBoundLtNegOne_nonneg κ σ ε, fresnelBoundLtNegOne_lt_one hκ hσ hε hε_le,
    fun x hx ↦ ?_⟩
  have hm := hyperboloidDirAt_mem_sstar hρ hx
  have hcs := real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere x)
    (norm_eq_of_mem_sphere (hyperboloidDirAt κ S Sstar ρ x))
  have ht : ⟪(x : EuclideanSpace ℝ (Fin n)),
      (hyperboloidDirAt κ S Sstar ρ x : EuclideanSpace ℝ (Fin n))⟫_ℝ ∈
      Set.Icc (1 / κ + ε) 1 := ⟨hsep x hx _ hm, hcs⟩
  exact ⟨fresnelReflect_le_fresnelBoundLtNegOne hκ hσ hε hα hβ hαβ ht,
    one_sub_fresnelBoundLtNegOne_le_fresnelTransmit hκ hσ hε hα hβ hαβ ht,
    fresnelTransmit_pos_of_lt_neg_one hκ hσ hε hα hβ hαβ ht, fresnelTransmit_le_one hα hβ⟩

private lemma tendsto_dir_of_tendsto {n : ℕ} {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)} (hSstar : IsClosed Sstar) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρSeq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    (hρSeq : ∀ k, IsHyperboloidRefractor κ S Sstar (ρSeq k))
    (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    {xSeq : ℕ → UnitSphere n} {x₀ : UnitSphere n} (hxSeq : ∀ k, xSeq k ∈ S)
    (hx₀ : x₀ ∈ S \ hyperboloidSingularSet κ S Sstar ρ) (hx_lim : Tendsto xSeq atTop (𝓝 x₀))
    (hρ_at : Tendsto (fun k ↦ ρSeq k (xSeq k)) atTop (𝓝 (ρ x₀)))
    (hρ_pt : ∀ y ∈ S, Tendsto (fun k ↦ ρSeq k y) atTop (𝓝 (ρ y))) :
    Tendsto (fun k ↦ hyperboloidDirAt κ S Sstar (ρSeq k) (xSeq k)) atTop
      (𝓝 (hyperboloidDirAt κ S Sstar ρ x₀)) := by
  let mSeq : ℕ → UnitSphere n := fun k ↦ hyperboloidDirAt κ S Sstar (ρSeq k) (xSeq k)
  by_contra hnot
  obtain ⟨U, hU_nhds, hfreq⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨φ, hφ_mono, hnotU⟩ := extraction_of_frequently_atTop hfreq
  have hmSeq_in : ∀ j, mSeq (φ j) ∈ Sstar :=
    fun j ↦ hyperboloidDirAt_mem_sstar (hρSeq (φ j)) (hxSeq (φ j))
  obtain ⟨m', hm'S, ψ, hψ_mono, hm'_lim⟩ := hSstar.isCompact.tendsto_subseq hmSeq_in
  have hcomp := hφ_mono.comp hψ_mono
  obtain ⟨b', hb'⟩ := isSupportingHyperboloid_of_tendsto hκ hε hsep (fun j ↦ hxSeq (φ (ψ j)))
    hx₀.1 (fun j ↦ hmSeq_in (ψ j)) hm'S (hx_lim.comp hcomp.tendsto_atTop) hm'_lim
    (hρ.pos hκ hε hsep hx₀.1) (hρ_at.comp hcomp.tendsto_atTop)
    (fun z hz ↦ (hρ_pt z hz).comp hcomp.tendsto_atTop)
    fun j ↦ (hyperboloidDirAt_mem (hρSeq (φ (ψ j))) (hxSeq (φ (ψ j)))).2
  rw [← hyperboloidDirAt_eq_of_mem hx₀ ⟨hm'S, b', hb'⟩] at hm'_lim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hm'_lim.eventually hU_nhds)
  exact hnotU (ψ N) (hN N le_rfl)

/-- Continuity of the supporting direction map `hyperboloidDirAt` on the nonsingular set
`S \ hyperboloidSingularSet κ S Sstar ρ`. -/
theorem continuousOn_hyperboloidDirAt {n : ℕ} {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε)
    {S Sstar : Set (UnitSphere n)} (hSstar : IsClosed Sstar) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) :
    ContinuousOn (hyperboloidDirAt κ S Sstar ρ) (S \ hyperboloidSingularSet κ S Sstar ρ) := by
  intro x₀ hx₀; rw [ContinuousWithinAt, Filter.tendsto_iff_seq_tendsto]
  intro xSeq hxSeq; obtain ⟨hx_lim, hx_ev⟩ := tendsto_nhdsWithin_iff.mp hxSeq
  obtain ⟨N, hN⟩ := eventually_atTop.mp hx_ev
  have hshift := hx_lim.comp (tendsto_add_atTop_nat N)
  have hρ_at : Tendsto (fun k ↦ ρ (xSeq (k + N))) atTop (𝓝 (ρ x₀)) :=
    (hρ.1 x₀ hx₀.1).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hshift (Eventually.of_forall fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1))
  exact (tendsto_add_atTop_iff_nat N).mp (tendsto_dir_of_tendsto hκ hε hSstar hsep (fun _ ↦ hρ) hρ
    (fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1) hx₀ hshift hρ_at fun _ _ ↦ tendsto_const_nhds)

/-- Continuity of `hyperboloidFresnelReflect` on `S \ hyperboloidSingularSet κ S Sstar ρ`. -/
theorem continuousOn_hyperboloidFresnelReflect {n : ℕ} {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) {S Sstar : Set (UnitSphere n)}
    (hSstar : IsClosed Sstar) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) :
    ContinuousOn (hyperboloidFresnelReflect κ σ α β S Sstar ρ)
      (S \ hyperboloidSingularSet κ S Sstar ρ) := by
  let g : UnitSphere n → ℝ := fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin n)),
    (hyperboloidDirAt κ S Sstar ρ x : EuclideanSpace ℝ (Fin n))⟫_ℝ
  have hg_cont : ContinuousOn g (S \ hyperboloidSingularSet κ S Sstar ρ) :=
    (continuous_subtype_val.continuousOn).inner (continuous_subtype_val.comp_continuousOn
      (continuousOn_hyperboloidDirAt (by linarith) hε hSstar hsep hρ))
  exact (continuousOn_fresnelReflect_lt_neg_one hκ hσ).comp hg_cont fun x hx ↦
    ⟨by linarith [hsep x hx.1 _ (hyperboloidDirAt_mem_sstar hρ hx.1)],
      real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere x)
        (norm_eq_of_mem_sphere (hyperboloidDirAt κ S Sstar ρ x))⟩

/-- Continuity of `hyperboloidFresnelTransmit` on `S \ hyperboloidSingularSet κ S Sstar ρ`. -/
theorem continuousOn_hyperboloidFresnelTransmit {n : ℕ} {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) {S Sstar : Set (UnitSphere n)}
    (hSstar : IsClosed Sstar) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) :
    ContinuousOn (hyperboloidFresnelTransmit κ σ α β S Sstar ρ)
      (S \ hyperboloidSingularSet κ S Sstar ρ) :=
  (funext (hyperboloidFresnelTransmit_eq_one_sub κ σ α β S Sstar ρ)) ▸
    continuousOn_const.sub (continuousOn_hyperboloidFresnelReflect hκ hσ hε hSstar hsep hρ)

/-- `hyperboloidFresnelReflect` is `sphereMeasure n`-a.e. strongly measurable on `S`. -/
theorem aestronglyMeasurable_hyperboloidFresnelReflect {n : ℕ} {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) {S Sstar : Set (UnitSphere n)}
    (hS : IsCompact S) (hSstar : IsClosed Sstar) (hS_null : sphereMeasure n (S \ interior S) = 0)
    (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) :
    AEStronglyMeasurable (hyperboloidFresnelReflect κ σ α β S Sstar ρ)
      ((sphereMeasure n).restrict S) := by
  obtain ⟨N, hEN, hN_meas, hN_null⟩ := exists_measurable_superset_of_null
    (sphereMeasure_hyperboloidSingularSet_eq_zero hκ hε hS hS_null hsep hρ)
  have hasm := ((continuousOn_hyperboloidFresnelReflect (α := α) (β := β) hκ hσ hε hSstar hsep
    hρ).mono (sdiff_subset_sdiff_right hEN)).aestronglyMeasurable (μ := sphereMeasure n)
    (hS.isClosed.measurableSet.diff hN_meas)
  have hres : (sphereMeasure n).restrict S = (sphereMeasure n).restrict (S \ N) :=
    Measure.restrict_congr_set (ae_eq_set.mpr ⟨measure_mono_null (fun x hx ↦ by
      by_contra h; exact hx.2 ⟨hx.1, h⟩) hN_null,
      by rw [Set.sdiff_eq_empty.mpr sdiff_subset, measure_empty]⟩)
  rwa [hres]

/-- `hyperboloidFresnelTransmit` is `sphereMeasure n`-a.e. strongly measurable on `S`. -/
theorem aestronglyMeasurable_hyperboloidFresnelTransmit {n : ℕ} {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) {S Sstar : Set (UnitSphere n)}
    (hS : IsCompact S) (hSstar : IsClosed Sstar) (hS_null : sphereMeasure n (S \ interior S) = 0)
    (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsHyperboloidRefractor κ S Sstar ρ) :
    AEStronglyMeasurable (hyperboloidFresnelTransmit κ σ α β S Sstar ρ)
      ((sphereMeasure n).restrict S) := by
  obtain ⟨N, hEN, hN_meas, hN_null⟩ := exists_measurable_superset_of_null
    (sphereMeasure_hyperboloidSingularSet_eq_zero hκ hε hS hS_null hsep hρ)
  have hasm := ((continuousOn_hyperboloidFresnelTransmit (α := α) (β := β) hκ hσ hε hSstar hsep
    hρ).mono (sdiff_subset_sdiff_right hEN)).aestronglyMeasurable (μ := sphereMeasure n)
    (hS.isClosed.measurableSet.diff hN_meas)
  have hres : (sphereMeasure n).restrict S = (sphereMeasure n).restrict (S \ N) :=
    Measure.restrict_congr_set (ae_eq_set.mpr ⟨measure_mono_null (fun x hx ↦ by
      by_contra h; exact hx.2 ⟨hx.1, h⟩) hN_null,
      by rw [Set.sdiff_eq_empty.mpr sdiff_subset, measure_empty]⟩)
  rwa [hres]

/-- Full-sequence convergence: if `ρSeq k → ρ` pointwise on `S`, then
`hyperboloidFresnelTransmit` along `ρSeq k` converges to that along `ρ` at every nonsingular point
`y ∈ S \ hyperboloidSingularSet κ S Sstar ρ`. -/
theorem tendsto_hyperboloidFresnelTransmit_of_tendsto {n : ℕ} {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) {S Sstar : Set (UnitSphere n)}
    (hSstar : IsClosed Sstar) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρSeq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    (hρSeq : ∀ k, IsHyperboloidRefractor κ S Sstar (ρSeq k))
    (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    (hρ_pt : ∀ x ∈ S, Tendsto (fun k ↦ ρSeq k x) atTop (𝓝 (ρ x)))
    {y : UnitSphere n} (hy : y ∈ S \ hyperboloidSingularSet κ S Sstar ρ) :
    Tendsto (fun k ↦ hyperboloidFresnelTransmit κ σ α β S Sstar (ρSeq k) y) atTop
      (𝓝 (hyperboloidFresnelTransmit κ σ α β S Sstar ρ y)) := by
  have hm_lim := tendsto_dir_of_tendsto (by linarith) hε hSstar hsep hρSeq hρ
    (fun _ ↦ hy.1) hy tendsto_const_nhds (hρ_pt y hy.1) hρ_pt
  have hinner : Tendsto (fun k ↦ ⟪(y : EuclideanSpace ℝ (Fin n)),
      (hyperboloidDirAt κ S Sstar (ρSeq k) y : EuclideanSpace ℝ (Fin n))⟫_ℝ) atTop
      (𝓝 ⟪(y : EuclideanSpace ℝ (Fin n)),
        (hyperboloidDirAt κ S Sstar ρ y : EuclideanSpace ℝ (Fin n))⟫_ℝ) :=
    tendsto_const_nhds.inner (continuous_subtype_val.continuousAt.tendsto.comp hm_lim)
  have hmem : ∀ m ∈ Sstar,
      ⟪(y : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ ∈ Set.Icc (1 / κ) 1 :=
    fun m hm ↦ ⟨by linarith [hsep y hy.1 m hm],
      real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere y) (norm_eq_of_mem_sphere m)⟩
  exact ((continuousOn_fresnelTransmit_lt_neg_one hκ hσ).continuousWithinAt
    (hmem _ (hyperboloidDirAt_mem_sstar hρ hy.1))).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinner
      (Eventually.of_forall fun k ↦ hmem _ (hyperboloidDirAt_mem_sstar (hρSeq k) hy.1)))

/-- Subsequence convergence of Fresnel transmission coefficients at any point of `S` outside the
union of the limit and approximating singular sets. -/
theorem exists_subseq_tendsto_hyperboloidFresnelTransmit {n : ℕ} {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) {S Sstar : Set (UnitSphere n)}
    (hSstar : IsClosed Sstar) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρSeq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    (hρSeq : ∀ k, IsHyperboloidRefractor κ S Sstar (ρSeq k))
    (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    (hρ_pt : ∀ x ∈ S, Tendsto (fun k ↦ ρSeq k x) atTop (𝓝 (ρ x))) {y : UnitSphere n}
    (hy : y ∈ S \ (hyperboloidSingularSet κ S Sstar ρ ∪
      ⋃ k, hyperboloidSingularSet κ S Sstar (ρSeq k))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j ↦ hyperboloidFresnelTransmit κ σ α β S Sstar (ρSeq (φ j)) y) atTop
        (𝓝 (hyperboloidFresnelTransmit κ σ α β S Sstar ρ y)) :=
  ⟨id, strictMono_id, tendsto_hyperboloidFresnelTransmit_of_tendsto hκ hσ hε hSstar hsep hρSeq hρ
    hρ_pt ⟨hy.1, fun h ↦ hy.2 (Set.mem_union_left _ h)⟩⟩

private lemma indicator_one_bdd {α : Type*} (A : ℕ → Set α) (y : α) :
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦ (A k).indicator (fun _ ↦ (1 : ℝ)) y) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun k ↦ (A k).indicator (fun _ ↦ (1 : ℝ)) y) :=
  ⟨isBoundedUnder_of ⟨1, fun k ↦ by by_cases h : y ∈ A k <;> simp [h]⟩,
   isBoundedUnder_of ⟨0, fun k ↦ by by_cases h : y ∈ A k <;> simp [h]⟩⟩

private lemma indicator_mul_bdd {α : Type*} (A : ℕ → Set α) (v : ℕ → ℝ) {c : ℝ}
    (hv : Tendsto v atTop (𝓝 c)) (y : α) :
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦ (A k).indicator (fun _ ↦ v k) y) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun k ↦ (A k).indicator (fun _ ↦ v k) y) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv 1 zero_lt_one
  refine ⟨⟨max (0 : ℝ) (|c| + 1), eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩⟩,
    ⟨min (0 : ℝ) (-(|c| + 1)), eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩⟩⟩
  · have hd := hN k hk; rw [Real.dist_eq] at hd
    have hvk : |v k| ≤ |c| + 1 := by linarith [abs_sub_abs_le_abs_sub (v k) c]
    by_cases h : y ∈ A k
    · simp only [indicator_of_mem h]; exact le_max_of_le_right ((le_abs_self _).trans hvk)
    · simp only [indicator_of_notMem h]; exact le_max_left (0 : ℝ) _
  · have hd := hN k hk; rw [Real.dist_eq] at hd
    have hvk : -(|c| + 1) ≤ v k := by linarith [abs_sub_abs_le_abs_sub (v k) c, neg_abs_le (v k)]
    by_cases h : y ∈ A k
    · simp only [indicator_of_mem h]; exact min_le_of_right_le hvk
    · simp only [indicator_of_notMem h]; exact min_le_left (0 : ℝ) _

private lemma limsup_indicator_mul_tendsto {α : Type*} (A : ℕ → Set α) (v : ℕ → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hv : Tendsto v atTop (𝓝 c)) (y : α) :
    Filter.limsup (fun k ↦ (A k).indicator (fun _ ↦ v k) y) atTop =
      c * Filter.limsup (fun k ↦ (A k).indicator (fun _ ↦ (1 : ℝ)) y) atTop := by
  have hb := indicator_mul_bdd A v hv y; have hu := indicator_one_bdd A y
  by_cases hfreq : ∃ᶠ k in atTop, y ∈ A k
  · have hlim_u : Filter.limsup (fun k ↦ (A k).indicator (fun _ ↦ (1 : ℝ)) y) atTop = 1 :=
      le_antisymm (Filter.limsup_le_of_le hu.2.isCoboundedUnder_le (Eventually.of_forall fun _ ↦
        indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)))
        (Filter.le_limsup_of_frequently_le (hfreq.mono fun k hk ↦ by simp [hk]) hu.1)
    rw [hlim_u, mul_one]; refine le_antisymm ?_ ((Filter.le_limsup_iff' hb.2.isCoboundedUnder_le
      hb.1).mpr fun b hb_lt ↦ (hfreq.and_eventually (hv.eventually (lt_mem_nhds hb_lt))).mono
      fun k ⟨hk, hvk⟩ ↦ by simp [hk, hvk.le])
    refine (Filter.limsup_le_iff' hb.2.isCoboundedUnder_le hb.1).mpr fun b hb_gt ↦ ?_
    have hmax := max_eq_right hc ▸ (tendsto_const_nhds (x := (0 : ℝ))).max hv
    filter_upwards [hmax.eventually (gt_mem_nhds hb_gt)] with k hk
    by_cases h : y ∈ A k
    · simp only [indicator_of_mem h]; exact (le_max_right 0 (v k)).trans hk.le
    · simp only [indicator_of_notMem h]; exact (le_max_left 0 (v k)).trans hk.le
  · have hev := Filter.not_frequently.mp hfreq
    have h1 : Tendsto (fun k ↦ (A k).indicator (fun _ ↦ (1 : ℝ)) y) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hev.mono fun k hk ↦ by simp [hk])
    have h0 : Tendsto (fun k ↦ (A k).indicator (fun _ ↦ v k) y) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hev.mono fun k hk ↦ by simp [hk])
    rw [h1.limsup_eq, mul_zero, h0.limsup_eq]

private lemma liminf_indicator_mul_tendsto {α : Type*} (A : ℕ → Set α) (v : ℕ → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hv : Tendsto v atTop (𝓝 c)) (y : α) :
    Filter.liminf (fun k ↦ (A k).indicator (fun _ ↦ v k) y) atTop =
      c * Filter.liminf (fun k ↦ (A k).indicator (fun _ ↦ (1 : ℝ)) y) atTop := by
  have hb := indicator_mul_bdd A v hv y; have hu := indicator_one_bdd A y
  by_cases hev : ∀ᶠ k in atTop, y ∈ A k
  · have h1 : Tendsto (fun k ↦ (A k).indicator (fun _ ↦ (1 : ℝ)) y) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (hev.mono fun k hk ↦ by simp [hk])
    have hc_lim : Tendsto (fun k ↦ (A k).indicator (fun _ ↦ v k) y) atTop (𝓝 c) :=
      hv.congr' (hev.mono fun k hk ↦ by simp [hk])
    rw [h1.liminf_eq, mul_one, hc_lim.liminf_eq]
  · have hfreq := Filter.not_eventually.mp hev
    have hlim_u : Filter.liminf (fun k ↦ (A k).indicator (fun _ ↦ (1 : ℝ)) y) atTop = 0 :=
      le_antisymm (Filter.liminf_le_of_frequently_le (hfreq.mono fun k hk ↦ by simp [hk]) hu.2)
        (Filter.le_liminf_of_le hu.1.isCoboundedUnder_ge (Eventually.of_forall fun _ ↦
          indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    rw [hlim_u, mul_zero]; refine le_antisymm
      (Filter.liminf_le_of_frequently_le (hfreq.mono fun k hk ↦ by simp [hk]) hb.2) ?_
    refine (Filter.le_liminf_iff' hb.1.isCoboundedUnder_ge hb.2).mpr fun b hb_lt ↦ ?_
    have hmin := min_eq_left hc ▸ (tendsto_const_nhds (x := (0 : ℝ))).min hv
    filter_upwards [hmin.eventually (lt_mem_nhds hb_lt)] with k hk
    by_cases h : y ∈ A k
    · simp only [indicator_of_mem h]; exact hk.le.trans (min_le_right 0 (v k))
    · simp only [indicator_of_notMem h]; exact hk.le.trans (min_le_left 0 (v k))

private lemma limsup_indicator_ofReal_tendsto {α : Type*} (A : ℕ → Set α) (v : ℕ → ℝ) (c : ℝ)
    (hv : Tendsto v atTop (𝓝 c)) (y : α) :
    Filter.limsup (fun k ↦ (A k).indicator (fun _ ↦ ENNReal.ofReal (v k)) y) atTop =
      ENNReal.ofReal c * (Filter.limsup A atTop).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
  have hv' : Tendsto (fun k ↦ ENNReal.ofReal (v k)) atTop (𝓝 (ENNReal.ofReal c)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hv
  by_cases hfreq : ∃ᶠ k in atTop, y ∈ A k
  · rw [indicator_of_mem (Filter.mem_limsup_iff_frequently_mem.mpr hfreq), mul_one]
    refine le_antisymm ((Filter.limsup_le_iff').mpr fun b hb ↦ ?_) ((Filter.le_limsup_iff').mpr
      fun b hb ↦ (hfreq.and_eventually (hv'.eventually (lt_mem_nhds hb))).mono
      fun k ⟨hk, hvk⟩ ↦ by simp [hk, hvk.le])
    filter_upwards [hv'.eventually (gt_mem_nhds hb)] with k hk
    by_cases h : y ∈ A k <;> simp [h, hk.le]
  · have hev := Filter.not_frequently.mp hfreq
    have h0 : Tendsto (fun k ↦ (A k).indicator (fun _ ↦ ENNReal.ofReal (v k)) y) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hev.mono fun k hk ↦ by simp [hk])
    rw [indicator_of_notMem ((Filter.mem_limsup_iff_frequently_mem).not.mpr hfreq), mul_zero,
      h0.limsup_eq]

private lemma liminf_indicator_ofReal_tendsto {α : Type*} (A : ℕ → Set α) (v : ℕ → ℝ) (c : ℝ)
    (hv : Tendsto v atTop (𝓝 c)) (y : α) :
    Filter.liminf (fun k ↦ (A k).indicator (fun _ ↦ ENNReal.ofReal (v k)) y) atTop =
      ENNReal.ofReal c * (Filter.liminf A atTop).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
  have hv' : Tendsto (fun k ↦ ENNReal.ofReal (v k)) atTop (𝓝 (ENNReal.ofReal c)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hv
  by_cases hev : ∀ᶠ k in atTop, y ∈ A k
  · have hc_lim : Tendsto (fun k ↦ (A k).indicator (fun _ ↦ ENNReal.ofReal (v k)) y)
        atTop (𝓝 (ENNReal.ofReal c)) := hv'.congr' (hev.mono fun k hk ↦ by simp [hk])
    rw [indicator_of_mem (Filter.mem_liminf_iff_eventually_mem.mpr hev), mul_one, hc_lim.liminf_eq]
  · have hfreq := Filter.not_eventually.mp hev
    rw [indicator_of_notMem ((Filter.mem_liminf_iff_eventually_mem).not.mpr hev), mul_zero]
    exact le_antisymm
      (Filter.liminf_le_of_frequently_le (hfreq.mono fun k hk ↦ by simp [hk])) bot_le

/-- `limsup` of the product of trace indicators and Fresnel transmission coefficients at a
nonsingular point factors as the limit transmission coefficient times `limsup` of indicators. -/
theorem limsup_indicator_mul_hyperboloidFresnelTransmit {n : ℕ} {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hSstar : IsClosed Sstar) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρSeq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    (hρSeq : ∀ k, IsHyperboloidRefractor κ S Sstar (ρSeq k))
    (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    (hρ_pt : ∀ x ∈ S, Tendsto (fun k ↦ ρSeq k x) atTop (𝓝 (ρ x))) (F : Set (UnitSphere n))
    {y : UnitSphere n} (hy : y ∈ S \ hyperboloidSingularSet κ S Sstar ρ) :
    Filter.limsup (fun k ↦ (hyperboloidTraceMap κ S Sstar (ρSeq k) F).indicator
        (fun x ↦ hyperboloidFresnelTransmit κ σ α β S Sstar (ρSeq k) x) y) atTop =
      hyperboloidFresnelTransmit κ σ α β S Sstar ρ y * Filter.limsup (fun k ↦
        (hyperboloidTraceMap κ S Sstar (ρSeq k) F).indicator (fun _ ↦ (1 : ℝ)) y) atTop :=
  limsup_indicator_mul_tendsto _ _
    (hyperboloidFresnelTransmit_nonneg (σ := σ) (α := α) (β := β) hκ hσ hε hα hβ hαβ hsep hρ hy.1)
    (tendsto_hyperboloidFresnelTransmit_of_tendsto (α := α) (β := β) hκ hσ hε hSstar hsep hρSeq
      hρ hρ_pt hy) y

/-- `liminf` of the product of trace indicators and Fresnel transmission coefficients at a
nonsingular point factors as the limit transmission coefficient times `liminf` of indicators. -/
theorem liminf_indicator_mul_hyperboloidFresnelTransmit {n : ℕ} {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hSstar : IsClosed Sstar) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρSeq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    (hρSeq : ∀ k, IsHyperboloidRefractor κ S Sstar (ρSeq k))
    (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    (hρ_pt : ∀ x ∈ S, Tendsto (fun k ↦ ρSeq k x) atTop (𝓝 (ρ x))) (F : Set (UnitSphere n))
    {y : UnitSphere n} (hy : y ∈ S \ hyperboloidSingularSet κ S Sstar ρ) :
    Filter.liminf (fun k ↦ (hyperboloidTraceMap κ S Sstar (ρSeq k) F).indicator
        (fun x ↦ hyperboloidFresnelTransmit κ σ α β S Sstar (ρSeq k) x) y) atTop =
      hyperboloidFresnelTransmit κ σ α β S Sstar ρ y * Filter.liminf (fun k ↦
        (hyperboloidTraceMap κ S Sstar (ρSeq k) F).indicator (fun _ ↦ (1 : ℝ)) y) atTop :=
  liminf_indicator_mul_tendsto _ _
    (hyperboloidFresnelTransmit_nonneg (σ := σ) (α := α) (β := β) hκ hσ hε hα hβ hαβ hsep hρ hy.1)
    (tendsto_hyperboloidFresnelTransmit_of_tendsto (α := α) (β := β) hκ hσ hε hSstar hsep hρSeq
      hρ hρ_pt hy) y

/-- Extended nonnegative (`ℝ≥0∞`) `limsup` identity for trace indicators weighted by Fresnel
transmission coefficients. -/
theorem limsup_indicator_ofReal_hyperboloidFresnelTransmit {n : ℕ} {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) {S Sstar : Set (UnitSphere n)}
    (hSstar : IsClosed Sstar) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρSeq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    (hρSeq : ∀ k, IsHyperboloidRefractor κ S Sstar (ρSeq k))
    (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    (hρ_pt : ∀ x ∈ S, Tendsto (fun k ↦ ρSeq k x) atTop (𝓝 (ρ x))) (F : Set (UnitSphere n))
    {y : UnitSphere n} (hy : y ∈ S \ hyperboloidSingularSet κ S Sstar ρ) :
    Filter.limsup (fun k ↦ (hyperboloidTraceMap κ S Sstar (ρSeq k) F).indicator (fun x ↦
        ENNReal.ofReal (hyperboloidFresnelTransmit κ σ α β S Sstar (ρSeq k) x)) y) atTop =
      ENNReal.ofReal (hyperboloidFresnelTransmit κ σ α β S Sstar ρ y) *
        (Filter.limsup (fun k ↦ hyperboloidTraceMap κ S Sstar (ρSeq k) F) atTop).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) y :=
  limsup_indicator_ofReal_tendsto _ _ _
    (tendsto_hyperboloidFresnelTransmit_of_tendsto hκ hσ hε hSstar hsep hρSeq hρ hρ_pt hy) y

/-- Extended nonnegative (`ℝ≥0∞`) `liminf` identity for trace indicators weighted by Fresnel
transmission coefficients. -/
theorem liminf_indicator_ofReal_hyperboloidFresnelTransmit {n : ℕ} {κ σ ε α β : ℝ}
    (hκ : κ < -1) (hσ : 0 < σ) (hε : 0 < ε) {S Sstar : Set (UnitSphere n)}
    (hSstar : IsClosed Sstar) (hsep : ∀ x ∈ S, ∀ m ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρSeq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    (hρSeq : ∀ k, IsHyperboloidRefractor κ S Sstar (ρSeq k))
    (hρ : IsHyperboloidRefractor κ S Sstar ρ)
    (hρ_pt : ∀ x ∈ S, Tendsto (fun k ↦ ρSeq k x) atTop (𝓝 (ρ x))) (F : Set (UnitSphere n))
    {y : UnitSphere n} (hy : y ∈ S \ hyperboloidSingularSet κ S Sstar ρ) :
    Filter.liminf (fun k ↦ (hyperboloidTraceMap κ S Sstar (ρSeq k) F).indicator (fun x ↦
        ENNReal.ofReal (hyperboloidFresnelTransmit κ σ α β S Sstar (ρSeq k) x)) y) atTop =
      ENNReal.ofReal (hyperboloidFresnelTransmit κ σ α β S Sstar ρ y) *
        (Filter.liminf (fun k ↦ hyperboloidTraceMap κ S Sstar (ρSeq k) F) atTop).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) y :=
  liminf_indicator_ofReal_tendsto _ _ _
    (tendsto_hyperboloidFresnelTransmit_of_tendsto hκ hσ hε hSstar hsep hρSeq hρ hρ_pt hy) y

end Papers.arxiv_2603_11092
