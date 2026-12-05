module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2603_11092.NegativeRefraction.EllipsoidRefractor
public import Papers.arxiv_2603_11092.NegativeRefraction.FresnelBounds

import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

/-!
# Trace Topology, Borel Measurability, and Fresnel Convergence for Ellipsoid Refractors

Formalization of the trace-map topology and measurability properties, uniform-limit stability,
and Fresnel coefficient bounds, continuity, and `limsup`/`liminf` indicator limit theorems
(Sections 4.1–4.2) of Haokun Sui and Feida Jiang, *Far field refraction problem with loss of
energy in negative refractive index material* (`arXiv:2603.11092v1`) for `-1 < κ < 0`.

## Main declarations

* **Trace topology and σ-algebra**: `isClosed_ellipsoidTraceMap_singleton`,
  `compl_ellipsoidTraceMap_subset`, `isCompact_ellipsoidTraceMap_of_isCompact`,
  `ellipsoidTraceSigmaAlgebra`, `ellipsoidTraceSigmaAlgebra_measurableSet_iff`,
  `borel_le_ellipsoidTraceSigmaAlgebra`, `ellipsoidTraceSubtypeSigmaAlgebra`,
  `ellipsoidTraceSubtypeSigmaAlgebra_measurableSet_iff`,
  `borel_le_ellipsoidTraceSubtypeSigmaAlgebra`, `measurableSet_ellipsoidTraceMap_of_borel`.
* **Convergence and trace semicontinuity**: `tendsto_ellipsoid_and_normal`,
  `tendsto_semiEllipsoid_and_normal`,
  `tendsto_ellipsoid_and_normal_of_eq_ellipsoidRadius`,
  `isEllipsoidRefractor_of_tendstoUniformlyOn`, `limsup_ellipsoidTraceMap_subset_of_tendsto`,
  `limsup_ellipsoidTraceMap_subset`, `ellipsoidTraceMap_subset_liminf_union_singular`.
* **Fresnel bounds, continuity, and convergence**: `ellipsoidFresnelTransmit_nonneg_of_mem`,
  `ellipsoidFresnel_bounds`, `ellipsoidFresnelTransmit_pos`, `continuousOn_ellipsoidDirAt`,
  `continuousOn_ellipsoidFresnelReflect`, `continuousOn_ellipsoidFresnelTransmit`,
  `aestronglyMeasurable_ellipsoidFresnelReflect`, `aestronglyMeasurable_ellipsoidFresnelTransmit`,
  `tendsto_ellipsoidFresnelTransmit_of_tendsto`, `subseq_tendsto_ellipsoidFresnelTransmit`,
  `limsup_indicator_mul_ellipsoidFresnelTransmit`, `liminf_indicator_mul_ellipsoidFresnelTransmit`,
  `limsup_ofReal_indicator_mul_ellipsoidFresnelTransmit`,
  `liminf_ofReal_indicator_mul_ellipsoidFresnelTransmit`.

## Source correspondence

`manuscript.tex` (`arXiv:2603.11092v1`):
`\label{lem4.3}`–`\label{lem4.7}`, `\label{prop4.1}`–`\label{prop4.2}`,
`\label{thm4.1}` (`(4.4)`–`(4.5)`).

## Source notes

Proposition `\label{prop4.1}` in `arXiv:2603.11092v1` writes `C_ε < t_Γ(x) < 1`; as recorded in
`FresnelBounds.lean`, the repaired uniform bounds proved in `ellipsoidFresnel_bounds` are
`0 ≤ r_Γ(x) ≤ C_ε < 1` and `0 < 1 - C_ε ≤ t_Γ(x) ≤ 1`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

noncomputable section

namespace Papers.arxiv_2603_11092

private lemma norm_coe_unitSphere' {n : ℕ} (u : UnitSphere n) :
    ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.prop

private lemma inner_unitSphere_le_one' {n : ℕ} (u v : UnitSphere n) :
    ⟪(u : EuclideanSpace ℝ (Fin n)), (v : EuclideanSpace ℝ (Fin n))⟫_ℝ ≤ 1 :=
  real_inner_le_one_of_norm_eq_one (norm_coe_unitSphere' u) (norm_coe_unitSphere' v)

private lemma isSupportingEllipsoid_of_tendsto {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S : Set (UnitSphere n)} {ρ_seq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    {u m : ℕ → UnitSphere n} {x₀ m₀ : UnitSphere n}
    (hu : Tendsto u atTop (𝓝 x₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (hpt_x₀ : Tendsto (fun k ↦ ρ_seq k (u k)) atTop (𝓝 (ρ x₀)))
    (hpt_S : ∀ x ∈ S, Tendsto (fun k ↦ ρ_seq k x) atTop (𝓝 (ρ x))) (hpos : 0 < ρ x₀)
    (hsupp : ∀ k, ∃ b, IsSupportingEllipsoid κ S (ρ_seq k) (u k) (m k) b) :
    IsSupportingEllipsoid κ S ρ x₀ m₀ (ρ x₀ * (1 - κ * ⟪(m₀ : EuclideanSpace ℝ (Fin n)),
      (x₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ)) := by
  choose b hb using hsupp
  let b₀ : ℝ := ρ x₀ * (1 - κ * ⟪(m₀ : EuclideanSpace ℝ (Fin n)),
    (x₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ)
  have hden₀_pos := one_sub_mul_inner_pos_of_neg_one_lt_unit hκ₁ hκ₂ m₀ x₀
  have hm_coe : Tendsto (fun k ↦ (m k : EuclideanSpace ℝ (Fin n))) atTop
      (𝓝 (m₀ : EuclideanSpace ℝ (Fin n))) := continuous_subtype_val.continuousAt.tendsto.comp hm
  have hu_coe : Tendsto (fun k ↦ (u k : EuclideanSpace ℝ (Fin n))) atTop
      (𝓝 (x₀ : EuclideanSpace ℝ (Fin n))) := continuous_subtype_val.continuousAt.tendsto.comp hu
  have hb_tendsto : Tendsto b atTop (𝓝 b₀) := (funext fun k ↦
    supporting_ellipsoid_b_eq hκ₁ hκ₂ (hb k)) ▸ hpt_x₀.mul (tendsto_const_nhds.sub
    (tendsto_const_nhds.mul (hm_coe.inner hu_coe)))
  refine ⟨mul_pos hpos hden₀_pos, ?_, fun x hx ↦ ?_⟩
  · rw [ellipsoidRadius_def, mul_div_cancel_right₀ _ hden₀_pos.ne']
  · exact le_of_tendsto_of_tendsto (hpt_S x hx) (hb_tendsto.div (tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (hm_coe.inner tendsto_const_nhds)))
      (one_sub_mul_inner_pos_of_neg_one_lt_unit hκ₁ hκ₂ m₀ x).ne')
      (Eventually.of_forall fun k ↦ (hb k).2.2 x hx)

/-- For any `m ∈ Sstar`, the singleton trace set `ellipsoidTraceMap κ S Sstar ρ {m}` is closed
whenever `S` is closed and `-1 < κ < 0`. -/
theorem isClosed_ellipsoidTraceMap_singleton {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S Sstar : Set (UnitSphere n)} (hS : IsClosed S) {ρ : UnitSphere n → ℝ}
    (hρ : IsEllipsoidRefractor κ S Sstar ρ) {m : UnitSphere n} (hm : m ∈ Sstar) :
    IsClosed (ellipsoidTraceMap κ S Sstar ρ {m}) := by
  refine IsSeqClosed.isClosed fun u x₀ hu hx₀ ↦ ?_
  have hx₀S : x₀ ∈ S := hS.isSeqClosed (fun k ↦ (hu k).1) hx₀
  have hpt_x₀ : Tendsto (fun k ↦ ρ (u k)) atTop (𝓝 (ρ x₀)) := (hρ.1 x₀ hx₀S).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx₀
      (Eventually.of_forall fun k ↦ (hu k).1))
  exact mem_ellipsoidTraceMap_iff.mpr ⟨hx₀S, m, mem_singleton m, hm, _,
    isSupportingEllipsoid_of_tendsto hκ₁ hκ₂ hx₀ tendsto_const_nhds hpt_x₀
      (fun _ _ ↦ tendsto_const_nhds) (isEllipsoidRefractor_pos hκ₁ hκ₂ hρ hx₀S) fun k ↦ by
        obtain ⟨_, m', hm', hmN⟩ := hu k
        rw [mem_singleton_iff] at hm'
        exact (hm' ▸ hmN).2⟩

/-- Complement inclusion for the trace map: `S \ T_Γ(F) ⊆ T_Γ(Sstar \ F)`. -/
theorem compl_ellipsoidTraceMap_subset {n : ℕ} {κ : ℝ} {S Sstar : Set (UnitSphere n)}
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) (F : Set (UnitSphere n)) :
    S \ ellipsoidTraceMap κ S Sstar ρ F ⊆ ellipsoidTraceMap κ S Sstar ρ (Sstar \ F) := by
  rintro x ⟨hxS, hxF⟩
  obtain ⟨m, hmSstar, b, hb⟩ := hρ.2 x hxS
  exact ⟨hxS, m, ⟨hmSstar, fun hmF ↦ hxF ⟨hxS, m, hmF, hmSstar, b, hb⟩⟩, hmSstar, b, hb⟩

/-- Image of a compact set under `ellipsoidTraceMap κ S Sstar ρ` is compact when `S` is compact
and `Sstar` is closed. -/
theorem isCompact_ellipsoidTraceMap_of_isCompact {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S Sstar K : Set (UnitSphere n)} (hS : IsCompact S) (hSstar : IsClosed Sstar)
    (hK : IsCompact K) {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) :
    IsCompact (ellipsoidTraceMap κ S Sstar ρ K) := by
  refine IsCompact.of_isClosed_subset hS ?_ (ellipsoidTraceMap_subset κ S Sstar ρ K)
  refine IsSeqClosed.isClosed fun u x₀ hu hx₀ ↦ ?_
  have hx₀S : x₀ ∈ S := hS.isClosed.isSeqClosed (fun k ↦ (hu k).1) hx₀
  choose m hmK hmN using fun k ↦ (hu k).2
  obtain ⟨m₀, hm₀K, φ, hφ_mono, hmφ⟩ := hK.isSeqCompact hmK
  have huφ : Tendsto (u ∘ φ) atTop (𝓝 x₀) := hx₀.comp hφ_mono.tendsto_atTop
  have hpt_x₀ : Tendsto (fun j ↦ ρ (u (φ j))) atTop (𝓝 (ρ x₀)) := (hρ.1 x₀ hx₀S).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ huφ
      (Eventually.of_forall fun j ↦ (hu (φ j)).1))
  exact ⟨hx₀S, m₀, hm₀K, hSstar.isSeqClosed (fun j ↦ (hmN (φ j)).1) hmφ, _,
    isSupportingEllipsoid_of_tendsto hκ₁ hκ₂ huφ hmφ hpt_x₀ (fun _ _ ↦ tendsto_const_nhds)
      (isEllipsoidRefractor_pos hκ₁ hκ₂ hρ hx₀S) (fun j ↦ (hmN (φ j)).2)⟩

/-- The σ-algebra on `Sstar` of sets whose trace under `ellipsoidTraceMap κ S Sstar ρ` is
`NullMeasurableSet` with respect to `sphereMeasure n`. -/
@[instance_reducible]
def ellipsoidTraceSigmaAlgebra {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hbd : sphereMeasure n (S \ interior S) = 0)
    (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) :
    MeasurableSpace Sstar where
  MeasurableSet' F :=
    NullMeasurableSet (ellipsoidTraceMap κ S Sstar ρ (Subtype.val '' F)) (sphereMeasure n)
  measurableSet_empty := by simp
  measurableSet_compl F hF := by
    have him : Subtype.val '' Fᶜ = Sstar \ Subtype.val '' F := by
      ext m
      exact ⟨by rintro ⟨⟨m, hmS⟩, hmF, rfl⟩; exact ⟨hmS, fun ⟨⟨_, _⟩, h1, h2⟩ ↦
        hmF (by cases Subtype.ext h2; exact h1)⟩, by rintro ⟨hmS, hmF⟩; exact ⟨⟨m, hmS⟩,
        fun hm' ↦ hmF ⟨⟨m, hmS⟩, hm', rfl⟩, rfl⟩⟩
    rw [him]
    have hsplit : ellipsoidTraceMap κ S Sstar ρ (Sstar \ Subtype.val '' F) =
        (S \ ellipsoidTraceMap κ S Sstar ρ (Subtype.val '' F)) ∪
          (ellipsoidTraceMap κ S Sstar ρ (Sstar \ Subtype.val '' F) ∩
            ellipsoidTraceMap κ S Sstar ρ (Subtype.val '' F)) := by
      ext x
      refine ⟨fun hx ↦ ?_,
        fun hx ↦ hx.elim (fun h ↦ compl_ellipsoidTraceMap_subset hρ _ h) (fun h ↦ h.1)⟩
      by_cases hxA : x ∈ ellipsoidTraceMap κ S Sstar ρ (Subtype.val '' F)
      · exact Or.inr ⟨hx, hxA⟩
      · exact Or.inl ⟨hx.1, hxA⟩
    rw [hsplit]
    exact (hS.isClosed.measurableSet.nullMeasurableSet.diff hF).union
      (NullMeasurableSet.of_null (measure_mono_null
        (ellipsoidTraceMap_inter_sdiff_subset_singularSet κ S Sstar ρ disjoint_sdiff_self_left)
        (sphereMeasure_ellipsoidSingularSet_eq_zero hκ₁ hκ₂ hS hbd hadm hρ)))
  measurableSet_iUnion F hF := by
    rw [Set.image_iUnion, ellipsoidTraceMap_iUnion]
    exact NullMeasurableSet.iUnion hF

theorem ellipsoidTraceSigmaAlgebra_measurableSet_iff {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) {S Sstar : Set (UnitSphere n)} (hS : IsCompact S)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) (F : Set Sstar) :
    @MeasurableSet Sstar (ellipsoidTraceSigmaAlgebra hκ₁ hκ₂ hS hbd hadm hρ) F ↔
      NullMeasurableSet (ellipsoidTraceMap κ S Sstar ρ (Subtype.val '' F)) (sphereMeasure n) :=
  Iff.rfl

/-- Every Borel subset of `Sstar` belongs to `ellipsoidTraceSigmaAlgebra`. -/
theorem borel_le_ellipsoidTraceSigmaAlgebra {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hSstar : IsClosed Sstar)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) :
    borel Sstar ≤ ellipsoidTraceSigmaAlgebra hκ₁ hκ₂ hS hbd hadm hρ := by
  rw [borel_eq_generateFrom_isClosed]
  refine MeasurableSpace.generateFrom_le fun K hK ↦ ?_
  rw [ellipsoidTraceSigmaAlgebra_measurableSet_iff]
  have him := hSstar.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hK
  exact (isCompact_ellipsoidTraceMap_of_isCompact hκ₁ hκ₂ hS hSstar
    him.isCompact hρ).isClosed.measurableSet.nullMeasurableSet

/-- Subtype σ-algebra on `Sstar` of subsets `F : Set Sstar` whose trace
`ellipsoidTraceMap κ S Sstar ρ (Subtype.val '' F)` is `NullMeasurableSet` for `sphereMeasure n`. -/
@[instance_reducible]
def ellipsoidTraceSubtypeSigmaAlgebra {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hbd : sphereMeasure n (S \ interior S) = 0)
    (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) :
    MeasurableSpace Sstar :=
  ellipsoidTraceSigmaAlgebra hκ₁ hκ₂ hS hbd hadm hρ

theorem ellipsoidTraceSubtypeSigmaAlgebra_measurableSet_iff {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) {S Sstar : Set (UnitSphere n)} (hS : IsCompact S)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) (F : Set Sstar) :
    @MeasurableSet Sstar (ellipsoidTraceSubtypeSigmaAlgebra hκ₁ hκ₂ hS hbd hadm hρ) F ↔
      NullMeasurableSet (ellipsoidTraceMap κ S Sstar ρ (Subtype.val '' F)) (sphereMeasure n) :=
  Iff.rfl

/-- Every Borel subset of `Sstar` belongs to `ellipsoidTraceSubtypeSigmaAlgebra`. -/
theorem borel_le_ellipsoidTraceSubtypeSigmaAlgebra {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hSstar : IsClosed Sstar)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) :
    borel Sstar ≤ ellipsoidTraceSubtypeSigmaAlgebra hκ₁ hκ₂ hS hbd hadm hρ :=
  borel_le_ellipsoidTraceSigmaAlgebra hκ₁ hκ₂ hS hSstar hbd hadm hρ

/-- For every Borel set `F : Set (UnitSphere n)`, `ellipsoidTraceMap κ S Sstar ρ F` is
`NullMeasurableSet` with respect to `sphereMeasure n`. -/
theorem measurableSet_ellipsoidTraceMap_of_borel {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S Sstar : Set (UnitSphere n)} (hS : IsCompact S) (hSstar : IsClosed Sstar)
    (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) {F : Set (UnitSphere n)}
    (hF : MeasurableSet F) : NullMeasurableSet (ellipsoidTraceMap κ S Sstar ρ F)
      (sphereMeasure n) := by
  have hborel : @MeasurableSet Sstar (borel Sstar) (Subtype.val ⁻¹' F) := by
    rw [← BorelSpace.measurable_eq (α := Sstar)]
    exact hF.preimage continuous_subtype_val.measurable
  have hm := borel_le_ellipsoidTraceSigmaAlgebra hκ₁ hκ₂ hS hSstar hbd hadm hρ _ hborel
  rwa [ellipsoidTraceSigmaAlgebra_measurableSet_iff, Subtype.image_preimage_coe,
    Set.inter_comm Sstar F, ellipsoidTraceMap_inter_target] at hm

/-- Convergence of supporting semi-ellipsoid points `z_k ∈ E(m_k, b_k)` and their Cartesian and
unit normals. -/
theorem tendsto_ellipsoid_and_normal {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {m : ℕ → UnitSphere n} {m₀ : UnitSphere n} (hm : Tendsto m atTop (𝓝 m₀)) {b : ℕ → ℝ} {b₀ : ℝ}
    (hb₀ : 0 < b₀) (hb : Tendsto b atTop (𝓝 b₀)) {z : ℕ → EuclideanSpace ℝ (Fin n)}
    {z₀ : EuclideanSpace ℝ (Fin n)} (hz : Tendsto z atTop (𝓝 z₀))
    (hz_mem : ∀ k, ‖z k‖ - κ * ⟪(m k : EuclideanSpace ℝ (Fin n)), z k⟫_ℝ = b k) :
    (‖z₀‖ - κ * ⟪(m₀ : EuclideanSpace ℝ (Fin n)), z₀⟫_ℝ = b₀) ∧ z₀ ≠ 0 ∧
      Tendsto (fun k ↦ ellipsoidNormal κ (m k) (z k)) atTop (𝓝 (ellipsoidNormal κ m₀ z₀)) ∧
      Tendsto (fun k ↦ ‖ellipsoidNormal κ (m k) (z k)‖⁻¹ • ellipsoidNormal κ (m k) (z k))
        atTop (𝓝 (‖ellipsoidNormal κ m₀ z₀‖⁻¹ • ellipsoidNormal κ m₀ z₀)) := by
  have hm_coe : Tendsto (fun k ↦ (m k : EuclideanSpace ℝ (Fin n))) atTop
      (𝓝 (m₀ : EuclideanSpace ℝ (Fin n))) := continuous_subtype_val.continuousAt.tendsto.comp hm
  have hlim_eq : ‖z₀‖ - κ * ⟪(m₀ : EuclideanSpace ℝ (Fin n)), z₀⟫_ℝ = b₀ := tendsto_nhds_unique
    (hz.norm.sub (tendsto_const_nhds.mul (hm_coe.inner hz))) (by simpa only [hz_mem] using hb)
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, inner_zero_right, mul_zero, sub_zero] at hlim_eq
    linarith
  have hnorm_tendsto : Tendsto (fun k ↦ ellipsoidNormal κ (m k) (z k)) atTop
      (𝓝 (ellipsoidNormal κ m₀ z₀)) :=
    ((hz.norm.inv₀ (norm_ne_zero_iff.mpr hz₀_ne)).smul hz).sub (tendsto_const_nhds.smul hm_coe)
  exact ⟨hlim_eq, hz₀_ne, hnorm_tendsto, (hnorm_tendsto.norm.inv₀ (norm_ne_zero_iff.mpr
    (ellipsoidNormal_ne_zero hκ₂ hκ₁.ne' m₀ hz₀_ne))).smul hnorm_tendsto⟩

/-- Convergence of semi-ellipsoids `semiEllipsoid κ (m k) (b k)` and their Cartesian and unit
normals under convergence of directions, positive focal parameters, and points. -/
theorem tendsto_semiEllipsoid_and_normal {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {m : ℕ → UnitSphere n} {m₀ : UnitSphere n} (hm : Tendsto m atTop (𝓝 m₀)) {b : ℕ → ℝ} {b₀ : ℝ}
    (hb₀ : 0 < b₀) (hb : Tendsto b atTop (𝓝 b₀)) {z : ℕ → EuclideanSpace ℝ (Fin n)}
    {z₀ : EuclideanSpace ℝ (Fin n)} (hz : Tendsto z atTop (𝓝 z₀))
    (hz_mem : ∀ k, z k ∈ semiEllipsoid κ (m k) (b k)) :
    z₀ ∈ semiEllipsoid κ m₀ b₀ ∧
      Tendsto (fun k ↦ ellipsoidNormal κ (m k) (z k)) atTop (𝓝 (ellipsoidNormal κ m₀ z₀)) ∧
      Tendsto (fun k ↦ ‖ellipsoidNormal κ (m k) (z k)‖⁻¹ • ellipsoidNormal κ (m k) (z k))
        atTop (𝓝 (‖ellipsoidNormal κ m₀ z₀‖⁻¹ • ellipsoidNormal κ m₀ z₀)) := by
  obtain ⟨hlim_eq, hz₀_ne, hnorm_tendsto, hunit_norm_tendsto⟩ :=
    tendsto_ellipsoid_and_normal hκ₁ hκ₂ hm hb₀ hb hz fun k ↦ (hz_mem k).2.1
  have hm_coe : Tendsto (fun k ↦ (m k : EuclideanSpace ℝ (Fin n))) atTop
      (𝓝 (m₀ : EuclideanSpace ℝ (Fin n))) := continuous_subtype_val.continuousAt.tendsto.comp hm
  have hunit_lim : Tendsto (fun k ↦ ‖z k‖⁻¹ • z k) atTop (𝓝 (‖z₀‖⁻¹ • z₀)) :=
    (hz.norm.inv₀ (norm_ne_zero_iff.mpr hz₀_ne)).smul hz
  have hz₀_ineq : κ ≤ ⟪‖z₀‖⁻¹ • z₀, (m₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hunit_lim.inner hm_coe) fun k ↦ (hz_mem k).2.2
  exact ⟨⟨hz₀_ne, hlim_eq, hz₀_ineq⟩, hnorm_tendsto, hunit_norm_tendsto⟩

/-- Polar-coordinate corollary of `tendsto_ellipsoid_and_normal`. -/
theorem tendsto_ellipsoid_and_normal_of_eq_ellipsoidRadius {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) {m x : ℕ → UnitSphere n} {m₀ : UnitSphere n} (hm : Tendsto m atTop (𝓝 m₀))
    {b : ℕ → ℝ} {b₀ : ℝ} (hb_pos : ∀ k, 0 < b k) (hb₀ : 0 < b₀) (hb : Tendsto b atTop (𝓝 b₀))
    {z₀ : EuclideanSpace ℝ (Fin n)} (hz : Tendsto (fun k ↦ ellipsoidRadius κ (m k) (b k) (x k) •
      (x k : EuclideanSpace ℝ (Fin n))) atTop (𝓝 z₀)) :
    (‖z₀‖ - κ * ⟪(m₀ : EuclideanSpace ℝ (Fin n)), z₀⟫_ℝ = b₀) ∧ z₀ ≠ 0 ∧
      Tendsto (fun k ↦ ellipsoidNormal κ (m k) (ellipsoidRadius κ (m k) (b k) (x k) •
          (x k : EuclideanSpace ℝ (Fin n)))) atTop (𝓝 (ellipsoidNormal κ m₀ z₀)) ∧
      Tendsto (fun k ↦ ‖ellipsoidNormal κ (m k) (ellipsoidRadius κ (m k) (b k) (x k) •
            (x k : EuclideanSpace ℝ (Fin n)))‖⁻¹ • ellipsoidNormal κ (m k)
          (ellipsoidRadius κ (m k) (b k) (x k) • (x k : EuclideanSpace ℝ (Fin n))))
        atTop (𝓝 (‖ellipsoidNormal κ m₀ z₀‖⁻¹ • ellipsoidNormal κ m₀ z₀)) :=
  tendsto_ellipsoid_and_normal hκ₁ hκ₂ hm hb₀ hb hz fun k ↦
    (norm_sub_mul_inner_eq_of_eq_ellipsoidRadius hκ₁ hκ₂ (hb_pos k) rfl).2

/-- Uniform limit of uniformly positively lower-bounded ellipsoid refractors is an ellipsoid
refractor. -/
theorem isEllipsoidRefractor_of_tendstoUniformlyOn {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S Sstar : Set (UnitSphere n)} (hSstar : IsClosed Sstar) {ρ_seq : ℕ → UnitSphere n → ℝ}
    {ρ : UnitSphere n → ℝ} {a₁ : ℝ} (ha₁ : 0 < a₁) (hbound : ∀ k, ∀ x ∈ S, a₁ ≤ ρ_seq k x)
    (hrefr : ∀ k, IsEllipsoidRefractor κ S Sstar (ρ_seq k))
    (htend : TendstoUniformlyOn ρ_seq ρ atTop S) : IsEllipsoidRefractor κ S Sstar ρ := by
  refine ⟨htend.continuousOn (Frequently.of_forall fun k ↦ (hrefr k).1), fun x₀ hx₀ ↦ ?_⟩
  choose m hmSstar hsupp using fun k ↦ (hrefr k).2 x₀ hx₀
  obtain ⟨m₀, hm₀Sstar, φ, hφ_mono, hmφ⟩ := hSstar.isCompact.isSeqCompact hmSstar
  have hpt : ∀ x ∈ S, Tendsto (fun j ↦ ρ_seq (φ j) x) atTop (𝓝 (ρ x)) :=
    fun x hx ↦ (htend.tendsto_at hx).comp hφ_mono.tendsto_atTop
  exact ⟨m₀, hm₀Sstar, _, isSupportingEllipsoid_of_tendsto hκ₁ hκ₂ tendsto_const_nhds hmφ
    (hpt x₀ hx₀) hpt (lt_of_lt_of_le ha₁ (ge_of_tendsto (htend.tendsto_at hx₀)
      (Eventually.of_forall fun k ↦ hbound k x₀ hx₀))) (fun j ↦ hsupp (φ j))⟩

/-- Upper semicontinuity of trace sets under pointwise convergence onto compact `K ⊆ Sstar`. -/
theorem limsup_ellipsoidTraceMap_subset_of_tendsto {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S Sstar K : Set (UnitSphere n)} (hK : IsCompact K) (hK_sub : K ⊆ Sstar)
    {ρ_seq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    (hpt : ∀ x ∈ S, Tendsto (fun k ↦ ρ_seq k x) atTop (𝓝 (ρ x)))
    (hρ_pos : ∀ x ∈ S, 0 < ρ x) :
    Filter.limsup (fun k ↦ ellipsoidTraceMap κ S Sstar (ρ_seq k) K) atTop ⊆
      ellipsoidTraceMap κ S Sstar ρ K := by
  intro x₀ hx₀
  rw [Filter.mem_limsup_iff_frequently_mem] at hx₀
  obtain ⟨φ, hφ_tend, hφ_mem⟩ := Filter.exists_seq_forall_of_frequently hx₀
  choose m hmK hmN using fun j ↦ (hφ_mem j).2
  obtain ⟨m₀, hm₀K, ψ, hψ_mono, hmψ⟩ := hK.isSeqCompact hmK
  have hpt_sub : ∀ x ∈ S, Tendsto (fun i ↦ ρ_seq (φ (ψ i)) x) atTop (𝓝 (ρ x)) :=
    fun x hx ↦ (hpt x hx).comp (hφ_tend.comp hψ_mono.tendsto_atTop)
  exact ⟨(hφ_mem 0).1, m₀, hm₀K, hK_sub hm₀K, _, isSupportingEllipsoid_of_tendsto hκ₁ hκ₂
    tendsto_const_nhds hmψ (hpt_sub x₀ (hφ_mem 0).1) hpt_sub (hρ_pos x₀ (hφ_mem 0).1)
    (fun i ↦ (hmN (ψ i)).2)⟩

/-- Upper semicontinuity of trace sets onto a compact target set `K ⊆ Sstar` under uniform
convergence of uniformly positively lower-bounded refractors. -/
theorem limsup_ellipsoidTraceMap_subset {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S Sstar K : Set (UnitSphere n)} (hK : IsCompact K) (hK_sub : K ⊆ Sstar)
    {ρ_seq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ} {a₁ : ℝ} (ha₁ : 0 < a₁)
    (hbound : ∀ k, ∀ x ∈ S, a₁ ≤ ρ_seq k x) (htend : TendstoUniformlyOn ρ_seq ρ atTop S) :
    Filter.limsup (fun k ↦ ellipsoidTraceMap κ S Sstar (ρ_seq k) K) atTop ⊆
      ellipsoidTraceMap κ S Sstar ρ K :=
  limsup_ellipsoidTraceMap_subset_of_tendsto hκ₁ hκ₂ hK hK_sub (fun _ hx ↦ htend.tendsto_at hx)
    (fun x hx ↦ lt_of_lt_of_le ha₁ (ge_of_tendsto (htend.tendsto_at hx)
      (Eventually.of_forall fun k ↦ hbound k x hx)))

/-- Lower semicontinuity of trace sets up to the singular set of `ρ` for relatively open subsets
`G` of `Sstar`. -/
theorem ellipsoidTraceMap_subset_liminf_union_singular {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) {S Sstar G : Set (UnitSphere n)} (hSstar : IsClosed Sstar)
    (hG_open : IsOpen (Subtype.val ⁻¹' G : Set Sstar)) {ρ_seq : ℕ → UnitSphere n → ℝ}
    {ρ : UnitSphere n → ℝ} {a₁ : ℝ} (ha₁ : 0 < a₁) (hbound : ∀ k, ∀ x ∈ S, a₁ ≤ ρ_seq k x)
    (hrefr : ∀ k, IsEllipsoidRefractor κ S Sstar (ρ_seq k))
    (htend : TendstoUniformlyOn ρ_seq ρ atTop S) :
    ellipsoidTraceMap κ S Sstar ρ G ⊆
      Filter.liminf (fun k ↦ ellipsoidTraceMap κ S Sstar (ρ_seq k) G) atTop ∪
        ellipsoidSingularSet κ S Sstar ρ := by
  intro x hx
  by_cases hxE : x ∈ ellipsoidSingularSet κ S Sstar ρ
  · exact Or.inr hxE
  · refine Or.inl ?_
    rw [Filter.mem_liminf_iff_eventually_mem]
    have hK_closed : IsClosed (Sstar \ G) := by
      have h1 : IsClosed (Subtype.val ⁻¹' (Sstar \ G) : Set Sstar) :=
        (show (Subtype.val ⁻¹' (Sstar \ G) : Set Sstar) = (Subtype.val ⁻¹' G : Set Sstar)ᶜ by
          ext m; simp) ▸ hG_open.isClosed_compl
      have h2 : Subtype.val '' (Subtype.val ⁻¹' (Sstar \ G) : Set Sstar) = Sstar \ G := by
        rw [Subtype.image_preimage_coe]
        exact Set.inter_eq_right.mpr Set.sdiff_subset
      exact h2 ▸ hSstar.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp h1
    have hnot_compl : x ∉ ellipsoidTraceMap κ S Sstar ρ (Sstar \ G) := by
      rintro ⟨_, m₂, hm₂SG, hm₂N⟩
      rcases hx with ⟨hxS, m₁, hm₁G, hm₁N⟩
      exact hxE ⟨hxS, m₁, hm₁N, m₂, hm₂N, fun h_eq ↦ hm₂SG.2 (h_eq ▸ hm₁G)⟩
    have hnot_limsup :
        x ∉ Filter.limsup (fun k ↦ ellipsoidTraceMap κ S Sstar (ρ_seq k) (Sstar \ G)) atTop :=
      fun hx_ls ↦ hnot_compl (limsup_ellipsoidTraceMap_subset hκ₁ hκ₂ hK_closed.isCompact
        Set.sdiff_subset ha₁ hbound htend hx_ls)
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] at hnot_limsup
    filter_upwards [hnot_limsup] with k hk
    by_contra hxG
    exact hk (compl_ellipsoidTraceMap_subset (hrefr k) G ⟨hx.1, hxG⟩)

/-! ### Section 4.2: Fresnel Coefficient Bounds, Continuity, and Convergence -/

private lemma fresnelBoundNegOneLt_lt_one_of_pos {κ σ ε : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    (hσ : 0 < σ) (hε : 0 < ε) : fresnelBoundNegOneLt κ σ ε < 1 := by
  let t : ℝ := κ + ε
  have ht_gt : κ < t := by dsimp [t]; linarith
  have hkt : κ * t < 1 := by have : κ * t < κ * κ := mul_lt_mul_of_neg_left ht_gt hκ₂; nlinarith
  have hdenP : 0 < σ - κ + (1 - κ * σ) * t := by
    have : 0 < 1 - κ * σ := by nlinarith
    nlinarith [show 0 < 1 - κ ^ 2 by nlinarith]
  have hdenQ : 0 < 1 - κ * σ + (σ - κ) * t := by nlinarith [show 0 < 1 - κ ^ 2 by nlinarith]
  have hp_lt : fresnelP κ σ t < 1 := by rw [fresnelP_def, div_lt_one hdenP]; linarith
  have hp_gt : -1 < fresnelP κ σ t := by rw [fresnelP_def, lt_div_iff₀ hdenP]; nlinarith
  have hq_lt : fresnelQ κ σ t < 1 := by rw [fresnelQ_def, div_lt_one hdenQ]; nlinarith
  have hq_gt : -1 < fresnelQ κ σ t := by rw [fresnelQ_def, lt_div_iff₀ hdenQ]; nlinarith
  have hratio : ((σ - 1) / (σ + 1)) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (sq_pos_of_pos (by linarith))]; nlinarith
  rw [fresnelBoundNegOneLt_def]
  exact max_lt (max_lt (by nlinarith) (by nlinarith)) hratio

private lemma fresnelTransmit_nonneg_of_mem_Icc {κ σ α β t : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) (ht : t ∈ Set.Icc κ 1) :
    0 ≤ fresnelTransmit κ σ α β t := by
  have hκ_ne : κ ≠ 1 := by linarith
  have hk_le : κ ≤ 1 := ht.1.trans ht.2
  have hp_lo := fresnelP_one hκ_ne ▸
    (fresnelP_strictAntiOn_neg_one_lt hκ₁ hκ₂ hσ).antitoneOn ht ⟨hk_le, le_rfl⟩ ht.2
  have hp_hi := fresnelP_self hκ₁ hκ₂ hσ ▸
    (fresnelP_strictAntiOn_neg_one_lt hκ₁ hκ₂ hσ).antitoneOn ⟨le_rfl, hk_le⟩ ht ht.1
  have hq_lo := fresnelQ_one hκ_ne ▸
    (fresnelQ_strictAntiOn_neg_one_lt hκ₁ hκ₂ hσ).antitoneOn ht ⟨hk_le, le_rfl⟩ ht.2
  have hq_hi := fresnelQ_self hκ₁ hκ₂ ▸
    (fresnelQ_strictAntiOn_neg_one_lt hκ₁ hκ₂ hσ).antitoneOn ⟨le_rfl, hk_le⟩ ht ht.1
  have : -1 ≤ (σ - 1) / (σ + 1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have : -1 ≤ -(σ - 1) / (σ + 1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hp_sq : (fresnelP κ σ t) ^ 2 ≤ 1 := by nlinarith
  have hq_sq : (fresnelQ κ σ t) ^ 2 ≤ 1 := by nlinarith
  rw [fresnelTransmit_def, fresnelReflect_def]
  linarith [(add_le_add (mul_le_mul_of_nonneg_left hp_sq hα)
    (mul_le_mul_of_nonneg_left hq_sq hβ)).trans_eq (by linarith : α * 1 + β * 1 = 1)]

/-- Nonnegativity of `ellipsoidFresnelTransmit` at any point `x ∈ S` under admissibility
`κ ≤ ⟪x, m⟫_ℝ`. -/
theorem ellipsoidFresnelTransmit_nonneg_of_mem {n : ℕ} {κ σ α β : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) {x : UnitSphere n}
    (hx : x ∈ S) : 0 ≤ ellipsoidFresnelTransmit κ σ α β S Sstar ρ x :=
  ellipsoidFresnelTransmit_def .. ▸ fresnelTransmit_nonneg_of_mem_Icc hκ₁ hκ₂ hσ hα hβ hαβ
    ⟨hadm x hx _ (ellipsoidDirAt_mem_target hρ hx), inner_unitSphere_le_one' x _⟩

/-- Uniform bounds on the Fresnel reflection and transmission coefficients of an ellipsoid
refractor under `κ + ε ≤ ⟪x, m⟫_ℝ`. -/
theorem ellipsoidFresnel_bounds {n : ℕ} {κ σ ε α β : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    (hε : 0 < ε) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) :
    let C := fresnelBoundNegOneLt κ σ ε
    0 ≤ C ∧ C < 1 ∧ ∀ x ∈ S, ellipsoidFresnelReflect κ σ α β S Sstar ρ x ≤ C ∧
      1 - C ≤ ellipsoidFresnelTransmit κ σ α β S Sstar ρ x ∧
      0 < ellipsoidFresnelTransmit κ σ α β S Sstar ρ x ∧
      ellipsoidFresnelTransmit κ σ α β S Sstar ρ x ≤ 1 := by
  have hC_lt : fresnelBoundNegOneLt κ σ ε < 1 :=
    fresnelBoundNegOneLt_lt_one_of_pos hκ₁ hκ₂ hσ hε
  refine ⟨fresnelBoundNegOneLt_nonneg κ σ ε, hC_lt, fun x hx ↦ ?_⟩
  have ht : _ ∈ Set.Icc (κ + ε) 1 :=
    ⟨hadm x hx _ (ellipsoidDirAt_mem_target hρ hx), inner_unitSphere_le_one' x _⟩
  have h1_sub : 1 - fresnelBoundNegOneLt κ σ ε ≤ ellipsoidFresnelTransmit κ σ α β S Sstar ρ x :=
    ellipsoidFresnelTransmit_def .. ▸
      one_sub_fresnelBoundNegOneLt_le_fresnelTransmit hκ₁ hκ₂ hσ hε hα hβ hαβ ht
  exact ⟨ellipsoidFresnelReflect_def .. ▸
      fresnelReflect_le_fresnelBoundNegOneLt hκ₁ hκ₂ hσ hε hα hβ hαβ ht,
    h1_sub, lt_of_lt_of_le (sub_pos.mpr hC_lt) h1_sub, fresnelTransmit_le_one hα hβ⟩

/-- Strict positivity of `ellipsoidFresnelTransmit` at every `x ∈ S` under `κ + ε ≤ ⟪x, m⟫_ℝ`. -/
theorem ellipsoidFresnelTransmit_pos {n : ℕ} {κ σ ε α β : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    (hε : 0 < ε) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) {x : UnitSphere n}
    (hx : x ∈ S) : 0 < ellipsoidFresnelTransmit κ σ α β S Sstar ρ x :=
  ((ellipsoidFresnel_bounds hκ₁ hκ₂ hε hσ hα hβ hαβ hadm hρ).2.2 x hx).2.2.1

/-- Continuity of the supporting direction map `ellipsoidDirAt` on `S \ ellipsoidSingularSet`. -/
theorem continuousOn_ellipsoidDirAt {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    {S Sstar : Set (UnitSphere n)} (hSstar : IsClosed Sstar) {ρ : UnitSphere n → ℝ}
    (hρ : IsEllipsoidRefractor κ S Sstar ρ) :
    ContinuousOn (ellipsoidDirAt κ S Sstar ρ) (S \ ellipsoidSingularSet κ S Sstar ρ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.mpr fun u x₀ hx₀ ↦
    Filter.tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  let v : ℕ → UnitSphere n := fun k ↦ (u k : UnitSphere n)
  obtain ⟨m₀, hm₀Sstar, ψ, hψ_mono, hmψ⟩ := hSstar.isCompact.isSeqCompact
    (fun j ↦ ellipsoidDirAt_mem_target hρ (u (φ j)).2.1)
  have hv_sub : Tendsto (fun i ↦ v (φ (ψ i))) atTop (𝓝 x₀.1) :=
    ((continuous_subtype_val.continuousAt.tendsto.comp hx₀).comp hφ).comp hψ_mono.tendsto_atTop
  have hpt_x₀ : Tendsto (fun i ↦ ρ (v (φ (ψ i)))) atTop (𝓝 (ρ x₀.1)) :=
    (hρ.1 x₀.1 x₀.2.1).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hv_sub (Eventually.of_forall fun i ↦ (u (φ (ψ i))).2.1))
  have hsupp := isSupportingEllipsoid_of_tendsto hκ₁ hκ₂ hv_sub hmψ hpt_x₀
    (fun _ _ ↦ tendsto_const_nhds) (isEllipsoidRefractor_pos hκ₁ hκ₂ hρ x₀.2.1)
    (fun i ↦ (ellipsoidDirAt_mem_of_isEllipsoidRefractor hρ (u (φ (ψ i))).2.1).2)
  refine ⟨ψ, ?_⟩
  simpa [Function.comp_def, ellipsoidDirAt_eq_of_mem x₀.2 ⟨hm₀Sstar, _, hsupp⟩] using hmψ

/-- Continuity of `ellipsoidFresnelReflect` on `S \ ellipsoidSingularSet κ S Sstar ρ`. -/
theorem continuousOn_ellipsoidFresnelReflect {n : ℕ} {κ σ α β : ℝ} (hκ₁ : -1 < κ) (hκ₂ : κ < 0)
    (hσ : 0 < σ) {S Sstar : Set (UnitSphere n)} (hSstar : IsClosed Sstar) (hadm : ∀ x ∈ S,
      ∀ m ∈ Sstar, κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) :
    ContinuousOn (ellipsoidFresnelReflect κ σ α β S Sstar ρ)
      (S \ ellipsoidSingularSet κ S Sstar ρ) :=
  (continuousOn_fresnelReflect_neg_one_lt hκ₁ hκ₂ hσ).comp
    (continuous_subtype_val.continuousOn.inner (continuous_subtype_val.continuousOn.comp
      (continuousOn_ellipsoidDirAt hκ₁ hκ₂ hSstar hρ) fun _ _ ↦ Set.mem_univ _))
    fun x hx ↦ ⟨hadm x hx.1 _ (ellipsoidDirAt_mem_target hρ hx.1), inner_unitSphere_le_one' x _⟩

/-- Continuity of `ellipsoidFresnelTransmit` on `S \ ellipsoidSingularSet κ S Sstar ρ`. -/
theorem continuousOn_ellipsoidFresnelTransmit {n : ℕ} {κ σ α β : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hσ : 0 < σ) {S Sstar : Set (UnitSphere n)} (hSstar : IsClosed Sstar)
    (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) :
    ContinuousOn (ellipsoidFresnelTransmit κ σ α β S Sstar ρ)
      (S \ ellipsoidSingularSet κ S Sstar ρ) := by
  have hfun : ellipsoidFresnelTransmit κ σ α β S Sstar ρ =
      fun x ↦ 1 - ellipsoidFresnelReflect κ σ α β S Sstar ρ x := by
    ext x; rw [ellipsoidFresnelTransmit_def, ellipsoidFresnelReflect_def, fresnelTransmit_def]
  exact hfun ▸ continuousOn_const.sub
    (continuousOn_ellipsoidFresnelReflect hκ₁ hκ₂ hσ hSstar hadm hρ)

/-- `AEStronglyMeasurable` property of `ellipsoidFresnelReflect` on
`(sphereMeasure n).restrict S`. -/
theorem aestronglyMeasurable_ellipsoidFresnelReflect {n : ℕ} {κ σ α β : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hσ : 0 < σ) {S Sstar : Set (UnitSphere n)} (hS : IsCompact S)
    (hSstar : IsClosed Sstar) (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S,
      ∀ m ∈ Sstar, κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) :
    AEStronglyMeasurable (ellipsoidFresnelReflect κ σ α β S Sstar ρ)
      ((sphereMeasure n).restrict S) := by
  obtain ⟨E', hEE', hE'_meas, hE'_null⟩ := exists_measurable_superset_of_null
    (sphereMeasure_ellipsoidSingularSet_eq_zero hκ₁ hκ₂ hS hbd hadm hρ)
  have hae_set : S \ E' =ᵐ[sphereMeasure n] S := by
    rw [ae_eq_set]
    exact ⟨by rw [show (S \ E') \ S = ∅ by ext x; simp]; exact measure_empty,
      by rw [Set.sdiff_sdiff_right_self]; exact measure_mono_null Set.inter_subset_right hE'_null⟩
  rw [← Measure.restrict_congr_set hae_set]
  exact ((continuousOn_ellipsoidFresnelReflect hκ₁ hκ₂ hσ hSstar hadm hρ).mono
    (Set.sdiff_subset_sdiff_right hEE')).aestronglyMeasurable
    (hS.isClosed.measurableSet.diff hE'_meas)

/-- `AEStronglyMeasurable` property of `ellipsoidFresnelTransmit` on
`(sphereMeasure n).restrict S`. -/
theorem aestronglyMeasurable_ellipsoidFresnelTransmit {n : ℕ} {κ σ α β : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hσ : 0 < σ) {S Sstar : Set (UnitSphere n)} (hS : IsCompact S)
    (hSstar : IsClosed Sstar) (hbd : sphereMeasure n (S \ interior S) = 0) (hadm : ∀ x ∈ S,
      ∀ m ∈ Sstar, κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ : UnitSphere n → ℝ} (hρ : IsEllipsoidRefractor κ S Sstar ρ) :
    AEStronglyMeasurable (ellipsoidFresnelTransmit κ σ α β S Sstar ρ)
      ((sphereMeasure n).restrict S) := by
  obtain ⟨E', hEE', hE'_meas, hE'_null⟩ := exists_measurable_superset_of_null
    (sphereMeasure_ellipsoidSingularSet_eq_zero hκ₁ hκ₂ hS hbd hadm hρ)
  have hae_set : S \ E' =ᵐ[sphereMeasure n] S := by
    rw [ae_eq_set]
    exact ⟨by rw [show (S \ E') \ S = ∅ by ext x; simp]; exact measure_empty,
      by rw [Set.sdiff_sdiff_right_self]; exact measure_mono_null Set.inter_subset_right hE'_null⟩
  rw [← Measure.restrict_congr_set hae_set]
  exact ((continuousOn_ellipsoidFresnelTransmit hκ₁ hκ₂ hσ hSstar hadm hρ).mono
    (Set.sdiff_subset_sdiff_right hEE')).aestronglyMeasurable
    (hS.isClosed.measurableSet.diff hE'_meas)

/-- Full-sequence convergence of Fresnel transmission coefficients at every nonsingular point `y`
of the limit refractor `ρ` under pointwise convergence `ρ_seq k → ρ`. -/
theorem tendsto_ellipsoidFresnelTransmit_of_tendsto {n : ℕ} {κ σ α β : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hσ : 0 < σ) {S Sstar : Set (UnitSphere n)} (hSstar : IsClosed Sstar)
    (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ_seq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    (hρ_seq : ∀ k, IsEllipsoidRefractor κ S Sstar (ρ_seq k))
    (hρ : IsEllipsoidRefractor κ S Sstar ρ)
    (hpt : ∀ x ∈ S, Tendsto (fun k ↦ ρ_seq k x) atTop (𝓝 (ρ x)))
    {y : UnitSphere n} (hy : y ∈ S \ ellipsoidSingularSet κ S Sstar ρ) :
    Tendsto (fun k ↦ ellipsoidFresnelTransmit κ σ α β S Sstar (ρ_seq k) y)
      atTop (𝓝 (ellipsoidFresnelTransmit κ σ α β S Sstar ρ y)) := by
  have hdir : Tendsto (fun k ↦ ellipsoidDirAt κ S Sstar (ρ_seq k) y)
      atTop (𝓝 (ellipsoidDirAt κ S Sstar ρ y)) := by
    refine Filter.tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
    obtain ⟨m₀, hm₀Sstar, ψ, hψ_mono, hmψ⟩ := hSstar.isCompact.isSeqCompact
      (fun j ↦ ellipsoidDirAt_mem_target (hρ_seq (φ j)) hy.1)
    have hpt_sub : ∀ x ∈ S, Tendsto (fun i ↦ ρ_seq (φ (ψ i)) x) atTop (𝓝 (ρ x)) :=
      fun x hx ↦ (hpt x hx).comp (hφ.comp hψ_mono.tendsto_atTop)
    have hsupp := isSupportingEllipsoid_of_tendsto hκ₁ hκ₂ tendsto_const_nhds hmψ
      (hpt_sub y hy.1) hpt_sub (isEllipsoidRefractor_pos hκ₁ hκ₂ hρ hy.1)
      (fun i ↦ (ellipsoidDirAt_mem_of_isEllipsoidRefractor (hρ_seq (φ (ψ i))) hy.1).2)
    exact ⟨ψ, (ellipsoidDirAt_eq_of_mem hy ⟨hm₀Sstar, _, hsupp⟩).symm ▸ hmψ⟩
  have hinner : Tendsto (fun k ↦ ⟪(y : EuclideanSpace ℝ (Fin n)),
      (ellipsoidDirAt κ S Sstar (ρ_seq k) y : EuclideanSpace ℝ (Fin n))⟫_ℝ) atTop
      (𝓝 ⟪(y : EuclideanSpace ℝ (Fin n)),
        (ellipsoidDirAt κ S Sstar ρ y : EuclideanSpace ℝ (Fin n))⟫_ℝ) :=
    tendsto_const_nhds.inner (continuous_subtype_val.continuousAt.tendsto.comp hdir)
  have hcomp := (continuousOn_fresnelTransmit_neg_one_lt hκ₁ hκ₂ hσ (α := α)
    (β := β)).continuousWithinAt ⟨hadm y hy.1 _ (ellipsoidDirAt_mem_target hρ hy.1),
      inner_unitSphere_le_one' y _⟩
  exact hcomp.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinner
    (Eventually.of_forall fun k ↦ ⟨hadm y hy.1 _ (ellipsoidDirAt_mem_target (hρ_seq k) hy.1),
      inner_unitSphere_le_one' y _⟩))

/-- Subsequence convergence corollary off the union of singular sets
`E = ellipsoidSingularSet ρ ∪ ⋃ k, ellipsoidSingularSet (ρ_seq k)`. -/
theorem subseq_tendsto_ellipsoidFresnelTransmit {n : ℕ} {κ σ α β : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hσ : 0 < σ) {S Sstar : Set (UnitSphere n)} (hSstar : IsClosed Sstar)
    (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ_seq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    (hρ_seq : ∀ k, IsEllipsoidRefractor κ S Sstar (ρ_seq k))
    (hρ : IsEllipsoidRefractor κ S Sstar ρ)
    (hpt : ∀ x ∈ S, Tendsto (fun k ↦ ρ_seq k x) atTop (𝓝 (ρ x))) {y : UnitSphere n}
    (hy : y ∈ S \ (ellipsoidSingularSet κ S Sstar ρ ∪
      ⋃ k, ellipsoidSingularSet κ S Sstar (ρ_seq k))) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j ↦ ellipsoidFresnelTransmit κ σ α β S Sstar (ρ_seq (φ j)) y)
        atTop (𝓝 (ellipsoidFresnelTransmit κ σ α β S Sstar ρ y)) :=
  ⟨id, strictMono_id, tendsto_ellipsoidFresnelTransmit_of_tendsto hκ₁ hκ₂ hσ hSstar hadm hρ_seq hρ
    hpt ⟨hy.1, fun h ↦ hy.2 (Or.inl h)⟩⟩

private lemma indicator_one_mem_zero_one {α : Type*} (s : Set α) (y : α) :
    s.indicator (fun _ ↦ (1 : ℝ)) y = 0 ∨ s.indicator (fun _ ↦ (1 : ℝ)) y = 1 := by
  by_cases hy : y ∈ s <;> simp [hy]

private lemma limsup_indicator_mul_eq_of_tendsto {α : Type*} {F : ℕ → Set α} {t : ℕ → ℝ} {t₀ : ℝ}
    {y : α} (ht_nonneg : ∀ k, 0 ≤ t k) (ht_tend : Tendsto t atTop (𝓝 t₀)) :
    Filter.limsup (fun k ↦ (F k).indicator (fun _ ↦ (1 : ℝ)) y * t k) atTop =
      t₀ * Filter.limsup (fun k ↦ (F k).indicator (fun _ ↦ (1 : ℝ)) y) atTop := by
  let χ : ℕ → ℝ := fun k ↦ (F k).indicator (fun _ ↦ (1 : ℝ)) y
  have hχ_nn : ∀ k, 0 ≤ χ k := fun k ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hχ_le : ∀ k, χ k ≤ 1 := fun k ↦ by
    rcases indicator_one_mem_zero_one (F k) y with h | h <;> simp [χ, h]
  have hbdd_χ : atTop.IsBoundedUnder (· ≤ ·) χ := isBoundedUnder_of ⟨1, hχ_le⟩
  have hcobdd_χ : atTop.IsCoboundedUnder (· ≤ ·) χ :=
    ⟨0, fun _ ha ↦ let ⟨k, hk⟩ := (eventually_map.mp ha).exists; (hχ_nn k).trans hk⟩
  obtain ⟨M, -, hM⟩ := ht_tend.bddAbove_range.exists_ge 0
  have hbdd_prod : atTop.IsBoundedUnder (· ≤ ·) (fun k ↦ χ k * t k) := isBoundedUnder_of ⟨M, fun k ↦
    (mul_le_of_le_one_left (ht_nonneg k) (hχ_le k)).trans (hM (t k) (mem_range_self k))⟩
  have hcobdd_prod : atTop.IsCoboundedUnder (· ≤ ·) (fun k ↦ χ k * t k) := ⟨0, fun _ ha ↦
    let ⟨k, hk⟩ := (eventually_map.mp ha).exists; (mul_nonneg (hχ_nn k) (ht_nonneg k)).trans hk⟩
  by_cases hfreq : ∃ᶠ k in atTop, y ∈ F k
  · have hprod_ls : Filter.limsup (fun k ↦ χ k * t k) atTop = t₀ := by
      refine le_antisymm ?_ ?_
      · rw [limsup_le_iff' hcobdd_prod hbdd_prod]
        intro b hb
        filter_upwards [ht_tend.eventually (Iio_mem_nhds hb)] with k hk
        exact (mul_le_of_le_one_left (ht_nonneg k) (hχ_le k)).trans hk.le
      · rw [le_limsup_iff hcobdd_prod hbdd_prod]
        intro b hb
        exact (hfreq.and_eventually (ht_tend.eventually (Ioi_mem_nhds hb))).mono
          fun k ⟨hkF, hkt⟩ ↦ by simpa [χ, hkF] using hkt
    rw [le_antisymm (limsup_le_of_le hcobdd_χ (Eventually.of_forall hχ_le))
        (le_limsup_of_frequently_le (hfreq.mono fun k hk ↦ by simp [χ, hk]) hbdd_χ),
      hprod_ls, mul_one]
  · rw [Filter.not_frequently] at hfreq
    have hχ_ev : χ =ᶠ[atTop] fun _ ↦ (0 : ℝ) := hfreq.mono fun k hk ↦ by simp [χ, hk]
    have hprod_ev : (fun k ↦ χ k * t k) =ᶠ[atTop] fun _ ↦ (0 : ℝ) :=
      hfreq.mono fun k hk ↦ by simp [χ, hk]
    rw [limsup_congr hχ_ev, limsup_congr hprod_ev, limsup_const]; ring

private lemma liminf_indicator_mul_eq_of_tendsto {α : Type*} {F : ℕ → Set α} {t : ℕ → ℝ} {t₀ : ℝ}
    {y : α} (ht_nonneg : ∀ k, 0 ≤ t k) (ht_tend : Tendsto t atTop (𝓝 t₀)) :
    Filter.liminf (fun k ↦ (F k).indicator (fun _ ↦ (1 : ℝ)) y * t k) atTop =
      t₀ * Filter.liminf (fun k ↦ (F k).indicator (fun _ ↦ (1 : ℝ)) y) atTop := by
  let χ : ℕ → ℝ := fun k ↦ (F k).indicator (fun _ ↦ (1 : ℝ)) y
  have hχ_nn : ∀ k, 0 ≤ χ k := fun k ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hχ_le : ∀ k, χ k ≤ 1 := fun k ↦ by
    rcases indicator_one_mem_zero_one (F k) y with h | h <;> simp [χ, h]
  have hbdd_χ : atTop.IsBoundedUnder (· ≥ ·) χ := isBoundedUnder_of ⟨0, hχ_nn⟩
  have hcobdd_χ : atTop.IsCoboundedUnder (· ≥ ·) χ :=
    ⟨1, fun _ ha ↦ let ⟨k, hk⟩ := (eventually_map.mp ha).exists; hk.trans (hχ_le k)⟩
  have hprod_nn : ∀ k, 0 ≤ χ k * t k := fun k ↦ mul_nonneg (hχ_nn k) (ht_nonneg k)
  have hbdd_prod : atTop.IsBoundedUnder (· ≥ ·) (fun k ↦ χ k * t k) :=
    isBoundedUnder_of ⟨0, hprod_nn⟩
  by_cases hev : ∀ᶠ k in atTop, y ∈ F k
  · have hχ_ev : χ =ᶠ[atTop] fun _ ↦ (1 : ℝ) := hev.mono fun k hk ↦ by simp [χ, hk]
    have hprod_ev : (fun k ↦ χ k * t k) =ᶠ[atTop] t := hev.mono fun k hk ↦ by simp [χ, hk]
    rw [liminf_congr hχ_ev, liminf_congr hprod_ev, liminf_const, ht_tend.liminf_eq, mul_one]
  · rw [Filter.not_eventually] at hev
    obtain ⟨M, -, hM⟩ := ht_tend.bddAbove_range.exists_ge 0
    have hcobdd_prod : atTop.IsCoboundedUnder (· ≥ ·) (fun k ↦ χ k * t k) :=
      ⟨M, fun _ ha ↦ let ⟨k, hk⟩ := (eventually_map.mp ha).exists; hk.trans
        ((mul_le_of_le_one_left (ht_nonneg k) (hχ_le k)).trans (hM (t k) (mem_range_self k)))⟩
    rw [le_antisymm (liminf_le_of_frequently_le (hev.mono fun k hk ↦ by simp [χ, hk]) hbdd_χ)
        (le_liminf_of_le hcobdd_χ (Eventually.of_forall hχ_nn)),
      le_antisymm (liminf_le_of_frequently_le (hev.mono fun k hk ↦ by simp [χ, hk]) hbdd_prod)
        (le_liminf_of_le hcobdd_prod (Eventually.of_forall hprod_nn)), mul_zero]

private lemma limsup_ofReal_indicator_mul_eq_of_tendsto {α : Type*} {F : ℕ → Set α} {t : ℕ → ℝ}
    {t₀ : ℝ} {y : α} (ht_tend : Tendsto t atTop (𝓝 t₀)) :
    Filter.limsup (fun k ↦ ENNReal.ofReal ((F k).indicator (fun _ ↦ (1 : ℝ)) y * t k)) atTop =
      ENNReal.ofReal t₀ *
        Filter.limsup (fun k ↦ ENNReal.ofReal ((F k).indicator (fun _ ↦ (1 : ℝ)) y)) atTop := by
  let χ : ℕ → ℝ := fun k ↦ (F k).indicator (fun _ ↦ (1 : ℝ)) y
  have hχ_nn : ∀ k, 0 ≤ χ k := fun k ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hχ_le1 : ∀ k, ENNReal.ofReal (χ k) ≤ 1 := fun k ↦ by
    rcases indicator_one_mem_zero_one (F k) y with h | h <;> · dsimp only [χ]; rw [h]; norm_num
  have ht_enn := ENNReal.tendsto_ofReal ht_tend
  have hmul : ∀ k, ENNReal.ofReal ((F k).indicator (fun _ ↦ (1 : ℝ)) y * t k) =
      ENNReal.ofReal (χ k) * ENNReal.ofReal (t k) := fun k ↦ ENNReal.ofReal_mul (hχ_nn k)
  simp_rw [hmul]
  by_cases hfreq : ∃ᶠ k in atTop, y ∈ F k
  · have hprod_ls : Filter.limsup (fun k ↦ ENNReal.ofReal (χ k) * ENNReal.ofReal (t k)) atTop =
        ENNReal.ofReal t₀ := by
      refine le_antisymm ?_ ?_
      · rw [limsup_le_iff']
        intro b hb
        filter_upwards [ht_enn.eventually (Iio_mem_nhds hb)] with k hk
        exact (mul_le_of_le_one_left' (hχ_le1 k)).trans hk.le
      · rw [le_limsup_iff]
        intro b hb
        exact (hfreq.and_eventually (ht_enn.eventually (Ioi_mem_nhds hb))).mono
          fun k ⟨hkF, hkt⟩ ↦ by dsimp only [χ]; rw [Set.indicator_of_mem hkF]; simpa using hkt
    rw [le_antisymm (limsup_le_of_le (h := Eventually.of_forall hχ_le1))
      (le_limsup_of_frequently_le (hfreq.mono fun k hk ↦ by
        dsimp only [χ]; rw [Set.indicator_of_mem hk]; simp)), hprod_ls, mul_one]
  · rw [Filter.not_frequently] at hfreq
    have hχ_ev : (fun k ↦ ENNReal.ofReal (χ k)) =ᶠ[atTop] fun _ ↦ (0 : ℝ≥0∞) :=
      hfreq.mono fun k hk ↦ by dsimp only [χ]; rw [Set.indicator_of_notMem hk]; simp
    have hprod_ev :
        (fun k ↦ ENNReal.ofReal (χ k) * ENNReal.ofReal (t k)) =ᶠ[atTop] fun _ ↦ (0 : ℝ≥0∞) :=
      hfreq.mono fun k hk ↦ by dsimp only [χ]; rw [Set.indicator_of_notMem hk]; simp
    rw [limsup_congr hχ_ev, limsup_congr hprod_ev, limsup_const, mul_zero]

private lemma liminf_ofReal_indicator_mul_eq_of_tendsto {α : Type*} {F : ℕ → Set α} {t : ℕ → ℝ}
    {t₀ : ℝ} {y : α} (ht_tend : Tendsto t atTop (𝓝 t₀)) :
    Filter.liminf (fun k ↦ ENNReal.ofReal ((F k).indicator (fun _ ↦ (1 : ℝ)) y * t k)) atTop =
      ENNReal.ofReal t₀ *
        Filter.liminf (fun k ↦ ENNReal.ofReal ((F k).indicator (fun _ ↦ (1 : ℝ)) y)) atTop := by
  let χ : ℕ → ℝ := fun k ↦ (F k).indicator (fun _ ↦ (1 : ℝ)) y
  have hχ_nn : ∀ k, 0 ≤ χ k := fun k ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have ht_enn := ENNReal.tendsto_ofReal ht_tend
  have hmul : ∀ k, ENNReal.ofReal ((F k).indicator (fun _ ↦ (1 : ℝ)) y * t k) =
      ENNReal.ofReal (χ k) * ENNReal.ofReal (t k) := fun k ↦ ENNReal.ofReal_mul (hχ_nn k)
  simp_rw [hmul]
  by_cases hev : ∀ᶠ k in atTop, y ∈ F k
  · have hχ_ev : (fun k ↦ ENNReal.ofReal (χ k)) =ᶠ[atTop] fun _ ↦ (1 : ℝ≥0∞) :=
      hev.mono fun k hk ↦ by dsimp only [χ]; rw [Set.indicator_of_mem hk]; simp
    have hprod_ev : (fun k ↦ ENNReal.ofReal (χ k) * ENNReal.ofReal (t k)) =ᶠ[atTop]
        (fun k ↦ ENNReal.ofReal (t k)) :=
      hev.mono fun k hk ↦ by dsimp only [χ]; rw [Set.indicator_of_mem hk]; simp
    rw [liminf_congr hχ_ev, liminf_congr hprod_ev, liminf_const, ht_enn.liminf_eq, mul_one]
  · rw [Filter.not_eventually] at hev
    have hχ_li : Filter.liminf (fun k ↦ ENNReal.ofReal (χ k)) atTop = 0 :=
      le_antisymm (liminf_le_of_frequently_le (hev.mono fun k hk ↦ by
        dsimp only [χ]; rw [Set.indicator_of_notMem hk]; simp)) zero_le
    have hprod_li : Filter.liminf (fun k ↦ ENNReal.ofReal (χ k) * ENNReal.ofReal (t k)) atTop =
        0 := le_antisymm (liminf_le_of_frequently_le (hev.mono fun k hk ↦ by
      dsimp only [χ]; rw [Set.indicator_of_notMem hk]; simp)) zero_le
    rw [hχ_li, hprod_li, mul_zero]

/-- Upper limit interchange `limsup (χ_{F_k}(y) * t_k(y)) = t(y) * limsup χ_{F_k}(y)` in `ℝ`. -/
theorem limsup_indicator_mul_ellipsoidFresnelTransmit {n : ℕ} {κ σ α β : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hSstar : IsClosed Sstar) (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ_seq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    (hρ_seq : ∀ k, IsEllipsoidRefractor κ S Sstar (ρ_seq k)) (hρ : IsEllipsoidRefractor κ S Sstar ρ)
    (hpt : ∀ x ∈ S, Tendsto (fun k ↦ ρ_seq k x) atTop (𝓝 (ρ x))) (F : Set (UnitSphere n))
    {y : UnitSphere n} (hy : y ∈ S \ ellipsoidSingularSet κ S Sstar ρ) :
    Filter.limsup (fun k ↦
      (ellipsoidTraceMap κ S Sstar (ρ_seq k) F).indicator (fun _ ↦ (1 : ℝ)) y *
        ellipsoidFresnelTransmit κ σ α β S Sstar (ρ_seq k) y) atTop =
      ellipsoidFresnelTransmit κ σ α β S Sstar ρ y * Filter.limsup (fun k ↦
        (ellipsoidTraceMap κ S Sstar (ρ_seq k) F).indicator (fun _ ↦ (1 : ℝ)) y) atTop :=
  limsup_indicator_mul_eq_of_tendsto
    (fun k ↦ ellipsoidFresnelTransmit_nonneg_of_mem hκ₁ hκ₂ hσ hα hβ hαβ hadm (hρ_seq k) hy.1)
    (tendsto_ellipsoidFresnelTransmit_of_tendsto hκ₁ hκ₂ hσ hSstar hadm hρ_seq hρ hpt hy)

/-- Lower limit interchange `liminf (χ_{F_k}(y) * t_k(y)) = t(y) * liminf χ_{F_k}(y)` in `ℝ`. -/
theorem liminf_indicator_mul_ellipsoidFresnelTransmit {n : ℕ} {κ σ α β : ℝ} (hκ₁ : -1 < κ)
    (hκ₂ : κ < 0) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    {S Sstar : Set (UnitSphere n)} (hSstar : IsClosed Sstar) (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ_seq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    (hρ_seq : ∀ k, IsEllipsoidRefractor κ S Sstar (ρ_seq k)) (hρ : IsEllipsoidRefractor κ S Sstar ρ)
    (hpt : ∀ x ∈ S, Tendsto (fun k ↦ ρ_seq k x) atTop (𝓝 (ρ x))) (F : Set (UnitSphere n))
    {y : UnitSphere n} (hy : y ∈ S \ ellipsoidSingularSet κ S Sstar ρ) :
    Filter.liminf (fun k ↦
      (ellipsoidTraceMap κ S Sstar (ρ_seq k) F).indicator (fun _ ↦ (1 : ℝ)) y *
        ellipsoidFresnelTransmit κ σ α β S Sstar (ρ_seq k) y) atTop =
      ellipsoidFresnelTransmit κ σ α β S Sstar ρ y * Filter.liminf (fun k ↦
        (ellipsoidTraceMap κ S Sstar (ρ_seq k) F).indicator (fun _ ↦ (1 : ℝ)) y) atTop :=
  liminf_indicator_mul_eq_of_tendsto
    (fun k ↦ ellipsoidFresnelTransmit_nonneg_of_mem hκ₁ hκ₂ hσ hα hβ hαβ hadm (hρ_seq k) hy.1)
    (tendsto_ellipsoidFresnelTransmit_of_tendsto hκ₁ hκ₂ hσ hSstar hadm hρ_seq hρ hpt hy)

/-- `ENNReal.ofReal` form of `limsup_indicator_mul_ellipsoidFresnelTransmit`. -/
theorem limsup_ofReal_indicator_mul_ellipsoidFresnelTransmit {n : ℕ} {κ σ α β : ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) {S Sstar : Set (UnitSphere n)}
    (hSstar : IsClosed Sstar) (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ_seq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    (hρ_seq : ∀ k, IsEllipsoidRefractor κ S Sstar (ρ_seq k)) (hρ : IsEllipsoidRefractor κ S Sstar ρ)
    (hpt : ∀ x ∈ S, Tendsto (fun k ↦ ρ_seq k x) atTop (𝓝 (ρ x))) (F : Set (UnitSphere n))
    {y : UnitSphere n} (hy : y ∈ S \ ellipsoidSingularSet κ S Sstar ρ) :
    Filter.limsup (fun k ↦
      ENNReal.ofReal ((ellipsoidTraceMap κ S Sstar (ρ_seq k) F).indicator (fun _ ↦ (1 : ℝ)) y *
        ellipsoidFresnelTransmit κ σ α β S Sstar (ρ_seq k) y)) atTop =
      ENNReal.ofReal (ellipsoidFresnelTransmit κ σ α β S Sstar ρ y) * Filter.limsup (fun k ↦
        ENNReal.ofReal ((ellipsoidTraceMap κ S Sstar (ρ_seq k) F).indicator (fun _ ↦ (1 : ℝ)) y))
          atTop :=
  limsup_ofReal_indicator_mul_eq_of_tendsto
    (tendsto_ellipsoidFresnelTransmit_of_tendsto hκ₁ hκ₂ hσ hSstar hadm hρ_seq hρ hpt hy)

/-- `ENNReal.ofReal` form of `liminf_indicator_mul_ellipsoidFresnelTransmit`. -/
theorem liminf_ofReal_indicator_mul_ellipsoidFresnelTransmit {n : ℕ} {κ σ α β : ℝ}
    (hκ₁ : -1 < κ) (hκ₂ : κ < 0) (hσ : 0 < σ) {S Sstar : Set (UnitSphere n)}
    (hSstar : IsClosed Sstar) (hadm : ∀ x ∈ S, ∀ m ∈ Sstar,
      κ ≤ ⟪(x : EuclideanSpace ℝ (Fin n)), (m : EuclideanSpace ℝ (Fin n))⟫_ℝ)
    {ρ_seq : ℕ → UnitSphere n → ℝ} {ρ : UnitSphere n → ℝ}
    (hρ_seq : ∀ k, IsEllipsoidRefractor κ S Sstar (ρ_seq k)) (hρ : IsEllipsoidRefractor κ S Sstar ρ)
    (hpt : ∀ x ∈ S, Tendsto (fun k ↦ ρ_seq k x) atTop (𝓝 (ρ x))) (F : Set (UnitSphere n))
    {y : UnitSphere n} (hy : y ∈ S \ ellipsoidSingularSet κ S Sstar ρ) :
    Filter.liminf (fun k ↦
      ENNReal.ofReal ((ellipsoidTraceMap κ S Sstar (ρ_seq k) F).indicator (fun _ ↦ (1 : ℝ)) y *
        ellipsoidFresnelTransmit κ σ α β S Sstar (ρ_seq k) y)) atTop =
      ENNReal.ofReal (ellipsoidFresnelTransmit κ σ α β S Sstar ρ y) * Filter.liminf (fun k ↦
        ENNReal.ofReal ((ellipsoidTraceMap κ S Sstar (ρ_seq k) F).indicator (fun _ ↦ (1 : ℝ)) y))
          atTop :=
  liminf_ofReal_indicator_mul_eq_of_tendsto
    (tendsto_ellipsoidFresnelTransmit_of_tendsto hκ₁ hκ₂ hσ hSstar hadm hρ_seq hρ hpt hy)

end Papers.arxiv_2603_11092
