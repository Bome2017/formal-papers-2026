module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiro Hiranouchi, "Krasner Completions of
   Filtered Bands", arXiv:2609.00820, https://arxiv.org/abs/2609.00820. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2609_00820.FilteredBand
public import Papers.arxiv_2609_00820.ValuedFieldBasic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Valued Fields: Finite-Level Comparison and the Krasner--Linzi Reconstruction Theorem

This module completes the formalization of Section 3.1 (and Equation 1.1) of Toshiro Hiranouchi,
*"Krasner Completions of Filtered Bands"* (`arXiv:2609.00820`), building on `ValuedFieldBasic`:

1. **Finite-level completion comparison (`ValuedField.finiteLevelBandEquiv`,
   `ValuedField.finiteLevelKrasnerEquiv`)**:
   canonical band and Krasner-hyperfield isomorphisms
   $K / U_v^\gamma \xrightarrow{\simeq} \widehat{K} / U_{\widehat{v}}^\gamma$ induced by the dense
   embedding $K \hookrightarrow \widehat{K}$, compatible
   with transitions (`ValuedField.transition_finiteLevelBandEquiv`).
2. **Krasner--Linzi reconstruction theorem (`ValuedField.completeFieldKrasnerEquiv`,
   `ValuedField.krasnerCompletionEquiv`, `ValuedField.krasnerHyperfieldTowerEquiv`)**:
   closedness of all null loci $\mathcal{N}_r(K)$ in the filtration topology, bijectivity of
   $\eta_K^\times : K^\times \to \varprojlim_{\gamma \in \Gamma_{\ge 0}} K^\times / U_v^\gamma$
   for complete valued fields, and the canonical band isomorphisms identifying $\widehat{K}$ with
   $\varprojlim_{\gamma \in \Gamma_{\ge 0}} K / U_v^\gamma$ and
   $\varprojlim_{\gamma \in \Gamma_{\ge 0}} K_\gamma$ (`\label{thm:krasner}`, `\eqref{eq:kras}`).
3. **Concrete non-vacuity witnesses (`ValuedField.laurentSeriesRatKrasnerCompletionEquiv`,
   `ValuedField.ratFuncRatKrasnerCompletionEquiv`,
   `ValuedField.exists_nonDiscrete_valued_krasnerCompletionEquiv`)**:
   explicit instantiations on the non-discrete valued fields `LaurentSeries ℚ` ($\mathbb{Q}((X))$)
   and `RatFunc ℚ` ($\mathbb{Q}(X)$).

## Source correspondence

- Source paper: `band.tex` (`arXiv:2609.00820`)
  - `\eqref{eq:kras}`: `Papers.arxiv_2609_00820.ValuedField.krasnerCompletionEquiv`,
    `Papers.arxiv_2609_00820.ValuedField.krasnerQuotientTower`,
    `Papers.arxiv_2609_00820.ValuedField.krasnerHyperfieldTowerEquiv`.
  - `\label{prop:finite-level-comparison}`:
    `Papers.arxiv_2609_00820.ValuedField.finiteLevelBandEquiv`,
    `Papers.arxiv_2609_00820.ValuedField.transition_finiteLevelBandEquiv`,
    `Papers.arxiv_2609_00820.ValuedField.finiteLevelKrasnerEquiv`.
  - `\label{thm:krasner}`:
    `Papers.arxiv_2609_00820.ValuedField.bandFiltration_topology_le`,
    `Papers.arxiv_2609_00820.ValuedField.isClosed_nullLocus_bandFiltration`,
    `Papers.arxiv_2609_00820.ValuedField.bijective_canonicalUnitsHom_bandFiltration`,
    `Papers.arxiv_2609_00820.ValuedField.completeFieldKrasnerEquiv`,
    `Papers.arxiv_2609_00820.ValuedField.krasnerCompletionEquiv`,
    `Papers.arxiv_2609_00820.ValuedField.krasnerCompletionEquiv_of_coe`.
-/

public section

namespace Papers.arxiv_2609_00820

namespace ValuedField

open MonoidWithZeroHom MonoidWithZeroHom.ValueGroup₀
open scoped Band Topology Valued

universe u v

/-! ### Section 1: Finite-Level Completion Comparison -/

section CompletionQuotientComparison
variable (K : Type u) [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] [hv : Valued K Γ₀]

/-- Finite-level band morphism $K / U_v^\gamma \to \widehat{K} / U_{\widehat{v}}^\gamma$ induced
by `UniformSpace.Completion.coeRingHom : K →+* UniformSpace.Completion K`. -/
noncomputable def finiteLevelBandHom (γ : NonnegValueGroup K) :
    QuotientBand K (bandFiltration K γ) →ᵇ
      QuotientBand (UniformSpace.Completion K) (completionBandFiltration K γ) :=
  QuotientBand.map
    (Band.ofRingHom (UniformSpace.Completion.coeRingHom : K →+* UniformSpace.Completion K))
    fun u hu ↦ by
      rw [completionBandFiltration_apply]
      rw [bandFiltration_apply] at hu
      have hEq :
          (Band.ofRingHom
              (UniformSpace.Completion.coeRingHom : K →+* UniformSpace.Completion K)).unitsMap u =
            Units.map
              (UniformSpace.Completion.coeRingHom : K →+* UniformSpace.Completion K).toMonoidHom
              u :=
        Units.ext (Band.ofRingHom_apply _ (u : K))
      rw [hEq]
      exact (unitsMap_coe_mem_completionUnitSubgroup_iff (K := K)).mpr hu

/-- Forward evaluation of `ValuedField.finiteLevelBandHom` on an orbit class. -/
@[simp, grind =] lemma finiteLevelBandHom_mk (γ : NonnegValueGroup K) (x : K) :
    finiteLevelBandHom K γ (QuotientBand.mk (bandFiltration K γ) x) =
      QuotientBand.mk (completionBandFiltration K γ) (x : UniformSpace.Completion K) := by
  dsimp only [finiteLevelBandHom]
  rw [QuotientBand.map_mk, Band.ofRingHom_apply]
  rfl

/-- `ValuedField.finiteLevelBandHom K γ` is bijective on underlying pointed commutative monoids. -/
theorem finiteLevelBandHom_bijective (γ : NonnegValueGroup K) :
    Function.Bijective (finiteLevelBandHom K γ) := by
  refine ⟨QuotientBand.ind₂ fun a b h ↦ ?_, QuotientBand.ind fun x ↦ ?_⟩
  · rw [finiteLevelBandHom_mk, finiteLevelBandHom_mk] at h
    by_cases ha : a = 0
    · subst ha
      rw [UniformSpace.Completion.coe_zero, map_zero, eq_comm, QuotientBand.mk_eq_zero_iff,
        ← UniformSpace.Completion.coe_zero, UniformSpace.Completion.coe_inj] at h
      subst h; rfl
    · have haC : (a : UniformSpace.Completion K) ≠ 0 := by
        rw [Ne, ← UniformSpace.Completion.coe_zero, UniformSpace.Completion.coe_inj]; exact ha
      have hb : b ≠ 0 := by
        intro hb0; subst hb0
        rw [UniformSpace.Completion.coe_zero, map_zero, QuotientBand.mk_eq_zero_iff] at h
        exact haC h
      rcases QuotientBand.mk_eq_mk_iff.mp h with ⟨w, hw, hbw⟩
      rw [completionBandFiltration_apply] at hw
      let u : Kˣ := (Units.mk0 a ha)⁻¹ * Units.mk0 b hb
      have hbu : b = a * (u : K) := by
        change b = a * (a⁻¹ * b)
        rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      have huw :
          Units.map
              (UniformSpace.Completion.coeRingHom : K →+* UniformSpace.Completion K).toMonoidHom
              u = w := by
        ext
        apply mul_left_cancel₀ haC
        change (a : UniformSpace.Completion K) * ((u : K) : UniformSpace.Completion K) =
          (a : UniformSpace.Completion K) * (w : UniformSpace.Completion K)
        rw [← UniformSpace.Completion.coe_mul, ← hbu, hbw]
      have hu_mem : u ∈ unitSubgroup K γ :=
        unitsMap_coe_mem_completionUnitSubgroup_iff.mp (huw ▸ hw)
      exact QuotientBand.mk_eq_mk_iff.mpr ⟨u, hu_mem, hbu⟩
  · by_cases hx : x = 0
    · subst hx
      exact ⟨0, by rw [map_zero, map_zero]⟩
    · have hex_ne : Valued.extension x ≠ 0 := Valued.extension_eq_zero_iff.not.mpr hx
      have hex_pos : 0 < Valued.extension x := zero_lt_iff.mpr hex_ne
      let r : hv.v.ValueGroup₀ := Valued.extension x * (γ.toUnit : hv.v.ValueGroup₀)
      have hr_ne : r ≠ 0 := mul_ne_zero hex_ne γ.val_toUnit_ne_zero
      let δ : (Valued.valuedCompletion (K := K)).v.ValueGroup₀ˣ :=
        Units.mk0 (valueGroup₀CompletionOrderMonoidIso K r)
          ((map_ne_zero (valueGroup₀CompletionOrderMonoidIso K)).mpr hr_ne)
      have hnhds :
          {y : UniformSpace.Completion K |
            (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).restrict (y - x) <
              (δ : (Valued.valuedCompletion (K := K)).v.ValueGroup₀)} ∈ 𝓝 x :=
        Valued.mem_nhds.mpr ⟨δ, Set.Subset.rfl⟩
      obtain ⟨a, ha_mem⟩ := UniformSpace.Completion.denseRange_coe.mem_nhds hnhds
      change (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).restrict
          ((a : UniformSpace.Completion K) - x) <
        valueGroup₀CompletionOrderMonoidIso K r at ha_mem
      rw [restrict_completion_eq, map_lt_map_iff (valueGroup₀CompletionOrderMonoidIso K)] at ha_mem
      have ha_lt_x :
          Valued.extension ((a : UniformSpace.Completion K) - x) < Valued.extension x :=
        lt_of_lt_of_le ha_mem (mul_le_of_le_one_right hex_pos.le γ.val_toUnit_le_one)
      have haC_ne : (a : UniformSpace.Completion K) ≠ 0 := by
        intro ha0
        rw [ha0, zero_sub, extension_neg] at ha_lt_x
        exact lt_irrefl _ ha_lt_x
      let w : (UniformSpace.Completion K)ˣ :=
        (Units.mk0 x hx)⁻¹ * Units.mk0 (a : UniformSpace.Completion K) haC_ne
      have hw_mem : w ∈ completionUnitSubgroup K γ := by
        rw [mem_completionUnitSubgroup_iff]
        have hsub :
            (w : UniformSpace.Completion K) - 1 = x⁻¹ * ((a : UniformSpace.Completion K) - x) := by
          change x⁻¹ * (a : UniformSpace.Completion K) - 1 =
            x⁻¹ * ((a : UniformSpace.Completion K) - x)
          rw [mul_sub, inv_mul_cancel₀ hx]
        rw [hsub, extension_mul, extension_inv]
        calc
          (Valued.extension x)⁻¹ * Valued.extension ((a : UniformSpace.Completion K) - x)
              < (Valued.extension x)⁻¹ * (Valued.extension x * (γ.toUnit : hv.v.ValueGroup₀)) :=
            mul_lt_mul_of_pos_left ha_mem (inv_pos.mpr hex_pos)
          _ = (γ.toUnit : hv.v.ValueGroup₀) := inv_mul_cancel_left₀ hex_ne _
      have hxw :
          (a : UniformSpace.Completion K) * ((w⁻¹ : (UniformSpace.Completion K)ˣ) : _) = x := by
        rw [Units.val_inv_eq_inv_val]
        change (a : UniformSpace.Completion K) * (x⁻¹ * (a : UniformSpace.Completion K))⁻¹ = x
        rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel₀ haC_ne, one_mul]
      refine ⟨QuotientBand.mk (bandFiltration K γ) a, ?_⟩
      rw [finiteLevelBandHom_mk]
      exact QuotientBand.mk_eq_mk_iff.mpr
        ⟨w⁻¹, (completionUnitSubgroup K γ).inv_mem hw_mem, hxw.symm⟩

/-- `ValuedField.finiteLevelBandHom K γ` reflects null relations. -/
theorem finiteLevelBandHom_reflectsNull (γ : NonnegValueGroup K) :
    (finiteLevelBandHom K γ).ReflectsNull := by
  rw [(finiteLevelBandHom K γ).reflectsNull_iff_forall_fin]
  intro r q hq
  classical
  let a : Fin r → K := fun i ↦ (QuotientBand.mk_surjective (bandFiltration K γ) (q i)).choose
  have hqa : ∀ i, q i = QuotientBand.mk (bandFiltration K γ) (a i) := fun i ↦
    (QuotientBand.mk_surjective (bandFiltration K γ) (q i)).choose_spec.symm
  rw [← Band.sum_of_mem_nullIdeal_iff] at hq ⊢
  simp_rw [hqa, finiteLevelBandHom_mk] at hq
  simp_rw [hqa]
  let s : Finset (Fin r) := Finset.univ.filter fun i ↦ a i ≠ 0
  have hsumK :
      (∑ i, PointedFormalSum.of (QuotientBand.mk (bandFiltration K γ) (a i))) =
        ∑ i ∈ s, PointedFormalSum.of (QuotientBand.mk (bandFiltration K γ) (a i)) := by
    refine (Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ ?_).symm
    have hai : a i = 0 := by simpa [s] using his
    simp [hai]
  have hsumC :
      (∑ i, PointedFormalSum.of
          (QuotientBand.mk (completionBandFiltration K γ) (a i : UniformSpace.Completion K))) =
        ∑ i ∈ s, PointedFormalSum.of
          (QuotientBand.mk (completionBandFiltration K γ) (a i : UniformSpace.Completion K)) := by
    refine (Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ ?_).symm
    have hai : a i = 0 := by simpa [s] using his
    simp [hai]
  rw [hsumK]
  rcases s.eq_empty_or_nonempty with hs0 | hs
  · rw [hs0, Finset.sum_empty]; exact (Band.nullIdeal _).zero_mem
  · rw [hsumC] at hq
    have ha_s : ∀ i ∈ s, a i ≠ 0 := fun i hi ↦ (Finset.mem_filter.mp hi).2
    have haC_s : ∀ i ∈ s, (a i : UniformSpace.Completion K) ≠ 0 := fun i hi ↦ by
      rw [Ne, ← UniformSpace.Completion.coe_zero, UniformSpace.Completion.coe_inj]
      exact ha_s i hi
    rw [finset_sum_of_mk_completionBandFiltration_mem_nullIdeal_iff hs haC_s γ] at hq
    rw [finset_sum_of_mk_bandFiltration_mem_nullIdeal_iff hs ha_s γ]
    have hsum_coe :
        (∑ i ∈ s, (a i : UniformSpace.Completion K)) =
          ((∑ i ∈ s, a i : K) : UniformSpace.Completion K) :=
      (map_sum (UniformSpace.Completion.coeRingHom : K →+* UniformSpace.Completion K) a s).symm
    rw [hsum_coe, Valued.extension_extends] at hq
    have hsup_eq :
        (s.sup' hs fun i ↦ Valued.extension (a i : UniformSpace.Completion K)) =
          s.sup' hs fun i ↦ hv.v.restrict (a i) :=
      Finset.sup'_congr hs rfl fun i _ ↦ Valued.extension_extends (a i)
    rwa [hsup_eq] at hq

/-- Finite-level comparison isomorphism of bands
$K / U_v^\gamma \xrightarrow{\simeq} \widehat{K} / U_{\widehat{v}}^\gamma$ induced by the dense
embedding $K \hookrightarrow \widehat{K}$. -/
noncomputable def finiteLevelBandEquiv (γ : NonnegValueGroup K) :
    QuotientBand K (bandFiltration K γ) ≃ᵇ
      QuotientBand (UniformSpace.Completion K) (completionBandFiltration K γ) :=
  BandEquiv.ofBijectiveReflects (finiteLevelBandHom K γ)
    (finiteLevelBandHom_bijective K γ) (finiteLevelBandHom_reflectsNull K γ)

lemma finiteLevelBandEquiv_def (γ : NonnegValueGroup K) :
    finiteLevelBandEquiv K γ =
      BandEquiv.ofBijectiveReflects (finiteLevelBandHom K γ)
        (finiteLevelBandHom_bijective K γ) (finiteLevelBandHom_reflectsNull K γ) := by rfl

@[simp] lemma toBandHom_finiteLevelBandEquiv (γ : NonnegValueGroup K) :
    (finiteLevelBandEquiv K γ).toBandHom = finiteLevelBandHom K γ :=
  BandEquiv.toBandHom_ofBijectiveReflects _ _ _

/-- Evaluation of `ValuedField.finiteLevelBandEquiv` on an orbit class in `K / U_v^\gamma`. -/
@[simp, grind =] theorem finiteLevelBandEquiv_mk (γ : NonnegValueGroup K) (x : K) :
    finiteLevelBandEquiv K γ (QuotientBand.mk (bandFiltration K γ) x) =
      QuotientBand.mk (completionBandFiltration K γ) (x : UniformSpace.Completion K) := by
  rw [finiteLevelBandEquiv_def, BandEquiv.ofBijectiveReflects_apply, finiteLevelBandHom_mk]

/-- Inverse evaluation of `ValuedField.finiteLevelBandEquiv` on an orbit class from `K`. -/
@[simp, grind =] theorem finiteLevelBandEquiv_symm_mk_coe (γ : NonnegValueGroup K) (x : K) :
    (finiteLevelBandEquiv K γ).symm
        (QuotientBand.mk (completionBandFiltration K γ) (x : UniformSpace.Completion K)) =
      QuotientBand.mk (bandFiltration K γ) x := by
  rw [← finiteLevelBandEquiv_mk K γ x]
  exact (finiteLevelBandEquiv K γ).symm_apply_apply _

/-- Compatibility of `ValuedField.finiteLevelBandEquiv` with transition morphisms for `γ₁ ≤ γ₂`. -/
theorem transition_finiteLevelBandEquiv {γ₁ γ₂ : NonnegValueGroup K} (hγ : γ₁ ≤ γ₂)
    (q : QuotientBand K (bandFiltration K γ₂)) :
    QuotientBand.transition ((completionBandFiltration K).antitone hγ)
        (finiteLevelBandEquiv K γ₂ q) =
      finiteLevelBandEquiv K γ₁
        (QuotientBand.transition ((bandFiltration K).antitone hγ) q) := by
  refine QuotientBand.ind (fun x ↦ ?_) q
  rw [finiteLevelBandEquiv_mk, QuotientBand.transition_mk, QuotientBand.transition_mk,
    finiteLevelBandEquiv_mk]

/-- Induced Krasner hyperfield isomorphism between Krasner's finite-level quotient hyperfields of
`(K, v)` and `(UniformSpace.Completion K, v̂)` at level `γ`. -/
noncomputable def finiteLevelKrasnerEquiv (γ : NonnegValueGroup K) :
    KrasnerEquiv (KrasnerQuotient (unitSubgroup K γ))
      (KrasnerQuotient (completionUnitSubgroup K γ)) :=
  HyperringBand.toKrasnerEquiv
    ((fieldQuotientBandEquiv K γ).symm.trans
      ((finiteLevelBandEquiv K γ).trans (completionFieldQuotientBandEquiv K γ)))

lemma finiteLevelKrasnerEquiv_def (γ : NonnegValueGroup K) :
    finiteLevelKrasnerEquiv K γ =
      HyperringBand.toKrasnerEquiv
        ((fieldQuotientBandEquiv K γ).symm.trans
          ((finiteLevelBandEquiv K γ).trans (completionFieldQuotientBandEquiv K γ))) := by rfl

/-- Evaluation of `ValuedField.finiteLevelKrasnerEquiv` on a coset class `KrasnerQuotient.mk`. -/
@[simp, grind =] theorem finiteLevelKrasnerEquiv_mk (γ : NonnegValueGroup K) (x : K) :
    finiteLevelKrasnerEquiv K γ (KrasnerQuotient.mk (unitSubgroup K γ) x) =
      KrasnerQuotient.mk (completionUnitSubgroup K γ) (x : UniformSpace.Completion K) := by
  rw [finiteLevelKrasnerEquiv_def, HyperringBand.toKrasnerEquiv_apply, BandEquiv.trans_apply,
    BandEquiv.trans_apply, fieldQuotientBandEquiv_symm_of_mk, finiteLevelBandEquiv_mk,
    completionFieldQuotientBandEquiv_mk, HyperringBand.val_of]

end CompletionQuotientComparison

/-! ### Section 2: The Krasner--Linzi Reconstruction Theorem -/

section KrasnerLinzi
variable (K : Type u) [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] [hv : Valued K Γ₀]

/-- The filtration topology `(ValuedField.bandFiltration K).topology` on `K` is finer than the
valuation topology `UniformSpace.toTopologicalSpace`. -/
theorem bandFiltration_topology_le :
    (bandFiltration K).topology ≤ UniformSpace.toTopologicalSpace (α := K) := by
  rw [(bandFiltration K).topology_le_iff_forall_ne_zero (UniformSpace.toTopologicalSpace (α := K))]
  intro a ha s hs
  rcases Valued.mem_nhds.mp hs with ⟨δ, hδ⟩
  let α₀ : hv.v.ValueGroup₀ˣ :=
    Units.mk0 (hv.v.restrict a) ((Valuation.ne_zero_iff hv.v.restrict).mpr ha)
  let u₀ : hv.v.ValueGroup₀ˣ := min 1 (α₀⁻¹ * δ)
  have hu₀_le : (u₀ : hv.v.ValueGroup₀) ≤ 1 := by
    change ((min 1 (α₀⁻¹ * δ) : hv.v.ValueGroup₀ˣ) : hv.v.ValueGroup₀) ≤ 1
    rw [Units.min_val, Units.val_one]
    exact min_le_left _ _
  let γ : NonnegValueGroup K := NonnegValueGroup.ofUnit u₀ hu₀_le
  refine ⟨γ, fun b hb ↦ hδ ?_⟩
  rcases (bandFiltration K).mem_orbitSet_iff.mp hb with ⟨u, hu, rfl⟩
  rw [bandFiltration_apply, mem_unitSubgroup_iff, NonnegValueGroup.toUnit_ofUnit] at hu
  change hv.v.restrict (a * (u : K) - a) < (δ : hv.v.ValueGroup₀)
  have hsub : a * (u : K) - a = a * ((u : K) - 1) := by ring
  have hα_pos : 0 < (α₀ : hv.v.ValueGroup₀) := Units.zero_lt α₀
  have hu₀_bound : (α₀ : hv.v.ValueGroup₀) * (u₀ : hv.v.ValueGroup₀) ≤ (δ : hv.v.ValueGroup₀) := by
    have hle : (u₀ : hv.v.ValueGroup₀) ≤ ((α₀⁻¹ * δ : hv.v.ValueGroup₀ˣ) : hv.v.ValueGroup₀) := by
      change ((min 1 (α₀⁻¹ * δ) : hv.v.ValueGroup₀ˣ) : hv.v.ValueGroup₀) ≤ _
      rw [Units.min_val]
      exact min_le_right _ _
    calc
      (α₀ : hv.v.ValueGroup₀) * (u₀ : hv.v.ValueGroup₀)
          ≤ (α₀ : hv.v.ValueGroup₀) * ((α₀⁻¹ * δ : hv.v.ValueGroup₀ˣ) : hv.v.ValueGroup₀) :=
        mul_le_mul_right hle _
      _ = (δ : hv.v.ValueGroup₀) := by
        rw [Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hsub, map_mul]
  have ha_eq : hv.v.restrict a = (α₀ : hv.v.ValueGroup₀) := rfl
  rw [ha_eq]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hu hα_pos) hu₀_bound

private lemma isClosed_pi_aux {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} (hf : Continuous f) {r : ℕ} {S : Set (Fin r → β)} (hS : IsClosed S) :
    IsClosed ((fun (a : Fin r → α) i ↦ f (a i)) ⁻¹' S) :=
  hS.preimage (continuous_pi fun i ↦ hf.comp (continuous_apply i))

private lemma isClosed_of_pi_le {X : Type*} {t₁ t₂ : TopologicalSpace X} (hle : t₁ ≤ t₂)
    {r : ℕ} {S : Set (Fin r → X)}
    (hS : @IsClosed (Fin r → X) (@Pi.topologicalSpace _ _ fun _ ↦ t₂) S) :
    @IsClosed (Fin r → X) (@Pi.topologicalSpace _ _ fun _ ↦ t₁) S :=
  @isClosed_pi_aux X X t₁ t₂ id (continuous_id_iff_le.mpr hle) r S hS

/-- Every `r`-th null locus `nullLocus K r` of a valued field `(K, v)` is closed in the product
filtration topology `(ValuedField.bandFiltration K).prodTopology r`. -/
theorem isClosed_nullLocus_bandFiltration (r : ℕ) :
    @IsClosed (Fin r → K) ((bandFiltration K).prodTopology r) (nullLocus K r) := by
  rw [BandFiltration.prodTopology_def]
  exact isClosed_of_pi_le (bandFiltration_topology_le K) (isClosed_nullLocus_commRing K r)

/-- For any valued field `(K, v)`, $\bigcap_{\gamma \in \Gamma_{\ge 0}} U_v^\gamma = \{1\}$. -/
@[simp] theorem iInf_unitSubgroup_eq_bot :
    (⨅ γ : NonnegValueGroup K, unitSubgroup K γ) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [Subgroup.mem_bot]
  rw [Subgroup.mem_iInf] at hu
  have hbot : hv.v.restrict ((u : K) - 1) < 1 := by simpa using hu ⊥
  have hsub0 : (u : K) - 1 = 0 := by
    by_contra hne
    have hv_ne : hv.v.restrict ((u : K) - 1) ≠ 0 :=
      (Valuation.ne_zero_iff hv.v.restrict).mpr hne
    let w : hv.v.ValueGroup₀ˣ := Units.mk0 (hv.v.restrict ((u : K) - 1)) hv_ne
    have hw_le : (w : hv.v.ValueGroup₀) ≤ 1 := by simpa [w] using hbot.le
    have hself := hu (NonnegValueGroup.ofUnit w hw_le)
    rw [mem_unitSubgroup_iff, NonnegValueGroup.toUnit_ofUnit] at hself
    exact lt_irrefl (hv.v.restrict ((u : K) - 1)) hself
  exact Units.ext (sub_eq_zero.mp hsub0)

/-- For any valued field `(K, v)`, `(ValuedField.bandFiltration K).canonicalUnitsHom` is
injective. -/
theorem injective_canonicalUnitsHom_bandFiltration :
    Function.Injective (bandFiltration K).canonicalUnitsHom := by
  rw [(bandFiltration K).injective_canonicalUnitsHom_iff]
  simpa only [bandFiltration_apply] using iInf_unitSubgroup_eq_bot K

private lemma cauchy_atTop_of_compatible_units {a : NonnegValueGroup K → Kˣ}
    (hcompat : ∀ ⦃γ₁ γ₂ : NonnegValueGroup K⦄, γ₁ ≤ γ₂ → a γ₂ * (a γ₁)⁻¹ ∈ unitSubgroup K γ₁) :
    Cauchy (Filter.map (fun γ : NonnegValueGroup K ↦ (a γ : K)) Filter.atTop) ∧
      (∀ γ : NonnegValueGroup K, hv.v.restrict (a γ : K) = hv.v.restrict (a ⊥ : K)) ∧
      ∀ ⦃γ₀ γ₁ γ₂ : NonnegValueGroup K⦄, γ₀ ≤ γ₁ → γ₀ ≤ γ₂ →
        hv.v.restrict ((a γ₂ : K) - (a γ₁ : K)) <
          hv.v.restrict (a ⊥ : K) * (γ₀.toUnit : hv.v.ValueGroup₀) := by
  let α₀ : hv.v.ValueGroup₀ˣ :=
    Units.mk0 (hv.v.restrict (a ⊥ : K))
      ((Valuation.ne_zero_iff hv.v.restrict).mpr (Units.ne_zero (a ⊥)))
  have hα_pos : 0 < (α₀ : hv.v.ValueGroup₀) := Units.zero_lt α₀
  have hval_const :
      ∀ γ : NonnegValueGroup K, hv.v.restrict (a γ : K) = (α₀ : hv.v.ValueGroup₀) := fun γ ↦ by
    have h1 := restrict_eq_one_of_mem_unitSubgroup (hcompat (bot_le : ⊥ ≤ γ))
    have hprod : (a γ : K) = ((a γ * (a ⊥)⁻¹ : Kˣ) : K) * (a ⊥ : K) := by
      rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
    rw [hprod, map_mul, h1, one_mul]; rfl
  have hdiff : ∀ ⦃γ₀ γ₁ γ₂ : NonnegValueGroup K⦄, γ₀ ≤ γ₁ → γ₀ ≤ γ₂ →
      hv.v.restrict ((a γ₂ : K) - (a γ₁ : K)) <
        (α₀ : hv.v.ValueGroup₀) * (γ₀.toUnit : hv.v.ValueGroup₀) := by
    intro γ₀ γ₁ γ₂ h₁ h₂
    have hq : a γ₂ * (a γ₁)⁻¹ ∈ unitSubgroup K γ₀ := by
      have hmul := (unitSubgroup K γ₀).mul_mem (hcompat h₂)
        ((unitSubgroup K γ₀).inv_mem (hcompat h₁))
      have heq : (a γ₂ * (a γ₀)⁻¹) * (a γ₁ * (a γ₀)⁻¹)⁻¹ = a γ₂ * (a γ₁)⁻¹ := by
        rw [mul_inv_rev, inv_inv, mul_assoc (a γ₂) (a γ₀)⁻¹,
          ← mul_assoc (a γ₀)⁻¹ (a γ₀) (a γ₁)⁻¹, inv_mul_cancel, one_mul]
      rwa [heq] at hmul
    have hsub : (a γ₂ : K) - (a γ₁ : K) = (a γ₁ : K) * (((a γ₂ * (a γ₁)⁻¹ : Kˣ) : K) - 1) := by
      rw [mul_sub, mul_one, Units.val_mul, mul_comm (a γ₁ : K), mul_assoc, Units.inv_mul, mul_one]
    rw [hsub, map_mul, hval_const γ₁]
    exact mul_lt_mul_of_pos_left (mem_unitSubgroup_iff.mp hq) hα_pos
  refine ⟨Valued.cauchy_iff.mpr ⟨Filter.map_neBot, fun ε ↦ ?_⟩, hval_const, hdiff⟩
  let u₀ : hv.v.ValueGroup₀ˣ := min 1 (α₀⁻¹ * ε)
  have hu₀_le : (u₀ : hv.v.ValueGroup₀) ≤ 1 := by
    change ((min 1 (α₀⁻¹ * ε) : hv.v.ValueGroup₀ˣ) : hv.v.ValueGroup₀) ≤ 1
    rw [Units.min_val, Units.val_one]; exact min_le_left _ _
  let γ₀ : NonnegValueGroup K := NonnegValueGroup.ofUnit u₀ hu₀_le
  have hγ₀ : (α₀ : hv.v.ValueGroup₀) * (γ₀.toUnit : hv.v.ValueGroup₀) ≤ (ε : hv.v.ValueGroup₀) := by
    rw [NonnegValueGroup.toUnit_ofUnit]
    have hle :
        (u₀ : hv.v.ValueGroup₀) ≤ ((α₀⁻¹ * ε : hv.v.ValueGroup₀ˣ) : hv.v.ValueGroup₀) := by
      change ((min 1 (α₀⁻¹ * ε) : hv.v.ValueGroup₀ˣ) : hv.v.ValueGroup₀) ≤ _
      rw [Units.min_val]; exact min_le_right _ _
    calc
      (α₀ : hv.v.ValueGroup₀) * (u₀ : hv.v.ValueGroup₀)
          ≤ (α₀ : hv.v.ValueGroup₀) * ((α₀⁻¹ * ε : hv.v.ValueGroup₀ˣ) : hv.v.ValueGroup₀) :=
        mul_le_mul_right hle _
      _ = (ε : hv.v.ValueGroup₀) := by rw [Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
  refine ⟨(fun γ : NonnegValueGroup K ↦ (a γ : K)) '' Set.Ici γ₀,
    Filter.image_mem_map (Filter.mem_atTop γ₀), ?_⟩
  rintro _ ⟨γ₁, hγ₁, rfl⟩ _ ⟨γ₂, hγ₂, rfl⟩
  exact lt_of_lt_of_le (hdiff hγ₁ hγ₂) hγ₀

/-- When a valued field `(K, v)` is complete (`[CompleteSpace K]`), the canonical homomorphism
$\eta_K^\times : K^\times \to \varprojlim_{\gamma \in \Gamma_{\ge 0}} K^\times / U_v^\gamma$
is bijective. -/
theorem bijective_canonicalUnitsHom_bandFiltration [CompleteSpace K] :
    Function.Bijective (bandFiltration K).canonicalUnitsHom := by
  refine ⟨injective_canonicalUnitsHom_bandFiltration K, fun ξ ↦ ?_⟩
  let a : NonnegValueGroup K → Kˣ := fun γ ↦ (QuotientGroup.mk_surjective (ξ γ)).choose
  have ha : ∀ γ : NonnegValueGroup K, QuotientGroup.mk (a γ) = ξ γ :=
    fun γ ↦ (QuotientGroup.mk_surjective (ξ γ)).choose_spec
  have hcompat : ∀ ⦃γ₁ γ₂ : NonnegValueGroup K⦄, γ₁ ≤ γ₂ →
      a γ₂ * (a γ₁)⁻¹ ∈ unitSubgroup K γ₁ := by
    intro γ₁ γ₂ hγ
    have hmk : (QuotientGroup.mk (a γ₂) : Kˣ ⧸ bandFiltration K γ₁) = QuotientGroup.mk (a γ₁) := by
      rw [← GroupQuotient.mapInclusion_mk ((bandFiltration K).antitone hγ) (a γ₂), ha γ₂,
        ξ.2 hγ, ha γ₁]
    rw [eq_comm, QuotientGroup.eq, bandFiltration_apply, mul_comm] at hmk
    exact hmk
  let α₀ : hv.v.ValueGroup₀ˣ :=
    Units.mk0 (hv.v.restrict (a ⊥ : K))
      ((Valuation.ne_zero_iff hv.v.restrict).mpr (Units.ne_zero (a ⊥)))
  have hα_pos : 0 < (α₀ : hv.v.ValueGroup₀) := Units.zero_lt α₀
  obtain ⟨hCauchy, hval_const, hdiff⟩ := cauchy_atTop_of_compatible_units K hcompat
  obtain ⟨x, hx_tendsto⟩ := CompleteSpace.complete hCauchy
  have hx_val : hv.v.restrict x = (α₀ : hv.v.ValueGroup₀) := by
    have hmem : {y : K | hv.v.restrict (y - x) < (α₀ : hv.v.ValueGroup₀)} ∈ 𝓝 x :=
      Valued.mem_nhds.mpr ⟨α₀, Set.Subset.rfl⟩
    rcases (Filter.Tendsto.eventually hx_tendsto hmem).exists with ⟨γ₁, hγ₁⟩
    change hv.v.restrict ((a γ₁ : K) - x) < (α₀ : hv.v.ValueGroup₀) at hγ₁
    have hlt : hv.v.restrict (x - (a γ₁ : K)) < hv.v.restrict (a γ₁ : K) := by
      rw [Valuation.map_sub_swap, hval_const γ₁]; exact hγ₁
    calc
      hv.v.restrict x = hv.v.restrict (x - (a γ₁ : K) + (a γ₁ : K)) := by rw [sub_add_cancel]
      _ = hv.v.restrict (a γ₁ : K) := hv.v.restrict.map_add_eq_of_lt_right hlt
      _ = (α₀ : hv.v.ValueGroup₀) := hval_const γ₁
  have hx_ne : x ≠ 0 := by
    intro hx0; subst hx0
    rw [map_zero] at hx_val
    exact α₀.ne_zero hx_val.symm
  let ux : Kˣ := Units.mk0 x hx_ne
  refine ⟨ux, BandFiltration.UnitQuotientLimit.ext fun γ ↦ ?_⟩
  rw [BandFiltration.canonicalUnitsHom_apply, ← ha γ, QuotientGroup.eq, bandFiltration_apply]
  have hmem_nhds :
      {y : K | hv.v.restrict (y - x) <
        ((α₀ * γ.toUnit : hv.v.ValueGroup₀ˣ) : hv.v.ValueGroup₀)} ∈ 𝓝 x :=
    Valued.mem_nhds.mpr ⟨α₀ * γ.toUnit, Set.Subset.rfl⟩
  rcases Filter.mem_atTop_sets.mp (hx_tendsto hmem_nhds) with ⟨γ₁, hγ₁⟩
  let δ : NonnegValueGroup K := max γ γ₁
  have hδ₁ : hv.v.restrict (x - (a δ : K)) <
      (α₀ : hv.v.ValueGroup₀) * (γ.toUnit : hv.v.ValueGroup₀) := by
    rw [Valuation.map_sub_swap]
    exact hγ₁ δ (le_max_right γ γ₁)
  have hδ₂ : hv.v.restrict ((a δ : K) - (a γ : K)) <
      (α₀ : hv.v.ValueGroup₀) * (γ.toUnit : hv.v.ValueGroup₀) :=
    hdiff le_rfl (le_max_left γ γ₁)
  have hxa : hv.v.restrict (x - (a γ : K)) <
      (α₀ : hv.v.ValueGroup₀) * (γ.toUnit : hv.v.ValueGroup₀) := by
    have hsplit : x - (a γ : K) = (x - (a δ : K)) + ((a δ : K) - (a γ : K)) := by ring
    rw [hsplit]
    exact hv.v.restrict.map_add_lt hδ₁ hδ₂
  have hux_mem : (a γ)⁻¹ * ux ∈ unitSubgroup K γ := by
    rw [mem_unitSubgroup_iff]
    have hsub : (((a γ)⁻¹ * ux : Kˣ) : K) - 1 = (((a γ)⁻¹ : Kˣ) : K) * (x - (a γ : K)) := by
      change (((a γ)⁻¹ : Kˣ) : K) * x - 1 = (((a γ)⁻¹ : Kˣ) : K) * (x - (a γ : K))
      rw [mul_sub, Units.inv_mul]
    have hainv : hv.v.restrict (((a γ)⁻¹ : Kˣ) : K) = (α₀ : hv.v.ValueGroup₀)⁻¹ := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, hval_const γ]; rfl
    rw [hsub, map_mul, hainv]
    calc
      (α₀ : hv.v.ValueGroup₀)⁻¹ * hv.v.restrict (x - (a γ : K))
          < (α₀ : hv.v.ValueGroup₀)⁻¹ *
              ((α₀ : hv.v.ValueGroup₀) * (γ.toUnit : hv.v.ValueGroup₀)) :=
        mul_lt_mul_of_pos_left hxa (inv_pos.mpr hα_pos)
      _ = (γ.toUnit : hv.v.ValueGroup₀) := inv_mul_cancel_left₀ α₀.ne_zero _
  have hinv := (unitSubgroup K γ).inv_mem hux_mem
  rwa [mul_inv_rev, inv_inv] at hinv

/-- Canonical band isomorphism reconstructing any complete valued field `(K, v)` from its
principal-unit quotient bands. -/
noncomputable def completeFieldKrasnerEquiv [CompleteSpace K] :
    K ≃ᵇ (bandFiltration K).KrasnerCompletion :=
  (bandFiltration K).krasnerCompletionEquivOfUnitsBijective
    (bijective_canonicalUnitsHom_bandFiltration K)
    fun r _ ↦ isClosed_nullLocus_bandFiltration K r

lemma completeFieldKrasnerEquiv_def [CompleteSpace K] :
    completeFieldKrasnerEquiv K =
      (bandFiltration K).krasnerCompletionEquivOfUnitsBijective
        (bijective_canonicalUnitsHom_bandFiltration K)
        (fun r _ ↦ isClosed_nullLocus_bandFiltration K r) := by rfl

@[simp, grind =] lemma completeFieldKrasnerEquiv_apply [CompleteSpace K] (a : K) :
    completeFieldKrasnerEquiv K a = (bandFiltration K).canonicalHom a := by
  rw [completeFieldKrasnerEquiv_def]
  exact (bandFiltration K).krasnerCompletionEquivOfUnitsBijective_apply _ _ a

@[simp] lemma toBandHom_completeFieldKrasnerEquiv [CompleteSpace K] :
    (completeFieldKrasnerEquiv K).toBandHom = (bandFiltration K).canonicalHom := by
  rw [completeFieldKrasnerEquiv_def]
  exact (bandFiltration K).toBandHom_krasnerCompletionEquivOfUnitsBijective _ _

/-- **Krasner--Linzi Reconstruction Theorem**: for any valued field
`(K, v)`, there is a canonical isomorphism of bands
$\widehat{K} \xrightarrow{\simeq} \varprojlim_{\gamma \in \Gamma_{\ge 0}} K / U_v^\gamma$
between `UniformSpace.Completion K` and `(ValuedField.bandFiltration K).KrasnerCompletion`. -/
noncomputable def krasnerCompletionEquiv :
    UniformSpace.Completion K ≃ᵇ (bandFiltration K).KrasnerCompletion :=
  ((completeFieldKrasnerEquiv (UniformSpace.Completion K)).trans
      (completionBandFiltrationKrasnerEquiv K).symm).trans
    ((bandFiltration K).equivKrasnerCompletion (completionBandFiltration K)
      (finiteLevelBandEquiv K) fun _ _ hγ q ↦ transition_finiteLevelBandEquiv K hγ q).symm

lemma krasnerCompletionEquiv_def :
    krasnerCompletionEquiv K =
      ((completeFieldKrasnerEquiv (UniformSpace.Completion K)).trans
          (completionBandFiltrationKrasnerEquiv K).symm).trans
        ((bandFiltration K).equivKrasnerCompletion (completionBandFiltration K)
          (finiteLevelBandEquiv K)
          (fun _ _ hγ q ↦ transition_finiteLevelBandEquiv K hγ q)).symm := by rfl

/-- Coordinatewise characterization of `ValuedField.krasnerCompletionEquiv K` via
`ValuedField.finiteLevelBandEquiv K γ`. -/
@[simp, grind =] theorem finiteLevelBandEquiv_krasnerCompletionEquiv_apply
    (y : UniformSpace.Completion K) (γ : NonnegValueGroup K) :
    finiteLevelBandEquiv K γ (krasnerCompletionEquiv K y γ) =
      QuotientBand.mk (completionBandFiltration K γ) y := by
  let z : (completionBandFiltration K).KrasnerCompletion :=
    ((completeFieldKrasnerEquiv (UniformSpace.Completion K)).trans
      (completionBandFiltrationKrasnerEquiv K).symm) y
  have h1 : krasnerCompletionEquiv K y γ = (finiteLevelBandEquiv K γ).symm (z γ) := by
    rw [krasnerCompletionEquiv_def, BandEquiv.trans_apply]
    exact BandFiltration.equivKrasnerCompletion_symm_apply _ _ _ _ z γ
  have h2 : finiteLevelBandEquiv K γ (krasnerCompletionEquiv K y γ) = z γ :=
    (congrArg (finiteLevelBandEquiv K γ) h1).trans ((finiteLevelBandEquiv K γ).apply_symm_apply _)
  refine h2.trans ?_
  dsimp only [z]
  rw [BandEquiv.trans_apply, completionBandFiltrationKrasnerEquiv_symm_apply,
    completeFieldKrasnerEquiv_apply, BandFiltration.canonicalHom_apply]
  rfl

/-- Explicit action of `ValuedField.krasnerCompletionEquiv K` on elements embedded from `K`. -/
@[simp, grind =] theorem krasnerCompletionEquiv_of_coe (x : K) :
    krasnerCompletionEquiv K (x : UniformSpace.Completion K) =
      (bandFiltration K).canonicalHom x := by
  ext γ
  apply EquivLike.injective (finiteLevelBandEquiv K γ)
  rw [finiteLevelBandEquiv_krasnerCompletionEquiv_apply, BandFiltration.canonicalHom_apply,
    finiteLevelBandEquiv_mk]

/-- Compatibility of `ValuedField.krasnerCompletionEquiv K` with
`(ValuedField.bandFiltration K).canonicalHom` along `Band.ofRingHom`. -/
theorem krasnerCompletionEquiv_comp_ofRingHom_coe :
    (krasnerCompletionEquiv K).toBandHom.comp
        (Band.ofRingHom
          (UniformSpace.Completion.coeRingHom : K →+* UniformSpace.Completion K)) =
      (bandFiltration K).canonicalHom :=
  BandHom.ext fun x ↦ by
    rw [BandHom.comp_apply, Band.ofRingHom_apply, BandEquiv.coe_toBandHom]
    exact krasnerCompletionEquiv_of_coe K x

/-- Projective tower $(B(K_\gamma))_{\gamma \in \Gamma_{\ge 0}}$ of the bands associated with
Krasner's quotient hyperfields $K_\gamma = K^\times / U_v^\gamma \cup \{0\}$. -/
@[expose] noncomputable def krasnerQuotientTower : BandTower.{v, u} (NonnegValueGroup K) where
  obj γ := HyperringBand (KrasnerQuotient (unitSubgroup K γ))
  map {_ _} hγ :=
    HyperringBand.mapHom (KrasnerQuotient.transitionUnitalInclHom (antitone_unitSubgroup K hγ))
  map_refl γ _ := by rw [KrasnerQuotient.transitionUnitalInclHom_refl, HyperringBand.mapHom_id]
  map_comp {_ _ _} h₁₂ h₂₃ := by
    rw [← HyperringBand.mapHom_comp, KrasnerQuotient.transitionUnitalInclHom_comp]

lemma krasnerQuotientTower_obj (γ : NonnegValueGroup K) :
    (krasnerQuotientTower K).obj γ = HyperringBand (KrasnerQuotient (unitSubgroup K γ)) := by rfl
@[simp, grind =] lemma krasnerQuotientTower_map {γ₁ γ₂ : NonnegValueGroup K} (hγ : γ₁ ≤ γ₂) :
    (krasnerQuotientTower K).map hγ =
      HyperringBand.mapHom
        (KrasnerQuotient.transitionUnitalInclHom (antitone_unitSubgroup K hγ)) := by rfl

/-- Hyperfield-tower formulation of the Krasner--Linzi isomorphism (`\eqref{eq:kras}`). -/
noncomputable def krasnerHyperfieldTowerEquiv :
    UniformSpace.Completion K ≃ᵇ (krasnerQuotientTower K).Limit :=
  (krasnerCompletionEquiv K).trans
    ((bandFiltration K).equivTowerLimit (S := krasnerQuotientTower K) (fieldQuotientBandEquiv K)
      fun _ _ hγ q ↦ by
        rw [krasnerQuotientTower_map, fieldQuotientBandEquiv_def, fieldQuotientBandEquiv_def]
        exact (Band.quotientBandEquivKrasnerQuotient_transition_apply
          (antitone_unitSubgroup K hγ) q).symm)

@[simp, grind =] lemma krasnerHyperfieldTowerEquiv_coe_apply (x : K) (γ : NonnegValueGroup K) :
    krasnerHyperfieldTowerEquiv K (x : UniformSpace.Completion K) γ =
      HyperringBand.of (KrasnerQuotient.mk (unitSubgroup K γ) x) := by
  have h1 :
      krasnerHyperfieldTowerEquiv K (x : UniformSpace.Completion K) γ =
        fieldQuotientBandEquiv K γ (krasnerCompletionEquiv K (x : UniformSpace.Completion K) γ) :=
    BandFiltration.equivTowerLimit_apply (S := krasnerQuotientTower K) (bandFiltration K)
      (fieldQuotientBandEquiv K) _ (krasnerCompletionEquiv K (x : UniformSpace.Completion K)) γ
  refine h1.trans ?_
  rw [krasnerCompletionEquiv_of_coe, BandFiltration.canonicalHom_apply, fieldQuotientBandEquiv_mk]

end KrasnerLinzi

/-! ### Section 3: Concrete Non-Vacuity Witnesses on `LaurentSeries ℚ` and `RatFunc ℚ` -/

section NonVacuity

private lemma not_discreteTopology_of_exists_v_lt_one {K : Type u} [Field K] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] [MulArchimedean Γ₀] [hv : Valued K Γ₀]
    {x : K} (hx0 : x ≠ 0) (hx1 : hv.v x < 1) :
    ¬ DiscreteTopology K := by
  intro hDisc
  have h0_open : IsOpen {(0 : K)} := isOpen_discrete {(0 : K)}
  rcases Valued.mem_nhds_zero.mp (h0_open.mem_nhds rfl) with ⟨γ, hγ⟩
  have hvx_ne : hv.v x ≠ 0 := (Valuation.ne_zero_iff hv.v).mpr hx0
  let u : Γ₀ˣ := Units.mk0 (hv.v x) hvx_ne
  let γ₀ : Γ₀ˣ := Units.map (ValueGroup₀.embedding (f := (hv.v : K →*₀ Γ₀))).toMonoidHom γ
  have hu1 : u < 1 := Units.val_lt_val.mp hx1
  obtain ⟨n, hn⟩ := exists_pow_lt hu1 γ₀
  have hpow_mem : x ^ n ∈ {y : K | hv.v.restrict y < (γ : hv.v.ValueGroup₀)} := by
    change hv.v.restrict (x ^ n) < (γ : hv.v.ValueGroup₀)
    rw [hv.v.restrict_lt_iff_lt_embedding, map_pow]
    exact Units.val_lt_val.mpr hn
  exact pow_ne_zero n hx0 (Set.mem_singleton_iff.mp (hγ hpow_mem))

private lemma laurentSeries_single_one_lt_one :
    (HahnSeries.single (1 : ℤ) (1 : ℚ) : LaurentSeries ℚ) ≠ 0 ∧
      Valued.v (HahnSeries.single (1 : ℤ) (1 : ℚ) : LaurentSeries ℚ) < 1 := by
  have ht_val : Valued.v (HahnSeries.single (1 : ℤ) (1 : ℚ) : LaurentSeries ℚ) =
      WithZero.exp (-1 : ℤ) :=
    LaurentSeries.valuation_single_zpow (K := ℚ) 1
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hv0 : Valued.v (HahnSeries.single (1 : ℤ) (1 : ℚ) : LaurentSeries ℚ) = 0 := by
      rw [h0, map_zero]
    exact WithZero.coe_ne_zero (ht_val.symm.trans hv0)
  · rw [ht_val, ← WithZero.exp_zero, WithZero.exp_lt_exp]; decide

/-- The `X`-adic valuation topology on `LaurentSeries ℚ` ($\mathbb{Q}((X))$) is non-discrete. -/
theorem not_discreteTopology_laurentSeries_rat : ¬ DiscreteTopology (LaurentSeries ℚ) :=
  not_discreteTopology_of_exists_v_lt_one laurentSeries_single_one_lt_one.1
    laurentSeries_single_one_lt_one.2

/-- The `X`-adic valuation topology on `RatFunc ℚ` ($\mathbb{Q}(X)$) is non-discrete. -/
theorem not_discreteTopology_ratFunc_rat : ¬ DiscreteTopology (RatFunc ℚ) := by
  have hx_val : Valued.v (RatFunc.X : RatFunc ℚ) = WithZero.exp (-1 : ℤ) := by
    have hcoe := LaurentSeries.valuation_coe_ratFunc (K := ℚ) RatFunc.X
    have hX : ((RatFunc.X : RatFunc ℚ) : LaurentSeries ℚ) =
        ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ (1 : ℕ) := by simp
    rw [← hcoe, hX, LaurentSeries.valuation_X_pow (K := ℚ) 1, Nat.cast_one]
  have hx_lt : Valued.v (RatFunc.X : RatFunc ℚ) < 1 := by
    rw [hx_val, ← WithZero.exp_zero, WithZero.exp_lt_exp]; decide
  exact not_discreteTopology_of_exists_v_lt_one RatFunc.X_ne_zero hx_lt

/-- Concrete instantiation of `ValuedField.krasnerCompletionEquiv` on `LaurentSeries ℚ`. -/
noncomputable def laurentSeriesRatKrasnerCompletionEquiv :
    UniformSpace.Completion (LaurentSeries ℚ) ≃ᵇ
      (bandFiltration (LaurentSeries ℚ)).KrasnerCompletion :=
  krasnerCompletionEquiv (LaurentSeries ℚ)

/-- Concrete instantiation of `ValuedField.krasnerCompletionEquiv` on `RatFunc ℚ`. -/
noncomputable def ratFuncRatKrasnerCompletionEquiv :
    UniformSpace.Completion (RatFunc ℚ) ≃ᵇ (bandFiltration (RatFunc ℚ)).KrasnerCompletion :=
  krasnerCompletionEquiv (RatFunc ℚ)

/-- Non-vacuity witness on `LaurentSeries ℚ`: non-discrete valuation topology, nontrivial value
group and nonnegative cone, and nontrivial Krasner completion canonically isomorphic to
`UniformSpace.Completion (LaurentSeries ℚ)`. -/
theorem exists_nonDiscrete_valued_krasnerCompletionEquiv :
    ¬ DiscreteTopology (LaurentSeries ℚ) ∧
      Nontrivial (AddValueGroup (LaurentSeries ℚ)) ∧
      Nontrivial (NonnegValueGroup (LaurentSeries ℚ)) ∧
      Nontrivial (bandFiltration (LaurentSeries ℚ)).KrasnerCompletion ∧
      (∃ x : LaurentSeries ℚ, x ≠ 0 ∧ Valued.v x ≠ 1) ∧
      ∃ e : UniformSpace.Completion (LaurentSeries ℚ) ≃ᵇ
          (bandFiltration (LaurentSeries ℚ)).KrasnerCompletion,
        ∀ y : LaurentSeries ℚ,
          e (y : UniformSpace.Completion (LaurentSeries ℚ)) =
            (bandFiltration (LaurentSeries ℚ)).canonicalHom y := by
  let t : LaurentSeries ℚ := HahnSeries.single (1 : ℤ) (1 : ℚ)
  obtain ⟨ht_ne, ht_lt⟩ := laurentSeries_single_one_lt_one
  let hvL : Valued (LaurentSeries ℚ) (WithZero (Multiplicative ℤ)) := inferInstance
  have hrt_ne : hvL.v.restrict t ≠ 0 := (Valuation.ne_zero_iff hvL.v.restrict).mpr ht_ne
  let u : hvL.v.ValueGroup₀ˣ := Units.mk0 (hvL.v.restrict t) hrt_ne
  have hu_lt : (u : hvL.v.ValueGroup₀) < 1 := hvL.v.restrict_lt_one_iff.mpr ht_lt
  let γ : NonnegValueGroup (LaurentSeries ℚ) := NonnegValueGroup.ofUnit u hu_lt.le
  have hγ_ne_bot : γ ≠ ⊥ := fun hbot ↦ hu_lt.ne <| by
    simpa [γ] using
      congrArg (fun z : NonnegValueGroup (LaurentSeries ℚ) ↦ (z.toUnit : hvL.v.ValueGroup₀)) hbot
  exact ⟨not_discreteTopology_laurentSeries_rat,
    ⟨⟨γ.val, 0, fun h ↦ hγ_ne_bot (Subtype.ext h)⟩⟩,
    ⟨⟨γ, ⊥, hγ_ne_bot⟩⟩,
    laurentSeriesRatKrasnerCompletionEquiv.symm.nontrivial,
    ⟨t, ht_ne, ht_lt.ne⟩,
    laurentSeriesRatKrasnerCompletionEquiv,
    krasnerCompletionEquiv_of_coe (LaurentSeries ℚ)⟩

end NonVacuity

end ValuedField

end Papers.arxiv_2609_00820

end
