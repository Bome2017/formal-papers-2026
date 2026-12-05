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

public import Mathlib.RingTheory.Valuation.ValuationRing
public import Papers.arxiv_2609_00820.ValuedField

import Mathlib.Algebra.BigOperators.Fin

/-!
# Valuation Rings: Ultrametric Null Relations and Non-Idyll Krasner Reconstruction

This module formalizes Section 3.2 (and the valuation-ring theorem of Section 1) of Toshiro
Hiranouchi, *"Krasner Completions of Filtered Bands"* (`arXiv:2609.00820`):

1. **Integer subring filtrations, density, and closedness**: principal unit filtrations
   `integerUnitSubgroup`, `integerBandFiltration`, `completionIntegerUnitSubgroup`,
   `completionIntegerBandFiltration`, density (`exists_coe_integer_extension_sub_lt`), and
   closedness/completeness (`isClosed_integer_completion`, `completeSpace_integer_completion`).
2. **Ultrametric null-relation criterion**:
   `finset_sum_of_mk_integerBandFiltration_mem_nullIdeal_iff`,
   `sum_of_mk_integerBandFiltration_mem_nullIdeal_iff`, and
   `finset_sum_of_mk_completionIntegerBandFiltration_mem_nullIdeal_iff`.
3. **Finite-level completion comparison**:
   `integerFiniteLevelEquiv` and `transition_integerFiniteLevelEquiv`.
4. **Valuation-ring Krasner reconstruction**:
   `completeIntegerKrasnerEquiv`, `integerKrasnerEquiv`, and the abstract `[ValuationRing R]`
   reconstruction `valuationRingKrasnerEquiv`.
   (The concrete $k[t]_{(t)} \hookrightarrow k\llbracket t \rrbracket$ example lives in
   `ValuationRingExample`.)
-/

public section

namespace Papers.arxiv_2609_00820

namespace ValuationRingBand

open MonoidWithZeroHom MonoidWithZeroHom.ValueGroup₀ ValuedField
open scoped Band Topology Valued

universe u v

/-! ### Section 1: Valuation Subring Filtrations, Density, and Closedness -/

section IntegerFiltration
variable (K : Type u) [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] [hv : Valued K Γ₀]

/-- Principal unit subgroup $U_v^\gamma \le \mathcal{O}_K^\times$ of the valuation ring `𝒪[K]`. -/
def integerUnitSubgroup (γ : NonnegValueGroup K) : Subgroup (𝒪[K])ˣ :=
  (unitSubgroup K γ).comap (Units.map (𝒪[K]).subtype.toMonoidHom)

/-- Principal unit subgroup $U_{\widehat{v}}^\gamma \le \mathcal{O}_{\widehat{K}}^\times$. -/
@[expose] noncomputable def completionIntegerUnitSubgroup (γ : NonnegValueGroup K) :
    Subgroup (𝒪[UniformSpace.Completion K])ˣ :=
  integerUnitSubgroup (UniformSpace.Completion K) (nonnegValueGroupCompletionOrderIso K γ)

section IntegerUnitAPI
variable {K}

@[simp, grind =] theorem mem_integerUnitSubgroup_iff {γ : NonnegValueGroup K} {u : (𝒪[K])ˣ} :
    u ∈ integerUnitSubgroup K γ ↔
      hv.v.restrict (((u : 𝒪[K]) : K) - 1) < (γ.toUnit : hv.v.ValueGroup₀) :=
  Subgroup.mem_comap.trans mem_unitSubgroup_iff

@[simp, grind =] theorem mem_completionIntegerUnitSubgroup_iff {γ : NonnegValueGroup K}
    {u : (𝒪[UniformSpace.Completion K])ˣ} :
    u ∈ completionIntegerUnitSubgroup K γ ↔
      Valued.extension (((u : 𝒪[UniformSpace.Completion K]) : UniformSpace.Completion K) - 1) <
        (γ.toUnit : hv.v.ValueGroup₀) :=
  Subgroup.mem_comap.trans mem_completionUnitSubgroup_iff

/-- Every unit `u : (𝒪[K])ˣ` has valuation `1` in `Γ₀`. -/
theorem v_eq_one_of_integer_unit (u : (𝒪[K])ˣ) : hv.v ((u : 𝒪[K]) : K) = 1 := by
  have hmul : hv.v ((u : 𝒪[K]) : K) * hv.v (((u⁻¹ : (𝒪[K])ˣ) : 𝒪[K]) : K) = 1 := by
    rw [← map_mul, ← Subring.coe_mul, Units.mul_inv, OneMemClass.coe_one, map_one]
  refine le_antisymm (u : 𝒪[K]).2 ?_
  have hle := mul_le_mul_right ((u⁻¹ : (𝒪[K])ˣ) : 𝒪[K]).2 (hv.v ((u : 𝒪[K]) : K))
  rwa [hmul, mul_one] at hle

/-- Lift any `w ∈ unitSubgroup K γ` to a unit in `integerUnitSubgroup K γ`. -/
def integerUnitOfMemUnitSubgroup {γ : NonnegValueGroup K} (w : Kˣ)
    (hw : w ∈ unitSubgroup K γ) : (𝒪[K])ˣ where
  val := ⟨(w : K), coe_mem_integer_of_mem_unitSubgroup hw⟩
  inv := ⟨((w⁻¹ : Kˣ) : K), coe_mem_integer_of_mem_unitSubgroup ((unitSubgroup K γ).inv_mem hw)⟩
  val_inv := Subtype.ext (Units.mul_inv w)
  inv_val := Subtype.ext (Units.inv_mul w)

@[simp, grind =] lemma coe_integerUnitOfMemUnitSubgroup {γ : NonnegValueGroup K} (w : Kˣ)
    (hw : w ∈ unitSubgroup K γ) :
    (((integerUnitOfMemUnitSubgroup w hw : (𝒪[K])ˣ) : 𝒪[K]) : K) = (w : K) := by rfl
theorem integerUnitOfMemUnitSubgroup_mem {γ : NonnegValueGroup K} (w : Kˣ)
    (hw : w ∈ unitSubgroup K γ) :
    integerUnitOfMemUnitSubgroup w hw ∈ integerUnitSubgroup K γ :=
  mem_integerUnitSubgroup_iff.mpr (mem_unitSubgroup_iff.mp hw)

end IntegerUnitAPI

theorem antitone_integerUnitSubgroup : Antitone (integerUnitSubgroup K) :=
  fun _ _ hγ ↦ Subgroup.comap_mono (antitone_unitSubgroup K hγ)
theorem antitone_completionIntegerUnitSubgroup : Antitone (completionIntegerUnitSubgroup K) :=
  fun _ _ hγ ↦ antitone_integerUnitSubgroup (UniformSpace.Completion K)
    ((nonnegValueGroupCompletionOrderIso K).monotone hγ)

/-- Canonical principal-unit filtration on `𝒪[K]`. -/
@[expose] def integerBandFiltration : BandFiltration 𝒪[K] (NonnegValueGroup K) where
  subgroup := integerUnitSubgroup K
  antitone' := antitone_integerUnitSubgroup K
lemma integerBandFiltration_apply (γ : NonnegValueGroup K) :
    integerBandFiltration K γ = integerUnitSubgroup K γ := by rfl

/-- Canonical principal-unit filtration on `𝒪[UniformSpace.Completion K]`. -/
@[expose] noncomputable def completionIntegerBandFiltration :
    BandFiltration 𝒪[UniformSpace.Completion K] (NonnegValueGroup K) :=
  (integerBandFiltration (UniformSpace.Completion K)).comap
    ⟨nonnegValueGroupCompletionOrderIso K, (nonnegValueGroupCompletionOrderIso K).monotone⟩
lemma completionIntegerBandFiltration_apply (γ : NonnegValueGroup K) :
    completionIntegerBandFiltration K γ = completionIntegerUnitSubgroup K γ := by rfl

/-- Dense ring embedding `𝒪[K] →+* 𝒪[UniformSpace.Completion K]`. -/
noncomputable def integerCoeRingHom : 𝒪[K] →+* 𝒪[UniformSpace.Completion K] :=
  (UniformSpace.Completion.coeRingHom.comp (𝒪[K]).subtype).codRestrict
    (𝒪[UniformSpace.Completion K]) fun a ↦ by
      change Valued.v ((a : K) : UniformSpace.Completion K) ≤ 1
      rw [Valued.valuedCompletion_apply]; exact a.2
@[simp, grind =] lemma coe_integerCoeRingHom (a : 𝒪[K]) :
    (integerCoeRingHom K a : UniformSpace.Completion K) = ((a : K) : UniformSpace.Completion K) :=
  by rfl

/-- Pullback of `completionIntegerUnitSubgroup K γ` along `integerCoeRingHom K`. -/
theorem unitsMap_integerCoe_mem_iff {γ : NonnegValueGroup K} {u : (𝒪[K])ˣ} :
    Units.map (integerCoeRingHom K).toMonoidHom u ∈ completionIntegerUnitSubgroup K γ ↔
      u ∈ integerUnitSubgroup K γ := by
  rw [mem_completionIntegerUnitSubgroup_iff, mem_integerUnitSubgroup_iff]
  have hsub :
      (((Units.map (integerCoeRingHom K).toMonoidHom u : (𝒪[UniformSpace.Completion K])ˣ) :
          𝒪[UniformSpace.Completion K]) : UniformSpace.Completion K) - 1 =
        ((((u : 𝒪[K]) : K) - 1 : K) : UniformSpace.Completion K) := by
    change ((u : 𝒪[K]) : K) - (1 : UniformSpace.Completion K) = ↑(((u : 𝒪[K]) : K) - 1)
    rw [UniformSpace.Completion.coe_sub, UniformSpace.Completion.coe_one]
  rw [hsub, Valued.extension_extends]

/-- Density of `𝒪[K]` inside `𝒪[UniformSpace.Completion K]`. -/
theorem exists_coe_integer_extension_sub_lt {x : 𝒪[UniformSpace.Completion K]}
    (hx : (x : UniformSpace.Completion K) ≠ 0) (γ : NonnegValueGroup K) :
    ∃ a : 𝒪[K], (a : K) ≠ 0 ∧
      hv.v.restrict (a : K) = Valued.extension (x : UniformSpace.Completion K) ∧
      Valued.extension (((a : K) : UniformSpace.Completion K) - (x : UniformSpace.Completion K)) <
        Valued.extension (x : UniformSpace.Completion K) * (γ.toUnit : hv.v.ValueGroup₀) := by
  let xC : UniformSpace.Completion K := x
  let vC : Valuation (UniformSpace.Completion K) Γ₀ := Valued.v
  let e := valueGroup₀CompletionOrderMonoidIso K
  have hex_ne : Valued.extension xC ≠ 0 := Valued.extension_eq_zero_iff.not.mpr hx
  let δ : vC.ValueGroup₀ˣ := Units.mk0 (e (Valued.extension xC * (γ.toUnit : hv.v.ValueGroup₀)))
    ((map_ne_zero e).mpr (mul_ne_zero hex_ne γ.val_toUnit_ne_zero))
  obtain ⟨a, ha_mem⟩ := UniformSpace.Completion.denseRange_coe.mem_nhds
    (Valued.mem_nhds.mpr ⟨δ, Set.Subset.rfl⟩ :
      {y : UniformSpace.Completion K | vC.restrict (y - xC) < (δ : vC.ValueGroup₀)} ∈ 𝓝 xC)
  change vC.restrict ((a : UniformSpace.Completion K) - xC) <
    e (Valued.extension xC * (γ.toUnit : hv.v.ValueGroup₀)) at ha_mem
  rw [restrict_completion_eq, map_lt_map_iff e] at ha_mem
  have ha_lt_x : Valued.extension ((a : UniformSpace.Completion K) - xC) < Valued.extension xC :=
    lt_of_lt_of_le ha_mem (mul_le_of_le_one_right (zero_lt_iff.mpr hex_ne).le γ.val_toUnit_le_one)
  have hEqR : vC.restrict (a : UniformSpace.Completion K) = vC.restrict xC := by
    have hlt : vC.restrict ((a : UniformSpace.Completion K) - xC) < vC.restrict xC := by
      rw [restrict_completion_eq, restrict_completion_eq]; exact (map_lt_map_iff e).mpr ha_lt_x
    rw [← sub_add_cancel (a : UniformSpace.Completion K) xC]
    exact vC.restrict.map_add_eq_of_lt_right hlt
  have hrestrict_eq : hv.v.restrict a = Valued.extension xC := EquivLike.injective e
    (by rw [valueGroup₀CompletionOrderMonoidIso_restrict, hEqR, restrict_completion_eq])
  have ha_mem_int : a ∈ 𝒪[K] := by
    change hv.v a ≤ 1; rw [← Valued.valuedCompletion_apply a]
    have hEqV : vC (a : UniformSpace.Completion K) = vC xC := by
      simpa [Valuation.embedding_restrict] using congrArg ValueGroup₀.embedding hEqR
    exact hEqV ▸ x.2
  exact ⟨⟨a, ha_mem_int⟩, fun h0 ↦ hex_ne (by rw [← hrestrict_eq, show a = 0 from h0, map_zero]),
    hrestrict_eq, ha_mem⟩

/-- `𝒪[UniformSpace.Completion K]` is closed in `UniformSpace.Completion K`. -/
theorem isClosed_integer_completion :
    IsClosed (𝒪[UniformSpace.Completion K] : Set (UniformSpace.Completion K)) := by
  let vC : Valuation (UniformSpace.Completion K) Γ₀ := Valued.v
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hx_gt : (1 : Γ₀) < vC x := lt_of_not_ge hx
  have hx_ne : x ≠ 0 :=
    fun h0 ↦ not_lt_of_ge (zero_le : (0 : Γ₀) ≤ 1) (by rwa [h0, map_zero] at hx_gt)
  let α : vC.ValueGroup₀ˣ := Units.mk0 (vC.restrict x) ((Valuation.ne_zero_iff _).mpr hx_ne)
  refine Filter.mem_of_superset (Valued.mem_nhds.mpr ⟨α, Set.Subset.rfl⟩) fun y hy hy_mem ↦ ?_
  have hvy_eq : vC.restrict y = vC.restrict x := by
    rw [← sub_add_cancel y x]; exact vC.restrict.map_add_eq_of_lt_right hy
  have hvy : vC y = vC x := by
    simpa [Valuation.embedding_restrict] using congrArg ValueGroup₀.embedding hvy_eq
  exact not_lt_of_ge (hvy ▸ hy_mem) hx_gt

/-- `𝒪[UniformSpace.Completion K]` is complete for the induced valuation uniformity. -/
theorem completeSpace_integer_completion : CompleteSpace 𝒪[UniformSpace.Completion K] :=
  (isClosed_integer_completion K).completeSpace_coe

end IntegerFiltration

/-! ### Section 2: Valuation-Theoretic Null Criterion -/

section ValuationRingNull
variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] [hv : Valued K Γ₀]

/-- `Finset`-indexed valuation-theoretic characterization of null sums in `𝒪[K] / U_v^\gamma`. -/
theorem finset_sum_of_mk_integerBandFiltration_mem_nullIdeal_iff {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {a : ι → 𝒪[K]} (ha : ∀ i ∈ s, a i ≠ 0) (γ : NonnegValueGroup K) :
    (∑ i ∈ s, PointedFormalSum.of (QuotientBand.mk (integerBandFiltration K γ) (a i))) ∈
        Band.nullIdeal (QuotientBand 𝒪[K] (integerBandFiltration K γ)) ↔
      hv.v.restrict (∑ i ∈ s, (a i : K)) <
        (s.sup' hs fun i ↦ hv.v.restrict (a i : K)) * (γ.toUnit : hv.v.ValueGroup₀) := by
  rw [QuotientBand.finset_sum_of_mk_mem_nullIdeal_iff]
  simp_rw [Band.sum_of_mem_nullIdeal_ofCommRing_iff, integerBandFiltration_apply]
  let M : hv.v.ValueGroup₀ := s.sup' hs fun i ↦ hv.v.restrict (a i : K)
  let c : hv.v.ValueGroup₀ := (γ.toUnit : hv.v.ValueGroup₀)
  refine ⟨fun ⟨u, hu, hzero⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · rw [← finset_sum_of_mk_bandFiltration_mem_nullIdeal_iff hs
      (fun i hi h0 ↦ ha i hi (Subtype.ext h0)) γ, QuotientBand.finset_sum_of_mk_mem_nullIdeal_iff]
    simp_rw [Band.sum_of_mem_nullIdeal_ofCommRing_iff, bandFiltration_apply]
    exact ⟨fun i ↦ Units.map (𝒪[K]).subtype.toMonoidHom (u i), hu,
      by simpa [map_sum, map_mul] using congrArg (𝒪[K]).subtype hzero⟩
  · classical
    let S : K := ∑ i ∈ s, (a i : K)
    obtain ⟨j, hj, hjM⟩ := Finset.exists_mem_eq_sup' hs fun i ↦ hv.v.restrict (a i : K)
    have haj : (a j : K) ≠ 0 := fun h0 ↦ ha j hj (Subtype.ext h0)
    have hM_pos : 0 < M := by
      rw [show M = hv.v.restrict (a j : K) from hjM]
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff hv.v.restrict).mpr haj)
    have hquot_lt : hv.v.restrict ((a j : K)⁻¹ * S) < c := by
      rw [map_mul, map_inv₀, ← show M = hv.v.restrict (a j : K) from hjM]
      calc M⁻¹ * hv.v.restrict S < M⁻¹ * (M * c) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hM_pos)
        _ = c := inv_mul_cancel_left₀ hM_pos.ne' c
    have h1_ne : 1 - (a j : K)⁻¹ * S ≠ 0 := fun h0 ↦ lt_irrefl (1 : hv.v.ValueGroup₀) <| by
      have hlt1 := lt_of_lt_of_le hquot_lt γ.val_toUnit_le_one
      rwa [(sub_eq_zero.mp h0).symm, map_one] at hlt1
    let wjK : Kˣ := Units.mk0 (1 - (a j : K)⁻¹ * S) h1_ne
    have hwjK_mem : wjK ∈ unitSubgroup K γ := by
      rw [mem_unitSubgroup_iff]
      have hsub : (wjK : K) - 1 = -((a j : K)⁻¹ * S) := by
        change (1 - (a j : K)⁻¹ * S) - 1 = -((a j : K)⁻¹ * S); ring
      rw [hsub, Valuation.map_neg]; exact hquot_lt
    let u : ι → (𝒪[K])ˣ := fun i ↦ if i = j then integerUnitOfMemUnitSubgroup wjK hwjK_mem else 1
    refine ⟨u, fun i ↦ by
      dsimp only [u]; split_ifs
      exacts [integerUnitOfMemUnitSubgroup_mem wjK hwjK_mem, (integerUnitSubgroup K γ).one_mem], ?_⟩
    apply Subtype.ext
    change (𝒪[K]).subtype (∑ i ∈ s, a i * (u i : 𝒪[K])) = (𝒪[K]).subtype 0
    rw [map_sum, map_zero]
    have hterm : ∀ i, (𝒪[K]).subtype (a i * (u i : 𝒪[K])) = (a i : K) - if i = j then S else 0 :=
      fun i ↦ by
        rw [map_mul]; dsimp only [u]; split_ifs with hij
        · subst hij; change (a i : K) * (1 - (a i : K)⁻¹ * S) = (a i : K) - S
          rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ haj, one_mul]
        · simp
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq' s j (fun _ ↦ S),
      ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
    exact sub_self S

/-- `Fin r`-indexed valuation-theoretic characterization of null sums in `𝒪[K] / U_v^\gamma`. -/
theorem sum_of_mk_integerBandFiltration_mem_nullIdeal_iff {r : ℕ} (hr : 1 ≤ r) {a : Fin r → 𝒪[K]}
    (ha : ∀ i, a i ≠ 0) (γ : NonnegValueGroup K) :
    (∑ i, PointedFormalSum.of (QuotientBand.mk (integerBandFiltration K γ) (a i))) ∈
        Band.nullIdeal (QuotientBand 𝒪[K] (integerBandFiltration K γ)) ↔
      hv.v.restrict (∑ i, (a i : K)) <
        (Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i ↦ hv.v.restrict (a i : K)) *
          (γ.toUnit : hv.v.ValueGroup₀) :=
  finset_sum_of_mk_integerBandFiltration_mem_nullIdeal_iff ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    (fun i _ ↦ ha i) γ

/-- Completion-indexed valuation-theoretic characterization of null sums in
`𝒪[UniformSpace.Completion K] / U_{\widehat{v}}^\gamma`. -/
theorem finset_sum_of_mk_completionIntegerBandFiltration_mem_nullIdeal_iff {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) {a : ι → 𝒪[UniformSpace.Completion K]}
    (ha : ∀ i ∈ s, a i ≠ 0) (γ : NonnegValueGroup K) :
    (∑ i ∈ s, PointedFormalSum.of
        (QuotientBand.mk (completionIntegerBandFiltration K γ) (a i))) ∈
        Band.nullIdeal
          (QuotientBand 𝒪[UniformSpace.Completion K] (completionIntegerBandFiltration K γ)) ↔
      Valued.extension (∑ i ∈ s, (a i : UniformSpace.Completion K)) <
        (s.sup' hs fun i ↦ Valued.extension (a i : UniformSpace.Completion K)) *
          (γ.toUnit : hv.v.ValueGroup₀) := by
  let γ' := nonnegValueGroupCompletionOrderIso K γ
  change (∑ i ∈ s, PointedFormalSum.of
      (QuotientBand.mk (integerBandFiltration (UniformSpace.Completion K) γ') (a i))) ∈
      Band.nullIdeal (QuotientBand 𝒪[UniformSpace.Completion K]
        (integerBandFiltration (UniformSpace.Completion K) γ')) ↔ _
  rw [finset_sum_of_mk_integerBandFiltration_mem_nullIdeal_iff hs ha γ']
  let e := valueGroup₀CompletionOrderMonoidIso K
  have hsup : (s.sup' hs fun i ↦ (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).restrict
      (a i : UniformSpace.Completion K)) =
        e (s.sup' hs fun i ↦ Valued.extension (a i : UniformSpace.Completion K)) := by
    rw [orderIso_map_finset_sup' e hs]
    exact Finset.sup'_congr hs rfl fun i _ ↦
      restrict_completion_eq K (a i : UniformSpace.Completion K)
  rw [restrict_completion_eq K _, hsup, val_toUnit_nonnegValueGroupCompletionOrderIso K γ,
    ← map_mul e]
  exact map_lt_map_iff e

end ValuationRingNull

/-! ### Section 3: Quotient Embeddings and Finite-Level Comparison -/

section IntegerFiniteLevelComparison
variable (K : Type u) [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] [hv : Valued K Γ₀]

/-- Level-`γ` embedding $\mathcal{O}_K / U_v^\gamma \hookrightarrow K / U_v^\gamma$. -/
noncomputable def integerToFieldQuotientHom (γ : NonnegValueGroup K) :
    QuotientBand 𝒪[K] (integerBandFiltration K γ) →ᵇ QuotientBand K (bandFiltration K γ) :=
  QuotientBand.map (Band.ofRingHom (𝒪[K]).subtype) fun u hu ↦ by
    rw [bandFiltration_apply]
    have hEq : (Band.ofRingHom (𝒪[K]).subtype).unitsMap u =
        Units.map (𝒪[K]).subtype.toMonoidHom u := Units.ext (Band.ofRingHom_apply _ (u : 𝒪[K]))
    rw [hEq]; exact hu

@[simp, grind =] lemma integerToFieldQuotientHom_mk (γ : NonnegValueGroup K) (a : 𝒪[K]) :
    integerToFieldQuotientHom K γ (QuotientBand.mk (integerBandFiltration K γ) a) =
      QuotientBand.mk (bandFiltration K γ) (a : K) := by
  dsimp only [integerToFieldQuotientHom]; rw [QuotientBand.map_mk, Band.ofRingHom_apply]; rfl

theorem integerToFieldQuotientHom_injective (γ : NonnegValueGroup K) :
    Function.Injective (integerToFieldQuotientHom K γ) :=
  QuotientBand.ind₂ fun _ _ h ↦ by
    rw [integerToFieldQuotientHom_mk, integerToFieldQuotientHom_mk] at h
    rcases QuotientBand.mk_eq_mk_iff.mp h with ⟨w, hw, hba⟩
    exact QuotientBand.mk_eq_mk_iff.mpr
      ⟨integerUnitOfMemUnitSubgroup w hw, integerUnitOfMemUnitSubgroup_mem w hw, Subtype.ext hba⟩

theorem integerToFieldQuotientHom_reflectsNull (γ : NonnegValueGroup K) :
    (integerToFieldQuotientHom K γ).ReflectsNull := by
  rw [(integerToFieldQuotientHom K γ).reflectsNull_iff_forall_fin]
  intro r q hq; classical
  let a : Fin r → 𝒪[K] :=
    fun i ↦ (QuotientBand.mk_surjective (integerBandFiltration K γ) (q i)).choose
  have hqa : ∀ i, q i = QuotientBand.mk (integerBandFiltration K γ) (a i) := fun i ↦
    (QuotientBand.mk_surjective (integerBandFiltration K γ) (q i)).choose_spec.symm
  rw [← Band.sum_of_mem_nullIdeal_iff] at hq ⊢
  simp_rw [hqa, integerToFieldQuotientHom_mk] at hq; simp_rw [hqa]
  rw [QuotientBand.sum_of_mk_mem_nullIdeal_iff] at hq ⊢
  simp_rw [Band.sum_of_mem_nullIdeal_ofCommRing_iff] at hq ⊢
  rcases hq with ⟨w, hw, hzero⟩
  refine ⟨fun i ↦ integerUnitOfMemUnitSubgroup (w i) (hw i),
    fun i ↦ integerUnitOfMemUnitSubgroup_mem (w i) (hw i), Subtype.ext ?_⟩
  change (𝒪[K]).subtype (∑ i, a i * (integerUnitOfMemUnitSubgroup (w i) (hw i) : 𝒪[K])) =
    (𝒪[K]).subtype 0
  rw [map_sum, map_zero]; simp only [map_mul, Subring.coe_subtype]; exact hzero

/-- Finite-level band morphism $\mathcal{O}_K / U_v^\gamma \to \mathcal{O}_{\widehat{K}} /
U_{\widehat{v}}^\gamma$. -/
noncomputable def integerFiniteLevelHom (γ : NonnegValueGroup K) :
    QuotientBand 𝒪[K] (integerBandFiltration K γ) →ᵇ
      QuotientBand 𝒪[UniformSpace.Completion K] (completionIntegerBandFiltration K γ) :=
  QuotientBand.map (Band.ofRingHom (integerCoeRingHom K)) fun u hu ↦ by
    rw [completionIntegerBandFiltration_apply]
    have hEq : (Band.ofRingHom (integerCoeRingHom K)).unitsMap u =
        Units.map (integerCoeRingHom K).toMonoidHom u :=
      Units.ext (Band.ofRingHom_apply _ (u : 𝒪[K]))
    rw [hEq]; exact (unitsMap_integerCoe_mem_iff (K := K)).mpr hu

@[simp, grind =] lemma integerFiniteLevelHom_mk (γ : NonnegValueGroup K) (a : 𝒪[K]) :
    integerFiniteLevelHom K γ (QuotientBand.mk (integerBandFiltration K γ) a) =
      QuotientBand.mk (completionIntegerBandFiltration K γ) (integerCoeRingHom K a) := by
  dsimp only [integerFiniteLevelHom]; rw [QuotientBand.map_mk, Band.ofRingHom_apply]

/-- `integerFiniteLevelHom K γ` is bijective. -/
theorem integerFiniteLevelHom_bijective (γ : NonnegValueGroup K) :
    Function.Bijective (integerFiniteLevelHom K γ) := by
  let γ' := nonnegValueGroupCompletionOrderIso K γ
  refine ⟨fun q₁ q₂ h ↦ ?_, QuotientBand.ind fun x ↦ ?_⟩
  · apply integerToFieldQuotientHom_injective K γ
    apply (finiteLevelBandHom_bijective K γ).1
    have hcomm : ∀ q,
        finiteLevelBandHom K γ (integerToFieldQuotientHom K γ q) =
          integerToFieldQuotientHom (UniformSpace.Completion K) γ'
            (integerFiniteLevelHom K γ q) :=
      QuotientBand.ind fun a ↦ by
        rw [integerToFieldQuotientHom_mk, finiteLevelBandHom_mk, integerFiniteLevelHom_mk]
        exact (integerToFieldQuotientHom_mk (UniformSpace.Completion K) γ'
          (integerCoeRingHom K a)).symm
    rw [hcomm q₁, hcomm q₂, h]
  · by_cases hx : x = 0
    · subst hx; exact ⟨0, by rw [map_zero, map_zero]⟩
    · let xC : UniformSpace.Completion K := x
      have hxC : xC ≠ 0 := fun h0 ↦ hx (Subtype.ext h0)
      obtain ⟨a, haK, _, ha_mem⟩ := exists_coe_integer_extension_sub_lt K hxC γ
      have hex_ne : Valued.extension xC ≠ 0 := Valued.extension_eq_zero_iff.not.mpr hxC
      have haC : ((a : K) : UniformSpace.Completion K) ≠ 0 := by
        rw [Ne, ← UniformSpace.Completion.coe_zero, UniformSpace.Completion.coe_inj]; exact haK
      let wK : (UniformSpace.Completion K)ˣ :=
        (Units.mk0 xC hxC)⁻¹ * Units.mk0 ((a : K) : UniformSpace.Completion K) haC
      have hwK_mem : wK ∈ completionUnitSubgroup K γ := by
        rw [mem_completionUnitSubgroup_iff]
        have hsub : (wK : UniformSpace.Completion K) - 1 =
            xC⁻¹ * (((a : K) : UniformSpace.Completion K) - xC) := by
          change xC⁻¹ * ((a : K) : UniformSpace.Completion K) - 1 = _
          rw [mul_sub, inv_mul_cancel₀ hxC]
        rw [hsub, extension_mul, extension_inv]
        calc (Valued.extension xC)⁻¹ * Valued.extension (((a : K) : UniformSpace.Completion K) - xC)
            < (Valued.extension xC)⁻¹ * (Valued.extension xC * (γ.toUnit : hv.v.ValueGroup₀)) :=
              mul_lt_mul_of_pos_left ha_mem (inv_pos.mpr (zero_lt_iff.mpr hex_ne))
          _ = (γ.toUnit : hv.v.ValueGroup₀) := inv_mul_cancel_left₀ hex_ne _
      let w : (𝒪[UniformSpace.Completion K])ˣ :=
        integerUnitOfMemUnitSubgroup (γ := γ') wK⁻¹ ((completionUnitSubgroup K γ).inv_mem hwK_mem)
      have hxw : integerCoeRingHom K a * (w : 𝒪[UniformSpace.Completion K]) = x := Subtype.ext <| by
        change ((a : K) : UniformSpace.Completion K) *
            ((wK⁻¹ : (UniformSpace.Completion K)ˣ) : UniformSpace.Completion K) = xC
        rw [Units.val_inv_eq_inv_val]
        change ((a : K) : UniformSpace.Completion K) *
            (xC⁻¹ * ((a : K) : UniformSpace.Completion K))⁻¹ = xC
        rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel₀ haC, one_mul]
      refine ⟨QuotientBand.mk (integerBandFiltration K γ) a, ?_⟩
      rw [integerFiniteLevelHom_mk]
      exact QuotientBand.mk_eq_mk_iff.mpr
        ⟨w, integerUnitOfMemUnitSubgroup_mem (γ := γ') wK⁻¹
          ((completionUnitSubgroup K γ).inv_mem hwK_mem), hxw.symm⟩

private lemma sum_eq_sum_filter {B : Type*} [CommMonoidWithZero B] {r : ℕ}
    {f : Fin r → B} {p : Fin r → Prop} [DecidablePred p] (hp : ∀ i, ¬ p i → f i = 0) :
    (∑ i : Fin r, PointedFormalSum.of (f i)) =
      ∑ i ∈ Finset.univ.filter p, PointedFormalSum.of (f i) :=
  (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
    have hfi : f i = 0 := hp i (by simpa using hi); simp [hfi]).symm

/-- `integerFiniteLevelHom K γ` reflects null relations. -/
theorem integerFiniteLevelHom_reflectsNull (γ : NonnegValueGroup K) :
    (integerFiniteLevelHom K γ).ReflectsNull := by
  rw [(integerFiniteLevelHom K γ).reflectsNull_iff_forall_fin]
  intro r q hq; classical
  let a : Fin r → 𝒪[K] :=
    fun i ↦ (QuotientBand.mk_surjective (integerBandFiltration K γ) (q i)).choose
  have hqa : ∀ i, q i = QuotientBand.mk (integerBandFiltration K γ) (a i) := fun i ↦
    (QuotientBand.mk_surjective (integerBandFiltration K γ) (q i)).choose_spec.symm
  rw [← Band.sum_of_mem_nullIdeal_iff] at hq ⊢
  simp_rw [hqa, integerFiniteLevelHom_mk] at hq; simp_rw [hqa]
  rw [sum_eq_sum_filter (p := fun i ↦ a i ≠ 0) fun i hi ↦ by rw [not_not.mp hi, map_zero]]
  rw [sum_eq_sum_filter (p := fun i ↦ a i ≠ 0) fun i hi ↦ by
    rw [not_not.mp hi, map_zero, map_zero]] at hq
  set s : Finset (Fin r) := Finset.univ.filter fun i ↦ a i ≠ 0
  rcases s.eq_empty_or_nonempty with hs0 | hs
  · rw [hs0, Finset.sum_empty]; exact (Band.nullIdeal _).zero_mem
  · have ha_s : ∀ i ∈ s, a i ≠ 0 := fun i hi ↦ (Finset.mem_filter.mp hi).2
    have haC_s : ∀ i ∈ s, integerCoeRingHom K (a i) ≠ 0 := fun i hi h0 ↦ by
      have hK : ((a i : K) : UniformSpace.Completion K) = 0 := congrArg Subtype.val h0
      rw [← UniformSpace.Completion.coe_zero, UniformSpace.Completion.coe_inj] at hK
      exact ha_s i hi (Subtype.ext hK)
    rw [finset_sum_of_mk_completionIntegerBandFiltration_mem_nullIdeal_iff hs haC_s γ] at hq
    rw [finset_sum_of_mk_integerBandFiltration_mem_nullIdeal_iff hs ha_s γ]
    have hsum_coe : (∑ i ∈ s, (integerCoeRingHom K (a i) : UniformSpace.Completion K)) =
        ((∑ i ∈ s, (a i : K) : K) : UniformSpace.Completion K) := by
      simp_rw [coe_integerCoeRingHom]
      exact (map_sum (UniformSpace.Completion.coeRingHom : K →+* UniformSpace.Completion K)
        (fun i ↦ (a i : K)) s).symm
    have hsup_eq :
        (s.sup' hs fun i ↦
          Valued.extension (integerCoeRingHom K (a i) : UniformSpace.Completion K)) =
          s.sup' hs fun i ↦ hv.v.restrict (a i : K) :=
      Finset.sup'_congr hs rfl fun i _ ↦ by rw [coe_integerCoeRingHom, Valued.extension_extends]
    rwa [hsum_coe, Valued.extension_extends, hsup_eq] at hq

/-- Finite-level band isomorphism $\mathcal{O}_K / U_v^\gamma \xrightarrow{\simeq}
\mathcal{O}_{\widehat{K}} / U_{\widehat{v}}^\gamma$. -/
noncomputable def integerFiniteLevelEquiv (γ : NonnegValueGroup K) :
    QuotientBand 𝒪[K] (integerBandFiltration K γ) ≃ᵇ
      QuotientBand 𝒪[UniformSpace.Completion K] (completionIntegerBandFiltration K γ) :=
  BandEquiv.ofBijectiveReflects (integerFiniteLevelHom K γ)
    (integerFiniteLevelHom_bijective K γ) (integerFiniteLevelHom_reflectsNull K γ)

@[simp, grind =] theorem integerFiniteLevelEquiv_mk (γ : NonnegValueGroup K) (a : 𝒪[K]) :
    integerFiniteLevelEquiv K γ (QuotientBand.mk (integerBandFiltration K γ) a) =
      QuotientBand.mk (completionIntegerBandFiltration K γ) (integerCoeRingHom K a) := by
  dsimp only [integerFiniteLevelEquiv]
  rw [BandEquiv.ofBijectiveReflects_apply, integerFiniteLevelHom_mk]

theorem transition_integerFiniteLevelEquiv {γ₁ γ₂ : NonnegValueGroup K} (hγ : γ₁ ≤ γ₂)
    (q : QuotientBand 𝒪[K] (integerBandFiltration K γ₂)) :
    QuotientBand.transition ((completionIntegerBandFiltration K).antitone hγ)
        (integerFiniteLevelEquiv K γ₂ q) =
      integerFiniteLevelEquiv K γ₁
        (QuotientBand.transition ((integerBandFiltration K).antitone hγ) q) :=
  QuotientBand.ind (fun _ ↦ by
    rw [integerFiniteLevelEquiv_mk, QuotientBand.transition_mk, QuotientBand.transition_mk,
      integerFiniteLevelEquiv_mk]) q

end IntegerFiniteLevelComparison

/-! ### Section 4: Valuation-Ring Krasner Reconstruction -/

section ValuationRingKrasner
variable (K : Type u) [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] [hv : Valued K Γ₀]

private noncomputable def completionIntegerToFieldQuotientHom (γ : NonnegValueGroup K) :
    QuotientBand 𝒪[UniformSpace.Completion K] (completionIntegerBandFiltration K γ) →ᵇ
      QuotientBand (UniformSpace.Completion K) (completionBandFiltration K γ) :=
  integerToFieldQuotientHom (UniformSpace.Completion K) (nonnegValueGroupCompletionOrderIso K γ)

private lemma completionIntegerToFieldQuotientHom_mk (γ : NonnegValueGroup K)
    (a : 𝒪[UniformSpace.Completion K]) :
    completionIntegerToFieldQuotientHom K γ
        (QuotientBand.mk (completionIntegerBandFiltration K γ) a) =
      QuotientBand.mk (completionBandFiltration K γ) (a : UniformSpace.Completion K) :=
  integerToFieldQuotientHom_mk (UniformSpace.Completion K)
    (nonnegValueGroupCompletionOrderIso K γ) a

/-- Inverse-limit embedding $\varprojlim_\gamma \mathcal{O}_{\widehat{K}} / U_{\widehat{v}}^\gamma
\hookrightarrow \varprojlim_\gamma \widehat{K} / U_{\widehat{v}}^\gamma$. -/
noncomputable def completionIntegerToFieldLimitHom :
    (completionIntegerBandFiltration K).KrasnerCompletion →ᵇ
      (completionBandFiltration K).KrasnerCompletion :=
  (completionIntegerBandFiltration K).mapKrasnerCompletion (completionBandFiltration K)
    (completionIntegerToFieldQuotientHom K) fun _ _ _ ↦ QuotientBand.hom_ext fun _ ↦ by
      rw [BandHom.comp_apply, BandHom.comp_apply, completionIntegerToFieldQuotientHom_mk,
        QuotientBand.transition_mk, QuotientBand.transition_mk,
        completionIntegerToFieldQuotientHom_mk]

private theorem completionIntegerToFieldLimitHom_injective :
    Function.Injective (completionIntegerToFieldLimitHom K) :=
  BandFiltration.mapKrasnerCompletion_injective fun γ ↦
    integerToFieldQuotientHom_injective (UniformSpace.Completion K)
      (nonnegValueGroupCompletionOrderIso K γ)

private lemma completionIntegerToFieldLimitHom_apply
    (z : (completionIntegerBandFiltration K).KrasnerCompletion) (γ : NonnegValueGroup K) :
    completionIntegerToFieldLimitHom K z γ = completionIntegerToFieldQuotientHom K γ (z γ) :=
  BandFiltration.mapKrasnerCompletion_apply _ _ _ _ z γ

private noncomputable def completionFieldKrasnerEquiv :
    UniformSpace.Completion K ≃ᵇ (completionBandFiltration K).KrasnerCompletion :=
  (completeFieldKrasnerEquiv (UniformSpace.Completion K)).trans
    (completionBandFiltrationKrasnerEquiv K).symm

private lemma completionFieldKrasnerEquiv_apply (y : UniformSpace.Completion K)
    (γ : NonnegValueGroup K) :
    completionFieldKrasnerEquiv K y γ = QuotientBand.mk (completionBandFiltration K γ) y := by
  dsimp only [completionFieldKrasnerEquiv]
  rw [BandEquiv.trans_apply, completionBandFiltrationKrasnerEquiv_symm_apply,
    completeFieldKrasnerEquiv_apply, BandFiltration.canonicalHom_apply]; rfl

private lemma completionIntegerToFieldLimitHom_comp_canonicalHom
    (a : 𝒪[UniformSpace.Completion K]) :
    completionIntegerToFieldLimitHom K ((completionIntegerBandFiltration K).canonicalHom a) =
      completionFieldKrasnerEquiv K (a : UniformSpace.Completion K) := by
  ext γ; rw [completionIntegerToFieldLimitHom_apply, BandFiltration.canonicalHom_apply,
    completionIntegerToFieldQuotientHom_mk, completionFieldKrasnerEquiv_apply]

/-- Canonical band isomorphism reconstructing `𝒪[UniformSpace.Completion K]` from its own
principal-unit quotient bands. -/
noncomputable def completeIntegerKrasnerEquiv :
    𝒪[UniformSpace.Completion K] ≃ᵇ (completionIntegerBandFiltration K).KrasnerCompletion :=
  BandEquiv.ofBijectiveReflects (completionIntegerBandFiltration K).canonicalHom
    (by
      refine ⟨fun a b h ↦ ?_, fun z ↦ ?_⟩
      · have h1 := congrArg (completionIntegerToFieldLimitHom K) h
        rw [completionIntegerToFieldLimitHom_comp_canonicalHom,
          completionIntegerToFieldLimitHom_comp_canonicalHom] at h1
        exact Subtype.ext ((completionFieldKrasnerEquiv K).injective h1)
      · let x : UniformSpace.Completion K :=
          (completionFieldKrasnerEquiv K).symm (completionIntegerToFieldLimitHom K z)
        obtain ⟨a, ha⟩ := QuotientBand.mk_surjective (completionIntegerBandFiltration K ⊥) (z ⊥)
        have hmk : QuotientBand.mk (completionBandFiltration K ⊥) x =
            QuotientBand.mk (completionBandFiltration K ⊥) (a : UniformSpace.Completion K) := by
          rw [← completionFieldKrasnerEquiv_apply K x ⊥]; dsimp only [x]
          rw [BandEquiv.apply_symm_apply, completionIntegerToFieldLimitHom_apply, ← ha,
            completionIntegerToFieldQuotientHom_mk]
        rcases QuotientBand.mk_eq_mk_iff.mp hmk.symm with ⟨u, hu, hxu⟩
        have hx_mem : x ∈ 𝒪[UniformSpace.Completion K] := by
          change Valued.v x ≤ 1
          rw [hxu, map_mul, v_eq_one_of_mem_unitSubgroup hu, mul_one]; exact a.2
        refine ⟨⟨x, hx_mem⟩, completionIntegerToFieldLimitHom_injective K ?_⟩
        rw [completionIntegerToFieldLimitHom_comp_canonicalHom]
        exact (completionFieldKrasnerEquiv K).apply_symm_apply _)
    (by
      rw [BandHom.reflectsNull_iff_forall_fin]; intro r a ha
      have ha2 : Band.IsNullFamily (Finset.univ : Finset (Fin r))
          (fun i ↦ completionFieldKrasnerEquiv K (a i : UniformSpace.Completion K)) := by
        simpa only [completionIntegerToFieldLimitHom_comp_canonicalHom] using
          (completionIntegerToFieldLimitHom K).map_isNullFamily ha
      rw [BandEquiv.map_isNullFamily_iff, ← Band.sum_of_mem_nullIdeal_iff,
        Band.sum_of_mem_nullIdeal_ofCommRing_iff] at ha2
      rw [← Band.sum_of_mem_nullIdeal_iff, Band.sum_of_mem_nullIdeal_ofCommRing_iff]
      apply Subtype.ext
      change (𝒪[UniformSpace.Completion K]).subtype (∑ i, a i) =
        (𝒪[UniformSpace.Completion K]).subtype 0
      rwa [map_sum, map_zero])

@[simp, grind =] lemma completeIntegerKrasnerEquiv_apply (a : 𝒪[UniformSpace.Completion K]) :
    completeIntegerKrasnerEquiv K a = (completionIntegerBandFiltration K).canonicalHom a := by
  dsimp only [completeIntegerKrasnerEquiv]; exact BandEquiv.ofBijectiveReflects_apply _ _ _ a

/-- **Valuation-Ring Krasner Reconstruction Theorem**:
$\mathcal{O}_{\widehat{K}} \xrightarrow{\simeq}
\varprojlim_{\gamma \in \Gamma_{\ge 0}} \mathcal{O}_K / U_v^\gamma$. -/
noncomputable def integerKrasnerEquiv :
    𝒪[UniformSpace.Completion K] ≃ᵇ (integerBandFiltration K).KrasnerCompletion :=
  (completeIntegerKrasnerEquiv K).trans
    ((integerBandFiltration K).equivKrasnerCompletion (completionIntegerBandFiltration K)
      (integerFiniteLevelEquiv K) fun _ _ hγ q ↦ transition_integerFiniteLevelEquiv K hγ q).symm

@[simp, grind =] theorem integerFiniteLevelEquiv_integerKrasnerEquiv_apply
    (x : 𝒪[UniformSpace.Completion K]) (γ : NonnegValueGroup K) :
    integerFiniteLevelEquiv K γ (integerKrasnerEquiv K x γ) =
      QuotientBand.mk (completionIntegerBandFiltration K γ) x := by
  let z : (completionIntegerBandFiltration K).KrasnerCompletion := completeIntegerKrasnerEquiv K x
  have h1 : integerKrasnerEquiv K x γ = (integerFiniteLevelEquiv K γ).symm (z γ) := by
    dsimp only [integerKrasnerEquiv]; rw [BandEquiv.trans_apply]
    exact BandFiltration.equivKrasnerCompletion_symm_apply _ _ _ _ z γ
  refine ((congrArg (integerFiniteLevelEquiv K γ) h1).trans
    ((integerFiniteLevelEquiv K γ).apply_symm_apply _)).trans ?_
  dsimp only [z]; rw [completeIntegerKrasnerEquiv_apply, BandFiltration.canonicalHom_apply]

@[simp, grind =] theorem integerKrasnerEquiv_of_coe (a : 𝒪[K]) :
    integerKrasnerEquiv K (integerCoeRingHom K a) = (integerBandFiltration K).canonicalHom a := by
  ext γ; apply EquivLike.injective (integerFiniteLevelEquiv K γ)
  rw [integerFiniteLevelEquiv_integerKrasnerEquiv_apply, BandFiltration.canonicalHom_apply,
    integerFiniteLevelEquiv_mk]

end ValuationRingKrasner

section AbstractValuationRing
variable (R : Type u) (K : Type v) [CommRing R] [IsDomain R] [ValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- Canonical `Valued` structure on a fraction field `K` of a valuation ring `R`. -/
@[instance_reducible, expose] noncomputable def valuationRingValued :
    Valued K (ValuationRing.ValueGroup R K) := Valued.mk' (ValuationRing.valuation R K)
/-- Nonnegative value-group cone $\Gamma_{\ge 0}$ associated with a valuation ring `R`. -/
abbrev valuationRingNonnegValueGroup : Type v :=
  @NonnegValueGroup K _ (ValuationRing.ValueGroup R K) _ (valuationRingValued R K)
/-- Completion $\widehat{R} = \mathcal{O}_{\widehat{K}}$ of a valuation ring `R`. -/
abbrev ValuationRingCompletion : Type v :=
  @Valued.integer (@UniformSpace.Completion K (valuationRingValued R K).toUniformSpace) _
    (ValuationRing.ValueGroup R K) _ (@Valued.valuedCompletion K _ _ _ (valuationRingValued R K))

/-- Principal unit subgroup $U_v^\gamma = \{u \in R^\times \mid v(u - 1) > \gamma\}$ of `R`. -/
@[expose] noncomputable def valuationRingUnitSubgroup (γ : valuationRingNonnegValueGroup R K) :
    Subgroup Rˣ :=
  let _ := valuationRingValued R K
  (integerUnitSubgroup K γ).comap (Units.map (ValuationRing.equivInteger R K).toMonoidHom)

/-- Principal-unit filtration $(U_v^\gamma)_{\gamma \in \Gamma_{\ge 0}}$ on `R`. -/
@[expose] noncomputable def valuationRingFiltration :
    BandFiltration R (valuationRingNonnegValueGroup R K) :=
  let _ := valuationRingValued R K
  ⟨valuationRingUnitSubgroup R K,
    fun _ _ hγ ↦ Subgroup.comap_mono (antitone_integerUnitSubgroup K hγ)⟩

/-- **Abstract Valuation-Ring Krasner Reconstruction Theorem**:
for any valuation ring `R` with fraction field `K`, `ValuationRingCompletion R K` is canonically
isomorphic as a band to `(valuationRingFiltration R K).KrasnerCompletion`. -/
noncomputable def valuationRingKrasnerEquiv :
    let _ := valuationRingValued R K
    ValuationRingCompletion R K ≃ᵇ (valuationRingFiltration R K).KrasnerCompletion := by
  let _ := valuationRingValued R K
  let eInt : R ≃ᵇ 𝒪[K] := Band.ofRingEquiv (ValuationRing.equivInteger R K)
  have hmap : ∀ γ : NonnegValueGroup K,
      (valuationRingFiltration R K γ).map eInt.unitsEquiv.toMonoidHom =
        integerBandFiltration K γ := fun γ ↦ by
    ext w; rw [Subgroup.mem_map]
    refine ⟨fun ⟨u, hu, hwu⟩ ↦ ?_, fun hw ↦ ⟨eInt.unitsEquiv.symm w, ?_,
        eInt.unitsEquiv.apply_symm_apply w⟩⟩
    · rw [← hwu]; have heq : eInt.unitsEquiv.toMonoidHom u =
        Units.map (ValuationRing.equivInteger R K).toMonoidHom u :=
        Units.ext (Band.ofRingEquiv_apply (ValuationRing.equivInteger R K) (u : R))
      rw [heq]; exact hu
    · have heq : Units.map (ValuationRing.equivInteger R K).toMonoidHom (eInt.unitsEquiv.symm w) =
          w := Units.ext <| by
        change (ValuationRing.equivInteger R K) ((eInt.unitsEquiv.symm w : Rˣ) : R) = (w : 𝒪[K])
        rw [← Band.ofRingEquiv_apply (ValuationRing.equivInteger R K)]
        exact congrArg Units.val (eInt.unitsEquiv.apply_symm_apply w)
      change Units.map (ValuationRing.equivInteger R K).toMonoidHom (eInt.unitsEquiv.symm w) ∈
        integerUnitSubgroup K γ
      rw [heq]; exact hw
  let eLevel : ∀ γ : NonnegValueGroup K,
      QuotientBand R (valuationRingFiltration R K γ) ≃ᵇ
        QuotientBand 𝒪[K] (integerBandFiltration K γ) :=
    fun γ ↦ QuotientBand.mapEquiv eInt (hmap γ)
  exact (integerKrasnerEquiv K).trans
    ((valuationRingFiltration R K).equivKrasnerCompletion (integerBandFiltration K) eLevel
      fun _ _ _ q ↦ QuotientBand.ind (fun _ ↦ by
        dsimp only [eLevel]; rw [QuotientBand.mapEquiv_mk, QuotientBand.transition_mk,
          QuotientBand.transition_mk, QuotientBand.mapEquiv_mk]) q).symm

end AbstractValuationRing

end ValuationRingBand

end Papers.arxiv_2609_00820

end
