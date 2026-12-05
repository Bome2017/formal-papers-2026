module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Isabel Cortez, Till Hauser, "Induced
   dynamics and quasifactors for minimal equicontinuous actions on Stone spaces",
   arXiv:2602.11034, https://arxiv.org/abs/2602.11034. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11034.Defs

import PaperLib.Dynamics.Minimal.EllisSemigroup.AuslanderEllis

/-!
# Almost Periodicity, Auslander's Equivalence, and Normal Subgroup Minimal Components

Formalizes Section 3.1 (`main.tex:573-599`) of María Isabel Cortez and Till Hauser, *"Induced
dynamics and quasifactors for minimal equicontinuous actions on Stone spaces"*
(`arXiv:2602.11034`).

## Main declarations

- `IsRegularlyRecurrent.exists_normal_finiteIndex`: restricting to `Γ.normalCore` yields a normal
  finite-index subgroup witnessing regular recurrence.
- `IsRegularlyRecurrent.isAlmostPeriodicPt`,
  `IsPointwiseRegularlyRecurrent.isPointwiseAlmostPeriodic`: every regularly recurrent point is
  almost periodic.
- `isAlmostPeriodicPt_iff_isMinimalSet_closure_orbit`, `isMinimalSet_eq_or_disjoint`,
  `isPointwiseAlmostPeriodic_iff_sUnion_isMinimalSet`: orbit-closure characterization of almost
  periodicity and decomposition of pointwise almost periodic actions into pairwise disjoint
  minimal components.
- `isPointwiseAlmostPeriodic_of_isDistal`: distal compact Hausdorff actions are pointwise almost
  periodic.
- `IsUniformlyAlmostPeriodic.isPointwiseAlmostPeriodic`,
  `isUniformEquicontinuous_iff_isUniformlyAlmostPeriodic`,
  `isEquicontinuous_iff_isUniformlyAlmostPeriodic`: equivalence between equicontinuity and uniform
  almost periodicity on compact Hausdorff spaces.
- `lem_normalSubgroupMinimalComponents_minimal_counterexample`,
  `lem_normalSubgroupMinimalComponents_counterexample`: counterexamples showing that
  normal-subgroup descent of almost periodicity fails without finite index of `Γ`, even for a
  minimal Stone action.
- `lem_normalSubgroupMinimalComponents`: sharp repair under `[Γ.Normal] [Γ.FiniteIndex]`.

## Source correspondence

- `main.tex`: Section 3 (`573-577`), Section 3.1 (`579-599`),
  and `lem:normalSubgroupMinimalComponents` (`593-598`).
- Note: `lem:normalSubgroupMinimalComponents` (`main.tex:593-598`) is formalized with the
  finite-index hypothesis `[Γ.FiniteIndex]`; see `README.md#formalization-notes`.
-/

open Filter Set TopologicalSpace UniformSpace
open scoped Pointwise Topology Uniformity

namespace Papers.arxiv_2602_11034

public section

/-! ### Regular Recurrence and Almost Periodicity Basics -/

/-- By passing to the normal core `Γ.normalCore`, the finite-index subgroup witnessing regular
recurrence at an open neighborhood can always be chosen normal. -/
theorem IsRegularlyRecurrent.exists_normal_finiteIndex {G X : Type*} [Group G]
    [TopologicalSpace X] [SMul G X] {x : X} (hx : IsRegularlyRecurrent G x) {U : Set X}
    (hUo : IsOpen U) (hxU : x ∈ U) :
    ∃ Γ : Subgroup G, Γ.FiniteIndex ∧ Γ.Normal ∧ ∀ g ∈ Γ, g • x ∈ U := by
  rw [isRegularlyRecurrent_iff] at hx
  obtain ⟨Λ, hΛfi, hΛU⟩ := hx U hUo hxU
  have _ : Λ.FiniteIndex := hΛfi
  exact ⟨Λ.normalCore, Subgroup.finiteIndex_normalCore Λ, inferInstance,
    fun g hg ↦ hΛU g (Subgroup.normalCore_le Λ hg)⟩

/-- Every regularly recurrent point is almost periodic. -/
theorem IsRegularlyRecurrent.isAlmostPeriodicPt {G X : Type*} [Group G] [TopologicalSpace X]
    [SMul G X] {x : X} (hx : IsRegularlyRecurrent G x) : MulAction.IsAlmostPeriodicPt G x := by
  rw [isRegularlyRecurrent_iff] at hx
  refine MulAction.isAlmostPeriodicPt_iff_isOpen.mpr fun U hUo hxU ↦ ?_
  obtain ⟨Γ, hΓfi, hΓU⟩ := hx U hUo hxU
  have _ : Γ.FiniteIndex := hΓfi
  have hsynd : Set.IsSyndeticSet (Γ : Set G) :=
    (Subgroup.isSyndeticSet_coe_iff_finiteIndex Γ).mpr hΓfi
  exact hsynd.mono fun g hg ↦ MulAction.mem_returnTimes_iff.mpr (hΓU g hg)

/-- Every pointwise regularly recurrent action is pointwise almost periodic. -/
theorem IsPointwiseRegularlyRecurrent.isPointwiseAlmostPeriodic {G X : Type*} [Group G]
    [TopologicalSpace X] [SMul G X] (h : IsPointwiseRegularlyRecurrent G X) :
    IsPointwiseAlmostPeriodic G X := by
  rw [isPointwiseRegularlyRecurrent_iff] at h
  rw [isPointwiseAlmostPeriodic_iff]
  exact fun x ↦ (h x).isAlmostPeriodicPt

/-- On a compact Hausdorff space, `x` is almost periodic if and only if `closure (orbit G x)` is a
minimal `G`-set. -/
theorem isAlmostPeriodicPt_iff_isMinimalSet_closure_orbit {G X : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]
    {x : X} :
    MulAction.IsAlmostPeriodicPt G x ↔
      MulAction.IsMinimalSet G (closure (MulAction.orbit G x)) :=
  MulAction.isAlmostPeriodicPt_iff_isMinimalSet_closure_orbit

/-- Any two minimal `G`-sets are either equal or disjoint. -/
theorem isMinimalSet_eq_or_disjoint {G X : Type*} [TopologicalSpace X] [SMul G X]
    {K₁ K₂ : Set X} (hK₁ : MulAction.IsMinimalSet G K₁) (hK₂ : MulAction.IsMinimalSet G K₂) :
    K₁ = K₂ ∨ Disjoint K₁ K₂ :=
  hK₁.eq_or_disjoint hK₂

/-- On a compact Hausdorff space, an action is pointwise almost periodic if and only if minimal
components cover `X` (forming a partition by `isMinimalSet_eq_or_disjoint`). -/
theorem isPointwiseAlmostPeriodic_iff_sUnion_isMinimalSet {G X : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] :
    IsPointwiseAlmostPeriodic G X ↔ ⋃₀ {K : Set X | MulAction.IsMinimalSet G K} = Set.univ := by
  rw [isPointwiseAlmostPeriodic_iff]
  constructor
  · intro h
    refine Set.eq_univ_of_forall fun x ↦ ?_
    exact ⟨closure (MulAction.orbit G x),
      isAlmostPeriodicPt_iff_isMinimalSet_closure_orbit.mp (h x),
      subset_closure (MulAction.mem_orbit_self x)⟩
  · intro h x
    have hx : x ∈ ⋃₀ {K : Set X | MulAction.IsMinimalSet G K} := h ▸ Set.mem_univ x
    obtain ⟨K, hK, hxK⟩ := Set.mem_sUnion.mp hx
    exact hK.isAlmostPeriodicPt_of_isCompact hK.isClosed.isCompact hxK

/-- Every distal action on a compact Hausdorff uniform space is pointwise almost periodic. -/
theorem isPointwiseAlmostPeriodic_of_isDistal {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsDistal G X] : IsPointwiseAlmostPeriodic G X := by
  rw [isPointwiseAlmostPeriodic_iff]
  exact fun x ↦ MulAction.isAlmostPeriodicPt_of_isDistal x

/-- Every uniformly almost periodic action is pointwise almost periodic. -/
theorem IsUniformlyAlmostPeriodic.isPointwiseAlmostPeriodic {G X : Type*} [Group G]
    [UniformSpace X] [SMul G X] (h : IsUniformlyAlmostPeriodic G X) :
    IsPointwiseAlmostPeriodic G X := by
  rw [isUniformlyAlmostPeriodic_iff] at h
  rw [isPointwiseAlmostPeriodic_iff]
  intro x U hU
  obtain ⟨ε, hε, hεU⟩ := (nhds_basis_uniformity (𝓤 X).basis_sets).mem_iff.mp hU
  obtain ⟨S, hS, hSball⟩ := h ε hε
  exact hS.mono fun g hg ↦
    MulAction.mem_returnTimes_iff.mpr (hεU (SetRel.mem_ball.mpr (hSball x g hg)))

/-- **Auslander's Equivalence**: on a compact Hausdorff space, an action is uniformly
equicontinuous if and only if it is uniformly almost periodic. -/
theorem isUniformEquicontinuous_iff_isUniformlyAlmostPeriodic {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] :
    MulAction.IsUniformEquicontinuous G X ↔ IsUniformlyAlmostPeriodic G X := by
  rw [isUniformlyAlmostPeriodic_iff]
  constructor
  · intro heq ε hε
    classical
    obtain ⟨ε₀, ⟨hε₀_mem, hε₀_open⟩, hε₀_sub⟩ := uniformity_hasBasis_open.mem_iff.mp hε
    let E := MulAction.EllisSemigroup G X
    have hΦ_cont : Continuous (fun p : E × X ↦ (p.1 • p.2, p.2)) :=
      continuous_smul.prodMk continuous_snd
    have htube : ({1} : Set E) ×ˢ (Set.univ : Set X) ⊆
        (fun p : E × X ↦ (p.1 • p.2, p.2)) ⁻¹' ε₀ := by
      rintro ⟨p, x⟩ ⟨hp, _⟩
      rcases Set.mem_singleton_iff.mp hp with rfl
      change ((1 : E) • x, x) ∈ ε₀
      rw [one_smul]
      exact refl_mem_uniformity hε₀_mem
    obtain ⟨W, V, hWo, _, h1W, hVuniv, hWV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ
        (hε₀_open.preimage hΦ_cont) htube
    have hW_mem : ∀ p ∈ W, ∀ x : X, (p • x, x) ∈ ε := fun p hp x ↦
      hε₀_sub (hWV (Set.mk_mem_prod hp (hVuniv (Set.mem_univ x))))
    have hmul_open : IsOpen ((fun p : E × E ↦ p.1 * p.2) ⁻¹' W) :=
      hWo.preimage continuous_mul
    obtain ⟨U₁, U₂, hU₁o, hU₂o, h1U₁, h1U₂, hU₁₂⟩ :=
      isOpen_prod_iff.mp hmul_open (1 : E) (1 : E) (by simpa using h1W)
    let W₁ : Set E := U₁ ∩ U₂
    have hW₁o : IsOpen W₁ := hU₁o.inter hU₂o
    have h1W₁ : (1 : E) ∈ W₁ := ⟨h1U₁, h1U₂⟩
    have hW₁_mul : ∀ {a b : E}, a ∈ W₁ → b ∈ W₁ → a * b ∈ W := fun ha hb ↦
      hU₁₂ (Set.mk_mem_prod ha.1 hb.2)
    have hcov : (⋃ p : E, (p⁻¹ * ·) ⁻¹' W₁) = Set.univ := by
      refine Set.eq_univ_of_forall fun p ↦ Set.mem_iUnion.mpr ⟨p, ?_⟩
      change p⁻¹ * p ∈ W₁
      simpa using h1W₁
    obtain ⟨P, hP⟩ := isCompact_univ.elim_finite_subcover
      (fun p : E ↦ (p⁻¹ * ·) ⁻¹' W₁)
      (fun p ↦ hW₁o.preimage (continuous_const.mul continuous_id))
      hcov.symm.subset
    have happrox : ∀ p : E, ∃ t : G, MulAction.EllisSemigroup.toEllisSemigroup t * p ∈ W₁ := by
      intro p
      have hopen : IsOpen ((· * p) ⁻¹' W₁) := hW₁o.preimage (continuous_id.mul continuous_const)
      have hne : ((· * p) ⁻¹' W₁).Nonempty := ⟨p⁻¹, by simpa using h1W₁⟩
      exact MulAction.EllisSemigroup.denseRange_toEllisSemigroup.exists_mem_open hopen hne
    choose tOf htOf using happrox
    refine ⟨{g : G | ∀ x : X, (g • x, x) ∈ ε}, ?_, fun x g hg ↦ hg x⟩
    refine Set.isSyndeticSet_iff.mpr ⟨P.image tOf, fun g ↦ ?_⟩
    let q : E := MulAction.EllisSemigroup.toEllisSemigroup g
    have hq_mem : q ∈ ⋃ p ∈ P, (p⁻¹ * ·) ⁻¹' W₁ := hP (Set.mem_univ q)
    rcases Set.mem_iUnion₂.mp hq_mem with ⟨p, hpP, hqp⟩
    refine ⟨tOf p, Finset.mem_image_of_mem tOf hpP, fun x ↦ ?_⟩
    have hprod : MulAction.EllisSemigroup.toEllisSemigroup (tOf p * g) ∈ W := by
      rw [MulAction.EllisSemigroup.toEllisSemigroup_mul]
      have hassoc :
          MulAction.EllisSemigroup.toEllisSemigroup (tOf p) * q =
            (MulAction.EllisSemigroup.toEllisSemigroup (tOf p) * p) * (p⁻¹ * q) := by
        simp only [mul_assoc, mul_inv_cancel_left]
      rw [hassoc]
      exact hW₁_mul (htOf p) hqp
    have heval := hW_mem _ hprod x
    rw [MulAction.EllisSemigroup.smul_apply, MulAction.EllisSemigroup.toEllisSemigroup_apply]
      at heval
    exact heval
  · intro hUAP
    rw [MulAction.isUniformEquicontinuous_iff_entourage]
    intro ε hε
    rcases comp_symm_mem_uniformity_sets hε with ⟨ε₁, hε₁, _, hε₁comp⟩
    rcases comp_symm_mem_uniformity_sets hε₁ with ⟨δ, hδ, hδsym, hδcomp⟩
    obtain ⟨S, hS, hSball⟩ := hUAP δ hδ
    obtain ⟨F, hF⟩ := Set.isSyndeticSet_iff_exists_finset_mul_eq_univ.mp hS
    have hη_mem : (⋂ f ∈ F, {p : X × X | (f⁻¹ • p.1, f⁻¹ • p.2) ∈ δ}) ∈ 𝓤 X := by
      refine (Filter.biInter_finset_mem F).mpr fun f _ ↦ ?_
      have huc : UniformContinuous (fun x : X ↦ f⁻¹ • x) :=
        CompactSpace.uniformContinuous_of_continuous (continuous_const_smul f⁻¹)
      exact huc hδ
    refine ⟨⋂ f ∈ F, {p : X × X | (f⁻¹ • p.1, f⁻¹ • p.2) ∈ δ}, hη_mem, fun x y hxy g ↦ ?_⟩
    have hg_univ : g⁻¹ ∈ (F : Set G) * S := hF.symm ▸ Set.mem_univ g⁻¹
    rcases Set.mem_mul.mp hg_univ with ⟨f, hfF, s, hsS, hfs⟩
    have hg_eq : g = s⁻¹ * f⁻¹ := by
      have h1 : g = (g⁻¹)⁻¹ := (inv_inv g).symm
      rw [h1, ← hfs, mul_inv_rev]
    have huv : (f⁻¹ • x, f⁻¹ • y) ∈ δ := by
      simpa using (Set.mem_iInter₂.mp hxy f hfF)
    have hu : (s⁻¹ • (f⁻¹ • x), f⁻¹ • x) ∈ δ := by
      have hmem := hSball (s⁻¹ • (f⁻¹ • x)) s hsS
      rw [smul_inv_smul] at hmem
      exact SetRel.symm δ hmem
    have hv : (f⁻¹ • y, s⁻¹ • (f⁻¹ • y)) ∈ δ := by
      have hmem := hSball (s⁻¹ • (f⁻¹ • y)) s hsS
      rw [smul_inv_smul] at hmem
      exact hmem
    have h1 : (s⁻¹ • (f⁻¹ • x), f⁻¹ • y) ∈ ε₁ :=
      hδcomp (SetRel.mem_comp.mpr ⟨f⁻¹ • x, hu, huv⟩)
    have h2 : (f⁻¹ • y, s⁻¹ • (f⁻¹ • y)) ∈ ε₁ :=
      hδcomp (SetRel.mem_comp.mpr ⟨f⁻¹ • y, refl_mem_uniformity hδ, hv⟩)
    have h3 : (s⁻¹ • (f⁻¹ • x), s⁻¹ • (f⁻¹ • y)) ∈ ε :=
      hε₁comp (SetRel.mem_comp.mpr ⟨f⁻¹ • y, h1, h2⟩)
    simpa only [hg_eq, mul_smul] using h3

/-- On a compact Hausdorff space, equicontinuity is equivalent to uniform almost periodicity. -/
theorem isEquicontinuous_iff_isUniformlyAlmostPeriodic {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] :
    MulAction.IsEquicontinuous G X ↔ IsUniformlyAlmostPeriodic G X :=
  (MulAction.isEquicontinuous_iff_isUniformEquicontinuous).trans
    isUniformEquicontinuous_iff_isUniformlyAlmostPeriodic

/-! ### Normal Subgroup Minimal Components: Counterexample and Sharp Repair -/

private noncomputable def counterexamplePt (p : ℤ × ℤ) : Bool :=
  if p.2 = 0 then decide (p.1 = 0)
  else decide ((2 ^ (multiplicity 2 p.2.natAbs + 1) : ℤ) ∣ p.1)

private lemma counterexamplePt_shift_eq {R K : ℕ} (hRK : R < 2 ^ (K + 1)) {u v : ℤ}
    (hu : (2 ^ (K + 2) : ℤ) ∣ u) (hv : ∃ q : ℤ, v = 2 ^ (K + 1) + (2 ^ (K + 2) : ℤ) * q)
    {i j : ℤ} (hi : i.natAbs ≤ R) (hj : j.natAbs ≤ R) :
    counterexamplePt (i + u, j + v) = counterexamplePt (i, j) := by
  obtain ⟨q, rfl⟩ := hv
  have hv_factor : (2 ^ (K + 1) : ℤ) + (2 ^ (K + 2) : ℤ) * q =
      (2 ^ (K + 1) : ℤ) * (1 + 2 * q) := by
    rw [pow_succ]
    ring
  have hodd_ne : 1 + 2 * q ≠ 0 := by omega
  have hv_natAbs : ((2 ^ (K + 1) : ℤ) + (2 ^ (K + 2) : ℤ) * q).natAbs =
      2 ^ (K + 1) * (1 + 2 * q).natAbs := by
    rw [hv_factor, Int.natAbs_mul]
    simp
  have hjv_ne : j + (2 ^ (K + 1) + (2 ^ (K + 2) : ℤ) * q) ≠ 0 := by
    intro hzero
    have heq : (2 ^ (K + 1) + (2 ^ (K + 2) : ℤ) * q).natAbs = j.natAbs := by
      have : (2 ^ (K + 1) + (2 ^ (K + 2) : ℤ) * q) = -j := by omega
      rw [this, Int.natAbs_neg]
    have hpos : 0 < (1 + 2 * q).natAbs := Int.natAbs_pos.mpr hodd_ne
    have hle : 2 ^ (K + 1) ≤ 2 ^ (K + 1) * (1 + 2 * q).natAbs :=
      Nat.le_mul_of_pos_right _ hpos
    rw [← hv_natAbs, heq] at hle
    omega
  have h2pow_v : (2 ^ (K + 1) : ℤ) ∣ (2 ^ (K + 1) + (2 ^ (K + 2) : ℤ) * q) := by
    rw [hv_factor]
    exact dvd_mul_right _ _
  have hnot_2dvd_odd : ¬ 2 ∣ (1 + 2 * q).natAbs := by
    intro hdvd
    have h2z : (2 : ℤ) ∣ 1 + 2 * q := Int.natCast_dvd.mpr hdvd
    omega
  simp only [counterexamplePt, hjv_ne, ↓reduceIte]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte, zero_add]
    have hval : multiplicity 2 ((2 ^ (K + 1) : ℤ) + (2 ^ (K + 2) : ℤ) * q).natAbs = K + 1 := by
      rw [hv_natAbs]
      have hne2 : (1 + 2 * q).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hodd_ne
      have hfin_odd : FiniteMultiplicity 2 (1 + 2 * q).natAbs :=
        Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero hne2⟩
      have hfin_prod : FiniteMultiplicity 2 (2 ^ (K + 1) * (1 + 2 * q).natAbs) :=
        Nat.finiteMultiplicity_iff.mpr
          ⟨by decide, Nat.mul_pos (pow_pos (by decide) _) (Nat.pos_of_ne_zero hne2)⟩
      rw [multiplicity_mul Nat.prime_two.prime hfin_prod,
        multiplicity_pow_self_of_prime Nat.prime_two.prime,
        (multiplicity_eq_zero hfin_odd).mpr hnot_2dvd_odd, add_zero]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [decide_eq_true_eq, hval, Int.dvd_add_left hu]
    constructor
    · intro hdvd
      by_contra hi0
      have hi_pos : 0 < i.natAbs := Int.natAbs_pos.mpr hi0
      have hdvd_nat : 2 ^ (K + 2) ∣ i.natAbs := Int.natCast_dvd.mp (by simpa using hdvd)
      have hle : 2 ^ (K + 2) ≤ i.natAbs := Nat.le_of_dvd hi_pos hdvd_nat
      have hpow_lt : 2 ^ (K + 1) < 2 ^ (K + 2) :=
        Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
      omega
    · intro hi0
      subst hi0
      exact dvd_zero _
  · simp only [hj0, ↓reduceIte]
    let r := multiplicity 2 j.natAbs
    have hj_nat_ne : j.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hj0
    have hfin_j : FiniteMultiplicity 2 j.natAbs :=
      Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero hj_nat_ne⟩
    have hr_dvd : 2 ^ r ∣ j.natAbs := pow_multiplicity_dvd 2 j.natAbs
    have hr_ndvd : ¬ 2 ^ (r + 1) ∣ j.natAbs :=
      mt hfin_j.pow_dvd_iff_le_multiplicity.mp (by omega)
    have hr_le : r ≤ K := by
      have hle_j : 2 ^ r ≤ j.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hj_nat_ne) hr_dvd
      have hlt : 2 ^ r < 2 ^ (K + 1) := lt_of_le_of_lt (hle_j.trans hj) hRK
      exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt)
    have hr1_le : r + 1 ≤ K + 1 := Nat.succ_le_succ hr_le
    have hr_z : (2 ^ r : ℤ) ∣ j := Int.natCast_dvd.mpr (by simpa using hr_dvd)
    have hr_nz : ¬ (2 ^ (r + 1) : ℤ) ∣ j := fun h ↦
      hr_ndvd (Int.natCast_dvd.mp (by simpa using h))
    have hpow_v_r1 : (2 ^ (r + 1) : ℤ) ∣ (2 ^ (K + 1) + (2 ^ (K + 2) : ℤ) * q) := by
      have hsub : (2 ^ (r + 1) : ℤ) ∣ (2 ^ (K + 1) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow 2 hr1_le
      exact hsub.trans h2pow_v
    have hpow_v_r : (2 ^ r : ℤ) ∣ (2 ^ (K + 1) + (2 ^ (K + 2) : ℤ) * q) := by
      have hsub : (2 ^ r : ℤ) ∣ (2 ^ (r + 1) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow 2 (Nat.le_succ r)
      exact hsub.trans hpow_v_r1
    have hjv_dvd_r : 2 ^ r ∣ (j + (2 ^ (K + 1) + (2 ^ (K + 2) : ℤ) * q)).natAbs := by
      have h := Int.dvd_add hr_z hpow_v_r
      exact Int.natCast_dvd.mp (by simpa using h)
    have hjv_ndvd_r1 : ¬ 2 ^ (r + 1) ∣ (j + (2 ^ (K + 1) + (2 ^ (K + 2) : ℤ) * q)).natAbs := by
      intro hdvd
      have h : (2 ^ (r + 1) : ℤ) ∣ j + (2 ^ (K + 1) + (2 ^ (K + 2) : ℤ) * q) :=
        Int.natCast_dvd.mpr (by simpa using hdvd)
      exact hr_nz ((Int.dvd_add_left hpow_v_r1).mp h)
    have hjv_val : multiplicity 2 (j + (2 ^ (K + 1) + (2 ^ (K + 2) : ℤ) * q)).natAbs = r := by
      have hjv_nat_ne : (j + (2 ^ (K + 1) + (2 ^ (K + 2) : ℤ) * q)).natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr hjv_ne
      have hfin_jv : FiniteMultiplicity 2 (j + (2 ^ (K + 1) + (2 ^ (K + 2) : ℤ) * q)).natAbs :=
        Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero hjv_nat_ne⟩
      have hle_r : r ≤ multiplicity 2 (j + (2 ^ (K + 1) + (2 ^ (K + 2) : ℤ) * q)).natAbs :=
        hfin_jv.pow_dvd_iff_le_multiplicity.mp hjv_dvd_r
      have hnot_r1 :
          ¬ r + 1 ≤ multiplicity 2 (j + (2 ^ (K + 1) + (2 ^ (K + 2) : ℤ) * q)).natAbs :=
        fun h ↦ hjv_ndvd_r1 (hfin_jv.pow_dvd_iff_le_multiplicity.mpr h)
      omega
    have hpow_u : (2 ^ (r + 1) : ℤ) ∣ u := by
      have hsub : (2 ^ (r + 1) : ℤ) ∣ (2 ^ (K + 2) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow 2 (hr1_le.trans (Nat.le_succ _))
      exact hsub.trans hu
    refine Bool.eq_iff_iff.mpr ?_
    simp only [decide_eq_true_eq, hjv_val, Int.dvd_add_left hpow_u]
    rfl

private def counterexampleSmul (g : Multiplicative (ℤ × ℤ)) (f : ℤ × ℤ → Bool) :
    ℤ × ℤ → Bool :=
  fun p ↦ f (p.1 + (Multiplicative.toAdd g).1, p.2 + (Multiplicative.toAdd g).2)

private lemma counterexample_almostPeriodic :
    let act : MulAction (Multiplicative (ℤ × ℤ)) (ℤ × ℤ → Bool) :=
      { smul := counterexampleSmul
        one_smul := fun f ↦ funext fun _ ↦ by
          change f (_ + 0, _ + 0) = f _
          simp
        mul_smul := fun g h f ↦ funext fun _ ↦ by
          change f (_ + ((Multiplicative.toAdd g).1 + (Multiplicative.toAdd h).1),
              _ + ((Multiplicative.toAdd g).2 + (Multiplicative.toAdd h).2)) =
            f ((_ + (Multiplicative.toAdd g).1) + (Multiplicative.toAdd h).1,
              (_ + (Multiplicative.toAdd g).2) + (Multiplicative.toAdd h).2)
          simp [add_assoc] }
    @MulAction.IsAlmostPeriodicPt (Multiplicative (ℤ × ℤ)) (ℤ × ℤ → Bool) _ _
      act.toSMul counterexamplePt := by
  intro act
  let G := Multiplicative (ℤ × ℤ)
  rw [@MulAction.isAlmostPeriodicPt_iff_isOpen G (ℤ × ℤ → Bool) _ _ act.toSMul]
  intro U hUo hxU
  rw [isOpen_pi_iff] at hUo
  obtain ⟨t, W, hW, hWU⟩ := hUo counterexamplePt hxU
  let R : ℕ := t.sup (fun p ↦ max p.1.natAbs p.2.natAbs)
  have hRK : R < 2 ^ (R + 1) :=
    lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self R))
  let M : ℤ := (2 ^ (R + 2) : ℤ)
  have hM_pos : 0 < M := by positivity
  let F : Finset G := ((Finset.Ico 0 M).product (Finset.Ico 0 M)).image Multiplicative.ofAdd
  refine Set.isSyndeticSet_iff.mpr ⟨F, fun s ↦ ?_⟩
  let a := (Multiplicative.toAdd s).1
  let b := (Multiplicative.toAdd s).2
  let c : ℤ := (-a) % M
  let d : ℤ := (2 ^ (R + 1) - b) % M
  have hc_mem : c ∈ Finset.Ico 0 M := Finset.mem_Ico.mpr
    ⟨Int.emod_nonneg (-a) hM_pos.ne', Int.emod_lt_of_pos (-a) hM_pos⟩
  have hd_mem : d ∈ Finset.Ico 0 M := Finset.mem_Ico.mpr
    ⟨Int.emod_nonneg _ hM_pos.ne', Int.emod_lt_of_pos _ hM_pos⟩
  refine ⟨Multiplicative.ofAdd (c, d),
    Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hc_mem, hd_mem⟩), ?_⟩
  refine (@MulAction.mem_returnTimes_iff G (ℤ × ℤ → Bool) act.toSMul _ _ _).mpr
    (hWU fun p hp ↦ ?_)
  have hu : M ∣ c + a := by
    have hdiv := Int.emod_add_mul_ediv (-a) M
    refine ⟨-((-a) / M), ?_⟩
    linarith
  have hv : ∃ q : ℤ, d + b = 2 ^ (R + 1) + M * q := by
    have hdiv := Int.emod_add_mul_ediv (2 ^ (R + 1) - b) M
    refine ⟨-((2 ^ (R + 1) - b) / M), ?_⟩
    linarith
  have hsup : max p.1.natAbs p.2.natAbs ≤ R := Finset.le_sup (f := fun q : ℤ × ℤ ↦
    max q.1.natAbs q.2.natAbs) hp
  have hi : p.1.natAbs ≤ R := le_trans (le_max_left _ _) hsup
  have hj : p.2.natAbs ≤ R := le_trans (le_max_right _ _) hsup
  have heq : (act.smul (Multiplicative.ofAdd (c, d) * s) counterexamplePt) p =
      counterexamplePt p := by
    change counterexamplePt (p.1 + (c + a), p.2 + (d + b)) = counterexamplePt (p.1, p.2)
    exact counterexamplePt_shift_eq hRK hu hv hi hj
  change (act.smul (Multiplicative.ofAdd (c, d) * s) counterexamplePt) p ∈ W p
  rw [heq]
  exact (hW p hp).2

/-- Counterexample showing that normal-subgroup descent of almost periodicity fails without the
`[Γ.FiniteIndex]` hypothesis: a minimal compact Hausdorff action of `G = ℤ × ℤ`, an almost
periodic point `x`, and a normal (infinite-index) subgroup `Γ = ℤ × {0}` such that `1 • x` is not
almost periodic for `Γ`. -/
theorem lem_normalSubgroupMinimalComponents_minimal_counterexample :
    ∃ (G X : Type) (_ : Group G) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : T2Space X) (_ : Nontrivial X) (_ : MulAction G X) (_ : ContinuousConstSMul G X)
      (Γ : Subgroup G) (_ : Γ.Normal) (x : X) (g : G),
      MulAction.IsMinimal G X ∧ ¬ Γ.FiniteIndex ∧
        MulAction.IsAlmostPeriodicPt G x ∧ ¬ MulAction.IsAlmostPeriodicPt Γ (g • x) := by
  let G := Multiplicative (ℤ × ℤ)
  let Γ : Subgroup G := AddSubgroup.toSubgroup ((⊤ : AddSubgroup ℤ).prod (⊥ : AddSubgroup ℤ))
  have hΓn : Γ.Normal := inferInstance
  have hΓinf : ¬ Γ.FiniteIndex := by
    intro hfi
    have _ : Finite (G ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex.finite
    let φ : ℤ → G ⧸ Γ := fun n ↦ QuotientGroup.mk (Multiplicative.ofAdd (0, n))
    have hinj : Function.Injective φ := fun a b hab ↦ by
      rw [QuotientGroup.eq] at hab
      change Multiplicative.toAdd
        ((Multiplicative.ofAdd ((0 : ℤ), a))⁻¹ * Multiplicative.ofAdd ((0 : ℤ), b)) ∈
          (⊤ : AddSubgroup ℤ).prod (⊥ : AddSubgroup ℤ) at hab
      simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, Prod.fst_neg, Prod.snd_neg, Prod.fst_add,
        Prod.snd_add, AddSubgroup.mem_prod, AddSubgroup.mem_top, AddSubgroup.mem_bot,
        true_and] at hab
      omega
    exact (Infinite.of_injective φ hinj).not_finite ‹_›
  let act : MulAction G (ℤ × ℤ → Bool) :=
    { smul := counterexampleSmul
      one_smul := fun f ↦ funext fun _ ↦ by
        change f (_ + 0, _ + 0) = f _
        simp
      mul_smul := fun g h f ↦ funext fun _ ↦ by
        change f (_ + ((Multiplicative.toAdd g).1 + (Multiplicative.toAdd h).1),
            _ + ((Multiplicative.toAdd g).2 + (Multiplicative.toAdd h).2)) =
          f ((_ + (Multiplicative.toAdd g).1) + (Multiplicative.toAdd h).1,
            (_ + (Multiplicative.toAdd g).2) + (Multiplicative.toAdd h).2)
        simp [add_assoc] }
  let _ : MulAction G (ℤ × ℤ → Bool) := act
  have hcc : ContinuousConstSMul G (ℤ × ℤ → Bool) :=
    ⟨fun g ↦ continuous_pi fun p ↦ continuous_apply _⟩
  have hap : MulAction.IsAlmostPeriodicPt G counterexamplePt := counterexample_almostPeriodic
  let K : Set (ℤ × ℤ → Bool) := closure (MulAction.orbit G counterexamplePt)
  have hK : MulAction.IsMinimalSet G K := hap.isMinimalSet_closure_orbit
  let S := SubMulAction.ofIsMinimalSet hK
  have hx₀K : counterexamplePt ∈ K := subset_closure (MulAction.mem_orbit_self _)
  let x : S := ⟨counterexamplePt, (SubMulAction.mem_ofIsMinimalSet_iff hK).mpr hx₀K⟩
  have hK_cpt : CompactSpace S := SubMulAction.compactSpace_of_isClosed
    (by rw [SubMulAction.coe_ofIsMinimalSet]; exact hK.isClosed)
  have hK_min : MulAction.IsMinimal G S := SubMulAction.isMinimal_of_isMinimalSet hK
  have hK_nt : Nontrivial S := by
    have hmem : Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) • counterexamplePt ∈ S :=
      (SubMulAction.mem_ofIsMinimalSet_iff hK).mpr
        (subset_closure (MulAction.mem_orbit _ _))
    refine ⟨⟨x, ⟨Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) • counterexamplePt, hmem⟩, fun heq ↦ ?_⟩⟩
    have hval := congrArg (fun z : S ↦ (z : ℤ × ℤ → Bool) (0, 0)) heq
    have hl : counterexamplePt (0, 0) = true := by simp [counterexamplePt]
    have hr : (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) • counterexamplePt) (0, 0) = false := by
      change counterexamplePt (0 + 1, 0 + 0) = false
      simp [counterexamplePt]
    change counterexamplePt (0, 0) =
      (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) • counterexamplePt) (0, 0) at hval
    rw [hl, hr] at hval
    exact Bool.false_ne_true hval.symm
  have hx_apG : MulAction.IsAlmostPeriodicPt G x :=
    (MulAction.isMinimalSet_univ_iff.mpr ⟨⟨x⟩, hK_min⟩).isAlmostPeriodicPt_of_isCompact
      isCompact_univ (Set.mem_univ x)
  have hnapΓ : ¬ MulAction.IsAlmostPeriodicPt Γ ((1 : G) • x) := by
    rw [one_smul, MulAction.isAlmostPeriodicPt_iff_isOpen]
    intro h
    let U : Set S := {z : S | (z : ℤ × ℤ → Bool) (0, 0) = true}
    have hUo : IsOpen U := by
      change IsOpen
        (((fun p : ℤ × ℤ → Bool ↦ p (0, 0)) ∘ Subtype.val) ⁻¹' ({true} : Set Bool))
      exact (isOpen_discrete {true}).preimage
        ((continuous_apply (0, 0)).comp continuous_subtype_val)
    have hxU : x ∈ U := by
      change counterexamplePt (0, 0) = true
      simp [counterexamplePt]
    have hsynd := h U hUo hxU
    have hsub : MulAction.returnTimes Γ x U ⊆ {(1 : Γ)} := by
      intro γ hγ
      rw [MulAction.mem_returnTimes_iff] at hγ
      have hsnd : (Multiplicative.toAdd (γ : G)).2 = 0 := by
        have hmem : Multiplicative.toAdd (γ : G) ∈
            (⊤ : AddSubgroup ℤ).prod (⊥ : AddSubgroup ℤ) := γ.2
        exact (AddSubgroup.mem_prod.mp hmem).2
      have hfst : (Multiplicative.toAdd (γ : G)).1 = 0 := by
        have heval : ((γ : G) • counterexamplePt) (0, 0) = true := hγ
        change counterexamplePt (0 + (Multiplicative.toAdd (γ : G)).1,
          0 + (Multiplicative.toAdd (γ : G)).2) = true at heval
        rw [hsnd, zero_add, zero_add] at heval
        simpa [counterexamplePt] using heval
      apply Set.mem_singleton_iff.mpr
      ext1
      apply Multiplicative.toAdd.injective
      ext <;> simp [hfst, hsnd]
    obtain ⟨F, hF⟩ := Set.isSyndeticSet_iff.mp (hsynd.mono hsub)
    have hfinΓ : Finite Γ := by
      refine Finite.of_injective (fun s : Γ ↦ (⟨s⁻¹, by
        obtain ⟨t, htF, hts⟩ := hF s
        have ht1 : t * s = 1 := Set.mem_singleton_iff.mp hts
        have heq : s⁻¹ = t := (eq_inv_of_mul_eq_one_left ht1).symm
        rwa [heq]⟩ : F)) fun s₁ s₂ h ↦ inv_injective (Subtype.mk.inj h)
    let ψ : ℤ → Γ := fun n ↦ ⟨Multiplicative.ofAdd (n, 0),
      AddSubgroup.mem_prod.mpr ⟨trivial, rfl⟩⟩
    have hψinj : Function.Injective ψ := fun a b hab ↦ by
      have := congrArg (fun γ : Γ ↦ (Multiplicative.toAdd (γ : G)).1) hab
      simpa [ψ] using this
    exact (Infinite.of_injective ψ hψinj).not_finite hfinΓ
  exact ⟨G, S, inferInstance, inferInstance, hK_cpt, inferInstance, hK_nt, inferInstance,
    inferInstance, Γ, hΓn, x, 1, hK_min, hΓinf, hx_apG, hnapΓ⟩

/-- Counterexample negating unrestricted normal-subgroup descent of almost periodicity when `Γ` is
not assumed to have finite index. -/
theorem lem_normalSubgroupMinimalComponents_counterexample :
    ∃ (G X : Type) (_ : Group G) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : T2Space X) (_ : Nontrivial X) (_ : MulAction G X) (_ : ContinuousConstSMul G X)
      (Γ : Subgroup G) (_ : Γ.Normal) (x : X) (g : G),
      MulAction.IsAlmostPeriodicPt G x ∧ ¬ MulAction.IsAlmostPeriodicPt Γ (g • x) := by
  obtain ⟨G, X, _, _, _, _, _, _, _, Γ, hΓn, x, g, _, _, hap, hnap⟩ :=
    lem_normalSubgroupMinimalComponents_minimal_counterexample
  exact ⟨G, X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Γ, hΓn, x, g, hap, hnap⟩

/-- **Sharp repair of normal-subgroup minimal-component descent**: if `x` is almost periodic for a
compact Hausdorff action `(X, G)` and `Γ ≤ G` is normal of finite index, then `g • x` is almost
periodic for `(X, Γ)` for every `g : G`. -/
theorem lem_normalSubgroupMinimalComponents {G X : Type*} [Group G] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]
    (Γ : Subgroup G) [Γ.Normal] [Γ.FiniteIndex] {x : X}
    (hx : MulAction.IsAlmostPeriodicPt G x) (g : G) :
    MulAction.IsAlmostPeriodicPt Γ (g • x) := by
  let K : Set X := closure (MulAction.orbit G x)
  have hK : MulAction.IsMinimalSet G K := hx.isMinimalSet_closure_orbit
  let S := SubMulAction.ofIsMinimalSet hK
  have _ : CompactSpace S := SubMulAction.compactSpace_of_isClosed
    (by rw [SubMulAction.coe_ofIsMinimalSet]; exact hK.isClosed)
  have _ : MulAction.IsMinimal G S := SubMulAction.isMinimal_of_isMinimalSet hK
  have hyK : g • x ∈ K := subset_closure (MulAction.mem_orbit x g)
  let y : S := ⟨g • x, (SubMulAction.mem_ofIsMinimalSet_iff hK).mpr hyK⟩
  have hKΓ : MulAction.IsMinimalSet Γ (closure (MulAction.orbit Γ y)) :=
    MulAction.isMinimalSet_closure_orbit_of_finiteIndex_normal (G := G) (X := S) Γ y
  have hy_ap : MulAction.IsAlmostPeriodicPt Γ y :=
    hKΓ.isAlmostPeriodicPt_of_isCompact isClosed_closure.isCompact
      (subset_closure (MulAction.mem_orbit_self y))
  refine MulAction.isAlmostPeriodicPt_iff_isOpen.mpr fun U hUo hgU ↦ ?_
  have hsynd := MulAction.isAlmostPeriodicPt_iff_isOpen.mp hy_ap
    (Subtype.val ⁻¹' U) (hUo.preimage continuous_subtype_val) hgU
  exact hsynd.mono fun γ hγ ↦ hγ

end

end Papers.arxiv_2602_11034
