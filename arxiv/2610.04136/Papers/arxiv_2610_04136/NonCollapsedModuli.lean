module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Continuous Families of
   Central Configurations for Even-Power Homogeneous Potentials", arXiv:2610.04136 (v1),
   https://arxiv.org/abs/2610.04136v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04136.Defs

import Papers.arxiv_2610_04136.DesignModuliCharts

/-!
# Hausdorff Similarity Moduli Space on Non-Collapsed Configurations

Defines the open subset `nonCollapsedConfigs N V` of non-collapsed $N$-body configurations and its
mass-preserving similarity quotient `nonCollapsedWeightedModuli N V m`, proving that the quotient
projection is an open quotient map onto a Hausdorff (`T2Space`), second-countable space for
`arXiv:2610.04136v1` (*Continuous Families of Central Configurations for Even-Power Homogeneous
Potentials* by Paweł Nurowski).

## Main declarations

* `Papers.arxiv_2610_04136.nonCollapsedConfigs`,
  `Papers.arxiv_2610_04136.isOpen_nonCollapsedConfigs`,
  `Papers.arxiv_2610_04136.nonCollapsedWeightedSetoid`,
  `Papers.arxiv_2610_04136.nonCollapsedWeightedModuli`.
* `Papers.arxiv_2610_04136.isOpenMap_mk_nonCollapsedWeightedModuli`,
  `Papers.arxiv_2610_04136.isOpenQuotientMap_mk_nonCollapsedWeightedModuli`,
  `Papers.arxiv_2610_04136.secondCountableTopology_nonCollapsedWeightedModuli`,
  `Papers.arxiv_2610_04136.t2Space_nonCollapsedWeightedModuli`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  Sections 4.2 and 5.2 (Hausdorff similarity moduli space $\Omega_+ / \sim_m$).

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open MeasureTheory Metric Set Finset Filter Topology TopologicalSpace
open _root_.Dynamics
open Papers.arxiv_2610_04136.Dynamics
open scoped RealInnerProductSpace Topology

section NonCollapsedModuli

/-- Configurations in `Fin N → V` that are not totally collapsed to a single point. -/
@[expose] def nonCollapsedConfigs (N : ℕ) (V : Type*) : Set (Fin N → V) :=
  {q | ∃ i j : Fin N, q i ≠ q j}

theorem nonCollapsedConfigs_def (N : ℕ) (V : Type*) :
    nonCollapsedConfigs N V = {q | ∃ i j : Fin N, q i ≠ q j} :=
  rfl

@[grind =]
theorem mem_nonCollapsedConfigs_iff {N : ℕ} {V : Type*} {q : Fin N → V} :
    q ∈ nonCollapsedConfigs N V ↔ ∃ i j : Fin N, q i ≠ q j :=
  Iff.rfl

theorem isOpen_nonCollapsedConfigs (N : ℕ) {V : Type*} [TopologicalSpace V] [T2Space V] :
    IsOpen (nonCollapsedConfigs N V) := by
  have heq : nonCollapsedConfigs N V =
      ⋃ (i : Fin N) (j : Fin N), {q : Fin N → V | q i ≠ q j} := by
    ext q; simp [nonCollapsedConfigs]
  rw [heq]
  exact isOpen_iUnion fun i ↦ isOpen_iUnion fun j ↦
    isOpen_ne_fun (continuous_apply i) (continuous_apply j)

/-- Weighted similarity equivalence relation restricted to `nonCollapsedConfigs N V`. -/
@[expose] def nonCollapsedWeightedSetoid (N : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (m : Fin N → ℝ) : Setoid (nonCollapsedConfigs N V) :=
  (weightedSimilarSetoid V m).comap Subtype.val

/-- Quotient space of non-collapsed configurations modulo Euclidean similarities and
mass-preserving permutations. -/
@[expose] def nonCollapsedWeightedModuli (N : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (m : Fin N → ℝ) : Type _ :=
  Quotient (nonCollapsedWeightedSetoid N V m)

/-- Quotient topology on `nonCollapsedWeightedModuli N V m`. -/
scoped instance instTopologicalSpaceNonCollapsedWeightedModuli (N : ℕ) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (m : Fin N → ℝ) :
    TopologicalSpace (nonCollapsedWeightedModuli N V m) :=
  inferInstanceAs (TopologicalSpace (Quotient (nonCollapsedWeightedSetoid N V m)))

open scoped Papers.arxiv_2610_04136

private def ambientSimHomeomorph {N : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (a : V) {s : ℝ} (hs : 0 < s) (Q : V ≃ₗᵢ[ℝ] V)
    (π : Equiv.Perm (Fin N)) : (Fin N → V) ≃ₜ (Fin N → V) where
  toFun q i := a + s • Q (q (π i))
  invFun q' i := s⁻¹ • Q.symm (q' (π.symm i) - a)
  left_inv q := funext fun i ↦ by
    simp [add_sub_cancel_left, LinearIsometryEquiv.symm_apply_apply, inv_smul_smul₀ hs.ne']
  right_inv q' := funext fun i ↦ by
    simp [LinearIsometryEquiv.apply_symm_apply, smul_inv_smul₀ hs.ne']
  continuous_toFun := continuous_pi fun i ↦
    continuous_const.add (continuous_const.smul (Q.continuous.comp (continuous_apply (π i))))
  continuous_invFun := continuous_pi fun i ↦
    continuous_const.smul
      (Q.symm.continuous.comp ((continuous_apply (π.symm i)).sub continuous_const))

/-- The similarity quotient map on non-collapsed configurations is an open map. -/
theorem isOpenMap_mk_nonCollapsedWeightedModuli (N : ℕ) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (m : Fin N → ℝ) :
    IsOpenMap (Quotient.mk (nonCollapsedWeightedSetoid N V m)) := by
  intro U hU
  have hU_amb : IsOpen ((Subtype.val : nonCollapsedConfigs N V → Fin N → V) '' U) :=
    (isOpen_nonCollapsedConfigs N).isOpenMap_subtype_val U hU
  let W_amb : Set (Fin N → V) :=
    ⋃ (p : Σ (a : V) (s : {s : ℝ // 0 < s}) (Q : V ≃ₗᵢ[ℝ] V),
        {π : Equiv.Perm (Fin N) // ∀ i, m (π i) = m i}),
      (ambientSimHomeomorph p.1 p.2.1.2 p.2.2.1 p.2.2.2.1) '' (Subtype.val '' U)
  have hW_open : IsOpen W_amb := isOpen_iUnion fun p ↦
    (ambientSimHomeomorph p.1 p.2.1.2 p.2.2.1 p.2.2.2.1).isOpenMap _ hU_amb
  have hpre :
      (Quotient.mk (nonCollapsedWeightedSetoid N V m)) ⁻¹'
          (Quotient.mk (nonCollapsedWeightedSetoid N V m) '' U) =
        (Subtype.val : nonCollapsedConfigs N V → Fin N → V) ⁻¹' W_amb := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image, W_amb, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hxU, hEq⟩
      have hsim : IsWeightedSimilar m x.1 y.1 := Quotient.exact hEq
      rcases isWeightedSimilar_iff.mp hsim with ⟨a, s, Q, π, hs, hm, hrel⟩
      refine ⟨⟨a, ⟨s, hs⟩, Q, ⟨π, hm⟩⟩, x.1, ⟨x, hxU, rfl⟩, funext fun i ↦ (hrel i).symm⟩
    · rintro ⟨⟨a, ⟨s, hs⟩, Q, ⟨π, hm⟩⟩, _, ⟨x, hxU, rfl⟩, hrel⟩
      refine ⟨x, hxU, Quotient.sound (isWeightedSimilar_iff.mpr ⟨a, s, Q, π, hs, hm, fun i ↦ ?_⟩)⟩
      exact (congrFun hrel i).symm
  rw [isOpen_coinduced]
  change IsOpen ((Quotient.mk (nonCollapsedWeightedSetoid N V m)) ⁻¹' _)
  rw [hpre]
  exact hW_open.preimage continuous_subtype_val

/-- The similarity quotient map on non-collapsed configurations is an open quotient map. -/
theorem isOpenQuotientMap_mk_nonCollapsedWeightedModuli (N : ℕ) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (m : Fin N → ℝ) :
    IsOpenQuotientMap (Quotient.mk (nonCollapsedWeightedSetoid N V m)) where
  surjective := Quotient.mk_surjective
  continuous := continuous_quotient_mk'
  isOpenMap := isOpenMap_mk_nonCollapsedWeightedModuli N m

/-- `nonCollapsedWeightedModuli N V m` is second countable whenever `V` is second countable. -/
theorem secondCountableTopology_nonCollapsedWeightedModuli (N : ℕ) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SecondCountableTopology V]
    (m : Fin N → ℝ) :
    SecondCountableTopology (nonCollapsedWeightedModuli N V m) :=
  TopologicalSpace.Quotient.secondCountableTopology (isOpenMap_mk_nonCollapsedWeightedModuli N m)

private lemma continuous_fin_sum {N : ℕ} {α M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    {f : Fin N → α → M} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : Fin N, f i x) := by
  induction N with
  | zero => simpa using continuous_const
  | succ k ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (hf 0).add (ih fun i ↦ hf i.succ)

private def configSpread {N : ℕ} {V : Type*} [NormedAddCommGroup V] (q : Fin N → V) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ‖q i - q j‖

private lemma continuous_configSpread (N : ℕ) {V : Type*} [NormedAddCommGroup V] :
    Continuous (configSpread (N := N) (V := V)) := by
  refine continuous_fin_sum fun i ↦ continuous_fin_sum fun j ↦ ?_
  exact ((continuous_apply i).sub (continuous_apply j)).norm

private lemma configSpread_pos_of_mem_nonCollapsedConfigs {N : ℕ} {V : Type*}
    [NormedAddCommGroup V] {q : Fin N → V} (hq : q ∈ nonCollapsedConfigs N V) :
    0 < configSpread q := by
  obtain ⟨i₀, j₀, hij⟩ := hq
  have hpos : 0 < ‖q i₀ - q j₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hij)
  have hinner : 0 < ∑ j : Fin N, ‖q i₀ - q j‖ :=
    Finset.sum_pos' (fun _ _ ↦ norm_nonneg _) ⟨j₀, Finset.mem_univ j₀, hpos⟩
  exact Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, hinner⟩

private def unweightedCentroid {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : Fin N → V) : V :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, q i

private lemma continuous_unweightedCentroid (N : ℕ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Continuous (unweightedCentroid (N := N) (V := V)) :=
  continuous_const.smul (continuous_fin_sum fun i ↦ continuous_apply i)

private lemma isWeightedSimilar_nonCollapsed_iff_unitary {N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (m : Fin N → ℝ) (q₁ q₂ : nonCollapsedConfigs N V) :
    IsWeightedSimilar m q₁.1 q₂.1 ↔
      ∃ (Q : unitary (V →L[ℝ] V)) (π : {π : Equiv.Perm (Fin N) // ∀ i, m (π i) = m i}),
        ∀ i : Fin N,
          configSpread q₁.1 • (q₂.1 i - unweightedCentroid q₂.1) =
            configSpread q₂.1 • (Q : V →L[ℝ] V) (q₁.1 (π.1 i) - unweightedCentroid q₁.1) := by
  obtain ⟨i₀, _, _⟩ := q₁.2
  have hN_pos : 0 < N := Fin.pos i₀
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  constructor
  · intro hsim
    rcases isWeightedSimilar_iff.mp hsim with ⟨a, s, Q_li, π, hs, hm, hq⟩
    let Q : unitary (V →L[ℝ] V) := Unitary.linearIsometryEquiv.symm Q_li
    have hQ_coe (v : V) : (Q : V →L[ℝ] V) v = Q_li v := by
      change (Unitary.linearIsometryEquiv Q) v = Q_li v
      rw [Unitary.linearIsometryEquiv.apply_symm_apply]
    have hcen : unweightedCentroid q₂.1 = a + s • Q_li (unweightedCentroid q₁.1) := by
      dsimp only [unweightedCentroid]
      have hsum : ∑ i : Fin N, q₂.1 i = (N : ℝ) • a + s • Q_li (∑ i : Fin N, q₁.1 i) := by
        simp_rw [hq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ N a, ← Finset.smul_sum, ← map_sum,
          Equiv.sum_comp π q₁.1]
      rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ hN_ne, one_smul, smul_comm, ← map_smul]
    have hdiff (i : Fin N) :
        q₂.1 i - unweightedCentroid q₂.1 = s • Q_li (q₁.1 (π i) - unweightedCentroid q₁.1) := by
      rw [hq i, hcen, map_sub, smul_sub]
      abel
    have hspr : configSpread q₂.1 = s * configSpread q₁.1 := by
      dsimp only [configSpread]
      have hterm (i j : Fin N) :
          ‖q₂.1 i - q₂.1 j‖ = s * ‖q₁.1 (π i) - q₁.1 (π j)‖ := by
        rw [hq i, hq j]
        have hsub :
            (a + s • Q_li (q₁.1 (π i))) - (a + s • Q_li (q₁.1 (π j))) =
              s • Q_li (q₁.1 (π i) - q₁.1 (π j)) := by
          rw [map_sub, smul_sub]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg hs.le, Q_li.norm_map]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Equiv.sum_comp π (fun i' ↦ ∑ j : Fin N, ‖q₁.1 i' - q₁.1 (π j)‖)]
      congr 1
      refine Finset.sum_congr rfl fun i' _ ↦ Equiv.sum_comp π (fun j' ↦ ‖q₁.1 i' - q₁.1 j'‖)
    refine ⟨Q, ⟨π, hm⟩, fun i ↦ ?_⟩
    rw [hdiff i, hQ_coe, hspr, smul_smul, mul_comm]
  · rintro ⟨Q, ⟨π, hm⟩, hrel⟩
    have hs₁ : 0 < configSpread q₁.1 := configSpread_pos_of_mem_nonCollapsedConfigs q₁.2
    have hs₂ : 0 < configSpread q₂.1 := configSpread_pos_of_mem_nonCollapsedConfigs q₂.2
    let s : ℝ := configSpread q₂.1 / configSpread q₁.1
    have hs_pos : 0 < s := div_pos hs₂ hs₁
    let Q_li : V ≃ₗᵢ[ℝ] V := Unitary.linearIsometryEquiv Q
    let a : V := unweightedCentroid q₂.1 - s • Q_li (unweightedCentroid q₁.1)
    refine isWeightedSimilar_iff.mpr ⟨a, s, Q_li, π, hs_pos, hm, fun i ↦ ?_⟩
    have hstep := congrArg (fun v : V ↦ (configSpread q₁.1)⁻¹ • v) (hrel i)
    dsimp only at hstep
    rw [inv_smul_smul₀ hs₁.ne', smul_smul] at hstep
    have hdiv : (configSpread q₁.1)⁻¹ * configSpread q₂.1 = s := by
      dsimp only [s]; ring
    have hQ_coe (v : V) : (Q : V →L[ℝ] V) v = Q_li v := rfl
    rw [hdiv, hQ_coe, map_sub, smul_sub] at hstep
    dsimp only [a]
    rw [eq_add_of_sub_eq hstep]
    abel

/-- `nonCollapsedWeightedModuli N V m` is Hausdorff (`T2Space`) for finite-dimensional `V`. -/
theorem t2Space_nonCollapsedWeightedModuli (N : ℕ) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (m : Fin N → ℝ) :
    T2Space (nonCollapsedWeightedModuli N V m) := by
  let X := nonCollapsedConfigs N V
  let Perm_m := {π : Equiv.Perm (Fin N) // ∀ i, m (π i) = m i}
  let K := unitary (V →L[ℝ] V) × Perm_m
  have : CompactSpace (unitary (V →L[ℝ] V)) := compactSpace_unitary_clm V
  have : Finite Perm_m := Subtype.finite
  let _ : TopologicalSpace Perm_m := ⊥
  have : DiscreteTopology Perm_m := ⟨rfl⟩
  have : CompactSpace Perm_m := isCompact_univ_iff.mp (Set.toFinite Set.univ).isCompact
  have : CompactSpace K := inferInstance
  let S : Set ((X × X) × K) :=
    {p | ∀ i : Fin N,
      configSpread p.1.1.1 • (p.1.2.1 i - unweightedCentroid p.1.2.1) =
        configSpread p.1.2.1 •
          (p.2.1 : V →L[ℝ] V) (p.1.1.1 (p.2.2.1 i) - unweightedCentroid p.1.1.1)}
  have hS_closed : IsClosed S := by
    have hS_eq : S =
        ⋂ (π : Perm_m), ⋂ (i : Fin N),
          {p : (X × X) × K |
            p.2.2 = π →
            configSpread p.1.1.1 • (p.1.2.1 i - unweightedCentroid p.1.2.1) =
              configSpread p.1.2.1 •
                (p.2.1 : V →L[ℝ] V) (p.1.1.1 (π.1 i) - unweightedCentroid p.1.1.1)} := by
      ext ⟨⟨q₁, q₂⟩, ⟨Q, π₀⟩⟩
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h π i hπ; subst hπ; exact h i
      · intro h i; exact h π₀ i rfl
    rw [hS_eq]
    refine isClosed_iInter fun π ↦ isClosed_iInter fun i ↦ ?_
    let E_eq : Set ((X × X) × K) :=
      {p | configSpread p.1.1.1 • (p.1.2.1 i - unweightedCentroid p.1.2.1) =
        configSpread p.1.2.1 •
          (p.2.1 : V →L[ℝ] V) (p.1.1.1 (π.1 i) - unweightedCentroid p.1.1.1)}
    let E_ne : Set ((X × X) × K) := {p | p.2.2 ≠ π}
    have h_eq : {p : (X × X) × K |
        p.2.2 = π →
        configSpread p.1.1.1 • (p.1.2.1 i - unweightedCentroid p.1.2.1) =
          configSpread p.1.2.1 •
            (p.2.1 : V →L[ℝ] V) (p.1.1.1 (π.1 i) - unweightedCentroid p.1.1.1)} =
        E_ne ∪ E_eq := by
      ext p; simp [E_ne, E_eq, imp_iff_not_or]
    rw [h_eq]
    refine IsClosed.union ?_ ?_
    · exact (isClosed_discrete ({π}ᶜ : Set Perm_m)).preimage (continuous_snd.comp continuous_snd)
    · have hq₁ : Continuous (fun p : (X × X) × K ↦ p.1.1.1) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
      have hq₂ : Continuous (fun p : (X × X) × K ↦ p.1.2.1) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
      have hQ : Continuous (fun p : (X × X) × K ↦ (p.2.1 : V →L[ℝ] V)) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
      have hLHS : Continuous (fun p : (X × X) × K ↦
          configSpread p.1.1.1 • (p.1.2.1 i - unweightedCentroid p.1.2.1)) :=
        ((continuous_configSpread N).comp hq₁).smul
          (((continuous_apply i).comp hq₂).sub ((continuous_unweightedCentroid N).comp hq₂))
      have hRHS : Continuous (fun p : (X × X) × K ↦
          configSpread p.1.2.1 •
            (p.2.1 : V →L[ℝ] V) (p.1.1.1 (π.1 i) - unweightedCentroid p.1.1.1)) :=
        ((continuous_configSpread N).comp hq₂).smul
          (hQ.clm_apply
            (((continuous_apply (π.1 i)).comp hq₁).sub
              ((continuous_unweightedCentroid N).comp hq₁)))
      exact isClosed_eq hLHS hRHS
  let R : Set (X × X) := {p | nonCollapsedWeightedSetoid N V m p.1 p.2}
  have hR_eq : R = Prod.fst '' S := by
    ext ⟨q₁, q₂⟩
    simp only [R, Set.mem_ofPred_eq, Set.mem_image, S]
    change IsWeightedSimilar m q₁.1 q₂.1 ↔ _
    rw [isWeightedSimilar_nonCollapsed_iff_unitary]
    constructor
    · rintro ⟨Q, π, h⟩; exact ⟨((q₁, q₂), (Q, π)), h, rfl⟩
    · rintro ⟨⟨_, ⟨Q, π⟩⟩, h, rfl⟩; exact ⟨Q, π, h⟩
  have hR_closed : IsClosed R := by
    rw [hR_eq]
    exact isClosedMap_fst_of_compactSpace S hS_closed
  let mk : X → nonCollapsedWeightedModuli N V m := Quotient.mk (nonCollapsedWeightedSetoid N V m)
  have hdiag : (Set.diagonal (nonCollapsedWeightedModuli N V m))ᶜ = (Prod.map mk mk) '' Rᶜ := by
    ext ⟨y₁, y₂⟩
    obtain ⟨x₁, rfl⟩ := Quotient.mk_surjective y₁
    obtain ⟨x₂, rfl⟩ := Quotient.mk_surjective y₂
    simp only [Set.mem_compl_iff, Set.mem_diagonal_iff, Set.mem_image, Prod.exists,
      Prod.map_apply, R, Set.mem_ofPred_eq]
    constructor
    · intro hne
      exact ⟨x₁, x₂, fun hsim ↦ hne (Quotient.sound hsim), rfl⟩
    · rintro ⟨z₁, z₂, hz, hEq⟩
      obtain ⟨hz₁, hz₂⟩ := Prod.mk.inj hEq
      intro heq_y
      exact hz (Quotient.exact (hz₁.trans (heq_y.trans hz₂.symm)))
  rw [t2_iff_isClosed_diagonal, ← isOpen_compl_iff, hdiag]
  exact ((isOpenMap_mk_nonCollapsedWeightedModuli N m).prodMap
    (isOpenMap_mk_nonCollapsedWeightedModuli N m)) _ hR_closed.isOpen_compl

end NonCollapsedModuli

end Papers.arxiv_2610_04136
