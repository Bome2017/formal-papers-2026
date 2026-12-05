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

public import Papers.arxiv_2610_04136.RelativeRotationSymmetries
public import PaperLib.Topology.Dimension.LocalDimension

import Papers.arxiv_2610_04136.DesignModuliCharts

/-!
# Topological Dimension of Generic Rotated Design Moduli

Formalizes the exact Lebesgue covering dimension (`coveringDim`) and Dowker local covering
dimension (`localCoveringDim`) $(s - 1)\frac{d(d - 1)}{2}$ of the generic similarity moduli
image `relativeRotationModuliImage`, together with compact stabilizer-invariant neighborhoods
and open finite-quotient coordinate charts around generic relative orientations in Theorem
1.6(iii) of `arXiv:2610.04136v1`.

## Main declarations

* `Papers.arxiv_2610_04136.coveringDim_relativeRotationModuliImage`,
  `Papers.arxiv_2610_04136.coveringDim_relativeRotationModuliImage_of_finrank_eq`,
  `Papers.arxiv_2610_04136.localCoveringDim_relativeRotationModuliImage`,
  `Papers.arxiv_2610_04136.localCoveringDim_relativeRotationModuliImage_of_finrank_eq`.
* `Papers.arxiv_2610_04136.exists_compact_stabilizerInvariant_moduli_nhds`,
  `Papers.arxiv_2610_04136.exists_compact_stabilizerInvariant_moduli_nhds_of_finrank_eq`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  Theorem 1.6(iii).

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open MeasureTheory Metric Set Finset Filter Topology TopologicalSpace
open TauCeti
open _root_.Dynamics
open Papers.arxiv_2610_04136.Dynamics Papers.arxiv_2610_04136.Quadrature
open scoped RealInnerProductSpace Topology Papers.arxiv_2610_04136

/-! ### 1. Global and local covering dimension of `relativeRotationModuliImage` -/

section CoveringDimensionModuli

private lemma hasCoveringDimLE_pi_specialOrthogonalGroup (s d : ℕ) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = d) :
    HasCoveringDimLE (Fin (s - 1) → TauCeti.specialOrthogonalGroup V)
      ((s - 1) * (d * (d - 1) / 2)) := by
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
  let m := (s - 1) * (d * (d - 1) / 2)
  have hcov_pt (G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :
      ∃ B : Set (Fin (s - 1) → TauCeti.specialOrthogonalGroup V),
        IsClosed B ∧ G ∈ interior B ∧ HasCoveringDimLE B m := by
    obtain ⟨B, _, hB_closed, _, hG_int, hB_dim, _, _⟩ :=
      exists_compact_cayleyBox_nhds b isOpen_univ (Set.mem_univ G)
    exact ⟨B, hB_closed, hG_int, hB_dim⟩
  choose B hB_closed hG_int hB_dim using hcov_pt
  have : CompactSpace (TauCeti.specialOrthogonalGroup V) := compactSpace_specialOrthogonalGroup V
  have : CompactSpace (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) := Pi.compactSpace
  obtain ⟨T, hT_cov⟩ := isCompact_univ.elim_finite_subcover (fun G ↦ interior (B G))
    (fun G ↦ isOpen_interior) fun G _ ↦ Set.mem_iUnion.mpr ⟨G, hG_int G⟩
  have hfin_cov : (⋃ G : T, B G.1) = Set.univ := by
    apply Set.eq_univ_of_forall fun x ↦ ?_
    have hx := hT_cov (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨G, hGT, hGx⟩ := hx
    exact ⟨⟨G, hGT⟩, interior_subset hGx⟩
  have : Finite T := T.finite_toSet
  exact hasCoveringDimLE_of_finite_closed_cover (fun G : T ↦ hB_closed G.1) hfin_cov
    fun G : T ↦ hB_dim G.1

private lemma coveringDim_genericRelativeRotationSet_aux {s d : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hd : 2 ≤ Module.finrank ℝ V) (hdim : Module.finrank ℝ V = d)
    (hs : 2 ≤ s) {R : ℝ} {k : ℕ} {m : ∀ a : Fin s, Fin (n a) → ℝ}
    {q : ∀ a : Fin s, Fin (n a) → V}
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    coveringDim (genericRelativeRotationSet hs q) =
      (((s - 1) * (d * (d - 1) / 2) : ℕ) : WithBot ℕ∞) := by
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
  let mDim := (s - 1) * (d * (d - 1) / 2)
  have hR : 0 < R := (isWeightedSphericalDesign_iff.mp (hdes ⟨0, by omega⟩)).1
  have hq : ∀ a i, ‖q a i‖ = R := fun a i ↦ (isWeightedSphericalDesign_iff.mp (hdes a)).2.2.2.1 i
  have : MetrizableSpace (TauCeti.specialOrthogonalGroup V) :=
    metrizableSpace_specialOrthogonalGroup V
  have : MetrizableSpace (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) := inferInstance
  have : TotallyNormalSpace (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) := by
    let _ := TopologicalSpace.metrizableSpaceMetric
      (Fin (s - 1) → TauCeti.specialOrthogonalGroup V)
    exact inferInstance
  have hle : HasCoveringDimLE (genericRelativeRotationSet hs q) mDim :=
    hasCoveringDimLE_subtype _ (hasCoveringDimLE_pi_specialOrthogonalGroup s d hdim)
  obtain ⟨G₀, _, hG₀⟩ := dense_iff_inter_open.mp
    (dense_genericRelativeRotationSet hd hs hR hq) Set.univ isOpen_univ ⟨fun _ ↦ 1, trivial⟩
  obtain ⟨B, _, hB_closed, hB_sub, _, _, hB_nlt, _⟩ :=
    exists_compact_cayleyBox_nhds b (isOpen_genericRelativeRotationSet hs q) hG₀
  have hnlt : ¬ HasCoveringDimLT (genericRelativeRotationSet hs q) mDim := by
    intro hlt
    let B_sub : Set (genericRelativeRotationSet hs q) := Subtype.val ⁻¹' B
    have hB_sub_closed : IsClosed B_sub := hB_closed.preimage continuous_subtype_val
    have hB_sub_lt : HasCoveringDimLT B_sub mDim := hB_sub_closed.hasCoveringDimLT hlt
    have he : B_sub ≃ₜ B := Set.subtypePreimageHomeomorph hB_sub
    exact hB_nlt ((he.hasCoveringDimLT mDim).mp hB_sub_lt)
  exact coveringDim_eq mDim hle hnlt

/-- Exact Lebesgue covering dimension (`coveringDim`) of `relativeRotationModuliImage` equals
$(s - 1) \frac{d(d - 1)}{2}$ (`\label{thm:generic-rotated-design-moduli}` (iii)). -/
theorem coveringDim_relativeRotationModuliImage {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hd : 2 ≤ Module.finrank ℝ V)
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    coveringDim (relativeRotationModuliImage hs hk hc hdes) =
      (((s - 1) * (Module.finrank ℝ V * (Module.finrank ℝ V - 1) / 2) : ℕ) : WithBot ℕ∞) := by
  have : MetrizableSpace (TauCeti.specialOrthogonalGroup V) :=
    metrizableSpace_specialOrthogonalGroup V
  have : MetrizableSpace (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) := inferInstance
  have : MetrizableSpace (genericRelativeRotationSet hs q) := inferInstance
  have : MetacompactSpace (genericRelativeRotationSet hs q) := inferInstance
  have : T4Space (genericRelativeRotationSet hs q) := by
    let _ := TopologicalSpace.metrizableSpaceMetric (genericRelativeRotationSet hs q)
    exact inferInstance
  have : MetacompactSpace (relativeRotationModuliImage hs hk hc hdes) :=
    metacompactSpace_relativeRotationModuliImage hs hk hc hdes
  have : T4Space (relativeRotationModuliImage hs hk hc hdes) :=
    t4Space_relativeRotationModuliImage hs hk hc hdes
  rw [← (isOpenMap_relativeRotationModuliMap hs hk hc hdes).coveringDim_eq_of_finite_preimage
    (continuous_relativeRotationModuliMap hs hk hc hdes)
    (surjective_relativeRotationModuliMap hs hk hc hdes)
    (finite_relativeRotationModuliMap_preimage hs hk hc hdes)]
  exact coveringDim_genericRelativeRotationSet_aux hd rfl hs hdes

theorem coveringDim_relativeRotationModuliImage_of_finrank_eq {s d : ℕ} {n : Fin s → ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hd : 2 ≤ Module.finrank ℝ V) (hdim : Module.finrank ℝ V = d)
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    coveringDim (relativeRotationModuliImage hs hk hc hdes) =
      (((s - 1) * (d * (d - 1) / 2) : ℕ) : WithBot ℕ∞) := by
  rw [coveringDim_relativeRotationModuliImage hd hs hk hc hdes, hdim]

/-- Exact Dowker local covering dimension (`localCoveringDim`) of `relativeRotationModuliImage`
equals $(s - 1) \frac{d(d - 1)}{2}$ (`\label{thm:generic-rotated-design-moduli}` (iii)). -/
theorem localCoveringDim_relativeRotationModuliImage {s : ℕ} {n : Fin s → ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hd : 2 ≤ Module.finrank ℝ V)
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    localCoveringDim (relativeRotationModuliImage hs hk hc hdes) =
      (((s - 1) * (Module.finrank ℝ V * (Module.finrank ℝ V - 1) / 2) : ℕ) : WithBot ℕ∞) := by
  have : ParacompactSpace (relativeRotationModuliImage hs hk hc hdes) :=
    paracompactSpace_relativeRotationModuliImage hs hk hc hdes
  rw [localCoveringDim_eq_coveringDim_of_paracompact]
  exact coveringDim_relativeRotationModuliImage hd hs hk hc hdes

theorem localCoveringDim_relativeRotationModuliImage_of_finrank_eq {s d : ℕ} {n : Fin s → ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hd : 2 ≤ Module.finrank ℝ V) (hdim : Module.finrank ℝ V = d)
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a)) :
    localCoveringDim (relativeRotationModuliImage hs hk hc hdes) =
      (((s - 1) * (d * (d - 1) / 2) : ℕ) : WithBot ℕ∞) := by
  rw [localCoveringDim_relativeRotationModuliImage hd hs hk hc hdes, hdim]

end CoveringDimensionModuli

/-! ### 2. Compact stabilizer-invariant coordinate neighborhoods and local finite quotients -/

section StabilizerInvariantNeighborhoods

universe u

/-- **Local stabilizer-invariant finite-quotient moduli neighborhood
(`\label{thm:generic-rotated-design-moduli}` (iii))**: around any generic relative orientation
$\mathbf{G}_0 \in \mathcal{U}_{\mathrm{rel}}$, there exist a finite stabilizer group $\Gamma$
acting by homeomorphisms on $SO(V)^{s-1}$ and fixing $\mathbf{G}_0$, a compact
$\Gamma$-invariant neighborhood $K_{\mathrm{dom}}$ and open $\Gamma$-invariant neighborhood
$W_{\mathrm{dom}} = \mathrm{interior} K_{\mathrm{dom}}$ inside
$\mathcal{U}_{\mathrm{rel}}$ on which similarity identifications coincide strictly with the
$\Gamma$-orbits, whose moduli images $M_K$ (compact closed) and $M_W$ (open in
`relativeRotationModuliImage`) each have exact `coveringDim` and `localCoveringDim` equal to
$(s - 1) \frac{d(d - 1)}{2}$. -/
theorem exists_compact_stabilizerInvariant_moduli_nhds {s : ℕ} {n : Fin s → ℕ} {V : Type u}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a))
    {G₀ : Fin (s - 1) → TauCeti.specialOrthogonalGroup V}
    (hG₀ : G₀ ∈ genericRelativeRotationSet hs q) :
    ∃ (Γ : Type u) (_ : Finite Γ)
      (act : Γ → (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) ≃ₜ
        (Fin (s - 1) → TauCeti.specialOrthogonalGroup V))
      (K_dom W_dom : Set (Fin (s - 1) → TauCeti.specialOrthogonalGroup V))
      (M_K M_W : Set (relativeRotationModuliImage hs hk hc hdes)),
      IsCompact K_dom ∧ IsClosed K_dom ∧ IsOpen W_dom ∧ G₀ ∈ W_dom ∧ W_dom ⊆ K_dom ∧
      K_dom ⊆ genericRelativeRotationSet hs q ∧
      (∀ γ : Γ, act γ G₀ = G₀ ∧ (act γ) '' K_dom = K_dom ∧ (act γ) '' W_dom = W_dom) ∧
      (∀ G₁ ∈ K_dom, ∀ G₂ ∈ K_dom,
        ambientRelativeRotationModuliMap hs hk hc hdes G₁ =
          ambientRelativeRotationModuliMap hs hk hc hdes G₂ ↔
        ∃ γ : Γ, act γ G₁ = G₂) ∧
      IsCompact M_K ∧ IsClosed M_K ∧ IsOpen M_W ∧
      relativeRotationModuliMap hs hk hc hdes ⟨G₀, hG₀⟩ ∈ M_W ∧ M_W ⊆ M_K ∧
      coveringDim M_K =
        (((s - 1) * (Module.finrank ℝ V * (Module.finrank ℝ V - 1) / 2) : ℕ) : WithBot ℕ∞) ∧
      localCoveringDim M_K =
        (((s - 1) * (Module.finrank ℝ V * (Module.finrank ℝ V - 1) / 2) : ℕ) : WithBot ℕ∞) ∧
      coveringDim M_W =
        (((s - 1) * (Module.finrank ℝ V * (Module.finrank ℝ V - 1) / 2) : ℕ) : WithBot ℕ∞) ∧
      localCoveringDim M_W =
        (((s - 1) * (Module.finrank ℝ V * (Module.finrank ℝ V - 1) / 2) : ℕ) : WithBot ℕ∞) := by
  classical
  have : Finite (RelSymmData c m q) := finite_relSymmData hk hdes
  have : MetrizableSpace (TauCeti.specialOrthogonalGroup V) :=
    metrizableSpace_specialOrthogonalGroup V
  have : MetrizableSpace (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) := inferInstance
  let b := stdOrthonormalBasis ℝ V
  let mDim := (s - 1) * (Module.finrank ℝ V * (Module.finrank ℝ V - 1) / 2)
  let Γ := {d : RelSymmData c m q // relSymmActFun hs d G₀ = G₀}
  have hΓ_fin : Finite Γ := Subtype.finite
  let sepNhds (d : RelSymmData c m q) :
      Set (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :=
    if h : relSymmActFun hs d G₀ = G₀ then Set.univ
    else
      let U₁ := (t2_separation (Ne.symm h)).choose
      let U₂ := (t2_separation (Ne.symm h)).choose_spec.choose
      U₁ ∩ (relSymmHomeomorph hs d) ⁻¹' U₂
  have hsep_open (d : RelSymmData c m q) : IsOpen (sepNhds d) := by
    dsimp only [sepNhds]
    split_ifs with h
    · exact isOpen_univ
    · exact (t2_separation (Ne.symm h)).choose_spec.choose_spec.1.inter
        ((t2_separation (Ne.symm h)).choose_spec.choose_spec.2.1.preimage
          (relSymmHomeomorph hs d).continuous)
  have hsep_mem (d : RelSymmData c m q) : G₀ ∈ sepNhds d := by
    dsimp only [sepNhds]
    split_ifs with h
    · exact Set.mem_univ _
    · refine ⟨(t2_separation (Ne.symm h)).choose_spec.choose_spec.2.2.1, ?_⟩
      rw [Set.mem_preimage, relSymmHomeomorph_apply]
      exact (t2_separation (Ne.symm h)).choose_spec.choose_spec.2.2.2.1
  have hsep_disj (d : RelSymmData c m q) (h : relSymmActFun hs d G₀ ≠ G₀)
      {G : Fin (s - 1) → TauCeti.specialOrthogonalGroup V}
      (hG₁ : G ∈ sepNhds d) (hG₂ : relSymmActFun hs d G ∈ sepNhds d) : False := by
    dsimp only [sepNhds] at hG₁ hG₂
    split_ifs at hG₁ hG₂ with h'
    · exact False.elim (h h')
    · have h₁ := hG₁.2
      rw [Set.mem_preimage, relSymmHomeomorph_apply] at h₁
      exact (t2_separation (Ne.symm h')).choose_spec.choose_spec.2.2.2.2.le_bot ⟨hG₂.1, h₁⟩
  let U₁ : Set (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :=
    genericRelativeRotationSet hs q ∩ ⋂ d : RelSymmData c m q, sepNhds d
  have hU₁_open : IsOpen U₁ :=
    (isOpen_genericRelativeRotationSet hs q).inter (isOpen_iInter_of_finite hsep_open)
  have hG₀_U₁ : G₀ ∈ U₁ := ⟨hG₀, Set.mem_iInter.mpr hsep_mem⟩
  let U₀ : Set (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :=
    ⋂ γ : Γ, (relSymmHomeomorph hs γ.1) ⁻¹' U₁
  have hU₀_open : IsOpen U₀ := isOpen_iInter_of_finite fun γ ↦
    hU₁_open.preimage (relSymmHomeomorph hs γ.1).continuous
  have hG₀_U₀ : G₀ ∈ U₀ := Set.mem_iInter.mpr fun γ ↦ by
    rw [Set.mem_preimage, relSymmHomeomorph_apply, γ.2]
    exact hG₀_U₁
  obtain ⟨B, hB_comp, hB_closed, hB_sub, hG₀_B, hB_le, _, _⟩ :=
    exists_compact_cayleyBox_nhds b hU₀_open hG₀_U₀
  let K_dom : Set (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :=
    ⋂ γ : Γ, (relSymmHomeomorph hs γ.1) ⁻¹' B
  let W_dom : Set (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) := interior K_dom
  have hK_closed : IsClosed K_dom := isClosed_iInter fun γ ↦
    hB_closed.preimage (relSymmHomeomorph hs γ.1).continuous
  have hK_sub_B : K_dom ⊆ B := fun G hG ↦ by
    have h1 := Set.mem_iInter.mp hG ⟨relSymmOne c m q, relSymmActFun_one hs c m q G₀⟩
    rwa [Set.mem_preimage, relSymmHomeomorph_apply, relSymmActFun_one] at h1
  have hK_comp : IsCompact K_dom := hB_comp.of_isClosed_subset hK_closed hK_sub_B
  have hU₀_sub_U₁ : U₀ ⊆ U₁ := fun G hG ↦ by
    have h1 := Set.mem_iInter.mp hG ⟨relSymmOne c m q, relSymmActFun_one hs c m q G₀⟩
    rwa [Set.mem_preimage, relSymmHomeomorph_apply, relSymmActFun_one] at h1
  have hK_sub_U₀ : K_dom ⊆ U₀ := fun G hG ↦ Set.mem_iInter.mpr fun γ ↦
    hU₀_sub_U₁ (hB_sub (Set.mem_iInter.mp hG γ))
  have hK_sub_gen : K_dom ⊆ genericRelativeRotationSet hs q :=
    fun G hG ↦ (hU₀_sub_U₁ (hK_sub_U₀ hG)).1
  have hW_open : IsOpen W_dom := isOpen_interior
  have hW_sub_K : W_dom ⊆ K_dom := interior_subset
  have hG₀_W : G₀ ∈ W_dom := by
    let V_int := ⋂ γ : Γ, (relSymmHomeomorph hs γ.1) ⁻¹' interior B
    have hV_open : IsOpen V_int := isOpen_iInter_of_finite fun γ ↦
      isOpen_interior.preimage (relSymmHomeomorph hs γ.1).continuous
    have hV_sub : V_int ⊆ K_dom := fun G hG ↦ Set.mem_iInter.mpr fun γ ↦
      Set.mem_preimage.mpr (interior_subset (Set.mem_iInter.mp hG γ))
    refine interior_maximal hV_sub hV_open (Set.mem_iInter.mpr fun γ ↦ ?_)
    rw [Set.mem_preimage, relSymmHomeomorph_apply, γ.2]
    exact hG₀_B
  obtain ⟨B', hB'_comp, hB'_closed, hB'_sub, _, _, hB'_nlt, _⟩ :=
    exists_compact_cayleyBox_nhds b hW_open hG₀_W
  have hΓ_mul (γ₁ γ₂ : Γ) : relSymmActFun hs (relSymmMul γ₁.1 γ₂.1) G₀ = G₀ := by
    rw [relSymmActFun_mul, γ₂.2, γ₁.2]
  have hΓ_inv (γ : Γ) : relSymmActFun hs (relSymmInv γ.1) G₀ = G₀ := by
    have h := congrArg (relSymmActFun hs (relSymmInv γ.1)) γ.2
    rw [relSymmActFun_inv_left] at h; exact h.symm
  have hact_K (γ : Γ) : (relSymmHomeomorph hs γ.1) '' K_dom = K_dom := by
    ext G
    constructor
    · rintro ⟨G', hG', rfl⟩
      refine Set.mem_iInter.mpr fun δ ↦ ?_
      rw [Set.mem_preimage, relSymmHomeomorph_apply, relSymmHomeomorph_apply, ← relSymmActFun_mul]
      have hmem := Set.mem_iInter.mp hG' ⟨relSymmMul δ.1 γ.1, hΓ_mul δ γ⟩
      rwa [Set.mem_preimage, relSymmHomeomorph_apply] at hmem
    · intro hG
      refine ⟨(relSymmHomeomorph hs γ.1).symm G, Set.mem_iInter.mpr fun δ ↦ ?_,
        (relSymmHomeomorph hs γ.1).apply_symm_apply G⟩
      rw [Set.mem_preimage, relSymmHomeomorph_apply, relSymmHomeomorph_symm_apply,
        ← relSymmActFun_mul]
      have hmem := Set.mem_iInter.mp hG ⟨relSymmMul δ.1 (relSymmInv γ.1), hΓ_mul δ ⟨_, hΓ_inv γ⟩⟩
      rwa [Set.mem_preimage, relSymmHomeomorph_apply] at hmem
  have hact_W (γ : Γ) : (relSymmHomeomorph hs γ.1) '' W_dom = W_dom := by
    calc (relSymmHomeomorph hs γ.1) '' interior K_dom
      _ = interior ((relSymmHomeomorph hs γ.1) '' K_dom) :=
        (relSymmHomeomorph hs γ.1).image_interior K_dom
      _ = interior K_dom := by rw [hact_K γ]
  let f := relativeRotationModuliMap hs hk hc hdes
  let M_K : Set (relativeRotationModuliImage hs hk hc hdes) :=
    f '' (Subtype.val ⁻¹' K_dom)
  let M_W : Set (relativeRotationModuliImage hs hk hc hdes) :=
    f '' (Subtype.val ⁻¹' W_dom)
  let heK : (Subtype.val ⁻¹' K_dom : Set (genericRelativeRotationSet hs q)) ≃ₜ K_dom :=
    Set.subtypePreimageHomeomorph hK_sub_gen
  let heW : (Subtype.val ⁻¹' W_dom : Set (genericRelativeRotationSet hs q)) ≃ₜ W_dom :=
    Set.subtypePreimageHomeomorph (hW_sub_K.trans hK_sub_gen)
  have : T2Space (relativeRotationModuliImage hs hk hc hdes) :=
    t2Space_relativeRotationModuliImage hs hk hc hdes
  have : CompactSpace K_dom := isCompact_iff_compactSpace.mp hK_comp
  have hpreK_compactSpace :
      CompactSpace (Subtype.val ⁻¹' K_dom : Set (genericRelativeRotationSet hs q)) :=
    heK.symm.compactSpace
  have hpreK_comp : IsCompact (Subtype.val ⁻¹' K_dom : Set (genericRelativeRotationSet hs q)) := by
    convert (isCompact_univ : IsCompact (Set.univ :
      Set (Subtype.val ⁻¹' K_dom : Set (genericRelativeRotationSet hs q)))).image
      continuous_subtype_val
    ext x
    simp
  have hMK_comp : IsCompact M_K :=
    hpreK_comp.image (continuous_relativeRotationModuliMap hs hk hc hdes)
  have hMK_closed : IsClosed M_K := hMK_comp.isClosed
  have hMW_open : IsOpen M_W :=
    (isOpenMap_relativeRotationModuliMap hs hk hc hdes) _ (hW_open.preimage continuous_subtype_val)
  have hMW_sub : M_W ⊆ M_K := Set.image_mono (Set.preimage_mono hW_sub_K)
  have hG₀_MW : f ⟨G₀, hG₀⟩ ∈ M_W := ⟨⟨G₀, hG₀⟩, hG₀_W, rfl⟩
  have hstab_iff : ∀ G₁ ∈ K_dom, ∀ G₂ ∈ K_dom,
      ambientRelativeRotationModuliMap hs hk hc hdes G₁ =
          ambientRelativeRotationModuliMap hs hk hc hdes G₂ ↔
        ∃ γ : Γ, relSymmHomeomorph hs γ.1 G₁ = G₂ := by
    intro G₁ h₁ G₂ h₂
    rw [relSymmActFun_eq_iff_ambient hs hk hc hdes (hK_sub_gen h₁) (hK_sub_gen h₂)]
    constructor
    · rintro ⟨d, hd⟩
      by_cases hfix : relSymmActFun hs d G₀ = G₀
      · exact ⟨⟨d, hfix⟩, by rwa [relSymmHomeomorph_apply]⟩
      · exfalso
        have h₁_U₁ := (hU₀_sub_U₁ (hK_sub_U₀ h₁)).2
        have h₂_U₁ := (hU₀_sub_U₁ (hK_sub_U₀ h₂)).2
        rw [Set.mem_iInter] at h₁_U₁ h₂_U₁
        exact hsep_disj d hfix (h₁_U₁ d) (hd ▸ h₂_U₁ d)
    · rintro ⟨γ, hγ⟩
      rw [relSymmHomeomorph_apply] at hγ
      exact ⟨γ.1, hγ⟩
  have hK_dim_le : HasCoveringDimLE K_dom mDim :=
    IsClosed.hasCoveringDimLE_of_subset hK_closed hK_sub_B hB_le
  have hK_dim_nlt : ¬ HasCoveringDimLT K_dom mDim := by
    intro hlt
    have heB' : (Subtype.val ⁻¹' B' : Set K_dom) ≃ₜ B' :=
      Set.subtypePreimageHomeomorph (hB'_sub.trans hW_sub_K)
    exact hB'_nlt ((heB'.hasCoveringDimLT mDim).mp
      ((hB'_closed.preimage continuous_subtype_val).hasCoveringDimLT hlt))
  have hK_covDim : coveringDim K_dom = (mDim : WithBot ℕ∞) :=
    coveringDim_eq mDim hK_dim_le hK_dim_nlt
  have : TotallyNormalSpace (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) := by
    let _ := TopologicalSpace.metrizableSpaceMetric
      (Fin (s - 1) → TauCeti.specialOrthogonalGroup V)
    exact inferInstance
  have hW_dim_le : HasCoveringDimLE W_dom mDim :=
    Topology.IsEmbedding.hasCoveringDimLE (e := fun x : W_dom ↦ (⟨x.1, hW_sub_K x.2⟩ : K_dom))
      (Topology.IsEmbedding.subtypeVal.codRestrict _ _) hK_dim_le
  have hW_dim_nlt : ¬ HasCoveringDimLT W_dom mDim := by
    intro hlt
    have heB' : (Subtype.val ⁻¹' B' : Set W_dom) ≃ₜ B' := Set.subtypePreimageHomeomorph hB'_sub
    exact hB'_nlt ((heB'.hasCoveringDimLT mDim).mp
      ((hB'_closed.preimage continuous_subtype_val).hasCoveringDimLT hlt))
  have hW_covDim : coveringDim W_dom = (mDim : WithBot ℕ∞) :=
    coveringDim_eq mDim hW_dim_le hW_dim_nlt
  have hK_dom_pre_covDim :
      coveringDim (Subtype.val ⁻¹' K_dom : Set (genericRelativeRotationSet hs q)) =
        (mDim : WithBot ℕ∞) :=
    heK.coveringDim_congr.trans hK_covDim
  have hW_dom_pre_covDim :
      coveringDim (Subtype.val ⁻¹' W_dom : Set (genericRelativeRotationSet hs q)) =
        (mDim : WithBot ℕ∞) :=
    heW.coveringDim_congr.trans hW_covDim
  let f_K : (Subtype.val ⁻¹' K_dom : Set (genericRelativeRotationSet hs q)) → M_K :=
    fun x ↦ ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
  have hfK_cont : Continuous f_K :=
    ((continuous_relativeRotationModuliMap hs hk hc hdes).comp continuous_subtype_val).subtype_mk _
  have hfK_surj : Function.Surjective f_K := by
    rintro ⟨y, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hfK_fin : ∀ y : M_K, (f_K ⁻¹' {y}).Finite := fun y ↦ by
    have hfin := finite_relativeRotationModuliMap_preimage hs hk hc hdes y.1
    exact (hfin.preimage Subtype.val_injective.injOn).subset fun x hx ↦
      congrArg Subtype.val hx
  have hfK_closed_map : IsClosedMap f_K := by
    have : CompactSpace (Subtype.val ⁻¹' K_dom : Set (genericRelativeRotationSet hs q)) :=
      hpreK_compactSpace
    have : T2Space M_K := inferInstance
    exact hfK_cont.isClosedMap
  have hfK_open : IsOpenMap f_K := by
    have hquot_K : Topology.IsQuotientMap f_K :=
      (isClosedQuotientMap_iff.mpr ⟨hfK_surj, hfK_cont, hfK_closed_map⟩).isQuotientMap
    intro O hO
    rw [← hquot_K.isOpen_preimage]
    obtain ⟨U_open, hU_isOpen, hO_eq⟩ := isOpen_induced_iff.mp (heK.isOpenMap O hO)
    have hO_iff (z : (Subtype.val ⁻¹' K_dom : Set (genericRelativeRotationSet hs q))) :
        z ∈ O ↔ z.1.1 ∈ U_open := by
      have hz := Set.ext_iff.mp hO_eq (heK z)
      rw [heK.injective.mem_set_image] at hz
      exact hz.symm
    let U_sat : Set (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) :=
      ⋃ γ : Γ, (relSymmHomeomorph hs γ.1) '' U_open
    have hU_sat_open : IsOpen U_sat :=
      isOpen_iUnion fun γ ↦ (relSymmHomeomorph hs γ.1).isOpenMap _ hU_isOpen
    have hpre_O : f_K ⁻¹' (f_K '' O) =
        (fun x : (Subtype.val ⁻¹' K_dom : Set (genericRelativeRotationSet hs q)) ↦
          (x.1.1 : Fin (s - 1) → TauCeti.specialOrthogonalGroup V)) ⁻¹' U_sat := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, U_sat, Set.mem_iUnion]
      constructor
      · rintro ⟨z, hzO, hz_eq⟩
        have hf_eq : f z.1 = f x.1 := congrArg Subtype.val hz_eq
        have h_amb : ambientRelativeRotationModuliMap hs hk hc hdes z.1.1 =
            ambientRelativeRotationModuliMap hs hk hc hdes x.1.1 := by
          have h1 := congrArg Subtype.val hf_eq
          dsimp only [f] at h1
          rwa [coe_relativeRotationModuliMap, coe_relativeRotationModuliMap] at h1
        obtain ⟨γ, hγ⟩ := (hstab_iff z.1.1 z.2 x.1.1 x.2).mp h_amb
        exact ⟨γ, z.1.1, (hO_iff z).mp hzO, hγ⟩
      · rintro ⟨γ, z_val, hzU, hz_eq⟩
        have hzK : z_val ∈ K_dom := by
          have hx_in : x.1.1 ∈ (relSymmHomeomorph hs γ.1) '' K_dom := by
            rw [hact_K γ]; exact x.2
          obtain ⟨w, hwK, hw_eq⟩ := hx_in
          have hweq : w = z_val := (relSymmHomeomorph hs γ.1).injective (hw_eq.trans hz_eq.symm)
          rwa [← hweq]
        let z : (Subtype.val ⁻¹' K_dom : Set (genericRelativeRotationSet hs q)) :=
          ⟨⟨z_val, hK_sub_gen hzK⟩, hzK⟩
        refine ⟨z, (hO_iff z).mpr hzU, Subtype.ext (Subtype.ext ?_)⟩
        change (f z.1 : nonCollapsedWeightedModuli (∑ a, n a) V (blockUnionMass c m)) =
          (f x.1 : nonCollapsedWeightedModuli (∑ a, n a) V (blockUnionMass c m))
        dsimp only [f]
        rw [coe_relativeRotationModuliMap, coe_relativeRotationModuliMap]
        exact (hstab_iff z_val hzK x.1.1 x.2).mpr ⟨γ, hz_eq⟩
    rw [hpre_O]
    exact hU_sat_open.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have : MetrizableSpace (relativeRotationModuliImage hs hk hc hdes) :=
    metrizableSpace_relativeRotationModuliImage hs hk hc hdes
  have : MetrizableSpace M_K := inferInstance
  have : ParacompactSpace M_K := inferInstance
  have : MetacompactSpace M_K := inferInstance
  have : T4Space M_K := by
    let _ := TopologicalSpace.metrizableSpaceMetric M_K
    exact inferInstance
  have : MetrizableSpace (Subtype.val ⁻¹' K_dom : Set (genericRelativeRotationSet hs q)) :=
    inferInstance
  have : MetacompactSpace (Subtype.val ⁻¹' K_dom : Set (genericRelativeRotationSet hs q)) :=
    inferInstance
  have : T4Space (Subtype.val ⁻¹' K_dom : Set (genericRelativeRotationSet hs q)) := by
    let _ := TopologicalSpace.metrizableSpaceMetric
      (Subtype.val ⁻¹' K_dom : Set (genericRelativeRotationSet hs q))
    exact inferInstance
  have hMK_covDim : coveringDim M_K = (mDim : WithBot ℕ∞) := by
    rw [← hfK_open.coveringDim_eq_of_finite_preimage hfK_cont hfK_surj hfK_fin]
    exact hK_dom_pre_covDim
  have hMK_locDim : localCoveringDim M_K = (mDim : WithBot ℕ∞) := by
    rw [localCoveringDim_eq_coveringDim_of_paracompact]
    exact hMK_covDim
  let f_W : (Subtype.val ⁻¹' W_dom : Set (genericRelativeRotationSet hs q)) → M_W :=
    fun x ↦ ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
  have hfW_cont : Continuous f_W :=
    ((continuous_relativeRotationModuliMap hs hk hc hdes).comp continuous_subtype_val).subtype_mk _
  have hfW_surj : Function.Surjective f_W := by
    rintro ⟨y, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hfW_fin : ∀ y : M_W, (f_W ⁻¹' {y}).Finite := fun y ↦ by
    have hfin := finite_relativeRotationModuliMap_preimage hs hk hc hdes y.1
    exact (hfin.preimage Subtype.val_injective.injOn).subset fun x hx ↦
      congrArg Subtype.val hx
  have hfW_open : IsOpenMap f_W := by
    intro O hO
    have hO_gen : IsOpen ((Subtype.val : _ → genericRelativeRotationSet hs q) '' O) :=
      (hW_open.preimage continuous_subtype_val).isOpenMap_subtype_val O hO
    have hO_mod : IsOpen (f '' (Subtype.val '' O)) :=
      (isOpenMap_relativeRotationModuliMap hs hk hc hdes) _ hO_gen
    have hpre_W : (Subtype.val : M_W → relativeRotationModuliImage hs hk hc hdes) ⁻¹'
        (f '' (Subtype.val '' O)) = f_W '' O := by
      ext ⟨y, hy⟩
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨a, ⟨b, hbO, rfl⟩, hfa⟩
        exact ⟨b, hbO, Subtype.ext hfa⟩
      · rintro ⟨b, hbO, hfb⟩
        exact ⟨b.1, ⟨b, hbO, rfl⟩, congrArg Subtype.val hfb⟩
    rw [← hpre_W]
    exact hO_mod.preimage continuous_subtype_val
  have : MetrizableSpace M_W := inferInstance
  have : ParacompactSpace M_W := inferInstance
  have : MetacompactSpace M_W := inferInstance
  have : T4Space M_W := by
    let _ := TopologicalSpace.metrizableSpaceMetric M_W
    exact inferInstance
  have : MetrizableSpace (Subtype.val ⁻¹' W_dom : Set (genericRelativeRotationSet hs q)) :=
    inferInstance
  have : MetacompactSpace (Subtype.val ⁻¹' W_dom : Set (genericRelativeRotationSet hs q)) :=
    inferInstance
  have : T4Space (Subtype.val ⁻¹' W_dom : Set (genericRelativeRotationSet hs q)) := by
    let _ := TopologicalSpace.metrizableSpaceMetric
      (Subtype.val ⁻¹' W_dom : Set (genericRelativeRotationSet hs q))
    exact inferInstance
  have hMW_covDim : coveringDim M_W = (mDim : WithBot ℕ∞) := by
    rw [← hfW_open.coveringDim_eq_of_finite_preimage hfW_cont hfW_surj hfW_fin]
    exact hW_dom_pre_covDim
  have hMW_locDim : localCoveringDim M_W = (mDim : WithBot ℕ∞) := by
    rw [localCoveringDim_eq_coveringDim_of_paracompact]
    exact hMW_covDim
  exact ⟨Γ, hΓ_fin, fun γ ↦ relSymmHomeomorph hs γ.1, K_dom, W_dom, M_K, M_W,
    hK_comp, hK_closed, hW_open, hG₀_W, hW_sub_K, hK_sub_gen,
    fun γ ↦ ⟨by rw [relSymmHomeomorph_apply]; exact γ.2, hact_K γ, hact_W γ⟩, hstab_iff,
    hMK_comp, hMK_closed, hMW_open, hG₀_MW, hMW_sub,
    hMK_covDim, hMK_locDim, hMW_covDim, hMW_locDim⟩

theorem exists_compact_stabilizerInvariant_moduli_nhds_of_finrank_eq {s d : ℕ} {n : Fin s → ℕ}
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hdim : Module.finrank ℝ V = d)
    (hs : 2 ≤ s) {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {c : Fin s → ℝ}
    {m : ∀ a : Fin s, Fin (n a) → ℝ} {q : ∀ a : Fin s, Fin (n a) → V}
    (hc : ∀ a : Fin s, 0 < c a)
    (hdes : ∀ a : Fin s, IsWeightedSphericalDesign R k (m a) (q a))
    {G₀ : Fin (s - 1) → TauCeti.specialOrthogonalGroup V}
    (hG₀ : G₀ ∈ genericRelativeRotationSet hs q) :
    ∃ (Γ : Type u) (_ : Finite Γ)
      (act : Γ → (Fin (s - 1) → TauCeti.specialOrthogonalGroup V) ≃ₜ
        (Fin (s - 1) → TauCeti.specialOrthogonalGroup V))
      (K_dom W_dom : Set (Fin (s - 1) → TauCeti.specialOrthogonalGroup V))
      (M_K M_W : Set (relativeRotationModuliImage hs hk hc hdes)),
      IsCompact K_dom ∧ IsClosed K_dom ∧ IsOpen W_dom ∧ G₀ ∈ W_dom ∧ W_dom ⊆ K_dom ∧
      K_dom ⊆ genericRelativeRotationSet hs q ∧
      (∀ γ : Γ, act γ G₀ = G₀ ∧ (act γ) '' K_dom = K_dom ∧ (act γ) '' W_dom = W_dom) ∧
      (∀ G₁ ∈ K_dom, ∀ G₂ ∈ K_dom,
        ambientRelativeRotationModuliMap hs hk hc hdes G₁ =
          ambientRelativeRotationModuliMap hs hk hc hdes G₂ ↔
        ∃ γ : Γ, act γ G₁ = G₂) ∧
      IsCompact M_K ∧ IsClosed M_K ∧ IsOpen M_W ∧
      relativeRotationModuliMap hs hk hc hdes ⟨G₀, hG₀⟩ ∈ M_W ∧ M_W ⊆ M_K ∧
      coveringDim M_K = (((s - 1) * (d * (d - 1) / 2) : ℕ) : WithBot ℕ∞) ∧
      localCoveringDim M_K = (((s - 1) * (d * (d - 1) / 2) : ℕ) : WithBot ℕ∞) ∧
      coveringDim M_W = (((s - 1) * (d * (d - 1) / 2) : ℕ) : WithBot ℕ∞) ∧
      localCoveringDim M_W = (((s - 1) * (d * (d - 1) / 2) : ℕ) : WithBot ℕ∞) := by
  subst d
  exact exists_compact_stabilizerInvariant_moduli_nhds hs hk hc hdes hG₀

end StabilizerInvariantNeighborhoods

end Papers.arxiv_2610_04136
