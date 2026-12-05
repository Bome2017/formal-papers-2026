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

public import Papers.arxiv_2610_04136.PlatonicSolids
public import Papers.arxiv_2610_04136.RotatedDesignModuli

import Papers.arxiv_2610_04136.EvenPowerDesign

/-!
# Core Platonic and Icosahedron--Dodecahedron Design Families

Core centrality, block-symmetry emptiness, open-dense generic relative orientation, finite
similarity-fiber, and collision-free witness results for the Platonic and icosahedron--dodecahedron
families in Subsection 4.3, Corollary
1.7(ii), and Corollary 1.8(ii) of `arXiv:2610.04136v1` (*Continuous Families
of Central Configurations for Even-Power Homogeneous Potentials* by Paweł Nurowski), prior to
topological moduli-dimension estimates.

## Main declarations

* `Papers.arxiv_2610_04136.fin2_vec_designStrength_le`,
  `Papers.arxiv_2610_04136.icosaDodecaBlocks_design`,
  `Papers.arxiv_2610_04136.platonicBlocks_design`.
* `Papers.arxiv_2610_04136.icosaDodecaConfig`,
  `Papers.arxiv_2610_04136.icosaDodecaMass`,
  `Papers.arxiv_2610_04136.icosaDodecaFamily_core`,
  `Papers.arxiv_2610_04136.icosaDodecaUnit_lambdas`.
* `Papers.arxiv_2610_04136.multiparameterPlatonicFamily_core`,
  `Papers.arxiv_2610_04136.platonicRelativeRotationFamily_core`,
  `Papers.arxiv_2610_04136.exists_collisionFree_icosaDodecaConfig`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{tab:platonic-design-strengths}`,
  `\label{subsec:polygonal-platonic-higher-dimensional}`.

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open MeasureTheory Metric MvPolynomial Polynomial Set Finset TauCeti TauCeti.Probability
open _root_.Dynamics
open Papers.arxiv_2610_04136.Dynamics Papers.arxiv_2610_04136.Quadrature
open scoped RealInnerProductSpace Topology

/-! ### 0. Reusable design-block witnesses for moduli statements -/

section BlockDesignHelpers

private lemma fin2_vec_pos' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : Fin 2) : 0 < ![a, b] i := by
  fin_cases i <;> simpa

/-- Transfer lower design-strength bounds from two Platonic solids to the `Fin 2` tuple
`![PX, PY]`. -/
theorem fin2_vec_designStrength_le {k : ℕ} {PX PY : PlatonicSolid}
    (hX : k ≤ PX.designStrength) (hY : k ≤ PY.designStrength) (i : Fin 2) :
    k ≤ (![PX, PY] i).designStrength := by
  fin_cases i <;> simpa

/-- Both blocks of the icosahedron--dodecahedron pair form equal-weight spherical `k`-designs on
$S_R(\mathbb{R}^3)$ for every `k ≤ 5`. -/
theorem icosaDodecaBlocks_design {k : ℕ} (hk5 : k ≤ 5) {R : ℝ} (hR : 0 < R) (a : Fin 2) :
    IsWeightedSphericalDesign R k
      (fun _ : Fin (![PlatonicSolid.icosahedron, PlatonicSolid.dodecahedron] a).numVertices ↦
        (1 : ℝ))
      (platonicVertices (![PlatonicSolid.icosahedron, PlatonicSolid.dodecahedron] a) R) := by
  fin_cases a
  · exact IsWeightedSphericalDesign.of_le (isWeightedSphericalDesign_platonic .icosahedron hR)
      (by simpa using hk5)
  · exact IsWeightedSphericalDesign.of_le (isWeightedSphericalDesign_platonic .dodecahedron hR)
      (by simpa using hk5)

/-- Any finite tuple of Platonic solids with individual design strengths at least `k` yields
equal-weight spherical `k`-design blocks on $S_R(\mathbb{R}^3)$. -/
theorem platonicBlocks_design {s k : ℕ} (P : Fin s → PlatonicSolid)
    (hstr : ∀ a : Fin s, k ≤ (P a).designStrength) {R : ℝ} (hR : 0 < R) (a : Fin s) :
    IsWeightedSphericalDesign R k (fun _ : Fin (P a).numVertices ↦ (1 : ℝ))
      (platonicVertices (P a) R) :=
  IsWeightedSphericalDesign.of_le (isWeightedSphericalDesign_platonic (P a) hR) (hstr a)

end BlockDesignHelpers

/-! ### 1. The $32$-body icosahedron--dodecahedron family (Subsection 4.3) -/

section IcosaDodecaFamily

/-- Assembled $32$-body configuration $X_{\mathrm{ico}} \cup Q X_{\mathrm{dod}}$ on
$S_R(\mathbb{R}^3)$. -/
def icosaDodecaConfig (R : ℝ)
    (Q : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 3))) :
    Fin (∑ a : Fin 2, (![PlatonicSolid.icosahedron, PlatonicSolid.dodecahedron] a).numVertices) →
      EuclideanSpace ℝ (Fin 3) :=
  blockUnionConfig
    (fun a x ↦ soToLinearIsometryEquiv (![1, Q] a) x)
    (fun a ↦ platonicVertices (![PlatonicSolid.icosahedron, PlatonicSolid.dodecahedron] a) R)

/-- Assembled mass vector giving mass $\mu_{\mathrm{ico}}$ to each of the $12$ icosahedron
vertices and $\mu_{\mathrm{dod}}$ to each of the $20$ dodecahedron vertices. -/
def icosaDodecaMass (μIco μDod : ℝ) :
    Fin (∑ a : Fin 2, (![PlatonicSolid.icosahedron, PlatonicSolid.dodecahedron] a).numVertices) →
      ℝ :=
  blockUnionMass ![μIco, μDod] (fun _ _ ↦ 1)

/-- Core properties of the icosahedron--dodecahedron $32$-body family: for $k \in \{2, 3, 4,
5\}$ ($\sigma = 2k \in \{4, 6, 8, 10\}$),
$\mu_{\mathrm{ico}}, \mu_{\mathrm{dod}} > 0$, $R > 0$, and $Q \in SO(3)$:
1. every collision-free union $X_{\mathrm{ico}} \cup Q X_{\mathrm{dod}}$ is central with
   multiplier $\lambda = -\frac{2^{2k-1}}{k+1}(12\mu_{\mathrm{ico}} + 20\mu_{\mathrm{dod}})
   R^{2k-2}$;
2. the two blocks have different vertex counts ($12 \ne 20$) so no orthogonal map can interchange
   them (`weightedBlockIsometries ... = ∅`);
3. generic relative orientations are open and dense with finite similarity fibers. -/
theorem icosaDodecaFamily_core {k : ℕ} (hk2 : 2 ≤ k) (hk5 : k ≤ 5)
    {μIco μDod R : ℝ} (hIco : 0 < μIco) (hDod : 0 < μDod) (hR : 0 < R)
    (Q : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 3)))
    (hcf : IsCollisionFree (icosaDodecaConfig R Q)) :
    let qBlocks : ∀ a : Fin 2,
        Fin (![PlatonicSolid.icosahedron, PlatonicSolid.dodecahedron] a).numVertices →
          EuclideanSpace ℝ (Fin 3) :=
      fun a ↦ platonicVertices (![PlatonicSolid.icosahedron, PlatonicSolid.dodecahedron] a) R
    let mBlocks : ∀ a : Fin 2,
        Fin (![PlatonicSolid.icosahedron, PlatonicSolid.dodecahedron] a).numVertices → ℝ :=
      fun _ _ ↦ 1
    IsHomogeneousCentralConfigWith (2 * k) (icosaDodecaMass μIco μDod) (icosaDodecaConfig R Q)
        (-((2 : ℝ) ^ (2 * k - 1) / ((k : ℝ) + 1)) * (12 * μIco + 20 * μDod) *
          R ^ (2 * k - 2)) ∧
    weightedBlockIsometries (fun _ : Fin 12 ↦ μIco) (platonicVertices .icosahedron R)
      (fun _ : Fin 20 ↦ μDod) (platonicVertices .dodecahedron R) = ∅ ∧
    IsOpen (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    Dense (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    (∀ G₀ ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks,
      {G ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks |
        IsWeightedSimilar (blockUnionMass ![μIco, μDod] mBlocks)
          (blockUnionConfig
            (fun a x ↦ soToLinearIsometryEquiv
              (liftRelativeRotations (by omega : 2 ≤ 2) G a) x) qBlocks)
          (blockUnionConfig
            (fun a x ↦ soToLinearIsometryEquiv
              (liftRelativeRotations (by omega : 2 ≤ 2) G₀ a) x) qBlocks)}.Finite) := by
  intro qBlocks mBlocks
  have hc : ∀ a : Fin 2, 0 < ![μIco, μDod] a := Fin.forall_fin_two.mpr ⟨hIco, hDod⟩
  have hdes := icosaDodecaBlocks_design hk5 hR
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hcc := relativeRotations_isHomogeneousCentralConfig (by omega) (by omega : 1 ≤ 2)
    (by omega : 1 ≤ k) hc hdes (Q := fun a ↦ soToLinearIsometryEquiv (![1, Q] a)) hcf
  have hM : totalMass (icosaDodecaMass μIco μDod) = 12 * μIco + 20 * μDod := by
    rw [icosaDodecaMass, totalMass_def,
      ← (finBlockEquiv (fun a : Fin 2 ↦
        (![PlatonicSolid.icosahedron, PlatonicSolid.dodecahedron] a).numVertices)).sum_comp,
      Fintype.sum_sigma]
    simp_rw [blockUnionMass_finBlockEquiv, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Fin.sum_univ_two]; simp
  rw [hdim] at hcc
  change IsHomogeneousCentralConfigWith (2 * k) (icosaDodecaMass μIco μDod)
    (icosaDodecaConfig R Q)
    (evenDesignMultiplier 3 k (totalMass (icosaDodecaMass μIco μDod)) R) at hcc
  rw [hM, evenDesignMultiplier_three] at hcc
  have h_nonint :
      weightedBlockIsometries (fun _ : Fin 12 ↦ μIco) (platonicVertices .icosahedron R)
        (fun _ : Fin 20 ↦ μDod) (platonicVertices .dodecahedron R) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hmem ↦ by
      obtain ⟨π, _⟩ := mem_weightedBlockIsometries_iff.mp hmem
      have hcard := Fintype.card_congr π
      simp at hcard
  have hq_norm :
      ∀ (a : Fin 2)
        (i : Fin (![PlatonicSolid.icosahedron, PlatonicSolid.dodecahedron] a).numVertices),
        ‖qBlocks a i‖ = R := fun a i ↦ norm_platonicVertices _ hR i
  exact ⟨hcc, h_nonint,
    isOpen_genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks,
    dense_genericRelativeRotationSet (by omega) (by omega : 2 ≤ 2) hR hq_norm,
    fun G₀ hG₀ ↦ finite_relativeRotation_fiber (by omega : 2 ≤ 2) hk2 hc hdes hG₀⟩

/-- Explicit central multipliers $-256/3, -256, -4096/5, -8192/3$ of the $32$-body
icosahedron--dodecahedron configuration at unit radius $R = 1$ and unit masses
$\mu_{\mathrm{ico}} = \mu_{\mathrm{dod}} = 1$ for $\sigma = 4, 6, 8, 10$. -/
theorem icosaDodecaUnit_lambdas :
    (-((2 : ℝ) ^ (2 * 2 - 1) / ((2 : ℝ) + 1)) * (12 * 1 + 20 * 1) * (1 : ℝ) ^ (2 * 2 - 2) =
      -256 / 3) ∧
    (-((2 : ℝ) ^ (2 * 3 - 1) / ((3 : ℝ) + 1)) * (12 * 1 + 20 * 1) * (1 : ℝ) ^ (2 * 3 - 2) =
      -256) ∧
    (-((2 : ℝ) ^ (2 * 4 - 1) / ((4 : ℝ) + 1)) * (12 * 1 + 20 * 1) * (1 : ℝ) ^ (2 * 4 - 2) =
      -4096 / 5) ∧
    (-((2 : ℝ) ^ (2 * 5 - 1) / ((5 : ℝ) + 1)) * (12 * 1 + 20 * 1) * (1 : ℝ) ^ (2 * 5 - 2) =
      -8192 / 3) := by
  norm_num

end IcosaDodecaFamily

/-! ### 2. Platonic relative-rotation and multiparameter families (Corollaries 1.7--1.8) -/

section PlatonicFamilies

/-- Core results for **Corollary 1.8(ii)**:
for $s \ge 2$, $k \ge 2$, Platonic solids $P_1, \dots, P_s$ each of design strength at least $k$,
common block masses $\mu_a > 0$, and radius $R > 0$:
1. for arbitrary $Q_1, \dots, Q_s \in SO(\mathbb{R}^3)$, every collision-free union
   $\bigcup_{a=1}^s Q_a X_{P_a}$ is a central configuration for $\sigma = 2k$;
2. the generic relative-orientation set $\mathcal{U}_{\mathrm{rel}} \subset SO(\mathbb{R}^3)^{s-1}$
   is open and dense with finite similarity fibers. -/
theorem multiparameterPlatonicFamily_core {s k : ℕ} (hs : 2 ≤ s) (hk : 2 ≤ k)
    (P : Fin s → PlatonicSolid) (hstr : ∀ a : Fin s, k ≤ (P a).designStrength)
    {μ : Fin s → ℝ} (hμ : ∀ a : Fin s, 0 < μ a)
    {R : ℝ} (hR : 0 < R) :
    let qBlocks : ∀ a : Fin s, Fin (P a).numVertices → EuclideanSpace ℝ (Fin 3) :=
      fun a ↦ platonicVertices (P a) R
    let mBlocks : ∀ a : Fin s, Fin (P a).numVertices → ℝ := fun _ _ ↦ 1
    (∀ (Q : Fin s → TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 3))),
      IsCollisionFree
        (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (Q a) x) qBlocks) →
      IsHomogeneousCentralConfigWith (2 * k) (blockUnionMass μ mBlocks)
        (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (Q a) x) qBlocks)
        (evenDesignMultiplier 3 k (totalMass (blockUnionMass μ mBlocks)) R)) ∧
    IsOpen (genericRelativeRotationSet hs qBlocks) ∧
    Dense (genericRelativeRotationSet hs qBlocks) ∧
    (∀ G₀ ∈ genericRelativeRotationSet hs qBlocks,
      {G ∈ genericRelativeRotationSet hs qBlocks |
        IsWeightedSimilar (blockUnionMass μ mBlocks)
          (blockUnionConfig
            (fun a x ↦ soToLinearIsometryEquiv (liftRelativeRotations hs G a) x) qBlocks)
          (blockUnionConfig
            (fun a x ↦ soToLinearIsometryEquiv (liftRelativeRotations hs G₀ a) x)
            qBlocks)}.Finite) := by
  intro qBlocks mBlocks
  have hdes := platonicBlocks_design P hstr hR
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hq_norm : ∀ a i, ‖qBlocks a i‖ = R := fun a i ↦ norm_platonicVertices (P a) hR i
  refine ⟨fun Q hcf ↦ ?_,
    isOpen_genericRelativeRotationSet hs qBlocks,
    dense_genericRelativeRotationSet (by omega) hs hR hq_norm,
    fun G₀ hG₀ ↦ finite_relativeRotation_fiber hs hk hμ hdes hG₀⟩
  have hcc := relativeRotations_isHomogeneousCentralConfig (by omega) (by omega : 1 ≤ s)
    (by omega : 1 ≤ k) hμ hdes (Q := fun a ↦ soToLinearIsometryEquiv (Q a)) hcf
  rw [hdim] at hcc; exact hcc

/-- Core results for **Corollary 1.7(ii)**:
for Platonic solids $P_X, P_Y$, $2 \le k \le \min(t_X, t_Y)$, common vertex masses
$\mu_X, \mu_Y > 0$, and radius $R > 0$:
1. for every $Q \in SO(\mathbb{R}^3)$, every collision-free union $X_{P_X} \cup Q X_{P_Y}$ is a
   central configuration for $\sigma = 2k$;
2. the generic relative-orientation set in $SO(\mathbb{R}^3)^1$ is open and dense with finite
   similarity fibers. -/
theorem platonicRelativeRotationFamily_core {k : ℕ} (hk : 2 ≤ k)
    (PX PY : PlatonicSolid) (hstrX : k ≤ PX.designStrength) (hstrY : k ≤ PY.designStrength)
    {μX μY R : ℝ} (hμX : 0 < μX) (hμY : 0 < μY) (hR : 0 < R) :
    let qBlocks : ∀ a : Fin 2, Fin (![PX, PY] a).numVertices → EuclideanSpace ℝ (Fin 3) :=
      fun a ↦ platonicVertices (![PX, PY] a) R
    let mBlocks : ∀ a : Fin 2, Fin (![PX, PY] a).numVertices → ℝ := fun _ _ ↦ 1
    (∀ (Q : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 3))),
      IsCollisionFree
        (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![1, Q] a) x) qBlocks) →
      IsHomogeneousCentralConfigWith (2 * k) (blockUnionMass ![μX, μY] mBlocks)
        (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![1, Q] a) x) qBlocks)
        (evenDesignMultiplier 3 k
          ((PX.numVertices : ℝ) * μX + (PY.numVertices : ℝ) * μY) R)) ∧
    IsOpen (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    Dense (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    (∀ G₀ ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks,
      {G ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks |
        IsWeightedSimilar (blockUnionMass ![μX, μY] mBlocks)
          (blockUnionConfig
            (fun a x ↦ soToLinearIsometryEquiv
              (liftRelativeRotations (by omega : 2 ≤ 2) G a) x) qBlocks)
          (blockUnionConfig
            (fun a x ↦ soToLinearIsometryEquiv
              (liftRelativeRotations (by omega : 2 ≤ 2) G₀ a) x) qBlocks)}.Finite) := by
  obtain ⟨hcent, hopen, hdense, hfib⟩ := multiparameterPlatonicFamily_core
    (by omega : 2 ≤ 2) hk ![PX, PY] (fin2_vec_designStrength_le hstrX hstrY) (μ := ![μX, μY])
    (fin2_vec_pos' hμX hμY) hR
  have hM :
      totalMass
        (blockUnionMass ![μX, μY]
          (fun (a : Fin 2) (_ : Fin (![PX, PY] a).numVertices) ↦ (1 : ℝ))) =
        (PX.numVertices : ℝ) * μX + (PY.numVertices : ℝ) * μY := by
    rw [totalMass_def, ← (finBlockEquiv (fun a : Fin 2 ↦ (![PX, PY] a).numVertices)).sum_comp,
      Fintype.sum_sigma]
    simp_rw [blockUnionMass_finBlockEquiv, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Fin.sum_univ_two]; simp
  refine ⟨fun Q hcf ↦ ?_, hopen, hdense, hfib⟩
  have h1 := hcent ![1, Q] hcf; rw [hM] at h1; exact h1

/-- Non-vacuity witness for `icosaDodecaFamily_core`: for any $R > 0$, there exists $Q \in SO(3)$
such that the $32$-body icosahedron--dodecahedron union `icosaDodecaConfig R Q` is collision-free
and hence simultaneously central for $\sigma \in \{4, 6, 8, 10\}$. -/
theorem exists_collisionFree_icosaDodecaConfig {R : ℝ} (hR : 0 < R) :
    ∃ Q : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 3)),
      IsCollisionFree (icosaDodecaConfig R Q) := by
  let qBlocks := fun a : Fin 2 ↦
    platonicVertices (![PlatonicSolid.icosahedron, PlatonicSolid.dodecahedron] a) R
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  obtain ⟨Q, _, hQgen⟩ := dense_iff_inter_open.mp
    (dense_genericRotationSet (by rw [hdim]; omega) (s := 2) hR (q := qBlocks)
      fun a ↦ norm_platonicVertices _ hR)
    Set.univ isOpen_univ ⟨fun _ ↦ 1, trivial⟩
  have hQgen' := mul_left_mem_genericRotationSet hQgen (Q 0)⁻¹
  have hQ_eq : (fun a : Fin 2 ↦ (Q 0)⁻¹ * Q a) = ![1, (Q 0)⁻¹ * Q 1] :=
    funext fun a ↦ by fin_cases a <;> simp
  rw [hQ_eq] at hQgen'
  exact ⟨(Q 0)⁻¹ * Q 1, isCollisionFree_of_mem_genericRotationSet
    (fun a ↦ isCollisionFree_platonicVertices _ hR) hQgen'⟩

end PlatonicFamilies

end Papers.arxiv_2610_04136
