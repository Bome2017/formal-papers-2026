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

public import Papers.arxiv_2610_04136.PlatonicFamiliesBase
public import Papers.arxiv_2610_04136.DesignModuliDimension

/-!
# Platonic and Icosahedron--Dodecahedron Design Families

Full topological moduli-dimension statements for the Platonic and icosahedron--dodecahedron
families in Subsection 4.3, Corollary
1.7(ii), and Corollary 1.8(ii) of `arXiv:2610.04136v1` (*Continuous Families
of Central Configurations for Even-Power Homogeneous Potentials* by Paweł Nurowski), combining
`PlatonicFamiliesBase` and `DesignModuliDimension`:

1. **The $32$-body icosahedron--dodecahedron family** (`icosaDodecaFamily_central`):
   $X_{\mathrm{ico}} \cup Q X_{\mathrm{dod}}$ is central simultaneously for
   $\sigma \in \{4, 6, 8, 10\}$ with
   $\lambda = -\frac{2^{2k-1}}{k+1}(12\mu_{\mathrm{ico}} + 20\mu_{\mathrm{dod}})R^{2k-2}$,
   non-interchangeable blocks ($12 \ne 20$), open-dense generic relative orientations, finite
   similarity fibers, and moduli covering dimension and local covering dimension $3$.
2. **Platonic relative-rotation and multiparameter families**
   (`multiparameterPlatonicFamily_central`, `platonicRelativeRotationFamily_central`):
   Corollaries 1.7(ii) and 1.8(ii) with open, dense generic relative orientations, finite similarity
   fibers, and moduli covering dimension and local covering dimension $3(s - 1)$ (and $3$ for pairs
   of Platonic solids).

## Main declarations

* `Papers.arxiv_2610_04136.icosaDodecaFamily_central`.
* `Papers.arxiv_2610_04136.multiparameterPlatonicFamily_central`,
  `Papers.arxiv_2610_04136.platonicRelativeRotationFamily_central`.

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

open _root_.Dynamics
open Papers.arxiv_2610_04136.Dynamics Papers.arxiv_2610_04136.Quadrature

/-! ### 1. The $32$-body icosahedron--dodecahedron family (Subsection 4.3) -/

section IcosaDodecaFamily

/-- Icosahedron--dodecahedron $32$-body family: for $k \in \{2, 3, 4, 5\}$ ($\sigma = 2k \in
\{4, 6, 8, 10\}$), $\mu_{\mathrm{ico}}, \mu_{\mathrm{dod}} > 0$, $R > 0$, and $Q \in SO(3)$:
1. every collision-free union $X_{\mathrm{ico}} \cup Q X_{\mathrm{dod}}$ is central with
   multiplier $\lambda = -\frac{2^{2k-1}}{k+1}(12\mu_{\mathrm{ico}} + 20\mu_{\mathrm{dod}})
   R^{2k-2}$;
2. the two blocks have different vertex counts ($12 \ne 20$) so no orthogonal map can interchange
   them (`weightedBlockIsometries ... = ∅`);
3. generic relative orientations are open and dense with finite similarity fibers, and the
   moduli image has covering dimension and local covering dimension $3$. -/
theorem icosaDodecaFamily_central {k : ℕ} (hk2 : 2 ≤ k) (hk5 : k ≤ 5)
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
    let hc : ∀ a : Fin 2, 0 < ![μIco, μDod] a := Fin.forall_fin_two.mpr ⟨hIco, hDod⟩
    let hdes := icosaDodecaBlocks_design hk5 hR
    IsHomogeneousCentralConfigWith (2 * k) (icosaDodecaMass μIco μDod) (icosaDodecaConfig R Q)
        (-((2 : ℝ) ^ (2 * k - 1) / ((k : ℝ) + 1)) * (12 * μIco + 20 * μDod) * R ^ (2 * k - 2)) ∧
    weightedBlockIsometries (fun _ : Fin 12 ↦ μIco) (platonicVertices .icosahedron R)
      (fun _ : Fin 20 ↦ μDod) (platonicVertices .dodecahedron R) = ∅ ∧
    IsOpen (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    Dense (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    (∀ G₀ ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks,
      {G ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks |
        IsWeightedSimilar (blockUnionMass ![μIco, μDod] mBlocks)
          (relativeRotationConfig (by omega : 2 ≤ 2) qBlocks G)
          (relativeRotationConfig (by omega : 2 ≤ 2) qBlocks G₀)}.Finite) ∧
    coveringDim (relativeRotationModuliImage (by omega : 2 ≤ 2) hk2 hc hdes) =
      ((3 : ℕ) : WithBot ℕ∞) ∧
    localCoveringDim (relativeRotationModuliImage (by omega : 2 ≤ 2) hk2 hc hdes) =
      ((3 : ℕ) : WithBot ℕ∞) := by
  intro qBlocks mBlocks hc hdes
  obtain ⟨hcc, h_nonint, hopen, hdense, hfib⟩ :=
    icosaDodecaFamily_core hk2 hk5 hIco hDod hR Q hcf
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  refine ⟨hcc, h_nonint, hopen, hdense, fun G₀ hG₀ ↦ by
    simp_rw [relativeRotationConfig_def]
    exact hfib G₀ hG₀, ?_, ?_⟩
  · simpa using coveringDim_relativeRotationModuliImage_of_finrank_eq (by omega) hdim
      (by omega : 2 ≤ 2) hk2 hc hdes
  · simpa using localCoveringDim_relativeRotationModuliImage_of_finrank_eq (by omega) hdim
      (by omega : 2 ≤ 2) hk2 hc hdes

end IcosaDodecaFamily

/-! ### 2. Platonic relative-rotation and multiparameter families (Corollaries 1.7--1.8) -/

section PlatonicFamilies

/-- **Corollary 1.8(ii)**: for $s \ge 2$,
$k \ge 2$, Platonic solids $P_1, \dots, P_s$ each of design strength at least $k$, common block
masses $\mu_a > 0$, and radius $R > 0$:
1. for arbitrary $Q_1, \dots, Q_s \in SO(\mathbb{R}^3)$, every collision-free union
   $\bigcup_{a=1}^s Q_a X_{P_a}$ is a central configuration for $\sigma = 2k$;
2. the generic relative-orientation set $\mathcal{U}_{\mathrm{rel}} \subset SO(\mathbb{R}^3)^{s-1}$
   is open and dense with finite similarity fibers;
3. the moduli image `relativeRotationModuliImage` has `coveringDim` and `localCoveringDim` equal
   to $3(s - 1)$. -/
theorem multiparameterPlatonicFamily_central {s k : ℕ} (hs : 2 ≤ s) (hk : 2 ≤ k)
    (P : Fin s → PlatonicSolid) (hstr : ∀ a : Fin s, k ≤ (P a).designStrength)
    {μ : Fin s → ℝ} (hμ : ∀ a : Fin s, 0 < μ a)
    {R : ℝ} (hR : 0 < R) :
    let qBlocks : ∀ a : Fin s, Fin (P a).numVertices → EuclideanSpace ℝ (Fin 3) :=
      fun a ↦ platonicVertices (P a) R
    let mBlocks : ∀ a : Fin s, Fin (P a).numVertices → ℝ := fun _ _ ↦ 1
    let hdes := platonicBlocks_design P hstr hR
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
          (relativeRotationConfig hs qBlocks G)
          (relativeRotationConfig hs qBlocks G₀)}.Finite) ∧
    coveringDim (relativeRotationModuliImage hs hk hμ hdes) =
      (((3 * (s - 1) : ℕ) : WithBot ℕ∞)) ∧
    localCoveringDim (relativeRotationModuliImage hs hk hμ hdes) =
      (((3 * (s - 1) : ℕ) : WithBot ℕ∞)) := by
  intro qBlocks mBlocks hdes
  obtain ⟨hcent, hopen, hdense, hfib⟩ :=
    multiparameterPlatonicFamily_core hs hk P hstr hμ hR
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  refine ⟨hcent, hopen, hdense, fun G₀ hG₀ ↦ by
    simp_rw [relativeRotationConfig_def]
    exact hfib G₀ hG₀, ?_, ?_⟩
  · have h := coveringDim_relativeRotationModuliImage_of_finrank_eq (by omega) hdim hs hk hμ hdes
    simpa [Nat.mul_comm] using h
  · have h :=
      localCoveringDim_relativeRotationModuliImage_of_finrank_eq (by omega) hdim hs hk hμ hdes
    simpa [Nat.mul_comm] using h

/-- **Corollary 1.7(ii)**:
for Platonic solids $P_X, P_Y$, $2 \le k \le \min(t_X, t_Y)$, common vertex masses
$\mu_X, \mu_Y > 0$, and radius $R > 0$:
1. for every $Q \in SO(\mathbb{R}^3)$, every collision-free union $X_{P_X} \cup Q X_{P_Y}$ is a
   central configuration for $\sigma = 2k$;
2. the generic relative-orientation set in $SO(\mathbb{R}^3)^1$ is open and dense with finite
   similarity fibers, and the moduli image `relativeRotationModuliImage` has `coveringDim` and
   `localCoveringDim` equal to $3$. -/
theorem platonicRelativeRotationFamily_central {k : ℕ} (hk : 2 ≤ k)
    (PX PY : PlatonicSolid) (hstrX : k ≤ PX.designStrength) (hstrY : k ≤ PY.designStrength)
    {μX μY R : ℝ} (hμX : 0 < μX) (hμY : 0 < μY) (hR : 0 < R) :
    let qBlocks : ∀ a : Fin 2, Fin (![PX, PY] a).numVertices → EuclideanSpace ℝ (Fin 3) :=
      fun a ↦ platonicVertices (![PX, PY] a) R
    let mBlocks : ∀ a : Fin 2, Fin (![PX, PY] a).numVertices → ℝ := fun _ _ ↦ 1
    let hc : ∀ a : Fin 2, 0 < ![μX, μY] a := Fin.forall_fin_two.mpr ⟨hμX, hμY⟩
    let hdes := platonicBlocks_design ![PX, PY] (fin2_vec_designStrength_le hstrX hstrY) hR
    (∀ (Q : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 3))),
      IsCollisionFree
        (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![1, Q] a) x) qBlocks) →
      IsHomogeneousCentralConfigWith (2 * k) (blockUnionMass ![μX, μY] mBlocks)
        (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![1, Q] a) x) qBlocks)
        (evenDesignMultiplier 3 k ((PX.numVertices : ℝ) * μX + (PY.numVertices : ℝ) * μY) R)) ∧
    IsOpen (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    Dense (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    (∀ G₀ ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks,
      {G ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks |
        IsWeightedSimilar (blockUnionMass ![μX, μY] mBlocks)
          (relativeRotationConfig (by omega : 2 ≤ 2) qBlocks G)
          (relativeRotationConfig (by omega : 2 ≤ 2) qBlocks G₀)}.Finite) ∧
    coveringDim (relativeRotationModuliImage (by omega : 2 ≤ 2) hk hc hdes) =
      ((3 : ℕ) : WithBot ℕ∞) ∧
    localCoveringDim (relativeRotationModuliImage (by omega : 2 ≤ 2) hk hc hdes) =
      ((3 : ℕ) : WithBot ℕ∞) := by
  intro qBlocks mBlocks hc hdes
  obtain ⟨hcent, hopen, hdense, hfib⟩ :=
    platonicRelativeRotationFamily_core hk PX PY hstrX hstrY hμX hμY hR
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  refine ⟨hcent, hopen, hdense, fun G₀ hG₀ ↦ by
    simp_rw [relativeRotationConfig_def]
    exact hfib G₀ hG₀, ?_, ?_⟩
  · simpa using coveringDim_relativeRotationModuliImage_of_finrank_eq (by omega) hdim
      (by omega : 2 ≤ 2) hk hc hdes
  · simpa using localCoveringDim_relativeRotationModuliImage_of_finrank_eq (by omega) hdim
      (by omega : 2 ≤ 2) hk hc hdes

end PlatonicFamilies

end Papers.arxiv_2610_04136
