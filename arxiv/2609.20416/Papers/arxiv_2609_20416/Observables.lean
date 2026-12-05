module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Nowak-Kępczyk, "Long-Lived
   Carpet-Like Transients in Time-Dependent Modular Discrete Laplacian Dynamics",
   arXiv:2609.20416, https://arxiv.org/abs/2609.20416v1, DOI:
   https://doi.org/10.1016/j.chaos.2026.119230. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.LatticePolygon
public import PaperLib.InformationTheory.Entropy.Tsallis
public import Papers.arxiv_2609_20416.Basic

/-!
# Geometric Envelope, Relative Density, Window Statistics, and Color Entropy

This module formalizes the geometric and statistical observables for modular discrete Laplacian
dynamics on $\mathbb{Z}^2$: the real convex bounding polygon $P_t = \mathrm{conv}(A_t)$, the
integer lattice envelope $\Lambda_t = P_t \cap \mathbb{Z}^2$, the relative density
$\rho_t = |A_t| / |\Lambda_t|$ together with its translation and unimodular orientation invariance,
finite-window trajectory statistics ($\mu_W$, $SD_W$, $CV_W$), and residue-class color entropy
$H_t = -\sum_{c = 0}^{k_t - 1} \pi_t^{(c)} \log \pi_t^{(c)}$ together with its sharp $\log k_t$
upper bound and binary-density reduction.

## Main declarations

- **Bounding Polygon and Lattice Envelope**: `boundingPolygon`, `convex_boundingPolygon`,
  `isBounded_boundingPolygon_of_finite_support`, `latticeEnvelope`,
  `support_subset_latticeEnvelope`, `finite_latticeEnvelope_of_finite_support`,
  `ncard_support_le_latticeCard`, `pos_latticeCard_of_nonempty_support`.
- **Relative Density and Lattice Symmetries**: `relativeDensity`, `relativeDensity_nonneg`,
  `relativeDensity_le_one`, `relativeDensity_pos_of_nonempty`, `relativeDensity_pointSeed`,
  `relativeDensity_mooreSeed`, `relativeDensity_translate`, `relativeDensity_comp_addEquiv`.
- **Trajectory Density and Finite-Window Statistics**: `trajDensity`, `evalWindow`,
  `two_le_card_evalWindow`, `windowMeanDensity`, `windowMeanDensity_nonneg`,
  `windowMeanDensity_le_one`, `windowDensitySD`, `windowDensitySD_nonneg`,
  `windowDensitySD_eq_zero_iff`, `windowDensityCV`, `windowDensityCV_nonneg`,
  `windowDensityCV_eq_zero_iff`.
- **Residue Frequencies and Color Entropy**: `residueFreq`, `residueFreq_zero_add_relativeDensity`,
  `residueFreq_one_of_isBinaryConfig`, `isProbDist_residueFreq`, `residueEntropyTerm`,
  `colorEntropy`, `colorEntropy_eq_finiteShannonEntropy`, `colorEntropy_nonneg`,
  `colorEntropy_le_log`, `colorEntropy_evolve_le_log`, `colorEntropy_two_eq_binary_density`,
  `colorEntropy_indicatorSeed_pair_eq_log_two`.

## Source correspondence

- Section 2.4: `boundingPolygon`, `latticeEnvelope`,
  `relativeDensity`, `relativeDensity_nonneg`, `relativeDensity_le_one`,
  `relativeDensity_translate`, `relativeDensity_comp_addEquiv`.
- Section 2.4: `trajDensity`, `evalWindow`, `windowMeanDensity`,
  `windowDensitySD`, `windowDensitySD_eq_zero_iff`, `windowDensityCV`.
- Section 2.4 and Section 3.1:
  `residueFreq`, `residueFreq_zero_add_relativeDensity`, `isProbDist_residueFreq`,
  `residueEntropyTerm`, `colorEntropy`, `colorEntropy_eq_finiteShannonEntropy`,
  `colorEntropy_nonneg`, `colorEntropy_le_log`, `colorEntropy_evolve_le_log`,
  `colorEntropy_two_eq_binary_density`.

## Formalization Notes

None.
-/

@[expose] public section

namespace ModularLaplacian

/-! ### Bounding Polygon and Lattice Envelope -/

/-- The bounding polygon $P_t = \mathrm{conv}(A_t) \subseteq \mathbb{R}^2$ of a lattice
configuration $u : \mathbb{Z}^2 \to \mathbb{N}$, defined as the real convex hull of its embedded
support $A_t = \{p \in \mathbb{Z}^2 : u(p) \neq 0\}$. -/
noncomputable def boundingPolygon (u : ℤ × ℤ → ℕ) : Set (ℝ × ℝ) :=
  convexHull ℝ (Convex.intPairToReal '' Function.support u)

theorem boundingPolygon_def (u : ℤ × ℤ → ℕ) :
    boundingPolygon u = convexHull ℝ (Convex.intPairToReal '' Function.support u) :=
  rfl

/-- Membership characterization for `boundingPolygon u`. -/
@[grind =]
theorem mem_boundingPolygon_iff {u : ℤ × ℤ → ℕ} {x : ℝ × ℝ} :
    x ∈ boundingPolygon u ↔ x ∈ convexHull ℝ (Convex.intPairToReal '' Function.support u) :=
  Iff.rfl

/-- Configurations with identical supports share the same bounding polygon. -/
theorem boundingPolygon_congr_support {u₁ u₂ : ℤ × ℤ → ℕ}
    (h : Function.support u₁ = Function.support u₂) :
    boundingPolygon u₁ = boundingPolygon u₂ := by
  rw [boundingPolygon_def, boundingPolygon_def, h]

/-- The bounding polygon of any lattice configuration is convex in $\mathbb{R}^2$. -/
theorem convex_boundingPolygon (u : ℤ × ℤ → ℕ) : Convex ℝ (boundingPolygon u) :=
  convex_convexHull ℝ _

/-- When the support of $u$ is empty, its bounding polygon is empty. -/
theorem boundingPolygon_of_support_eq_empty {u : ℤ × ℤ → ℕ} (h : Function.support u = ∅) :
    boundingPolygon u = ∅ := by
  rw [boundingPolygon_def, h, Set.image_empty, convexHull_empty]

@[simp, grind =]
theorem boundingPolygon_zero : boundingPolygon 0 = ∅ :=
  boundingPolygon_of_support_eq_empty Function.support_zero

/-- Every configuration with finite support has a bounded bounding polygon in $\mathbb{R}^2$. -/
theorem isBounded_boundingPolygon_of_finite_support {u : ℤ × ℤ → ℕ}
    (hu : (Function.support u).Finite) :
    Bornology.IsBounded (boundingPolygon u) := by
  have himg : (Convex.intPairToReal '' Function.support u).Finite :=
    hu.image Convex.intPairToReal
  obtain ⟨R, hR⟩ := himg.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hbox_sub : Convex.intPairToReal '' Function.support u ⊆
      Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
    intro x hx
    have hdist : dist x (0 : ℝ × ℝ) ≤ R := hR hx
    have h1 : |x.1| ≤ R := by
      have hle := (le_max_left (dist x.1 0) (dist x.2 0)).trans hdist
      simpa [Real.dist_eq] using hle
    have h2 : |x.2| ≤ R := by
      have hle := (le_max_right (dist x.1 0) (dist x.2 0)).trans hdist
      simpa [Real.dist_eq] using hle
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have hconv : Convex ℝ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) :=
    (convex_Icc (-R) R).prod (convex_Icc (-R) R)
  have hbd : Bornology.IsBounded (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) :=
    (Metric.isBounded_Icc (-R) R).prod (Metric.isBounded_Icc (-R) R)
  rw [boundingPolygon_def]
  exact hbd.subset (convexHull_min hbox_sub hconv)

/-- The integer lattice envelope $\Lambda_t = P_t \cap \mathbb{Z}^2$ of a configuration
$u : \mathbb{Z}^2 \to \mathbb{N}$, consisting of all lattice sites contained in `boundingPolygon u`.
-/
noncomputable def latticeEnvelope (u : ℤ × ℤ → ℕ) : Set (ℤ × ℤ) :=
  Convex.latticePoints (boundingPolygon u)

theorem latticeEnvelope_def (u : ℤ × ℤ → ℕ) :
    latticeEnvelope u = Convex.latticePoints (boundingPolygon u) :=
  rfl

@[simp, grind =]
theorem mem_latticeEnvelope_iff {u : ℤ × ℤ → ℕ} {p : ℤ × ℤ} :
    p ∈ latticeEnvelope u ↔ Convex.intPairToReal p ∈ boundingPolygon u := by
  rw [latticeEnvelope_def, Convex.mem_latticePoints_iff]

/-- Configurations with identical supports share the same lattice envelope. -/
theorem latticeEnvelope_congr_support {u₁ u₂ : ℤ × ℤ → ℕ}
    (h : Function.support u₁ = Function.support u₂) :
    latticeEnvelope u₁ = latticeEnvelope u₂ := by
  rw [latticeEnvelope_def, latticeEnvelope_def, boundingPolygon_congr_support h]

/-- When the support of $u$ is empty, its lattice envelope is empty. -/
theorem latticeEnvelope_of_support_eq_empty {u : ℤ × ℤ → ℕ} (h : Function.support u = ∅) :
    latticeEnvelope u = ∅ := by
  ext p
  simp [boundingPolygon_of_support_eq_empty h]

@[simp, grind =]
theorem latticeEnvelope_zero : latticeEnvelope 0 = ∅ :=
  latticeEnvelope_of_support_eq_empty Function.support_zero

/-- Every active site in $\mathrm{supp}(u)$ belongs to the lattice envelope $\Lambda_t$. -/
theorem support_subset_latticeEnvelope (u : ℤ × ℤ → ℕ) :
    Function.support u ⊆ latticeEnvelope u := by
  intro p hp
  rw [mem_latticeEnvelope_iff, boundingPolygon_def]
  exact subset_convexHull ℝ _ (Set.mem_image_of_mem Convex.intPairToReal hp)

/-- Every configuration with finite support has a finite lattice envelope. -/
theorem finite_latticeEnvelope_of_finite_support {u : ℤ × ℤ → ℕ}
    (hu : (Function.support u).Finite) :
    (latticeEnvelope u).Finite := by
  rw [latticeEnvelope_def]
  exact Convex.finite_latticePoints_of_isBounded (isBounded_boundingPolygon_of_finite_support hu)

/-- A configuration with nonempty support has a nonempty lattice envelope. -/
theorem nonempty_latticeEnvelope_of_nonempty_support {u : ℤ × ℤ → ℕ}
    (hne : (Function.support u).Nonempty) :
    (latticeEnvelope u).Nonempty :=
  hne.mono (support_subset_latticeEnvelope u)

/-- For any finite-support configuration $u$, the active site count $|\mathrm{supp}(u)|$ is at most
the lattice-point count $|\Lambda_t|$ of its bounding polygon. -/
theorem ncard_support_le_latticeCard {u : ℤ × ℤ → ℕ} (hu : (Function.support u).Finite) :
    (Function.support u).ncard ≤ Convex.latticeCard (boundingPolygon u) := by
  rw [Convex.latticeCard_def, ← latticeEnvelope_def]
  exact Set.ncard_le_ncard (support_subset_latticeEnvelope u)
    (finite_latticeEnvelope_of_finite_support hu)

/-- Any finite, nonempty configuration has strictly positive bounding-polygon lattice cardinality
$|\Lambda_t| > 0$. -/
theorem pos_latticeCard_of_nonempty_support {u : ℤ × ℤ → ℕ}
    (hu : (Function.support u).Finite) (hne : (Function.support u).Nonempty) :
    0 < Convex.latticeCard (boundingPolygon u) := by
  rw [Convex.latticeCard_def, ← latticeEnvelope_def]
  exact (Set.ncard_pos (finite_latticeEnvelope_of_finite_support hu)).mpr
    (nonempty_latticeEnvelope_of_nonempty_support hne)

/-! ### Relative Density and Lattice Symmetries -/

/-- The relative density $\rho_t = |A_t| / |\Lambda_t|$ of a lattice configuration
$u : \mathbb{Z}^2 \to \mathbb{N}$ within its bounding polygon $P_t$ (equal to $0$ when
$A_t = \varnothing$). -/
noncomputable def relativeDensity (u : ℤ × ℤ → ℕ) : ℝ :=
  ((Function.support u).ncard : ℝ) / (Convex.latticeCard (boundingPolygon u) : ℝ)

theorem relativeDensity_def (u : ℤ × ℤ → ℕ) :
    relativeDensity u =
      ((Function.support u).ncard : ℝ) / (Convex.latticeCard (boundingPolygon u) : ℝ) :=
  rfl

/-- Expression of `relativeDensity u` as the ratio of support and `latticeEnvelope` cardinalities.
-/
theorem relativeDensity_eq_ncard_div (u : ℤ × ℤ → ℕ) :
    relativeDensity u = ((Function.support u).ncard : ℝ) / ((latticeEnvelope u).ncard : ℝ) := by
  rw [relativeDensity_def, Convex.latticeCard_def, latticeEnvelope_def]

/-- Configurations with identical supports have equal relative density. -/
theorem relativeDensity_congr_support {u₁ u₂ : ℤ × ℤ → ℕ}
    (h : Function.support u₁ = Function.support u₂) :
    relativeDensity u₁ = relativeDensity u₂ := by
  rw [relativeDensity_def, relativeDensity_def, h, boundingPolygon_congr_support h]

/-- If the support of $u$ is empty, its relative density equals $0$. -/
theorem relativeDensity_of_support_eq_empty {u : ℤ × ℤ → ℕ} (h : Function.support u = ∅) :
    relativeDensity u = 0 := by
  rw [relativeDensity_def, h, Set.ncard_empty, Nat.cast_zero, zero_div]

@[simp, grind =]
theorem relativeDensity_zero : relativeDensity 0 = 0 :=
  relativeDensity_of_support_eq_empty Function.support_zero

/-- Relative density is nonnegative for every configuration $u$. -/
theorem relativeDensity_nonneg (u : ℤ × ℤ → ℕ) : 0 ≤ relativeDensity u := by
  rw [relativeDensity_def]
  positivity

/-- For any finite-support configuration $u$, the relative density satisfies $\rho_t \le 1$. -/
theorem relativeDensity_le_one {u : ℤ × ℤ → ℕ} (hu : (Function.support u).Finite) :
    relativeDensity u ≤ 1 := by
  by_cases hne : (Function.support u).Nonempty
  · have hpos : (0 : ℝ) < Convex.latticeCard (boundingPolygon u) :=
      Nat.cast_pos.mpr (pos_latticeCard_of_nonempty_support hu hne)
    rw [relativeDensity_def, div_le_one hpos]
    exact_mod_cast ncard_support_le_latticeCard hu
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [relativeDensity_of_support_eq_empty hne]
    norm_num

/-- Every finite configuration with nonempty support has strictly positive relative density. -/
theorem relativeDensity_pos_of_nonempty {u : ℤ × ℤ → ℕ}
    (hu : (Function.support u).Finite) (hne : (Function.support u).Nonempty) :
    0 < relativeDensity u := by
  rw [relativeDensity_def]
  exact div_pos (Nat.cast_pos.mpr ((Set.ncard_pos hu).mpr hne))
    (Nat.cast_pos.mpr (pos_latticeCard_of_nonempty_support hu hne))

@[simp, grind =]
theorem boundingPolygon_pointSeed : boundingPolygon pointSeed = {(0, 0)} := by
  rw [boundingPolygon_def, support_pointSeed, Set.image_singleton, Convex.intPairToReal_apply,
    Int.cast_zero, convexHull_singleton]

@[simp, grind =]
theorem latticeEnvelope_pointSeed : latticeEnvelope pointSeed = {(0, 0)} := by
  ext p
  rw [mem_latticeEnvelope_iff, boundingPolygon_pointSeed, Set.mem_singleton_iff,
    Set.mem_singleton_iff]
  constructor
  · intro hp
    exact Convex.intPairToReal_injective (by simpa using hp)
  · rintro rfl
    simp

/-- The single-site point seed completely fills its singleton bounding polygon ($\rho = 1$). -/
@[simp, grind =]
theorem relativeDensity_pointSeed : relativeDensity pointSeed = 1 := by
  rw [relativeDensity_eq_ncard_div, support_pointSeed, latticeEnvelope_pointSeed,
    Set.ncard_singleton]
  norm_num

@[simp, grind =]
theorem latticeEnvelope_mooreSeed :
    latticeEnvelope mooreSeed = Set.Icc (-1 : ℤ) 1 ×ˢ Set.Icc (-1 : ℤ) 1 := by
  apply Set.Subset.antisymm
  · have hsub_real : boundingPolygon mooreSeed ⊆
        Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      rw [boundingPolygon_def, support_mooreSeed]
      refine convexHull_min ?_ ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1))
      rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
      simp only [Set.mem_prod, Set.mem_Icc] at hxy
      rcases hxy with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      rw [Convex.intPairToReal_apply]
      simp only [Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩,
        ⟨by exact_mod_cast hy1, by exact_mod_cast hy2⟩⟩
    rintro ⟨x, y⟩ hp
    have hreal : Convex.intPairToReal (x, y) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 :=
      hsub_real (mem_latticeEnvelope_iff.mp hp)
    rw [Convex.intPairToReal_apply] at hreal
    simp only [Set.mem_prod, Set.mem_Icc] at hreal ⊢
    rcases hreal with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    exact ⟨⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩,
      ⟨by exact_mod_cast hy1, by exact_mod_cast hy2⟩⟩
  · rw [← support_mooreSeed]
    exact support_subset_latticeEnvelope mooreSeed

/-- The filled $3 \times 3$ Moore block seed completely fills its square bounding polygon
($\rho = 1$). -/
@[simp, grind =]
theorem relativeDensity_mooreSeed : relativeDensity mooreSeed = 1 := by
  rw [relativeDensity_eq_ncard_div, latticeEnvelope_mooreSeed, ← support_mooreSeed]
  have hfin : (Function.support mooreSeed).Finite :=
    (isSmallSeed_iff.mp isSmallSeed_mooreSeed).finite_support
  have hne : (Function.support mooreSeed).Nonempty := by
    refine ⟨(0, 0), ?_⟩
    rw [support_mooreSeed]
    simp
  have hpos : (0 : ℝ) < (Function.support mooreSeed).ncard :=
    Nat.cast_pos.mpr ((Set.ncard_pos hfin).mpr hne)
  exact div_self hpos.ne'

/-- Translation invariance of relative density under lattice shifts $p \mapsto u(p - v)$. -/
theorem relativeDensity_translate (v : ℤ × ℤ) (u : ℤ × ℤ → ℕ) :
    relativeDensity (fun p ↦ u (p - v)) = relativeDensity u := by
  have hsupp : Function.support (fun p ↦ u (p - v)) = (· + v) '' Function.support u := by
    ext p
    simp only [Function.mem_support, Set.mem_image]
    constructor
    · intro hp
      exact ⟨p - v, hp, sub_add_cancel p v⟩
    · rintro ⟨q, hq, rfl⟩
      simpa using hq
  have himg : Convex.intPairToReal '' Function.support (fun p ↦ u (p - v)) =
      (Convex.intPairToReal v + ·) '' (Convex.intPairToReal '' Function.support u) := by
    rw [hsupp]
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨Convex.intPairToReal q, ⟨q, hq, rfl⟩, by rw [map_add, add_comm]⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q + v, ⟨q, hq, rfl⟩, by rw [map_add, add_comm]⟩
  have hpoly : boundingPolygon (fun p ↦ u (p - v)) =
      (Convex.intPairToReal v + ·) '' boundingPolygon u := by
    rw [boundingPolygon_def, boundingPolygon_def, himg]
    exact ((AffineEquiv.constVAdd ℝ (ℝ × ℝ) (Convex.intPairToReal v)).toAffineMap.image_convexHull
      (Convex.intPairToReal '' Function.support u)).symm
  have henv : latticeEnvelope (fun p ↦ u (p - v)) = (· + v) '' latticeEnvelope u := by
    ext p
    rw [mem_latticeEnvelope_iff, hpoly]
    simp only [Set.mem_image, mem_latticeEnvelope_iff]
    constructor
    · rintro ⟨y, hy, hy_eq⟩
      have hsub : Convex.intPairToReal (p - v) = y := by
        rw [map_sub, ← hy_eq, add_sub_cancel_left]
      exact ⟨p - v, hsub ▸ hy, sub_add_cancel p v⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨Convex.intPairToReal q, hq, by rw [map_add, add_comm]⟩
  rw [relativeDensity_eq_ncard_div, relativeDensity_eq_ncard_div, hsupp, henv,
    Set.ncard_image_of_injective _ (add_left_injective v),
    Set.ncard_image_of_injective _ (add_left_injective v)]

/-- Canonical $\mathbb{R}$-linear extension $(x, y) \mapsto x \alpha(1, 0) + y \alpha(0, 1)$ of an
additive lattice endomorphism $\alpha : \mathbb{Z}^2 \to \mathbb{Z}^2$. -/
private noncomputable def liftIntPairLinear {F : Type*} [FunLike F (ℤ × ℤ) (ℤ × ℤ)]
    (α : F) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun z := z.1 • Convex.intPairToReal (α (1, 0)) + z.2 • Convex.intPairToReal (α (0, 1))
  map_add' z w := by
    ext <;> simp <;> ring
  map_smul' c z := by
    ext <;> simp <;> ring

private lemma liftIntPairLinear_intPairToReal {F : Type*} [FunLike F (ℤ × ℤ) (ℤ × ℤ)]
    [AddMonoidHomClass F (ℤ × ℤ) (ℤ × ℤ)] (α : F) (p : ℤ × ℤ) :
    liftIntPairLinear α (Convex.intPairToReal p) = Convex.intPairToReal (α p) := by
  have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by
    ext <;> simp
  conv_rhs => rw [hp]
  rw [map_add, map_zsmul, map_zsmul, map_add, map_zsmul, map_zsmul]
  simp [liftIntPairLinear, Convex.intPairToReal_def]

private lemma liftIntPairLinear_comp_apply (γ : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (z : ℝ × ℝ) :
    liftIntPairLinear γ (liftIntPairLinear γ.symm z) = z := by
  have hz : z = z.1 • Convex.intPairToReal (1, 0) + z.2 • Convex.intPairToReal (0, 1) := by
    ext <;> simp
  conv_lhs => rw [hz]
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    liftIntPairLinear_intPairToReal, liftIntPairLinear_intPairToReal,
    liftIntPairLinear_intPairToReal, liftIntPairLinear_intPairToReal]
  simp

/-- Orientation and unimodular symmetry invariance of relative density: precomposing $u$ with any
additive automorphism $\gamma \in \mathrm{Aut}(\mathbb{Z}^2) \cong GL_2(\mathbb{Z})$ leaves
`relativeDensity` unchanged. -/
theorem relativeDensity_comp_addEquiv (γ : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (u : ℤ × ℤ → ℕ) :
    relativeDensity (fun p ↦ u (γ p)) = relativeDensity u := by
  let L₁ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := liftIntPairLinear γ.symm
  let L₂ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := liftIntPairLinear γ
  have hL₂₁ : ∀ z, L₂ (L₁ z) = z := liftIntPairLinear_comp_apply γ
  have hsupp : Function.support (fun p ↦ u (γ p)) = γ.symm '' Function.support u := by
    ext p
    simp only [Function.mem_support, Set.mem_image]
    constructor
    · intro hp
      exact ⟨γ p, hp, γ.symm_apply_apply p⟩
    · rintro ⟨q, hq, rfl⟩
      simpa using hq
  have himg : Convex.intPairToReal '' Function.support (fun p ↦ u (γ p)) =
      L₁ '' (Convex.intPairToReal '' Function.support u) := by
    rw [hsupp]
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨Convex.intPairToReal q, ⟨q, hq, rfl⟩, liftIntPairLinear_intPairToReal γ.symm q⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨γ.symm q, ⟨q, hq, rfl⟩, (liftIntPairLinear_intPairToReal γ.symm q).symm⟩
  have hpoly : boundingPolygon (fun p ↦ u (γ p)) = L₁ '' boundingPolygon u := by
    rw [boundingPolygon_def, boundingPolygon_def, himg, L₁.image_convexHull]
  have henv : latticeEnvelope (fun p ↦ u (γ p)) = γ.symm '' latticeEnvelope u := by
    ext p
    rw [mem_latticeEnvelope_iff, hpoly]
    simp only [Set.mem_image, mem_latticeEnvelope_iff]
    constructor
    · rintro ⟨y, hy, hy_eq⟩
      have hLp : L₂ (Convex.intPairToReal p) = y := by
        rw [← hy_eq, hL₂₁]
      have hγp : Convex.intPairToReal (γ p) = y := by
        rw [← liftIntPairLinear_intPairToReal γ p, hLp]
      exact ⟨γ p, hγp ▸ hy, γ.symm_apply_apply p⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨Convex.intPairToReal q, hq, liftIntPairLinear_intPairToReal γ.symm q⟩
  rw [relativeDensity_eq_ncard_div, relativeDensity_eq_ncard_div, hsupp, henv,
    Set.ncard_image_of_injective _ γ.symm.injective,
    Set.ncard_image_of_injective _ γ.symm.injective]

/-! ### Trajectory Density and Finite-Window Statistics -/

/-- The relative-density trajectory $\rho_t$ of the modular Laplacian evolution $u_t$ generated
from initial seed $u_0$ under mask $M$ and modulus schedule $k$. -/
noncomputable def trajDensity (M : Finset (ℤ × ℤ)) (k : ℕ → ℕ) (u₀ : ℤ × ℤ → ℕ) (t : ℕ) : ℝ :=
  relativeDensity (evolve M k u₀ t)

theorem trajDensity_def (M : Finset (ℤ × ℤ)) (k : ℕ → ℕ) (u₀ : ℤ × ℤ → ℕ) :
    trajDensity M k u₀ = fun t ↦ relativeDensity (evolve M k u₀ t) :=
  rfl

@[simp, grind =]
theorem trajDensity_apply (M : Finset (ℤ × ℤ)) (k : ℕ → ℕ) (u₀ : ℤ × ℤ → ℕ) (t : ℕ) :
    trajDensity M k u₀ t = relativeDensity (evolve M k u₀ t) :=
  rfl

/-- Trajectory relative density is nonnegative at every iteration $t \ge 0$. -/
theorem trajDensity_nonneg (M : Finset (ℤ × ℤ)) (k : ℕ → ℕ) (u₀ : ℤ × ℤ → ℕ) (t : ℕ) :
    0 ≤ trajDensity M k u₀ t :=
  relativeDensity_nonneg (evolve M k u₀ t)

/-- Starting from any finite-support seed $u_0$, the trajectory relative density satisfies
$\rho_t \le 1$ for every iteration $t \ge 0$. -/
theorem trajDensity_le_one (M : Finset (ℤ × ℤ)) (k : ℕ → ℕ) {u₀ : ℤ × ℤ → ℕ}
    (hu₀ : (Function.support u₀).Finite) (t : ℕ) :
    trajDensity M k u₀ t ≤ 1 :=
  relativeDensity_le_one (finite_support_evolve M k hu₀ t)

/-- The finite inclusive evaluation window $W = \{t_a, t_a + 1, \ldots, t_b\} \subseteq \mathbb{N}$.
-/
def evalWindow (t_a t_b : ℕ) : Finset ℕ :=
  Finset.Icc t_a t_b

theorem evalWindow_def (t_a t_b : ℕ) : evalWindow t_a t_b = Finset.Icc t_a t_b :=
  rfl

@[simp, grind =]
theorem mem_evalWindow_iff {t_a t_b t : ℕ} :
    t ∈ evalWindow t_a t_b ↔ t_a ≤ t ∧ t ≤ t_b :=
  Finset.mem_Icc

@[simp, grind =]
theorem card_evalWindow (t_a t_b : ℕ) :
    (evalWindow t_a t_b).card = t_b + 1 - t_a :=
  Nat.card_Icc t_a t_b

/-- Whenever $t_a \le t_b$, the evaluation window `evalWindow t_a t_b` is nonempty. -/
theorem nonempty_evalWindow {t_a t_b : ℕ} (h : t_a ≤ t_b) :
    (evalWindow t_a t_b).Nonempty :=
  Finset.nonempty_Icc.mpr h

/-- Whenever $t_a < t_b$, the evaluation window `evalWindow t_a t_b` contains at least two steps.
-/
theorem two_le_card_evalWindow {t_a t_b : ℕ} (h : t_a < t_b) :
    2 ≤ (evalWindow t_a t_b).card := by
  rw [card_evalWindow]
  omega

/-- The finite-window mean density $\mu_W = \frac{1}{|W|} \sum_{t \in W} \rho_t$ over a finite
evaluation window $W \subseteq \mathbb{N}$. -/
noncomputable def windowMeanDensity (W : Finset ℕ) (ρ : ℕ → ℝ) : ℝ :=
  (∑ t ∈ W, ρ t) / (W.card : ℝ)

theorem windowMeanDensity_def (W : Finset ℕ) (ρ : ℕ → ℝ) :
    windowMeanDensity W ρ = (∑ t ∈ W, ρ t) / (W.card : ℝ) :=
  rfl

@[simp, grind =]
theorem windowMeanDensity_empty (ρ : ℕ → ℝ) : windowMeanDensity ∅ ρ = 0 := by
  simp [windowMeanDensity_def]

@[simp, grind =]
theorem windowMeanDensity_singleton (t : ℕ) (ρ : ℕ → ℝ) :
    windowMeanDensity {t} ρ = ρ t := by
  simp [windowMeanDensity_def]

/-- `windowMeanDensity W ρ` depends on $\rho$ only through its values on $W$. -/
theorem windowMeanDensity_congr {W : Finset ℕ} {ρ₁ ρ₂ : ℕ → ℝ}
    (h : ∀ t ∈ W, ρ₁ t = ρ₂ t) :
    windowMeanDensity W ρ₁ = windowMeanDensity W ρ₂ := by
  rw [windowMeanDensity_def, windowMeanDensity_def, Finset.sum_congr rfl h]

/-- If $\rho_t \ge 0$ on $W$, then the window mean density $\mu_W$ is nonnegative. -/
theorem windowMeanDensity_nonneg {W : Finset ℕ} {ρ : ℕ → ℝ} (h : ∀ t ∈ W, 0 ≤ ρ t) :
    0 ≤ windowMeanDensity W ρ := by
  rw [windowMeanDensity_def]
  exact div_nonneg (Finset.sum_nonneg h) (Nat.cast_nonneg W.card)

/-- Over any nonempty window $W$, if $\rho_t \le 1$ for all $t \in W$, then $\mu_W \le 1$. -/
theorem windowMeanDensity_le_one {W : Finset ℕ} {ρ : ℕ → ℝ}
    (hW : W.Nonempty) (h : ∀ t ∈ W, ρ t ≤ 1) :
    windowMeanDensity W ρ ≤ 1 := by
  have hpos : (0 : ℝ) < W.card := Nat.cast_pos.mpr hW.card_pos
  rw [windowMeanDensity_def, div_le_one hpos]
  calc
    ∑ t ∈ W, ρ t ≤ ∑ _t ∈ W, (1 : ℝ) := Finset.sum_le_sum h
    _ = (W.card : ℝ) := by simp

/-- The finite-window sample standard deviation
$SD_W = \sqrt{\frac{1}{|W| - 1} \sum_{t \in W} (\rho_t - \mu_W)^2}$ over an evaluation window
$W \subseteq \mathbb{N}$. -/
noncomputable def windowDensitySD (W : Finset ℕ) (ρ : ℕ → ℝ) : ℝ :=
  Real.sqrt ((∑ t ∈ W, (ρ t - windowMeanDensity W ρ) ^ 2) / ((W.card : ℝ) - 1))

theorem windowDensitySD_def (W : Finset ℕ) (ρ : ℕ → ℝ) :
    windowDensitySD W ρ =
      Real.sqrt ((∑ t ∈ W, (ρ t - windowMeanDensity W ρ) ^ 2) / ((W.card : ℝ) - 1)) :=
  rfl

@[simp, grind =]
theorem windowDensitySD_empty (ρ : ℕ → ℝ) : windowDensitySD ∅ ρ = 0 := by
  simp [windowDensitySD_def]

@[simp, grind =]
theorem windowDensitySD_singleton (t : ℕ) (ρ : ℕ → ℝ) : windowDensitySD {t} ρ = 0 := by
  simp [windowDensitySD_def]

/-- `windowDensitySD W ρ` depends on $\rho$ only through its values on $W$. -/
theorem windowDensitySD_congr {W : Finset ℕ} {ρ₁ ρ₂ : ℕ → ℝ}
    (h : ∀ t ∈ W, ρ₁ t = ρ₂ t) :
    windowDensitySD W ρ₁ = windowDensitySD W ρ₂ := by
  rw [windowDensitySD_def, windowDensitySD_def, windowMeanDensity_congr h]
  congr 2
  exact Finset.sum_congr rfl fun t ht ↦ by rw [h t ht]

/-- Window sample standard deviation $SD_W$ is nonnegative. -/
theorem windowDensitySD_nonneg (W : Finset ℕ) (ρ : ℕ → ℝ) :
    0 ≤ windowDensitySD W ρ := by
  rw [windowDensitySD_def]
  exact Real.sqrt_nonneg _

/-- On any evaluation window with $|W| \ge 2$, the sample standard deviation $SD_W$ vanishes if and
only if $\rho_t$ is constant on $W$ (equal to $\mu_W$ for every $t \in W$). -/
theorem windowDensitySD_eq_zero_iff {W : Finset ℕ} {ρ : ℕ → ℝ} (hW : 2 ≤ W.card) :
    windowDensitySD W ρ = 0 ↔ ∀ t ∈ W, ρ t = windowMeanDensity W ρ := by
  have hcard : (2 : ℝ) ≤ W.card := by exact_mod_cast hW
  have hdenom : 0 < (W.card : ℝ) - 1 := by linarith
  have hsum_nonneg : 0 ≤ ∑ t ∈ W, (ρ t - windowMeanDensity W ρ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [windowDensitySD_def, Real.sqrt_eq_zero (div_nonneg hsum_nonneg hdenom.le),
    div_eq_zero_iff, or_iff_left hdenom.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact forall₂_congr fun t _ ↦ by rw [sq_eq_zero_iff, sub_eq_zero]

/-- The finite-window coefficient of variation $CV_W = SD_W / \mu_W$ of a density trajectory over
an evaluation window $W \subseteq \mathbb{N}$. -/
noncomputable def windowDensityCV (W : Finset ℕ) (ρ : ℕ → ℝ) : ℝ :=
  windowDensitySD W ρ / windowMeanDensity W ρ

theorem windowDensityCV_def (W : Finset ℕ) (ρ : ℕ → ℝ) :
    windowDensityCV W ρ = windowDensitySD W ρ / windowMeanDensity W ρ :=
  rfl

@[simp, grind =]
theorem windowDensityCV_empty (ρ : ℕ → ℝ) : windowDensityCV ∅ ρ = 0 := by
  simp [windowDensityCV_def]

@[simp, grind =]
theorem windowDensityCV_singleton (t : ℕ) (ρ : ℕ → ℝ) : windowDensityCV {t} ρ = 0 := by
  simp [windowDensityCV_def]

/-- `windowDensityCV W ρ` depends on $\rho$ only through its values on $W$. -/
theorem windowDensityCV_congr {W : Finset ℕ} {ρ₁ ρ₂ : ℕ → ℝ}
    (h : ∀ t ∈ W, ρ₁ t = ρ₂ t) :
    windowDensityCV W ρ₁ = windowDensityCV W ρ₂ := by
  rw [windowDensityCV_def, windowDensityCV_def, windowDensitySD_congr h, windowMeanDensity_congr h]

/-- Whenever the window mean density $\mu_W$ is positive, the coefficient of variation $CV_W$ is
nonnegative. -/
theorem windowDensityCV_nonneg {W : Finset ℕ} {ρ : ℕ → ℝ} (hμ : 0 < windowMeanDensity W ρ) :
    0 ≤ windowDensityCV W ρ := by
  rw [windowDensityCV_def]
  exact div_nonneg (windowDensitySD_nonneg W ρ) hμ.le

/-- When $|W| \ge 2$ and $\mu_W > 0$, the coefficient of variation $CV_W$ vanishes if and only if
$\rho_t$ equals $\mu_W$ throughout $W$. -/
theorem windowDensityCV_eq_zero_iff {W : Finset ℕ} {ρ : ℕ → ℝ}
    (hW : 2 ≤ W.card) (hμ : 0 < windowMeanDensity W ρ) :
    windowDensityCV W ρ = 0 ↔ ∀ t ∈ W, ρ t = windowMeanDensity W ρ := by
  rw [windowDensityCV_def, div_eq_zero_iff, or_iff_left hμ.ne', windowDensitySD_eq_zero_iff hW]

/-! ### Residue-Class Frequencies and Color Entropy -/

/-- The empirical frequency $\pi_t^{(c)} = |\{p \in \Lambda_t : u(p) = c\}| / |\Lambda_t|$ of
residue value $c \in \mathbb{N}$ within the lattice envelope $\Lambda_t$ of $u$. -/
noncomputable def residueFreq (u : ℤ × ℤ → ℕ) (c : ℕ) : ℝ :=
  (({p ∈ latticeEnvelope u | u p = c}).ncard : ℝ) / (Convex.latticeCard (boundingPolygon u) : ℝ)

theorem residueFreq_def (u : ℤ × ℤ → ℕ) (c : ℕ) :
    residueFreq u c =
      (({p ∈ latticeEnvelope u | u p = c}).ncard : ℝ) /
        (Convex.latticeCard (boundingPolygon u) : ℝ) :=
  rfl

/-- Expression of `residueFreq u c` using the `ncard` of `latticeEnvelope u`. -/
theorem residueFreq_eq_ncard_div (u : ℤ × ℤ → ℕ) (c : ℕ) :
    residueFreq u c =
      (({p ∈ latticeEnvelope u | u p = c}).ncard : ℝ) / ((latticeEnvelope u).ncard : ℝ) := by
  rw [residueFreq_def, Convex.latticeCard_def, latticeEnvelope_def]

/-- If the support of $u$ is empty, every residue frequency vanishes. -/
theorem residueFreq_of_support_eq_empty {u : ℤ × ℤ → ℕ} (h : Function.support u = ∅) (c : ℕ) :
    residueFreq u c = 0 := by
  rw [residueFreq_eq_ncard_div, latticeEnvelope_of_support_eq_empty h]
  simp

@[simp, grind =]
theorem residueFreq_zero (c : ℕ) : residueFreq 0 c = 0 :=
  residueFreq_of_support_eq_empty Function.support_zero c

/-- Every residue frequency $\pi_t^{(c)}$ is nonnegative. -/
theorem residueFreq_nonneg (u : ℤ × ℤ → ℕ) (c : ℕ) : 0 ≤ residueFreq u c := by
  rw [residueFreq_def]
  positivity

/-- For any finite-support configuration $u$, every residue frequency satisfies
$\pi_t^{(c)} \le 1$. -/
theorem residueFreq_le_one {u : ℤ × ℤ → ℕ} (hfin : (Function.support u).Finite) (c : ℕ) :
    residueFreq u c ≤ 1 := by
  by_cases hne : (Function.support u).Nonempty
  · have hpos : (0 : ℝ) < (latticeEnvelope u).ncard := by
      have hcard := pos_latticeCard_of_nonempty_support hfin hne
      rw [Convex.latticeCard_def, ← latticeEnvelope_def] at hcard
      exact_mod_cast hcard
    rw [residueFreq_eq_ncard_div, div_le_one hpos]
    have hle : ({p ∈ latticeEnvelope u | u p = c}).ncard ≤ (latticeEnvelope u).ncard :=
      Set.ncard_le_ncard (fun _ hp ↦ hp.1) (finite_latticeEnvelope_of_finite_support hfin)
    exact_mod_cast hle
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [residueFreq_of_support_eq_empty hne]
    norm_num

/-- For any finite, nonempty configuration $u$, the zero-residue frequency inside $\Lambda_t$ and
the relative density sum to $1$: $\pi_t^{(0)} + \rho_t = 1$. -/
theorem residueFreq_zero_add_relativeDensity {u : ℤ × ℤ → ℕ}
    (hfin : (Function.support u).Finite) (hne : (Function.support u).Nonempty) :
    residueFreq u 0 + relativeDensity u = 1 := by
  have henv_fin : (latticeEnvelope u).Finite := finite_latticeEnvelope_of_finite_support hfin
  have hS0_fin : ({p ∈ latticeEnvelope u | u p = 0}).Finite :=
    henv_fin.subset fun _ hp ↦ hp.1
  have hdisj : Disjoint {p ∈ latticeEnvelope u | u p = 0} (Function.support u) := by
    rw [Set.disjoint_left]
    intro p hp0 hps
    exact hps hp0.2
  have hunion : {p ∈ latticeEnvelope u | u p = 0} ∪ Function.support u = latticeEnvelope u := by
    ext p
    simp only [Set.mem_union, Set.mem_sep_iff, Function.mem_support]
    constructor
    · rintro (⟨hp, _⟩ | hps)
      · exact hp
      · exact support_subset_latticeEnvelope u hps
    · intro hp
      by_cases h0 : u p = 0
      · exact Or.inl ⟨hp, h0⟩
      · exact Or.inr h0
  have hncard : ({p ∈ latticeEnvelope u | u p = 0}).ncard + (Function.support u).ncard =
      (latticeEnvelope u).ncard := by
    rw [← Set.ncard_union_eq hdisj hS0_fin hfin, hunion]
  have hpos : (0 : ℝ) < (latticeEnvelope u).ncard := by
    have hcard := pos_latticeCard_of_nonempty_support hfin hne
    rw [Convex.latticeCard_def, ← latticeEnvelope_def] at hcard
    exact_mod_cast hcard
  rw [residueFreq_eq_ncard_div, relativeDensity_eq_ncard_div, ← add_div, ← Nat.cast_add, hncard]
  exact div_self hpos.ne'

/-- For any binary configuration $u$, the unit-residue frequency $\pi_t^{(1)}$ equals the relative
density $\rho_t$. -/
theorem residueFreq_one_of_isBinaryConfig {u : ℤ × ℤ → ℕ} (hbin : IsBinaryConfig u) :
    residueFreq u 1 = relativeDensity u := by
  have hset : {p ∈ latticeEnvelope u | u p = 1} = Function.support u := by
    ext p
    simp only [Set.mem_sep_iff, Function.mem_support]
    constructor
    · rintro ⟨_, hp1⟩
      omega
    · intro hps
      refine ⟨support_subset_latticeEnvelope u hps, ?_⟩
      rcases isBinaryConfig_iff_mem.mp hbin p with hp0 | hp1
      · exact absurd hp0 hps
      · exact hp1
  rw [residueFreq_def, relativeDensity_def, hset]

/-- When $u$ has finite, nonempty support and takes values strictly below $k$ on its lattice
envelope $\Lambda_t$, the residue frequencies $(\pi_t^{(0)}, \ldots, \pi_t^{(k - 1)})$ form a
probability distribution on $\mathrm{Fin}\;k$. -/
theorem isProbDist_residueFreq {k : ℕ} {u : ℤ × ℤ → ℕ}
    (hfin : (Function.support u).Finite) (hne : (Function.support u).Nonempty)
    (hbd : ∀ p ∈ latticeEnvelope u, u p < k) :
    ProbabilityTheory.IsProbDist (fun c : Fin k ↦ residueFreq u c.val) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun c ↦ residueFreq_nonneg u c.val, ?_⟩
  let L : Finset (ℤ × ℤ) := (finite_latticeEnvelope_of_finite_support hfin).toFinset
  have hL_card : L.card = (latticeEnvelope u).ncard := by
    rw [← Set.ncard_coe_finset]
    simp [L]
  have hmaps : ∀ p ∈ L, u p ∈ Finset.range k := by
    intro p hp
    rw [Finset.mem_range]
    exact hbd p ((Set.Finite.mem_toFinset _).mp hp)
  have hfiber : ∑ c ∈ Finset.range k, ({p ∈ L | u p = c}).card = L.card :=
    (Finset.card_eq_sum_card_fiberwise hmaps).symm
  have hterm : ∀ c : ℕ, ({p ∈ L | u p = c}).card = ({p ∈ latticeEnvelope u | u p = c}).ncard := by
    intro c
    have hcoe : (({p ∈ L | u p = c} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) =
        {p ∈ latticeEnvelope u | u p = c} := by
      ext p
      simp [L]
    rw [← Set.ncard_coe_finset, hcoe]
  have hpos : (0 : ℝ) < (latticeEnvelope u).ncard := by
    have hcard := pos_latticeCard_of_nonempty_support hfin hne
    rw [Convex.latticeCard_def, ← latticeEnvelope_def] at hcard
    exact_mod_cast hcard
  rw [Fin.sum_univ_eq_sum_range (fun c ↦ residueFreq u c)]
  simp_rw [residueFreq_eq_ncard_div, ← Finset.sum_div, ← hterm]
  have hsum_cast : (∑ c ∈ Finset.range k, (({p ∈ L | u p = c}).card : ℝ)) =
      ((latticeEnvelope u).ncard : ℝ) := by
    exact_mod_cast hfiber.trans hL_card
  rw [hsum_cast]
  exact div_self hpos.ne'

/-- Diagnostic single-residue contribution $h_t^{(c)} = -\pi_t^{(c)} \log \pi_t^{(c)}$ (with
$0 \log 0 = 0$) to color entropy. -/
noncomputable def residueEntropyTerm (u : ℤ × ℤ → ℕ) (c : ℕ) : ℝ :=
  Real.negMulLog (residueFreq u c)

theorem residueEntropyTerm_def (u : ℤ × ℤ → ℕ) (c : ℕ) :
    residueEntropyTerm u c = Real.negMulLog (residueFreq u c) :=
  rfl

/-- Explicit $-\pi_t^{(c)} \log \pi_t^{(c)}$ representation of `residueEntropyTerm`. -/
theorem residueEntropyTerm_eq_neg_mul_log (u : ℤ × ℤ → ℕ) (c : ℕ) :
    residueEntropyTerm u c = -residueFreq u c * Real.log (residueFreq u c) := by
  rw [residueEntropyTerm_def, Real.negMulLog]

/-- If the support of $u$ is empty, every single-residue entropy contribution vanishes. -/
theorem residueEntropyTerm_of_support_eq_empty {u : ℤ × ℤ → ℕ}
    (h : Function.support u = ∅) (c : ℕ) :
    residueEntropyTerm u c = 0 := by
  rw [residueEntropyTerm_def, residueFreq_of_support_eq_empty h, Real.negMulLog_zero]

@[simp, grind =]
theorem residueEntropyTerm_zero (c : ℕ) : residueEntropyTerm 0 c = 0 :=
  residueEntropyTerm_of_support_eq_empty Function.support_zero c

/-- For any finite-support configuration $u$, every residue entropy contribution $h_t^{(c)}$ is
nonnegative. -/
theorem residueEntropyTerm_nonneg {u : ℤ × ℤ → ℕ} (hfin : (Function.support u).Finite) (c : ℕ) :
    0 ≤ residueEntropyTerm u c := by
  rw [residueEntropyTerm_def]
  exact Real.negMulLog_nonneg (residueFreq_nonneg u c) (residueFreq_le_one hfin c)

@[simp, grind =]
theorem residueEntropyTerm_pointSeed (c : ℕ) : residueEntropyTerm pointSeed c = 0 := by
  rw [residueEntropyTerm_def, residueFreq_eq_ncard_div, latticeEnvelope_pointSeed,
    Set.ncard_singleton, Nat.cast_one, div_one]
  by_cases hc : c = 1
  · subst hc
    have hset : {p ∈ ({(0, 0)} : Set (ℤ × ℤ)) | pointSeed p = 1} = {(0, 0)} := by
      ext p
      simp
    rw [hset, Set.ncard_singleton, Nat.cast_one, Real.negMulLog_one]
  · have hset : {p ∈ ({(0, 0)} : Set (ℤ × ℤ)) | pointSeed p = c} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro p ⟨hp0, hpc⟩
      rw [Set.mem_singleton_iff] at hp0
      subst hp0
      simp at hpc
      exact hc hpc.symm
    rw [hset, Set.ncard_empty, Nat.cast_zero, Real.negMulLog_zero]

/-- Color entropy $H_t = \sum_{c = 0}^{k - 1} h_t^{(c)} = -\sum_{c = 0}^{k - 1} \pi_t^{(c)}
\log \pi_t^{(c)}$ of a lattice configuration $u$ for modulus $k$. -/
noncomputable def colorEntropy (k : ℕ) (u : ℤ × ℤ → ℕ) : ℝ :=
  ∑ c ∈ Finset.range k, residueEntropyTerm u c

theorem colorEntropy_def (k : ℕ) (u : ℤ × ℤ → ℕ) :
    colorEntropy k u = ∑ c ∈ Finset.range k, residueEntropyTerm u c :=
  rfl

@[simp, grind =]
theorem colorEntropy_zero_left (u : ℤ × ℤ → ℕ) : colorEntropy 0 u = 0 := by
  simp [colorEntropy_def]

/-- If the support of $u$ is empty, its color entropy vanishes for every modulus $k$. -/
theorem colorEntropy_of_support_eq_empty (k : ℕ) {u : ℤ × ℤ → ℕ} (h : Function.support u = ∅) :
    colorEntropy k u = 0 := by
  rw [colorEntropy_def]
  exact Finset.sum_eq_zero fun c _ ↦ residueEntropyTerm_of_support_eq_empty h c

@[simp, grind =]
theorem colorEntropy_zero_right (k : ℕ) : colorEntropy k 0 = 0 :=
  colorEntropy_of_support_eq_empty k Function.support_zero

@[simp, grind =]
theorem colorEntropy_pointSeed (k : ℕ) : colorEntropy k pointSeed = 0 := by
  simp [colorEntropy_def]

/-- Explicit $-\sum_{c = 0}^{k - 1} \pi_t^{(c)} \log \pi_t^{(c)}$ representation of
`colorEntropy k u`. -/
theorem colorEntropy_eq_neg_sum_mul_log (k : ℕ) (u : ℤ × ℤ → ℕ) :
    colorEntropy k u = -∑ c ∈ Finset.range k, residueFreq u c * Real.log (residueFreq u c) := by
  rw [colorEntropy_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [residueEntropyTerm_eq_neg_mul_log]
  ring

/-- Bridge identifying `colorEntropy k u` with `InformationTheory.finiteShannonEntropy` of the
residue-frequency vector on $\mathrm{Fin}\;k$. -/
theorem colorEntropy_eq_finiteShannonEntropy (k : ℕ) (u : ℤ × ℤ → ℕ) :
    colorEntropy k u =
      InformationTheory.finiteShannonEntropy (fun c : Fin k ↦ residueFreq u c.val) := by
  rw [colorEntropy_def, InformationTheory.finiteShannonEntropy_eq_sum_negMulLog,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun c _ ↦ residueEntropyTerm_def u c.val

/-- Color entropy is nonnegative for every modulus $k$ and finite-support configuration $u$. -/
theorem colorEntropy_nonneg {k : ℕ} {u : ℤ × ℤ → ℕ} (hfin : (Function.support u).Finite) :
    0 ≤ colorEntropy k u := by
  rw [colorEntropy_def]
  exact Finset.sum_nonneg fun c _ ↦ residueEntropyTerm_nonneg hfin c

/-- Sharp upper bound $H_t \le \log k$ on color entropy for any modulus $k \ge 1$ and
finite-support configuration $u$ whose values on $\Lambda_t$ lie strictly below $k$. -/
theorem colorEntropy_le_log {k : ℕ} {u : ℤ × ℤ → ℕ} (hk : 1 ≤ k)
    (hfin : (Function.support u).Finite) (hbd : ∀ p ∈ latticeEnvelope u, u p < k) :
    colorEntropy k u ≤ Real.log k := by
  by_cases hne : (Function.support u).Nonempty
  · have hprob := isProbDist_residueFreq hfin hne hbd
    rw [colorEntropy_eq_finiteShannonEntropy]
    simpa [Fintype.card_fin] using InformationTheory.finiteShannonEntropy_le_log_card hprob
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [colorEntropy_of_support_eq_empty k hne]
    exact Real.log_nonneg (by exact_mod_cast hk)

/-- At any positive iteration $t \ge 1$ with positive modulus $k_t \ge 1$ starting from a
finite-support seed $u_0$, the evolved configuration's color entropy satisfies
$H_t \le \log k_t$. -/
theorem colorEntropy_evolve_le_log (M : Finset (ℤ × ℤ)) {k : ℕ → ℕ} {u₀ : ℤ × ℤ → ℕ} {t : ℕ}
    (ht : 1 ≤ t) (hk : 1 ≤ k t) (hu₀ : (Function.support u₀).Finite) :
    colorEntropy (k t) (evolve M k u₀ t) ≤ Real.log (k t) :=
  colorEntropy_le_log hk (finite_support_evolve M k hu₀ t) fun p _ ↦ evolve_lt ht hk p

/-- For any finite, nonempty binary configuration $u$, the modulus-$2$ color entropy reduces to the
binary Shannon entropy of its relative density:
$H_t = -(1 - \rho_t) \log(1 - \rho_t) - \rho_t \log \rho_t$. -/
theorem colorEntropy_two_eq_binary_density {u : ℤ × ℤ → ℕ}
    (hfin : (Function.support u).Finite) (hne : (Function.support u).Nonempty)
    (hbin : IsBinaryConfig u) :
    colorEntropy 2 u =
      Real.negMulLog (1 - relativeDensity u) + Real.negMulLog (relativeDensity u) := by
  have h0 : residueFreq u 0 = 1 - relativeDensity u :=
    eq_sub_of_add_eq (residueFreq_zero_add_relativeDensity hfin hne)
  have h1 : residueFreq u 1 = relativeDensity u :=
    residueFreq_one_of_isBinaryConfig hbin
  rw [colorEntropy_def, Finset.sum_range_succ, Finset.sum_range_one, residueEntropyTerm_def,
    residueEntropyTerm_def, h0, h1]

/-- Concrete sharpness witness: the two-point indicator configuration supported at $(0, 0)$ and
$(3, 0)$ has lattice envelope $\{(0, 0), (1, 0), (2, 0), (3, 0)\}$, relative density $1 / 2$, and
attains the maximum modulus-$2$ color entropy $\log 2$. -/
theorem colorEntropy_indicatorSeed_pair_eq_log_two :
    colorEntropy 2 (indicatorSeed {(0, 0), (3, 0)}) = Real.log 2 := by
  let S : Finset (ℤ × ℤ) := {(0, 0), (3, 0)}
  let E : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (2, 0), (3, 0)}
  have hfin : (Function.support (indicatorSeed S)).Finite := finite_support_indicatorSeed S
  have hne : (Function.support (indicatorSeed S)).Nonempty := by
    rw [support_indicatorSeed]
    exact ⟨(0, 0), by decide⟩
  have hbin : IsBinaryConfig (indicatorSeed S) := isBinaryConfig_indicatorSeed S
  have henv : latticeEnvelope (indicatorSeed S) = (E : Set (ℤ × ℤ)) := by
    apply Set.Subset.antisymm
    · have hsub_real : boundingPolygon (indicatorSeed S) ⊆
          Set.Icc (0 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 0 := by
        rw [boundingPolygon_def, support_indicatorSeed]
        refine convexHull_min ?_ ((convex_Icc (0 : ℝ) 3).prod (convex_Icc (0 : ℝ) 0))
        rintro _ ⟨p, hp, rfl⟩
        have hp' : p = (0, 0) ∨ p = (3, 0) := by simpa [S] using hp
        rcases hp' with rfl | rfl <;> simp
      rintro ⟨x, y⟩ hp
      have hreal := hsub_real (mem_latticeEnvelope_iff.mp hp)
      rw [Convex.intPairToReal_apply] at hreal
      simp only [Set.mem_prod, Set.mem_Icc] at hreal
      rcases hreal with ⟨⟨hx0, hx3⟩, ⟨hy0, hy0'⟩⟩
      have hx0' : (0 : ℤ) ≤ x := by exact_mod_cast hx0
      have hx3' : x ≤ 3 := by exact_mod_cast hx3
      have hy0a : (0 : ℤ) ≤ y := by exact_mod_cast hy0
      have hy0b : y ≤ 0 := by exact_mod_cast hy0'
      have hp_cases : (x, y) = (0, 0) ∨ (x, y) = (1, 0) ∨ (x, y) = (2, 0) ∨ (x, y) = (3, 0) := by
        simp only [Prod.mk.injEq]
        omega
      simpa [E] using hp_cases
    · intro p hp
      rw [mem_latticeEnvelope_iff, boundingPolygon_def, support_indicatorSeed]
      have h0 : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ (Convex.intPairToReal '' (S : Set (ℤ × ℤ))) :=
        subset_convexHull ℝ _ ⟨(0, 0), by simp [S], by simp⟩
      have h3 : ((3 : ℝ), (0 : ℝ)) ∈ convexHull ℝ (Convex.intPairToReal '' (S : Set (ℤ × ℤ))) :=
        subset_convexHull ℝ _ ⟨(3, 0), by simp [S], by simp⟩
      have hconv := convex_convexHull ℝ (Convex.intPairToReal '' (S : Set (ℤ × ℤ)))
      have hp' : p = (0, 0) ∨ p = (1, 0) ∨ p = (2, 0) ∨ p = (3, 0) := by simpa [E] using hp
      rcases hp' with rfl | rfl | rfl | rfl
      · simpa using h0
      · have hcomb := hconv h0 h3 (a := (2 / 3 : ℝ)) (b := (1 / 3 : ℝ))
          (by positivity) (by positivity) (by norm_num)
        convert hcomb using 1
        ext <;> norm_num
      · have hcomb := hconv h0 h3 (a := (1 / 3 : ℝ)) (b := (2 / 3 : ℝ))
          (by positivity) (by positivity) (by norm_num)
        convert hcomb using 1
        ext <;> norm_num
      · simpa using h3
  have hS_card : S.card = 2 := by decide
  have hE_card : E.card = 4 := by decide
  have hρ : relativeDensity (indicatorSeed S) = 1 / 2 := by
    rw [relativeDensity_eq_ncard_div, support_indicatorSeed, henv, Set.ncard_coe_finset,
      Set.ncard_coe_finset, hS_card, hE_card]
    norm_num
  rw [colorEntropy_two_eq_binary_density hfin hne hbin, hρ]
  have hhalf : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
  have hhalf' : (1 : ℝ) / 2 = (2 : ℝ)⁻¹ := one_div 2
  rw [hhalf, hhalf', Real.negMulLog, Real.log_inv]
  ring

end ModularLaplacian
