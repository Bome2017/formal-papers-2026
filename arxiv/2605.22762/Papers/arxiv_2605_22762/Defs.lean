module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supreeti Kamilya, Jarkko Kari, Katariina
   Paturi, "Minimality, transitivity and sensitivity of non-uniform cellular automata",
   arXiv:2605.22762, https://arxiv.org/abs/2605.22762. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.SubsystemSpace
public import PaperLib.Dynamics.Topological.SunDichotomy
public import Mathlib.Topology.MetricSpace.PiNat

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Preliminaries for Non-Uniform Cellular Automata

This module formalizes Section 2 of `arXiv:2605.22762` (*Minimality, transitivity and sensitivity
of non-uniform cellular automata* by Supreeti Kamilya, Jarkko Kari, and Katariina Paturi),
providing the foundational types, topological/metric bridges, and dynamical-system equivalences for
subset non-uniform cellular automata (subset NUCAs):

1. **Cells, configurations, shifts, and cylinders**:
   `Cell`, `restrictPattern`, `fullDomainConfigEquiv`, `shiftDomain`, `shiftPattern`, `shiftConfig`,
   `shiftConfigHomeomorph`, `cylinder`, and `fullCylinder`, together with openness, closedness,
   compactness (`CompactSpace (↥X → α)`), and the topological basis theorem
   (`isTopologicalBasis_cylinder`).
2. **Local rules, subset NUCAs, and recurrent rule distributions**:
   `LocalRule`, `SubsetNUCA`, `SubsetNUCA.cellNeighborhood`, `SubsetNUCA.globalMap`,
   `SubsetNUCA.continuous_globalMap`, `SubsetNUCA.exists_uniform_radius`, `SubsetNUCA.IsUniformCA`,
   `SubsetNUCA.fullMap`, `IsRecurrentRuleDist`, and `SubsetNUCA.IsRecurrent`.
3. **Product metric and cylinder bridges for sensitivity and equicontinuity**:
   `discreteMetricSpace`, `configMetricSpace`, `fullConfigMetricSpace` (whose induced topologies are
   definitionally `Pi.topologicalSpace`), uniform ball/cylinder inclusion lemmas,
   `IsCylinderSensitive`, `IsCylinderEquicontinuous`, and the exact equivalences
   `isSensitive_iff_isCylinderSensitive` and `equicontinuous_iff_isCylinderEquicontinuous`.
4. **Transitivity variants, minimality, cylinder reductions, and conjugacy transfer**:
   `IsSyndeticallyTransitive`, `IsStronglyTransitive`, the bounded-gap characterization of
   syndetic transitivity, the finite-complement characterization of topological mixing, the
   implication hierarchy onto topological transitivity, cylinder characterizations of all dynamical
   properties for subset NUCAs, and homeomorphism-conjugacy transfer theorems.

## Main declarations

- `Papers.arxiv_2605_22762.Cell`, `Papers.arxiv_2605_22762.restrictPattern`,
  `Papers.arxiv_2605_22762.shiftDomain`, `Papers.arxiv_2605_22762.shiftPattern`,
  `Papers.arxiv_2605_22762.shiftConfig`, `Papers.arxiv_2605_22762.cylinder`,
  `Papers.arxiv_2605_22762.fullCylinder`.
- `Papers.arxiv_2605_22762.LocalRule`, `Papers.arxiv_2605_22762.SubsetNUCA`,
  `Papers.arxiv_2605_22762.SubsetNUCA.globalMap`,
  `Papers.arxiv_2605_22762.SubsetNUCA.fullMap`,
  `Papers.arxiv_2605_22762.IsRecurrentRuleDist`,
  `Papers.arxiv_2605_22762.SubsetNUCA.IsRecurrent`.
- `Papers.arxiv_2605_22762.configMetricSpace`, `Papers.arxiv_2605_22762.IsCylinderSensitive`,
  `Papers.arxiv_2605_22762.IsCylinderEquicontinuous`,
  `Papers.arxiv_2605_22762.isSensitive_iff_isCylinderSensitive`,
  `Papers.arxiv_2605_22762.equicontinuous_iff_isCylinderEquicontinuous`.
- `Papers.arxiv_2605_22762.IsSyndeticallyTransitive`,
  `Papers.arxiv_2605_22762.IsStronglyTransitive`, cylinder characterizations, and conjugacy
  invariance theorems.

## Source correspondence

Corresponds to Section 2 (`Preliminaries`, Definitions 1–9 and surrounding topological remarks) of
Supreeti Kamilya, Jarkko Kari, and Katariina Paturi, *Minimality, transitivity and sensitivity of
non-uniform cellular automata*, `arXiv:2605.22762`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_22762

open Filter Function Set TopologicalSpace
open scoped Topology

/-! ### 1. Cells, configurations, shifts, and cylinders -/

section CellsAndCylinders

/-- A cell in the $d$-dimensional integer lattice $\mathbb{Z}^d$. -/
abbrev Cell (d : ℕ) := Fin d → ℤ

/-- Restriction of a configuration $c \in \Sigma^X$ to a subdomain $D \subseteq X$. -/
def restrictPattern {d : ℕ} {α : Type*} {X : Set (Cell d)} (c : ↥X → α)
    (D : Set (Cell d)) (hDX : D ⊆ X) : ↥D → α :=
  fun y ↦ c ⟨y.1, hDX y.2⟩

/-- Definitional unfolding of `restrictPattern`. -/
lemma restrictPattern_def {d : ℕ} {α : Type*} {X : Set (Cell d)} (c : ↥X → α)
    (D : Set (Cell d)) (hDX : D ⊆ X) :
    restrictPattern c D hDX = fun y ↦ c ⟨y.1, hDX y.2⟩ := rfl

/-- Pointwise evaluation of `restrictPattern`. -/
@[simp, grind =]
lemma restrictPattern_apply {d : ℕ} {α : Type*} {X : Set (Cell d)} (c : ↥X → α)
    (D : Set (Cell d)) (hDX : D ⊆ X) (y : ↥D) :
    restrictPattern c D hDX y = c ⟨y.1, hDX y.2⟩ := rfl

/-- Canonical homeomorphism identifying configurations on `Set.univ : Set (Cell d)` with full
configurations `Cell d → α`. -/
def fullDomainConfigEquiv (α : Type*) (d : ℕ) [TopologicalSpace α] :
    (↥(Set.univ : Set (Cell d)) → α) ≃ₜ (Cell d → α) :=
  Homeomorph.piCongrLeft (Y := fun _ : Cell d ↦ α) (Equiv.Set.univ (Cell d))

/-- Pointwise evaluation of `fullDomainConfigEquiv`. -/
@[simp, grind =]
lemma fullDomainConfigEquiv_apply {α : Type*} {d : ℕ} [TopologicalSpace α]
    (c : ↥(Set.univ : Set (Cell d)) → α) (x : Cell d) :
    fullDomainConfigEquiv α d c x = c ⟨x, trivial⟩ := rfl

/-- Pointwise evaluation of `(fullDomainConfigEquiv α d).symm`. -/
@[simp, grind =]
lemma fullDomainConfigEquiv_symm_apply {α : Type*} {d : ℕ} [TopologicalSpace α]
    (c : Cell d → α) (x : ↥(Set.univ : Set (Cell d))) :
    (fullDomainConfigEquiv α d).symm c x = c x.1 := rfl

/-- The shifted domain $D - \vec{x} = \{\vec{y} \in \mathbb{Z}^d \mid \vec{y} + \vec{x} \in D\}$.
-/
def shiftDomain {d : ℕ} (x : Cell d) (D : Set (Cell d)) : Set (Cell d) :=
  {y : Cell d | y + x ∈ D}

/-- Definitional unfolding of `shiftDomain`. -/
lemma shiftDomain_def {d : ℕ} (x : Cell d) (D : Set (Cell d)) :
    shiftDomain x D = {y : Cell d | y + x ∈ D} := rfl

/-- Membership characterization for `shiftDomain`. -/
@[simp, grind =]
lemma mem_shiftDomain_iff {d : ℕ} {x y : Cell d} {D : Set (Cell d)} :
    y ∈ shiftDomain x D ↔ y + x ∈ D := Iff.rfl

/-- Shifting `Set.univ` leaves `Set.univ` invariant. -/
@[simp]
lemma shiftDomain_univ {d : ℕ} (x : Cell d) :
    shiftDomain x (Set.univ : Set (Cell d)) = Set.univ := rfl

/-- Shifting by `0` leaves any domain unchanged. -/
@[simp]
lemma shiftDomain_zero {d : ℕ} (D : Set (Cell d)) : shiftDomain 0 D = D := by
  ext y; simp

/-- Composition law for shifted domains. -/
lemma shiftDomain_add {d : ℕ} (x z : Cell d) (D : Set (Cell d)) :
    shiftDomain (x + z) D = shiftDomain x (shiftDomain z D) := by
  ext y; simp [add_assoc]

/-- The $\vec{x}$-shift $\sigma_{\vec{x}}(p) \in \Sigma^{D - \vec{x}}$ of a pattern
$p \in \Sigma^D$, defined by $\sigma_{\vec{x}}(p)(\vec{y}) = p(\vec{y} + \vec{x})$. -/
def shiftPattern {d : ℕ} {α : Type*} {D : Set (Cell d)} (x : Cell d) (p : ↥D → α) :
    ↥(shiftDomain x D) → α :=
  fun y ↦ p ⟨y.1 + x, y.2⟩

/-- Definitional unfolding of `shiftPattern`. -/
lemma shiftPattern_def {d : ℕ} {α : Type*} {D : Set (Cell d)} (x : Cell d) (p : ↥D → α) :
    shiftPattern x p = fun y ↦ p ⟨y.1 + x, y.2⟩ := rfl

/-- Pointwise evaluation of `shiftPattern`. -/
@[simp, grind =]
lemma shiftPattern_apply {d : ℕ} {α : Type*} {D : Set (Cell d)} (x : Cell d) (p : ↥D → α)
    (y : ↥(shiftDomain x D)) : shiftPattern x p y = p ⟨y.1 + x, y.2⟩ := rfl

/-- The $\vec{x}$-shift $\sigma_{\vec{x}}(c) \in \Sigma^{\mathbb{Z}^d}$ of a full configuration
$c \in \Sigma^{\mathbb{Z}^d}$, given by $\sigma_{\vec{x}}(c)(\vec{y}) = c(\vec{y} + \vec{x})$. -/
def shiftConfig {d : ℕ} {α : Type*} (x : Cell d) (c : Cell d → α) : Cell d → α :=
  fun y ↦ c (y + x)

/-- Definitional unfolding of `shiftConfig`. -/
lemma shiftConfig_def {d : ℕ} {α : Type*} (x : Cell d) (c : Cell d → α) :
    shiftConfig x c = fun y ↦ c (y + x) := rfl

/-- Pointwise evaluation of `shiftConfig`. -/
@[simp, grind =]
lemma shiftConfig_apply {d : ℕ} {α : Type*} (x : Cell d) (c : Cell d → α) (y : Cell d) :
    shiftConfig x c y = c (y + x) := rfl

/-- Shifting a configuration by `0` is the identity. -/
@[simp]
lemma shiftConfig_zero {d : ℕ} {α : Type*} (c : Cell d → α) : shiftConfig 0 c = c := by
  ext y; simp

/-- Composition law for configuration shifts. -/
lemma shiftConfig_add {d : ℕ} {α : Type*} (x z : Cell d) (c : Cell d → α) :
    shiftConfig x (shiftConfig z c) = shiftConfig (x + z) c := by
  ext y; simp [add_assoc]

/-- Continuity of `shiftConfig x` for the product topology on `Cell d → α`. -/
@[fun_prop]
theorem continuous_shiftConfig {d : ℕ} {α : Type*} [TopologicalSpace α] (x : Cell d) :
    Continuous (shiftConfig (d := d) (α := α) x) :=
  continuous_pi fun y ↦ continuous_apply (y + x)

/-- Self-homeomorphism of `Cell d → α` given by `shiftConfig x`, with inverse `shiftConfig (-x)`.
-/
def shiftConfigHomeomorph (α : Type*) (d : ℕ) [TopologicalSpace α] (x : Cell d) :
    (Cell d → α) ≃ₜ (Cell d → α) where
  toFun := shiftConfig x
  invFun := shiftConfig (-x)
  left_inv c := by ext y; simp [add_assoc]
  right_inv c := by ext y; simp [add_assoc]
  continuous_toFun := continuous_shiftConfig x
  continuous_invFun := continuous_shiftConfig (-x)

/-- Shifting a restricted configuration agrees pointwise with restricting the shifted configuration.
-/
lemma shiftPattern_restrictPattern {d : ℕ} {α : Type*} [TopologicalSpace α] (x : Cell d)
    (D : Set (Cell d)) (c : ↥(Set.univ : Set (Cell d)) → α) (y : ↥(shiftDomain x D)) :
    shiftPattern x (restrictPattern c D (subset_univ D)) y =
      restrictPattern ((fullDomainConfigEquiv α d).symm
        (shiftConfig x (fullDomainConfigEquiv α d c))) (shiftDomain x D) (subset_univ _) y :=
  rfl

/-- The cylinder $\mathrm{Cyl}(c, D) = \{e \in \Sigma^X \mid e|_D = c|_D\}$ around configuration
$c \in \Sigma^X$ determined by a domain $D$. -/
def cylinder {d : ℕ} {α : Type*} {X : Set (Cell d)} (c : ↥X → α) (D : Set (Cell d)) :
    Set (↥X → α) :=
  {e : ↥X → α | ∀ x : ↥X, x.1 ∈ D → e x = c x}

/-- Definitional unfolding of `cylinder`. -/
lemma cylinder_def {d : ℕ} {α : Type*} {X : Set (Cell d)} (c : ↥X → α) (D : Set (Cell d)) :
    cylinder c D = {e : ↥X → α | ∀ x : ↥X, x.1 ∈ D → e x = c x} := rfl

/-- Membership characterization for `cylinder`. -/
@[simp, grind =]
lemma mem_cylinder_iff {d : ℕ} {α : Type*} {X : Set (Cell d)} {c e : ↥X → α}
    {D : Set (Cell d)} : e ∈ cylinder c D ↔ ∀ x : ↥X, x.1 ∈ D → e x = c x := Iff.rfl

/-- For `D ⊆ X`, membership in `cylinder c D` holds iff the restrictions of `e` and `c` to `D`
coincide. -/
lemma mem_cylinder_iff_restrictPattern {d : ℕ} {α : Type*} {X : Set (Cell d)} {c e : ↥X → α}
    {D : Set (Cell d)} (hDX : D ⊆ X) :
    e ∈ cylinder c D ↔ restrictPattern e D hDX = restrictPattern c D hDX := by
  simp only [mem_cylinder_iff, funext_iff, restrictPattern_apply, Subtype.forall]
  exact ⟨fun h y hy ↦ h y (hDX hy) hy, fun h y hy hyD ↦ h y hyD⟩

/-- Every configuration belongs to its own cylinder. -/
lemma self_mem_cylinder {d : ℕ} {α : Type*} {X : Set (Cell d)} (c : ↥X → α) (D : Set (Cell d)) :
    c ∈ cylinder c D := fun _ _ ↦ rfl

/-- Every cylinder is nonempty. -/
lemma nonempty_cylinder {d : ℕ} {α : Type*} {X : Set (Cell d)} (c : ↥X → α) (D : Set (Cell d)) :
    (cylinder c D).Nonempty := ⟨c, self_mem_cylinder c D⟩

/-- The cylinder determined by the empty domain is the whole configuration space. -/
@[simp]
lemma cylinder_empty {d : ℕ} {α : Type*} {X : Set (Cell d)} (c : ↥X → α) :
    cylinder c ∅ = Set.univ := by
  ext e; simp

/-- Antitonicity of cylinders with respect to the defining domain. -/
lemma cylinder_mono {d : ℕ} {α : Type*} {X : Set (Cell d)} (c : ↥X → α)
    {D₁ D₂ : Set (Cell d)} (h : D₁ ⊆ D₂) : cylinder c D₂ ⊆ cylinder c D₁ :=
  fun _ he x hx ↦ he x (h hx)

/-- Any member of `cylinder c D` defines the same cylinder on `D`. -/
lemma cylinder_eq_of_mem {d : ℕ} {α : Type*} {X : Set (Cell d)} {c e : ↥X → α}
    {D : Set (Cell d)} (he : e ∈ cylinder c D) : cylinder e D = cylinder c D := by
  ext f; simp only [mem_cylinder_iff]
  exact ⟨fun hf x hx ↦ (hf x hx).trans (he x hx), fun hf x hx ↦ (hf x hx).trans (he x hx).symm⟩

/-- Cylinder on a union of two domains equals the intersection of the two cylinders. -/
lemma cylinder_union {d : ℕ} {α : Type*} {X : Set (Cell d)} (c : ↥X → α)
    (D₁ D₂ : Set (Cell d)) : cylinder c (D₁ ∪ D₂) = cylinder c D₁ ∩ cylinder c D₂ := by
  ext e
  simp only [mem_cylinder_iff, mem_inter_iff, mem_union]
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun ⟨h₁, h₂⟩ x hx ↦ hx.elim (h₁ x) (h₂ x)⟩

/-- Every cylinder on a finite domain is open in the product topology on `↥X → α` when `α` is
discrete. -/
theorem isOpen_cylinder {d : ℕ} {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {X : Set (Cell d)} (c : ↥X → α) {D : Set (Cell d)} (hD : D.Finite) :
    IsOpen (cylinder c D) := by
  classical
  have hpre : (Subtype.val ⁻¹' D : Set ↥X).Finite := hD.preimage Subtype.val_injective.injOn
  have heq : cylinder c D = ⋂ x ∈ hpre.toFinset, (fun e : ↥X → α ↦ e x) ⁻¹' {c x} := by
    ext e
    simp only [mem_cylinder_iff, mem_iInter, Set.Finite.mem_toFinset, mem_preimage,
      mem_singleton_iff]
  rw [heq]
  exact isOpen_biInter_finset fun x _ ↦ (isOpen_discrete {c x}).preimage (continuous_apply x)

/-- Every cylinder on a finite domain is closed in the product topology on `↥X → α` when `α` is
discrete. -/
theorem isClosed_cylinder {d : ℕ} {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {X : Set (Cell d)} (c : ↥X → α) {D : Set (Cell d)} (hD : D.Finite) :
    IsClosed (cylinder c D) := by
  classical
  have hpre : (Subtype.val ⁻¹' D : Set ↥X).Finite := hD.preimage Subtype.val_injective.injOn
  have heq : cylinder c D = ⋂ x ∈ hpre.toFinset, (fun e : ↥X → α ↦ e x) ⁻¹' {c x} := by
    ext e
    simp only [mem_cylinder_iff, mem_iInter, Set.Finite.mem_toFinset, mem_preimage,
      mem_singleton_iff]
  rw [heq]
  exact isClosed_biInter fun x _ ↦ isClosed_singleton.preimage (continuous_apply x)

/-- Every open neighborhood of `c : ↥X → α` contains a cylinder `cylinder c D` on a finite
subdomain `D ⊆ X`. -/
theorem exists_cylinder_subset_of_isOpen {d : ℕ} {α : Type*} [TopologicalSpace α]
    {X : Set (Cell d)} {U : Set (↥X → α)} (hU : IsOpen U) {c : ↥X → α} (hc : c ∈ U) :
    ∃ D : Finset (Cell d), (D : Set (Cell d)) ⊆ X ∧ cylinder c (D : Set (Cell d)) ⊆ U := by
  classical
  obtain ⟨I, t, ht, hIU⟩ := isOpen_pi_iff.mp hU c hc
  refine ⟨I.image Subtype.val, ?_, fun e he ↦ hIU fun i hi ↦ ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨y, _, rfl⟩
    exact y.2
  · have hiD : i.1 ∈ ((I.image Subtype.val : Finset (Cell d)) : Set (Cell d)) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hi)
    rw [mem_cylinder_iff.mp he i hiD]
    exact (ht i hi).2

/-- Cylinders on finite subdomains `D ⊆ X` form a topological basis for `↥X → α` whenever `α`
carries the discrete topology. -/
theorem isTopologicalBasis_cylinder {d : ℕ} {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (X : Set (Cell d)) :
    TopologicalSpace.IsTopologicalBasis
      {U : Set (↥X → α) |
        ∃ (c : ↥X → α) (D : Finset (Cell d)),
          (D : Set (Cell d)) ⊆ X ∧ U = cylinder c (D : Set (Cell d))} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨c, D, _, rfl⟩
    exact isOpen_cylinder c D.finite_toSet
  · intro c U hc hU
    obtain ⟨D, hDX, hsub⟩ := exists_cylinder_subset_of_isOpen hU hc
    exact ⟨cylinder c (D : Set (Cell d)), ⟨c, D, hDX, rfl⟩, self_mem_cylinder c _, hsub⟩

/-- The configuration space `↥X → α` is compact whenever `α` is finite. -/
theorem compactSpace_config {d : ℕ} {α : Type*} [Finite α] [TopologicalSpace α]
    (X : Set (Cell d)) : CompactSpace (↥X → α) :=
  inferInstance

/-- Full-space cylinder $\mathrm{Cyl}(c, D) = \{e \in \Sigma^{\mathbb{Z}^d} \mid e|_D = c|_D\}$ on
$\Sigma^{\mathbb{Z}^d}$. -/
def fullCylinder {d : ℕ} {α : Type*} (c : Cell d → α) (D : Set (Cell d)) : Set (Cell d → α) :=
  {e : Cell d → α | ∀ x ∈ D, e x = c x}

/-- Definitional unfolding of `fullCylinder`. -/
lemma fullCylinder_def {d : ℕ} {α : Type*} (c : Cell d → α) (D : Set (Cell d)) :
    fullCylinder c D = {e : Cell d → α | ∀ x ∈ D, e x = c x} := rfl

/-- Membership characterization for `fullCylinder`. -/
@[simp, grind =]
lemma mem_fullCylinder_iff {d : ℕ} {α : Type*} {c e : Cell d → α} {D : Set (Cell d)} :
    e ∈ fullCylinder c D ↔ ∀ x ∈ D, e x = c x := Iff.rfl

/-- Image of a cylinder on `↥Set.univ → α` under `fullDomainConfigEquiv` is the corresponding
`fullCylinder`. -/
lemma fullDomainConfigEquiv_image_cylinder {d : ℕ} {α : Type*} [TopologicalSpace α]
    (c : ↥(Set.univ : Set (Cell d)) → α) (D : Set (Cell d)) :
    fullDomainConfigEquiv α d '' cylinder c D = fullCylinder (fullDomainConfigEquiv α d c) D := by
  ext e
  simp only [mem_image, mem_cylinder_iff, mem_fullCylinder_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩ x hx
    exact hf ⟨x, trivial⟩ hx
  · intro he
    refine ⟨(fullDomainConfigEquiv α d).symm e, fun x hx ↦ he x.1 hx, ?_⟩
    exact (fullDomainConfigEquiv α d).apply_symm_apply e

end CellsAndCylinders

/-! ### 2. Local rules, subset NUCAs, and recurrent rule distributions -/

section SubsetNUCAs

/-- A local rule with finite nonempty neighborhood $N \subseteq \mathbb{Z}^d$ and transition
function $f : \Sigma^N \to \Sigma$. -/
structure LocalRule (α : Type*) (d : ℕ) where
  /-- The finite neighborhood $N \subseteq \mathbb{Z}^d$ of the local rule. -/
  neighborhood : Finset (Cell d)
  /-- Nonemptiness of the neighborhood ($m \in \mathbb{Z}_+$). -/
  neighborhood_nonempty : neighborhood.Nonempty
  /-- The local transition function $\Sigma^N \to \Sigma$. -/
  rule : (neighborhood → α) → α

/-- Extensionality lemma for `LocalRule`: two local rules coincide when they have the same
neighborhood and agree on all patterns after transporting along neighborhood equality. -/
lemma LocalRule.ext' {α : Type*} {d : ℕ} {f g : LocalRule α d}
    (hN : f.neighborhood = g.neighborhood)
    (hrule : ∀ (p : f.neighborhood → α) (q : g.neighborhood → α),
      (∀ x (hx : x ∈ f.neighborhood), p ⟨x, hx⟩ = q ⟨x, hN ▸ hx⟩) → f.rule p = g.rule q) :
    f = g := by
  cases f with
  | mk N₁ hN₁ r₁ =>
    cases g with
    | mk N₂ hN₂ r₂ =>
      dsimp only at hN hrule
      subst hN
      congr 1
      funext p
      exact hrule p p fun _ _ ↦ rfl

/-- A subset non-uniform cellular automaton (subset NUCA) on domain $X \subseteq \mathbb{Z}^d$,
consisting of a finite rule set $\mathcal{R}$, a subset rule distribution
$\theta \in \mathcal{R}^X$, and the locality condition $N_\theta(\vec{x}) \subseteq X$ for all
$\vec{x} \in X$. -/
structure SubsetNUCA (α : Type*) (d : ℕ) (X : Set (Cell d)) where
  /-- The finite rule set $\mathcal{R}$ of available local rules. -/
  ruleSet : Set (LocalRule α d)
  /-- Finiteness of the rule set $\mathcal{R}$. -/
  ruleSet_finite : ruleSet.Finite
  /-- The rule distribution $\theta : X \to \mathcal{R}$ assigning a local rule to each cell in
  $X$. -/
  dist : ↥X → LocalRule α d
  /-- Every assigned local rule belongs to $\mathcal{R}$. -/
  dist_mem : ∀ x : ↥X, dist x ∈ ruleSet
  /-- Locality condition $N_\theta(\vec{x}) = N_{\theta(\vec{x})} + \vec{x} \subseteq X$. -/
  neighborhood_subset : ∀ x : ↥X, ∀ n ∈ (dist x).neighborhood, x.1 + n ∈ X

namespace SubsetNUCA

/-- The shifted neighborhood $N_\theta(\vec{x}) = N_{\theta(\vec{x})} + \vec{x} \subseteq X$ of a
cell $\vec{x} \in X$. -/
def cellNeighborhood {α : Type*} {d : ℕ} {X : Set (Cell d)} (A : SubsetNUCA α d X)
    (x : ↥X) : Finset (Cell d) :=
  (A.dist x).neighborhood.image (· + x.1)

/-- Membership characterization for `SubsetNUCA.cellNeighborhood`. -/
@[simp, grind =]
lemma mem_cellNeighborhood_iff {α : Type*} {d : ℕ} {X : Set (Cell d)} (A : SubsetNUCA α d X)
    (x : ↥X) (y : Cell d) :
    y ∈ A.cellNeighborhood x ↔ ∃ n ∈ (A.dist x).neighborhood, n + x.1 = y := by
  simp only [cellNeighborhood, Finset.mem_image]

/-- Every cell neighborhood $N_\theta(\vec{x})$ is contained in $X$. -/
lemma cellNeighborhood_subset {α : Type*} {d : ℕ} {X : Set (Cell d)} (A : SubsetNUCA α d X)
    (x : ↥X) : (A.cellNeighborhood x : Set (Cell d)) ⊆ X := by
  intro y hy
  rcases (A.mem_cellNeighborhood_iff x y).mp (Finset.mem_coe.mp hy) with ⟨n, hn, rfl⟩
  rw [add_comm]
  exact A.neighborhood_subset x n hn

/-- The global update rule $H_\theta : \Sigma^X \to \Sigma^X$ of a subset NUCA $A$. -/
def globalMap {α : Type*} {d : ℕ} {X : Set (Cell d)} (A : SubsetNUCA α d X)
    (c : ↥X → α) (x : ↥X) : α :=
  (A.dist x).rule fun n ↦ c ⟨x.1 + n.1, A.neighborhood_subset x n.1 n.2⟩

/-- Definitional unfolding of `SubsetNUCA.globalMap`. -/
lemma globalMap_def {α : Type*} {d : ℕ} {X : Set (Cell d)} (A : SubsetNUCA α d X)
    (c : ↥X → α) (x : ↥X) :
    A.globalMap c x = (A.dist x).rule fun n ↦ c ⟨x.1 + n.1, A.neighborhood_subset x n.1 n.2⟩ :=
  rfl

/-- Coordinatewise evaluation of `SubsetNUCA.globalMap`. -/
@[simp, grind =]
lemma globalMap_apply {α : Type*} {d : ℕ} {X : Set (Cell d)} (A : SubsetNUCA α d X)
    (c : ↥X → α) (x : ↥X) :
    A.globalMap c x = (A.dist x).rule fun n ↦ c ⟨x.1 + n.1, A.neighborhood_subset x n.1 n.2⟩ :=
  rfl

/-- Exact correspondence between `SubsetNUCA.globalMap` and shifting the restricted pattern
`restrictPattern c (A.cellNeighborhood x) (A.cellNeighborhood_subset x)`. -/
lemma globalMap_eq_shiftPattern {α : Type*} {d : ℕ} {X : Set (Cell d)} (A : SubsetNUCA α d X)
    (c : ↥X → α) (x : ↥X) :
    A.globalMap c x =
      (A.dist x).rule fun n ↦
        shiftPattern x.1 (restrictPattern c (A.cellNeighborhood x : Set (Cell d))
          (A.cellNeighborhood_subset x))
          ⟨n.1, by
            rw [mem_shiftDomain_iff, Finset.mem_coe, mem_cellNeighborhood_iff]
            exact ⟨n.1, n.2, rfl⟩⟩ := by
  simp only [globalMap_apply, shiftPattern_apply, restrictPattern_apply]
  congr 1
  funext n
  exact congrArg c (Subtype.ext (add_comm x.1 n.1))

/-- Locality of `SubsetNUCA.globalMap`: if `c` and `e` agree on all cells of `N_θ(x)`, then
`A.globalMap c x = A.globalMap e x`. -/
lemma globalMap_eq_of_eq_on_neighborhood {α : Type*} {d : ℕ} {X : Set (Cell d)}
    (A : SubsetNUCA α d X) {c e : ↥X → α} (x : ↥X)
    (hce : ∀ (n : Cell d) (hn : n ∈ (A.dist x).neighborhood),
      c ⟨x.1 + n, A.neighborhood_subset x n hn⟩ = e ⟨x.1 + n, A.neighborhood_subset x n hn⟩) :
    A.globalMap c x = A.globalMap e x := by
  simp only [globalMap_apply]
  exact congrArg (A.dist x).rule (funext fun n ↦ hce n.1 n.2)

/-- Every `SubsetNUCA.globalMap` is continuous for the product topology whenever `α` carries the
discrete topology. -/
@[fun_prop]
theorem continuous_globalMap {α : Type*} {d : ℕ} {X : Set (Cell d)} [TopologicalSpace α]
    [DiscreteTopology α] (A : SubsetNUCA α d X) : Continuous A.globalMap := by
  refine continuous_pi fun x ↦ ?_
  have hr : Continuous (A.dist x).rule := continuous_of_discreteTopology
  refine hr.comp (continuous_pi fun n ↦
    continuous_apply (⟨x.1 + n.1, A.neighborhood_subset x n.1 n.2⟩ : ↥X))

/-- Every subset NUCA has a finite positive uniform neighborhood radius `r ≥ 1` bounding
`|(n : Cell d) i|` across all rules in `A.ruleSet` and all coordinates `i : Fin d`. -/
theorem exists_uniform_radius {α : Type*} {d : ℕ} {X : Set (Cell d)} (A : SubsetNUCA α d X) :
    ∃ r : ℕ, 0 < r ∧
      ∀ x : ↥X, ∀ n ∈ (A.dist x).neighborhood, ∀ i : Fin d, (n i).natAbs ≤ r := by
  classical
  let F : Finset (LocalRule α d) := A.ruleSet_finite.toFinset
  let coordBound : LocalRule α d → ℕ := fun f ↦
    f.neighborhood.sup fun n ↦ (Finset.univ : Finset (Fin d)).sup fun i ↦ (n i).natAbs
  refine ⟨F.sup coordBound + 1, Nat.succ_pos _, fun x n hn i ↦ ?_⟩
  have hxF : A.dist x ∈ F := A.ruleSet_finite.mem_toFinset.mpr (A.dist_mem x)
  have h1 : (n i).natAbs ≤
      (Finset.univ : Finset (Fin d)).sup fun j ↦ (n j).natAbs :=
    Finset.le_sup (f := fun j ↦ (n j).natAbs) (Finset.mem_univ i)
  have h2 : ((Finset.univ : Finset (Fin d)).sup fun j ↦ (n j).natAbs) ≤
      coordBound (A.dist x) :=
    Finset.le_sup (f := fun m : Cell d ↦
      (Finset.univ : Finset (Fin d)).sup fun j ↦ (m j).natAbs) hn
  have h3 : coordBound (A.dist x) ≤ F.sup coordBound :=
    Finset.le_sup (f := coordBound) hxF
  omega

/-- A full NUCA (`X = Set.univ`) is a uniform CA if its rule set has cardinality `1` (i.e., is a
subsingleton, since `Set.univ` is nonempty). -/
def IsUniformCA {α : Type*} {d : ℕ} (A : SubsetNUCA α d Set.univ) : Prop :=
  A.ruleSet.Subsingleton

/-- Definitional unfolding of `SubsetNUCA.IsUniformCA`. -/
lemma isUniformCA_def {α : Type*} {d : ℕ} (A : SubsetNUCA α d Set.univ) :
    A.IsUniformCA = A.ruleSet.Subsingleton := rfl

/-- Characterization of `SubsetNUCA.IsUniformCA`. -/
@[simp, grind =]
lemma isUniformCA_iff {α : Type*} {d : ℕ} {A : SubsetNUCA α d Set.univ} :
    A.IsUniformCA ↔ A.ruleSet.Subsingleton := Iff.rfl

/-- A full NUCA is a uniform CA if and only if `A.ruleSet.ncard = 1`. -/
lemma isUniformCA_iff_ncard_eq_one {α : Type*} {d : ℕ} (A : SubsetNUCA α d Set.univ) :
    A.IsUniformCA ↔ A.ruleSet.ncard = 1 := by
  have hne : A.ruleSet.Nonempty := ⟨A.dist ⟨0, trivial⟩, A.dist_mem ⟨0, trivial⟩⟩
  rw [isUniformCA_iff, Set.ncard_eq_one]
  constructor
  · intro hsub
    exact ⟨A.dist ⟨0, trivial⟩, Set.eq_singleton_iff_unique_mem.mpr
      ⟨A.dist_mem ⟨0, trivial⟩, fun _ hy ↦ hsub hy (A.dist_mem ⟨0, trivial⟩)⟩⟩
  · rintro ⟨a, ha⟩
    rw [ha]
    exact Set.subsingleton_singleton

/-- Global update map of a full NUCA on `Cell d → α`. -/
def fullMap {α : Type*} {d : ℕ} (A : SubsetNUCA α d Set.univ) (c : Cell d → α) (x : Cell d) : α :=
  (A.dist ⟨x, trivial⟩).rule fun n ↦ c (x + n.1)

/-- Pointwise evaluation of `SubsetNUCA.fullMap`. -/
@[simp, grind =]
lemma fullMap_apply {α : Type*} {d : ℕ} (A : SubsetNUCA α d Set.univ) (c : Cell d → α)
    (x : Cell d) :
    A.fullMap c x = (A.dist ⟨x, trivial⟩).rule fun n ↦ c (x + n.1) := rfl

/-- `fullDomainConfigEquiv α d` conjugates `A.globalMap` to `A.fullMap`. -/
lemma semiconj_fullDomainConfigEquiv {α : Type*} {d : ℕ} [TopologicalSpace α]
    (A : SubsetNUCA α d Set.univ) :
    Function.Semiconj (fullDomainConfigEquiv α d) A.globalMap A.fullMap := fun c ↦ by
  ext x; rfl

/-- Continuity of `SubsetNUCA.fullMap` when `α` carries the discrete topology. -/
@[fun_prop]
theorem continuous_fullMap {α : Type*} {d : ℕ} [TopologicalSpace α] [DiscreteTopology α]
    (A : SubsetNUCA α d Set.univ) : Continuous A.fullMap := by
  refine continuous_pi fun x ↦ ?_
  have hr : Continuous (A.dist ⟨x, trivial⟩).rule := continuous_of_discreteTopology
  exact hr.comp (continuous_pi fun n ↦ continuous_apply (x + n.1))

end SubsetNUCA

/-- A rule distribution $\theta : \mathbb{Z}^d \to \mathcal{R}$ is spatially recurrent if for every
finite domain $D \subseteq \mathbb{Z}^d$ there exists $\vec{x} \neq \vec{0}$ such that
$\sigma_{\vec{x}}(\theta)|_D = \theta|_D$, i.e., $\theta(\vec{y} + \vec{x}) = \theta(\vec{y})$
for all $\vec{y} \in D$. -/
def IsRecurrentRuleDist {α : Type*} {d : ℕ} (θ : Cell d → LocalRule α d) : Prop :=
  ∀ D : Finset (Cell d), ∃ x : Cell d, x ≠ 0 ∧ ∀ y ∈ D, θ (y + x) = θ y

/-- Definitional unfolding of `IsRecurrentRuleDist`. -/
lemma isRecurrentRuleDist_def {α : Type*} {d : ℕ} (θ : Cell d → LocalRule α d) :
    IsRecurrentRuleDist θ =
      (∀ D : Finset (Cell d), ∃ x : Cell d, x ≠ 0 ∧ ∀ y ∈ D, θ (y + x) = θ y) := rfl

/-- Characterization of `IsRecurrentRuleDist`. -/
@[simp, grind =]
lemma isRecurrentRuleDist_iff {α : Type*} {d : ℕ} {θ : Cell d → LocalRule α d} :
    IsRecurrentRuleDist θ ↔
      ∀ D : Finset (Cell d), ∃ x : Cell d, x ≠ 0 ∧ ∀ y ∈ D, θ (y + x) = θ y := Iff.rfl

/-- Characterization of `IsRecurrentRuleDist` via `Set.domRestrict` and `shiftConfig`. -/
lemma isRecurrentRuleDist_iff_shiftConfig_restrict {α : Type*} {d : ℕ}
    (θ : Cell d → LocalRule α d) :
    IsRecurrentRuleDist θ ↔
      ∀ D : Finset (Cell d), ∃ x : Cell d, x ≠ 0 ∧
        (D : Set (Cell d)).domRestrict (shiftConfig x θ) = (D : Set (Cell d)).domRestrict θ := by
  simp only [isRecurrentRuleDist_iff, funext_iff, Set.domRestrict_apply, shiftConfig_apply,
    Subtype.forall, Finset.mem_coe]

/-- Spatial recurrence of the underlying rule distribution of a full NUCA `A`. -/
def SubsetNUCA.IsRecurrent {α : Type*} {d : ℕ} (A : SubsetNUCA α d Set.univ) : Prop :=
  IsRecurrentRuleDist fun x ↦ A.dist ⟨x, trivial⟩

/-- Definitional unfolding of `SubsetNUCA.IsRecurrent`. -/
lemma SubsetNUCA.isRecurrent_def {α : Type*} {d : ℕ} (A : SubsetNUCA α d Set.univ) :
    A.IsRecurrent = IsRecurrentRuleDist (fun x ↦ A.dist ⟨x, trivial⟩) := rfl

/-- Characterization of `SubsetNUCA.IsRecurrent`. -/
@[simp, grind =]
lemma SubsetNUCA.isRecurrent_iff {α : Type*} {d : ℕ} {A : SubsetNUCA α d Set.univ} :
    A.IsRecurrent ↔ IsRecurrentRuleDist (fun x ↦ A.dist ⟨x, trivial⟩) := Iff.rfl

end SubsetNUCAs

/-! ### 3. Product metric and cylinder bridges for sensitivity and equicontinuity -/

section MetricAndCylinderBridges

/-- Discrete `0`–`1` metric on any discrete topological space `α`, compatible with the given
`TopologicalSpace α` definitionally. -/
@[instance_reducible]
noncomputable def discreteMetricSpace (α : Type*) [TopologicalSpace α] [DiscreteTopology α] :
    MetricSpace α :=
  let _ := Classical.decEq α
  MetricSpace.ofDistTopology (fun a b : α ↦ if a = b then 0 else 1)
    (fun _ ↦ ite_eq_left rfl)
    (fun a b ↦ by
      by_cases h : a = b
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)])
    (fun a b c ↦ by
      by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hac : a = c <;> simp_all)
    (fun s ↦ by
      refine ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩, fun _ ↦ isOpen_discrete s⟩
      have hxy : x = y := by by_contra hne; rw [ite_eq_right hne] at hy; linarith
      rwa [← hxy])
    (fun a b h ↦ by by_contra hne; rw [ite_eq_right hne] at h; norm_num at h)

private lemma discreteMetricSpace_dist_self {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (a : α) : @dist α (discreteMetricSpace α).toDist a a = 0 := by
  let _ := Classical.decEq α
  exact ite_eq_left rfl

private lemma discreteMetricSpace_dist_of_ne {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {a b : α} (hne : a ≠ b) : @dist α (discreteMetricSpace α).toDist a b = 1 := by
  let _ := Classical.decEq α
  exact ite_eq_right hne

/-- Canonical `Encodable` structure on a subset `↥X` of `Cell d`. -/
@[instance_reducible]
noncomputable def cellSetEncodable {d : ℕ} (X : Set (Cell d)) : Encodable ↥X :=
  Encodable.ofCountable ↥X

/-- Metric space on configurations `↥X → α` inducing the product topology definitionally, built via
`PiCountable.metricSpace` from `discreteMetricSpace α` and `cellSetEncodable X`. -/
@[instance_reducible]
noncomputable def configMetricSpace (α : Type*) {d : ℕ} [TopologicalSpace α] [DiscreteTopology α]
    (X : Set (Cell d)) : MetricSpace (↥X → α) :=
  let _ : Encodable ↥X := cellSetEncodable X
  let _ : MetricSpace α := discreteMetricSpace α
  PiCountable.metricSpace

/-- The topology induced by `configMetricSpace α X` is definitionally `Pi.topologicalSpace`. -/
theorem configMetricSpace_toTopologicalSpace (α : Type*) {d : ℕ} [TopologicalSpace α]
    [DiscreteTopology α] (X : Set (Cell d)) :
    (configMetricSpace α X).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      Pi.topologicalSpace := rfl

/-- Product metric space on full configurations `Cell d → α` pulled back from
`configMetricSpace α Set.univ` along `(fullDomainConfigEquiv α d).symm`, whose topology is
definitionally `Pi.topologicalSpace`. -/
@[instance_reducible]
noncomputable def fullConfigMetricSpace (α : Type*) (d : ℕ) [TopologicalSpace α]
    [DiscreteTopology α] : MetricSpace (Cell d → α) :=
  @Topology.IsEmbedding.comapMetricSpace (Cell d → α) (↥(Set.univ : Set (Cell d)) → α)
    Pi.topologicalSpace (configMetricSpace α Set.univ) (fullDomainConfigEquiv α d).symm
    ((fullDomainConfigEquiv α d).symm).isEmbedding

/-- The topology induced by `fullConfigMetricSpace α d` is definitionally `Pi.topologicalSpace`. -/
theorem fullConfigMetricSpace_toTopologicalSpace (α : Type*) (d : ℕ) [TopologicalSpace α]
    [DiscreteTopology α] :
    (fullConfigMetricSpace α d).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      Pi.topologicalSpace := rfl

/-- Cylinder formulation of sensitivity to initial conditions for a map
`H : (↥X → α) → (↥X → α)`. -/
def IsCylinderSensitive {α : Type*} {d : ℕ} {X : Set (Cell d)}
    (H : (↥X → α) → (↥X → α)) : Prop :=
  ∃ E : Finset (Cell d), (E : Set (Cell d)) ⊆ X ∧
    ∀ (c : ↥X → α) (D : Finset (Cell d)), (D : Set (Cell d)) ⊆ X →
      ∃ e ∈ cylinder c (D : Set (Cell d)), ∃ r : ℕ,
        H^[r] e ∉ cylinder (H^[r] c) (E : Set (Cell d))

/-- Definitional unfolding of `IsCylinderSensitive`. -/
lemma isCylinderSensitive_def {α : Type*} {d : ℕ} {X : Set (Cell d)}
    (H : (↥X → α) → (↥X → α)) :
    IsCylinderSensitive H =
      (∃ E : Finset (Cell d), (E : Set (Cell d)) ⊆ X ∧
        ∀ (c : ↥X → α) (D : Finset (Cell d)), (D : Set (Cell d)) ⊆ X →
          ∃ e ∈ cylinder c (D : Set (Cell d)), ∃ r : ℕ,
            H^[r] e ∉ cylinder (H^[r] c) (E : Set (Cell d))) := rfl

/-- Logical characterization of `IsCylinderSensitive`. -/
@[simp, grind =]
lemma isCylinderSensitive_iff {α : Type*} {d : ℕ} {X : Set (Cell d)}
    {H : (↥X → α) → (↥X → α)} :
    IsCylinderSensitive H ↔
      ∃ E : Finset (Cell d), (E : Set (Cell d)) ⊆ X ∧
        ∀ (c : ↥X → α) (D : Finset (Cell d)), (D : Set (Cell d)) ⊆ X →
          ∃ e ∈ cylinder c (D : Set (Cell d)), ∃ r : ℕ,
            H^[r] e ∉ cylinder (H^[r] c) (E : Set (Cell d)) := Iff.rfl

/-- Cylinder formulation of equicontinuity for a map `H : (↥X → α) → (↥X → α)`. -/
def IsCylinderEquicontinuous {α : Type*} {d : ℕ} {X : Set (Cell d)}
    (H : (↥X → α) → (↥X → α)) : Prop :=
  ∀ E : Finset (Cell d), (E : Set (Cell d)) ⊆ X →
    ∃ D : Finset (Cell d), (D : Set (Cell d)) ⊆ X ∧
      ∀ c e : ↥X → α, e ∈ cylinder c (D : Set (Cell d)) →
        ∀ r : ℕ, H^[r] e ∈ cylinder (H^[r] c) (E : Set (Cell d))

/-- Definitional unfolding of `IsCylinderEquicontinuous`. -/
lemma isCylinderEquicontinuous_def {α : Type*} {d : ℕ} {X : Set (Cell d)}
    (H : (↥X → α) → (↥X → α)) :
    IsCylinderEquicontinuous H =
      (∀ E : Finset (Cell d), (E : Set (Cell d)) ⊆ X →
        ∃ D : Finset (Cell d), (D : Set (Cell d)) ⊆ X ∧
          ∀ c e : ↥X → α, e ∈ cylinder c (D : Set (Cell d)) →
            ∀ r : ℕ, H^[r] e ∈ cylinder (H^[r] c) (E : Set (Cell d))) := rfl

/-- Logical characterization of `IsCylinderEquicontinuous`. -/
@[simp, grind =]
lemma isCylinderEquicontinuous_iff {α : Type*} {d : ℕ} {X : Set (Cell d)}
    {H : (↥X → α) → (↥X → α)} :
    IsCylinderEquicontinuous H ↔
      ∀ E : Finset (Cell d), (E : Set (Cell d)) ⊆ X →
        ∃ D : Finset (Cell d), (D : Set (Cell d)) ⊆ X ∧
          ∀ c e : ↥X → α, e ∈ cylinder c (D : Set (Cell d)) →
            ∀ r : ℕ, H^[r] e ∈ cylinder (H^[r] c) (E : Set (Cell d)) := Iff.rfl

/-- Every cylinder-equicontinuous map on a nonempty alphabet `α` is not cylinder-sensitive. -/
theorem not_isCylinderSensitive_of_isCylinderEquicontinuous {α : Type*} [Nonempty α] {d : ℕ}
    {X : Set (Cell d)} {H : (↥X → α) → (↥X → α)} (heq : IsCylinderEquicontinuous H) :
    ¬ IsCylinderSensitive H := by
  rintro ⟨E, hEX, hsens⟩
  obtain ⟨D, hDX, hstab⟩ := heq E hEX
  let c : ↥X → α := fun _ ↦ Classical.arbitrary α
  obtain ⟨e, heD, r, hnot⟩ := hsens c D hDX
  exact hnot (hstab c e heD r)

section MetricBridge

attribute [local instance] configMetricSpace cellSetEncodable

private lemma dist_configMetricSpace_eq_tsum {α : Type*} {d : ℕ} [TopologicalSpace α]
    [DiscreteTopology α] (X : Set (Cell d)) (c e : ↥X → α) :
    dist c e =
      ∑' x : ↥X, by
        let _ := Classical.decEq α
        exact if c x = e x then (0 : ℝ) else (2⁻¹ : ℝ) ^ Encodable.encode x := by
  classical
  let _ : MetricSpace α := discreteMetricSpace α
  change @dist (↥X → α) PiCountable.dist c e = _
  rw [PiCountable.dist_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  by_cases h : c x = e x
  · rw [h, discreteMetricSpace_dist_self, ite_eq_left rfl, min_eq_right (by positivity)]
  · have hle : (2⁻¹ : ℝ) ^ Encodable.encode x ≤ 1 :=
      pow_le_one₀ (by positivity) (by norm_num)
    rw [discreteMetricSpace_dist_of_ne h, min_eq_left hle, ite_eq_right h]

private lemma dist_configMetricSpace_ge_of_ne {α : Type*} {d : ℕ} [TopologicalSpace α]
    [DiscreteTopology α] {X : Set (Cell d)} {c e : ↥X → α} (x : ↥X) (hne : c x ≠ e x) :
    (2⁻¹ : ℝ) ^ Encodable.encode x ≤ dist c e := by
  classical
  let f : ↥X → ℝ := fun y ↦
    let _ := Classical.decEq α
    if c y = e y then 0 else (2⁻¹ : ℝ) ^ Encodable.encode y
  have hsumm_two : Summable fun y : ↥X ↦ (2⁻¹ : ℝ) ^ Encodable.encode y := by
    simpa [one_div] using summable_geometric_two_encode (ι := ↥X)
  have hsumm : Summable f :=
    hsumm_two.of_nonneg_of_le (fun y ↦ by dsimp only [f]; split_ifs <;> positivity) fun y ↦ by
      dsimp only [f]; split_ifs <;> first | positivity | exact le_rfl
  have hle : f x ≤ ∑' y : ↥X, f y := hsumm.le_tsum x fun y _ ↦ by
    dsimp only [f]; split_ifs <;> positivity
  have hfx : f x = (2⁻¹ : ℝ) ^ Encodable.encode x := by
    dsimp only [f]; exact ite_eq_right hne
  rw [dist_configMetricSpace_eq_tsum]
  exact hfx ▸ hle

/-- Every positive radius `ε > 0` admits a finite subdomain `E ⊆ X` such that `cylinder c E` is
uniformly contained in `Metric.ball c ε` for all `c : ↥X → α`. -/
theorem exists_cylinder_subset_ball {α : Type*} {d : ℕ} [TopologicalSpace α] [DiscreteTopology α]
    (X : Set (Cell d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Finset (Cell d), (E : Set (Cell d)) ⊆ X ∧
      ∀ c : ↥X → α, cylinder c (E : Set (Cell d)) ⊆ Metric.ball c ε := by
  classical
  have hsumm : Summable fun x : ↥X ↦ (2⁻¹ : ℝ) ^ Encodable.encode x := by
    simpa [one_div] using summable_geometric_two_encode (ι := ↥X)
  have htend : Tendsto (fun K : Finset ↥X ↦ ∑' x : ↑(Kᶜ : Set ↥X), (2⁻¹ : ℝ) ^ Encodable.encode x.1)
      atTop (𝓝 0) :=
    tendsto_tsum_compl_atTop_zero fun x : ↥X ↦ (2⁻¹ : ℝ) ^ Encodable.encode x
  obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨K.image Subtype.val, ?_, fun c e he ↦ ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨y, _, rfl⟩
    exact y.2
  · let f : ↥X → ℝ := fun x ↦
      let _ := Classical.decEq α
      if e x = c x then 0 else (2⁻¹ : ℝ) ^ Encodable.encode x
    have hsumm_ce : Summable f :=
      hsumm.of_nonneg_of_le (fun _ ↦ by dsimp only [f]; split_ifs <;> positivity) fun _ ↦ by
        dsimp only [f]; split_ifs <;> first | positivity | exact le_rfl
    have hsumK : ∑ x ∈ K, f x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx_mem : x.1 ∈ ((K.image Subtype.val : Finset (Cell d)) : Set (Cell d)) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hx)
      dsimp only [f]
      exact ite_eq_left (mem_cylinder_iff.mp he x hx_mem)
    have htail : ∑' x : ↑(Kᶜ : Set ↥X), f x.1 ≤
        ∑' x : ↑(Kᶜ : Set ↥X), (2⁻¹ : ℝ) ^ Encodable.encode x.1 := by
      refine Summable.tsum_le_tsum
        (fun x ↦ by dsimp only [f]; split_ifs <;> first | positivity | exact le_rfl)
        (hsumm_ce.comp_injective Subtype.val_injective)
        (hsumm.comp_injective Subtype.val_injective)
    rw [Metric.mem_ball, dist_configMetricSpace_eq_tsum]
    change ∑' x : ↥X, f x < ε
    rw [← hsumm_ce.sum_add_tsum_compl (s := K), hsumK, zero_add]
    exact htail.trans_lt hK

/-- Every finite subdomain `D ⊆ X` admits a positive radius `δ > 0` such that `Metric.ball c δ` is
uniformly contained in `cylinder c D` for all `c : ↥X → α`. -/
theorem exists_ball_subset_cylinder {α : Type*} {d : ℕ} [TopologicalSpace α] [DiscreteTopology α]
    {X : Set (Cell d)} (D : Finset (Cell d)) (hDX : (D : Set (Cell d)) ⊆ X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ↥X → α, Metric.ball c δ ⊆ cylinder c (D : Set (Cell d)) := by
  classical
  by_cases hD : D.Nonempty
  · let emb : {x : Cell d // x ∈ D} ↪ ↥X :=
      ⟨fun x ↦ ⟨x.1, hDX (Finset.mem_coe.mpr x.2)⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥X → Cell d) h)⟩
    let K : Finset ↥X := D.attach.map emb
    have hKne : K.Nonempty := by
      rcases hD with ⟨x, hx⟩
      exact ⟨⟨x, hDX hx⟩, Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach D _, rfl⟩⟩
    let δ : ℝ := K.inf' hKne fun x ↦ (2⁻¹ : ℝ) ^ Encodable.encode x
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hKne).mpr fun x _ ↦ by positivity
    refine ⟨δ, hδ_pos, fun c e he x hxD ↦ ?_⟩
    by_contra hne
    have hxK : x ∈ K :=
      Finset.mem_map.mpr ⟨⟨x.1, Finset.mem_coe.mp hxD⟩, Finset.mem_attach D _, Subtype.ext rfl⟩
    have hle1 : δ ≤ (2⁻¹ : ℝ) ^ Encodable.encode x := Finset.inf'_le _ hxK
    have hle2 : (2⁻¹ : ℝ) ^ Encodable.encode x ≤ dist e c :=
      dist_configMetricSpace_ge_of_ne x hne
    have hlt : dist e c < δ := Metric.mem_ball.mp he
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hD
    subst hD
    exact ⟨1, zero_lt_one, fun c e _ _ hx ↦ False.elim (by simp at hx)⟩

/-- Under `configMetricSpace α X`, metric sensitivity (`Dynamics.IsSensitive H`) is equivalent to
`IsCylinderSensitive H`. -/
theorem isSensitive_iff_isCylinderSensitive {α : Type*} {d : ℕ} [TopologicalSpace α]
    [DiscreteTopology α] {X : Set (Cell d)} {H : (↥X → α) → (↥X → α)} :
    Dynamics.IsSensitive H ↔ IsCylinderSensitive H := by
  constructor
  · rintro ⟨ε, hε, hsens⟩
    obtain ⟨E, hEX, hE⟩ := exists_cylinder_subset_ball (α := α) X hε
    refine ⟨E, hEX, fun c D hDX ↦ ?_⟩
    obtain ⟨δ, hδ, hD⟩ := exists_ball_subset_cylinder (α := α) D hDX
    obtain ⟨e, heδ, r, hr⟩ := hsens c δ hδ
    refine ⟨e, hD c (Metric.mem_ball.mpr heδ), r, fun hcyl ↦ ?_⟩
    have hlt := Metric.mem_ball.mp (hE (H^[r] c) hcyl)
    rw [dist_comm] at hlt
    exact (hr.trans hlt).false
  · rintro ⟨E, hEX, hsens⟩
    obtain ⟨δE, hδE_pos, hE⟩ := exists_ball_subset_cylinder (α := α) E hEX
    refine ⟨δE / 2, half_pos hδE_pos, fun c δ hδ ↦ ?_⟩
    obtain ⟨D, hDX, hD⟩ := exists_cylinder_subset_ball (α := α) X hδ
    obtain ⟨e, heD, r, hr⟩ := hsens c D hDX
    refine ⟨e, Metric.mem_ball.mp (hD c heD), r, ?_⟩
    by_contra! hle
    have hball : H^[r] e ∈ Metric.ball (H^[r] c) δE := by
      rw [Metric.mem_ball, dist_comm]
      exact hle.trans_lt (half_lt_self hδE_pos)
    exact hr (hE (H^[r] c) hball)

/-- Under `configMetricSpace α X` over a finite discrete alphabet `α`, equicontinuity of the iterate
family `r ↦ H^[r]` is equivalent to `IsCylinderEquicontinuous H`. -/
theorem equicontinuous_iff_isCylinderEquicontinuous {α : Type*} {d : ℕ} [Finite α]
    [TopologicalSpace α] [DiscreteTopology α] {X : Set (Cell d)} {H : (↥X → α) → (↥X → α)} :
    Equicontinuous (fun r : ℕ ↦ H^[r]) ↔ IsCylinderEquicontinuous H := by
  constructor
  · intro heq E hEX
    have hunif : UniformEquicontinuous (fun r : ℕ ↦ H^[r]) :=
      CompactSpace.uniformEquicontinuous_of_equicontinuous heq
    obtain ⟨ε, hε_pos, hE⟩ := exists_ball_subset_cylinder (α := α) E hEX
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformEquicontinuous_iff.mp hunif ε hε_pos
    obtain ⟨D, hDX, hD⟩ := exists_cylinder_subset_ball (α := α) X hδ_pos
    refine ⟨D, hDX, fun c e heD r ↦ ?_⟩
    have hce_lt : dist c e < δ := by
      rw [dist_comm]
      exact Metric.mem_ball.mp (hD c heD)
    have hiter : dist (H^[r] c) (H^[r] e) < ε := hδ c e hce_lt r
    exact hE (H^[r] c) (Metric.mem_ball.mpr (by rwa [dist_comm]))
  · intro hcyl
    refine (Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦ ?_).equicontinuous
    obtain ⟨E, hEX, hE⟩ := exists_cylinder_subset_ball (α := α) X hε
    obtain ⟨D, hDX, hD⟩ := hcyl E hEX
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_ball_subset_cylinder (α := α) D hDX
    refine ⟨δ, hδ_pos, fun c e hce r ↦ ?_⟩
    have heD : e ∈ cylinder c (D : Set (Cell d)) :=
      hδ c (Metric.mem_ball.mpr (by rwa [dist_comm]))
    have hiter : H^[r] e ∈ cylinder (H^[r] c) (E : Set (Cell d)) := hD c e heD r
    have hball := Metric.mem_ball.mp (hE (H^[r] c) hiter)
    rwa [dist_comm] at hball

/-- Every cylinder-equicontinuous map on a nonempty discrete alphabet `α` is not sensitive under
`configMetricSpace α X`. -/
theorem not_isSensitive_of_isCylinderEquicontinuous {α : Type*} [Nonempty α] {d : ℕ}
    [TopologicalSpace α] [DiscreteTopology α] {X : Set (Cell d)} {H : (↥X → α) → (↥X → α)}
    (heq : IsCylinderEquicontinuous H) : ¬ Dynamics.IsSensitive H := by
  rw [isSensitive_iff_isCylinderSensitive]
  exact not_isCylinderSensitive_of_isCylinderEquicontinuous heq

end MetricBridge

end MetricAndCylinderBridges

/-! ### 4. Transitivity variants, minimality, cylinder reductions, and conjugacy bridges -/

section DynamicalProperties

/-- A map $F : S \to S$ is syndetically transitive if for all nonempty open sets $U, V \subseteq S$,
the hitting-time set $A_{U,V} = \{t \in \mathbb{N} \mid F^t(U) \cap V \neq \emptyset\}$ is
additively syndetic in $\mathbb{N}$. -/
def IsSyndeticallyTransitive {S : Type*} [TopologicalSpace S] (F : S → S) : Prop :=
  ∀ U V : Set S, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    Set.IsAddSyndeticSet (Dynamics.hittingTimes F U V)

/-- Definitional unfolding of `IsSyndeticallyTransitive`. -/
lemma isSyndeticallyTransitive_def {S : Type*} [TopologicalSpace S] (F : S → S) :
    IsSyndeticallyTransitive F =
      (∀ U V : Set S, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        Set.IsAddSyndeticSet (Dynamics.hittingTimes F U V)) := rfl

/-- Characterization of `IsSyndeticallyTransitive`. -/
@[simp, grind =]
lemma isSyndeticallyTransitive_iff {S : Type*} [TopologicalSpace S] {F : S → S} :
    IsSyndeticallyTransitive F ↔
      ∀ U V : Set S, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        Set.IsAddSyndeticSet (Dynamics.hittingTimes F U V) := Iff.rfl

private lemma isAddSyndeticSet_nat_iff_nonempty_and_bounded_gap (A : Set ℕ) :
    Set.IsAddSyndeticSet A ↔
      A.Nonempty ∧ ∃ n : ℕ, 0 < n ∧ ∀ t ∈ A, ∃ t' ∈ A, t < t' ∧ t' ≤ t + n := by
  classical
  constructor
  · intro ⟨F, hF⟩
    obtain ⟨t₀, _, ht₀⟩ := hF 0
    have hFne : F.Nonempty := by
      obtain ⟨s, hs, _⟩ := hF 0
      exact ⟨s, hs⟩
    let M := F.max' hFne
    refine ⟨⟨t₀ + 0, ht₀⟩, M + 1, Nat.succ_pos M, fun t ht ↦ ?_⟩
    obtain ⟨s, hs, hsm⟩ := hF (t + 1)
    exact ⟨s + (t + 1), hsm, by omega,
      by have := Finset.le_max' F s hs; omega⟩
  · rintro ⟨⟨t₀, ht₀⟩, n, hn_pos, hgap⟩
    refine ⟨Finset.range (t₀ + n), fun m ↦ ?_⟩
    by_cases hm : m ≤ t₀
    · refine ⟨t₀ - m, Finset.mem_range.mpr (by omega), ?_⟩
      simpa [show t₀ - m + m = t₀ by omega] using ht₀
    · let S := (Finset.range m).filter (· ∈ A)
      have hSne : S.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht₀⟩⟩
      let t₁ := S.max' hSne
      have ht₁_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
      have ht₁_lt : t₁ < m := Finset.mem_range.mp ht₁_mem.1
      obtain ⟨t', ht'A, ht₁_lt_t', ht'_le⟩ := hgap t₁ ht₁_mem.2
      have hm_le_t' : m ≤ t' := by
        by_contra hlt
        have ht'_S : t' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht'A⟩
        have := Finset.le_max' S t' ht'_S
        omega
      refine ⟨t' - m, Finset.mem_range.mpr (by omega), ?_⟩
      simpa [show t' - m + m = t' by omega] using ht'A

/-- Bounded-gap characterization of `IsSyndeticallyTransitive`: every hitting-time set `A_{U,V}` is
nonempty and admits `n > 0` such that every `t ∈ A_{U,V}` is followed by some `t' ∈ A_{U,V}` with
`t < t' ≤ t + n`. -/
theorem isSyndeticallyTransitive_iff_nonempty_and_bounded_gap {S : Type*} [TopologicalSpace S]
    {F : S → S} :
    IsSyndeticallyTransitive F ↔
      ∀ U V : Set S, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        (Dynamics.hittingTimes F U V).Nonempty ∧
          ∃ n : ℕ, 0 < n ∧ ∀ t ∈ Dynamics.hittingTimes F U V,
            ∃ t' ∈ Dynamics.hittingTimes F U V, t < t' ∧ t' ≤ t + n := by
  simp only [isSyndeticallyTransitive_iff, isAddSyndeticSet_nat_iff_nonempty_and_bounded_gap]

/-- A map $F : S \to S$ is strongly transitive if $\bigcup_{t \in \mathbb{N}} F^t(U) = S$ for every
nonempty open set $U \subseteq S$. -/
def IsStronglyTransitive {S : Type*} [TopologicalSpace S] (F : S → S) : Prop :=
  ∀ U : Set S, IsOpen U → U.Nonempty → (⋃ t : ℕ, F^[t] '' U) = Set.univ

/-- Definitional unfolding of `IsStronglyTransitive`. -/
lemma isStronglyTransitive_def {S : Type*} [TopologicalSpace S] (F : S → S) :
    IsStronglyTransitive F =
      (∀ U : Set S, IsOpen U → U.Nonempty → (⋃ t : ℕ, F^[t] '' U) = Set.univ) := rfl

/-- Characterization of `IsStronglyTransitive`. -/
@[simp, grind =]
lemma isStronglyTransitive_iff {S : Type*} [TopologicalSpace S] {F : S → S} :
    IsStronglyTransitive F ↔
      ∀ U : Set S, IsOpen U → U.Nonempty → (⋃ t : ℕ, F^[t] '' U) = Set.univ := Iff.rfl

/-- Elementwise characterization of `IsStronglyTransitive`: every nonempty open `U` hits every
point `y : S` in finitely many steps. -/
lemma isStronglyTransitive_iff_forall_mem {S : Type*} [TopologicalSpace S] {F : S → S} :
    IsStronglyTransitive F ↔
      ∀ U : Set S, IsOpen U → U.Nonempty → ∀ y : S, ∃ x ∈ U, ∃ t : ℕ, F^[t] x = y := by
  simp only [isStronglyTransitive_iff, Set.eq_univ_iff_forall, Set.mem_iUnion, Set.mem_image]
  exact ⟨fun h U hU hUne y ↦ let ⟨t, x, hxU, htx⟩ := h U hU hUne y; ⟨x, hxU, t, htx⟩,
    fun h U hU hUne y ↦ let ⟨x, hxU, t, htx⟩ := h U hU hUne y; ⟨t, x, hxU, htx⟩⟩

/-- Topological mixing is equivalent to finiteness of `ℕ \ A_{U,V}` for all nonempty open sets
`U, V`. -/
theorem isTopologicallyMixing_iff_compl_hittingTimes_finite {S : Type*} [TopologicalSpace S]
    {F : S → S} :
    Dynamics.IsTopologicallyMixing F ↔
      ∀ U V : Set S, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        (Dynamics.hittingTimes F U V)ᶜ.Finite := by
  constructor
  · intro hmix U V hU hUne hV hVne
    obtain ⟨N, hN⟩ := hmix U V hU hUne hV hVne
    refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
    by_contra hnot
    have hge : N ≤ n := Nat.not_lt.mp hnot
    exact hn (hN n hge)
  · intro hfin U V hU hUne hV hVne
    obtain ⟨N, hN⟩ := (hfin U V hU hUne hV hVne).bddAbove
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    by_contra hnot
    have hle : n ≤ N := hN hnot
    omega

/-- Every topologically mixing map is syndetically transitive. -/
theorem isSyndeticallyTransitive_of_isTopologicallyMixing {S : Type*} [TopologicalSpace S]
    {F : S → S} (hmix : Dynamics.IsTopologicallyMixing F) : IsSyndeticallyTransitive F := by
  intro U V hU hUne hV hVne
  obtain ⟨N, hN⟩ := hmix U V hU hUne hV hVne
  exact ⟨{N}, fun m ↦ ⟨N, Finset.mem_singleton_self N, hN (N + m) (Nat.le_add_right N m)⟩⟩

/-- Every strongly transitive map is topologically transitive. -/
theorem IsStronglyTransitive.isTopologicallyTransitive {S : Type*} [TopologicalSpace S]
    {F : S → S} (hstr : IsStronglyTransitive F) : Dynamics.IsTopologicallyTransitive F := by
  intro U V hU hUne _ ⟨v, hv⟩
  have hv_mem : v ∈ ⋃ t : ℕ, F^[t] '' U := by
    rw [hstr U hU hUne]
    exact Set.mem_univ v
  rcases Set.mem_iUnion.mp hv_mem with ⟨t, ht⟩
  exact ⟨t, v, ht, hv⟩

/-- Every syndetically transitive map is topologically transitive. -/
theorem IsSyndeticallyTransitive.isTopologicallyTransitive {S : Type*} [TopologicalSpace S]
    {F : S → S} (hsyn : IsSyndeticallyTransitive F) : Dynamics.IsTopologicallyTransitive F := by
  intro U V hU hUne hV hVne
  obtain ⟨F_fin, hcov⟩ := hsyn U V hU hUne hV hVne
  obtain ⟨t, _, ht⟩ := hcov 0
  rw [add_zero] at ht
  exact ⟨t, ht⟩

end DynamicalProperties

section CylinderCharacterizations

/-- Topological transitivity on `↥X → α` reduces to pairs of cylinders. -/
theorem isTopologicallyTransitive_iff_cylinder {α : Type*} {d : ℕ} [TopologicalSpace α]
    [DiscreteTopology α] {X : Set (Cell d)} {H : (↥X → α) → (↥X → α)} :
    Dynamics.IsTopologicallyTransitive H ↔
      ∀ (c e : ↥X → α) (D E : Finset (Cell d)),
        (D : Set (Cell d)) ⊆ X → (E : Set (Cell d)) ⊆ X →
        ∃ t : ℕ, (H^[t] '' cylinder c (D : Set (Cell d)) ∩
          cylinder e (E : Set (Cell d))).Nonempty := by
  constructor
  · intro htr c e D E hDX hEX
    exact htr (cylinder c (D : Set (Cell d))) (cylinder e (E : Set (Cell d)))
      (isOpen_cylinder c D.finite_toSet) (nonempty_cylinder c _)
      (isOpen_cylinder e E.finite_toSet) (nonempty_cylinder e _)
  · intro hcyl U V hU ⟨c, hcU⟩ hV ⟨e, heV⟩
    obtain ⟨D, hDX, hDU⟩ := exists_cylinder_subset_of_isOpen hU hcU
    obtain ⟨E, hEX, hEV⟩ := exists_cylinder_subset_of_isOpen hV heV
    obtain ⟨t, y, ⟨x, hxD, rfl⟩, hyE⟩ := hcyl c e D E hDX hEX
    exact ⟨t, H^[t] x, ⟨x, hDU hxD, rfl⟩, hEV hyE⟩

/-- Syndetic transitivity on `↥X → α` reduces to pairs of cylinders. -/
theorem isSyndeticallyTransitive_iff_cylinder {α : Type*} {d : ℕ} [TopologicalSpace α]
    [DiscreteTopology α] {X : Set (Cell d)} {H : (↥X → α) → (↥X → α)} :
    IsSyndeticallyTransitive H ↔
      ∀ (c e : ↥X → α) (D E : Finset (Cell d)),
        (D : Set (Cell d)) ⊆ X → (E : Set (Cell d)) ⊆ X →
        Set.IsAddSyndeticSet
          (Dynamics.hittingTimes H (cylinder c (D : Set (Cell d)))
            (cylinder e (E : Set (Cell d)))) := by
  constructor
  · intro hsyn c e D E hDX hEX
    exact hsyn (cylinder c (D : Set (Cell d))) (cylinder e (E : Set (Cell d)))
      (isOpen_cylinder c D.finite_toSet) (nonempty_cylinder c _)
      (isOpen_cylinder e E.finite_toSet) (nonempty_cylinder e _)
  · intro hcyl U V hU ⟨c, hcU⟩ hV ⟨e, heV⟩
    obtain ⟨D, hDX, hDU⟩ := exists_cylinder_subset_of_isOpen hU hcU
    obtain ⟨E, hEX, hEV⟩ := exists_cylinder_subset_of_isOpen hV heV
    exact (hcyl c e D E hDX hEX).mono (Dynamics.hittingTimes_mono hDU hEV)

/-- Strong transitivity on `↥X → α` reduces to cylinders. -/
theorem isStronglyTransitive_iff_cylinder {α : Type*} {d : ℕ} [TopologicalSpace α]
    [DiscreteTopology α] {X : Set (Cell d)} {H : (↥X → α) → (↥X → α)} :
    IsStronglyTransitive H ↔
      ∀ (c y : ↥X → α) (D : Finset (Cell d)), (D : Set (Cell d)) ⊆ X →
        ∃ e ∈ cylinder c (D : Set (Cell d)), ∃ t : ℕ, H^[t] e = y := by
  rw [isStronglyTransitive_iff_forall_mem]
  constructor
  · intro hstr c y D hDX
    exact hstr (cylinder c (D : Set (Cell d))) (isOpen_cylinder c D.finite_toSet)
      (nonempty_cylinder c _) y
  · intro hcyl U hU ⟨c, hcU⟩ y
    obtain ⟨D, hDX, hDU⟩ := exists_cylinder_subset_of_isOpen hU hcU
    obtain ⟨e, heD, t, hte⟩ := hcyl c y D hDX
    exact ⟨e, hDU heD, t, hte⟩

/-- Total transitivity on `↥X → α` reduces to pairs of cylinders. -/
theorem isTotallyTransitive_iff_cylinder {α : Type*} {d : ℕ} [TopologicalSpace α]
    [DiscreteTopology α] {X : Set (Cell d)} {H : (↥X → α) → (↥X → α)} :
    Dynamics.IsTotallyTransitive H ↔
      ∀ n : ℕ, 0 < n → ∀ (c e : ↥X → α) (D E : Finset (Cell d)),
        (D : Set (Cell d)) ⊆ X → (E : Set (Cell d)) ⊆ X →
        ∃ t : ℕ, ((H^[n])^[t] '' cylinder c (D : Set (Cell d)) ∩
          cylinder e (E : Set (Cell d))).Nonempty := by
  simp only [Dynamics.isTotallyTransitive_iff, isTopologicallyTransitive_iff_cylinder]

/-- Topological weak mixing on `↥X → α` reduces to pairs of cylinders. -/
theorem isTopologicallyWeaklyMixing_iff_cylinder {α : Type*} {d : ℕ} [TopologicalSpace α]
    [DiscreteTopology α] {X : Set (Cell d)} {H : (↥X → α) → (↥X → α)} :
    Dynamics.IsTopologicallyWeaklyMixing H ↔
      ∀ (c₁ c₂ e₁ e₂ : ↥X → α) (D₁ D₂ E₁ E₂ : Finset (Cell d)),
        (D₁ : Set (Cell d)) ⊆ X → (D₂ : Set (Cell d)) ⊆ X →
        (E₁ : Set (Cell d)) ⊆ X → (E₂ : Set (Cell d)) ⊆ X →
        ∃ t : ℕ,
          (H^[t] '' cylinder c₁ (D₁ : Set (Cell d)) ∩
            cylinder e₁ (E₁ : Set (Cell d))).Nonempty ∧
          (H^[t] '' cylinder c₂ (D₂ : Set (Cell d)) ∩
            cylinder e₂ (E₂ : Set (Cell d))).Nonempty := by
  have hprod_iter : ∀ t : ℕ, (Prod.map H H)^[t] = Prod.map (H^[t]) (H^[t]) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ', ih, Function.iterate_succ', Prod.map_comp_map]
  constructor
  · intro hwm c₁ c₂ e₁ e₂ D₁ D₂ E₁ E₂ hD₁X hD₂X hE₁X hE₂X
    let U₁ := cylinder c₁ (D₁ : Set (Cell d))
    let U₂ := cylinder c₂ (D₂ : Set (Cell d))
    let V₁ := cylinder e₁ (E₁ : Set (Cell d))
    let V₂ := cylinder e₂ (E₂ : Set (Cell d))
    obtain ⟨t, ⟨y₁, y₂⟩, ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, hxy⟩, hy₁, hy₂⟩ :=
      hwm (U₁ ×ˢ U₂) (V₁ ×ˢ V₂)
        ((isOpen_cylinder c₁ D₁.finite_toSet).prod (isOpen_cylinder c₂ D₂.finite_toSet))
        ((nonempty_cylinder c₁ _).prod (nonempty_cylinder c₂ _))
        ((isOpen_cylinder e₁ E₁.finite_toSet).prod (isOpen_cylinder e₂ E₂.finite_toSet))
        ((nonempty_cylinder e₁ _).prod (nonempty_cylinder e₂ _))
    rw [hprod_iter, Prod.map_apply, Prod.mk.injEq] at hxy
    exact ⟨t, ⟨y₁, ⟨x₁, hx₁, hxy.1⟩, hy₁⟩, ⟨y₂, ⟨x₂, hx₂, hxy.2⟩, hy₂⟩⟩
  · intro hcyl W₁ W₂ hW₁ ⟨⟨c₁, c₂⟩, hc⟩ hW₂ ⟨⟨e₁, e₂⟩, he⟩
    obtain ⟨U₁, U₂, hU₁, hU₂, hc₁, hc₂, hsubU⟩ := isOpen_prod_iff.mp hW₁ c₁ c₂ hc
    obtain ⟨V₁, V₂, hV₁, hV₂, he₁, he₂, hsubV⟩ := isOpen_prod_iff.mp hW₂ e₁ e₂ he
    obtain ⟨D₁, hD₁X, hD₁⟩ := exists_cylinder_subset_of_isOpen hU₁ hc₁
    obtain ⟨D₂, hD₂X, hD₂⟩ := exists_cylinder_subset_of_isOpen hU₂ hc₂
    obtain ⟨E₁, hE₁X, hE₁⟩ := exists_cylinder_subset_of_isOpen hV₁ he₁
    obtain ⟨E₂, hE₂X, hE₂⟩ := exists_cylinder_subset_of_isOpen hV₂ he₂
    obtain ⟨t, ⟨y₁, ⟨x₁, hx₁, hy₁_eq⟩, hy₁⟩, ⟨y₂, ⟨x₂, hx₂, hy₂_eq⟩, hy₂⟩⟩ :=
      hcyl c₁ c₂ e₁ e₂ D₁ D₂ E₁ E₂ hD₁X hD₂X hE₁X hE₂X
    refine ⟨t, (y₁, y₂), ⟨(x₁, x₂), hsubU ⟨hD₁ hx₁, hD₂ hx₂⟩, ?_⟩, hsubV ⟨hE₁ hy₁, hE₂ hy₂⟩⟩
    rw [hprod_iter, Prod.map_apply, hy₁_eq, hy₂_eq]

/-- Topological mixing on `↥X → α` reduces to pairs of cylinders. -/
theorem isTopologicallyMixing_iff_cylinder {α : Type*} {d : ℕ} [TopologicalSpace α]
    [DiscreteTopology α] {X : Set (Cell d)} {H : (↥X → α) → (↥X → α)} :
    Dynamics.IsTopologicallyMixing H ↔
      ∀ (c e : ↥X → α) (D E : Finset (Cell d)),
        (D : Set (Cell d)) ⊆ X → (E : Set (Cell d)) ⊆ X →
        ∃ N : ℕ, ∀ t ≥ N,
          (H^[t] '' cylinder c (D : Set (Cell d)) ∩ cylinder e (E : Set (Cell d))).Nonempty := by
  constructor
  · intro hmix c e D E hDX hEX
    exact hmix (cylinder c (D : Set (Cell d))) (cylinder e (E : Set (Cell d)))
      (isOpen_cylinder c D.finite_toSet) (nonempty_cylinder c _)
      (isOpen_cylinder e E.finite_toSet) (nonempty_cylinder e _)
  · intro hcyl U V hU ⟨c, hcU⟩ hV ⟨e, heV⟩
    obtain ⟨D, hDX, hDU⟩ := exists_cylinder_subset_of_isOpen hU hcU
    obtain ⟨E, hEX, hEV⟩ := exists_cylinder_subset_of_isOpen hV heV
    obtain ⟨N, hN⟩ := hcyl c e D E hDX hEX
    refine ⟨N, fun t ht ↦ ?_⟩
    obtain ⟨y, ⟨x, hxD, rfl⟩, hyE⟩ := hN t ht
    exact ⟨H^[t] x, ⟨x, hDU hxD, rfl⟩, hEV hyE⟩

/-- Minimality on `↥X → α` holds iff the forward orbit of every configuration meets every cylinder.
-/
theorem isMinimalMap_iff_cylinder {α : Type*} {d : ℕ} [TopologicalSpace α] [DiscreteTopology α]
    {X : Set (Cell d)} {H : (↥X → α) → (↥X → α)} :
    Dynamics.IsMinimalMap H ↔
      ∀ (c e : ↥X → α) (D : Finset (Cell d)), (D : Set (Cell d)) ⊆ X →
        ∃ t : ℕ, H^[t] c ∈ cylinder e (D : Set (Cell d)) := by
  constructor
  · intro hmin c e D hDX
    obtain ⟨_, hmem, ⟨t, rfl⟩⟩ :=
      (Dynamics.isTransitivePoint_iff.mp (hmin c)).inter_open_nonempty
        (cylinder e (D : Set (Cell d))) (isOpen_cylinder e D.finite_toSet) (nonempty_cylinder e _)
    exact ⟨t, hmem⟩
  · intro hcyl c
    rw [Dynamics.isTransitivePoint_iff, dense_iff_inter_open]
    intro V hV ⟨e, heV⟩
    obtain ⟨D, hDX, hDV⟩ := exists_cylinder_subset_of_isOpen hV heV
    obtain ⟨t, ht⟩ := hcyl c e D hDX
    exact ⟨H^[t] c, hDV ht, t, rfl⟩

/-- When `d > 0`, the full cell lattice `Set.univ : Set (Cell d)` is infinite. -/
theorem infinite_univ_cell {d : ℕ} [NeZero d] : (Set.univ : Set (Cell d)).Infinite := by
  let f : ℤ → Cell d := fun k _ ↦ k
  have hf : Function.Injective f := fun k₁ k₂ h ↦ congrFun h ⟨0, NeZero.pos d⟩
  exact Set.infinite_univ_iff.mpr (Infinite.of_injective f hf)

/-- For any topologically transitive map on `↥X → α` where `X` is infinite and `α` has at least
two elements, every cylinder `cylinder c D` contains some `e` that returns to `cylinder c D` at a
strictly positive iterate `n > 0`. -/
theorem exists_pos_mem_cylinder_iterate_of_isTopologicallyTransitive {α : Type*} {d : ℕ}
    [TopologicalSpace α] [DiscreteTopology α] [Nontrivial α] {X : Set (Cell d)}
    (hX : X.Infinite) {H : (↥X → α) → (↥X → α)} (htr : Dynamics.IsTopologicallyTransitive H)
    (c : ↥X → α) (D : Finset (Cell d)) :
    ∃ e ∈ cylinder c (D : Set (Cell d)), ∃ n : ℕ, 0 < n ∧
      H^[n] e ∈ cylinder c (D : Set (Cell d)) := by
  classical
  obtain ⟨x₀, hx₀X, hx₀D⟩ := (hX.sdiff D.finite_toSet).nonempty
  obtain ⟨a, ha⟩ := exists_ne (c ⟨x₀, hx₀X⟩)
  let c' : ↥X → α := fun y ↦ if y.1 = x₀ then a else c y
  let D' : Finset (Cell d) := insert x₀ D
  have hsub1 : cylinder c (D' : Set (Cell d)) ⊆ cylinder c (D : Set (Cell d)) :=
    cylinder_mono c (Finset.coe_subset.mpr (Finset.subset_insert x₀ D))
  have hsub2 : cylinder c' (D' : Set (Cell d)) ⊆ cylinder c (D : Set (Cell d)) := by
    intro f hf y hyD
    have hyD' : y.1 ∈ (D' : Set (Cell d)) :=
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hyD))
    have hy_ne : y.1 ≠ x₀ := fun heq ↦ hx₀D (heq ▸ hyD)
    rw [mem_cylinder_iff.mp hf y hyD']
    exact ite_eq_right hy_ne
  obtain ⟨n, _, ⟨e, he1, rfl⟩, he2⟩ :=
    htr (cylinder c (D' : Set (Cell d))) (cylinder c' (D' : Set (Cell d)))
      (isOpen_cylinder c D'.finite_toSet) (nonempty_cylinder c _)
      (isOpen_cylinder c' D'.finite_toSet) (nonempty_cylinder c' _)
  have hx₀D' : x₀ ∈ (D' : Set (Cell d)) := Finset.mem_coe.mpr (Finset.mem_insert_self x₀ D)
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn_eq
    have h1 := mem_cylinder_iff.mp he1 ⟨x₀, hx₀X⟩ hx₀D'
    have h2 := mem_cylinder_iff.mp he2 ⟨x₀, hx₀X⟩ hx₀D'
    simp only [Function.iterate_zero_apply, c', ite_eq_left rfl] at h1 h2
    exact ha (h1.symm.trans h2).symm
  exact ⟨e, hsub1 he1, n, hn_pos, hsub2 he2⟩

end CylinderCharacterizations

section ConjugacyBridges

private lemma semiconj_symm_of_homeomorph {S₁ S₂ : Type*} [TopologicalSpace S₁]
    [TopologicalSpace S₂] {e : S₁ ≃ₜ S₂} {F₁ : S₁ → S₁} {F₂ : S₂ → S₂}
    (hconj : Function.Semiconj e F₁ F₂) : Function.Semiconj e.symm F₂ F₁ := fun y ↦
  e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])

private lemma isTopologicallyTransitive_of_homeomorph {S₁ S₂ : Type*} [TopologicalSpace S₁]
    [TopologicalSpace S₂] {e : S₁ ≃ₜ S₂} {F₁ : S₁ → S₁} {F₂ : S₂ → S₂}
    (hconj : Function.Semiconj e F₁ F₂) (htr : Dynamics.IsTopologicallyTransitive F₁) :
    Dynamics.IsTopologicallyTransitive F₂ := by
  intro U V hU ⟨u, hu⟩ hV ⟨v, hv⟩
  obtain ⟨t, y, ⟨x, hx, hfx⟩, hy⟩ := htr (e ⁻¹' U) (e ⁻¹' V)
    (hU.preimage e.continuous) ⟨e.symm u, by simpa⟩
    (hV.preimage e.continuous) ⟨e.symm v, by simpa⟩
  exact ⟨t, e y, ⟨e x, hx, by rw [← hconj.iterate_right t x, hfx]⟩, hy⟩

/-- Topological transitivity is invariant under conjugacy by a homeomorphism. -/
theorem isTopologicallyTransitive_iff_of_homeomorph {S₁ S₂ : Type*} [TopologicalSpace S₁]
    [TopologicalSpace S₂] {e : S₁ ≃ₜ S₂} {F₁ : S₁ → S₁} {F₂ : S₂ → S₂}
    (hconj : Function.Semiconj e F₁ F₂) :
    Dynamics.IsTopologicallyTransitive F₁ ↔ Dynamics.IsTopologicallyTransitive F₂ :=
  ⟨isTopologicallyTransitive_of_homeomorph hconj,
    isTopologicallyTransitive_of_homeomorph (semiconj_symm_of_homeomorph hconj)⟩

private lemma hittingTimes_preimage_homeomorph {S₁ S₂ : Type*} [TopologicalSpace S₁]
    [TopologicalSpace S₂] {e : S₁ ≃ₜ S₂} {F₁ : S₁ → S₁} {F₂ : S₂ → S₂}
    (hconj : Function.Semiconj e F₁ F₂) (U V : Set S₂) :
    Dynamics.hittingTimes F₁ (e ⁻¹' U) (e ⁻¹' V) = Dynamics.hittingTimes F₂ U V := by
  ext t
  simp only [Dynamics.mem_hittingTimes_iff]
  constructor
  · rintro ⟨y, ⟨x, hx, hfx⟩, hy⟩
    exact ⟨e y, ⟨e x, hx, by rw [← hconj.iterate_right t x, hfx]⟩, hy⟩
  · rintro ⟨y, ⟨x, hx, hfx⟩, hy⟩
    refine ⟨e.symm y, ⟨e.symm x, by simpa, ?_⟩, by simpa⟩
    rw [← (semiconj_symm_of_homeomorph hconj).iterate_right t x, hfx]

private lemma isSyndeticallyTransitive_of_homeomorph {S₁ S₂ : Type*} [TopologicalSpace S₁]
    [TopologicalSpace S₂] {e : S₁ ≃ₜ S₂} {F₁ : S₁ → S₁} {F₂ : S₂ → S₂}
    (hconj : Function.Semiconj e F₁ F₂) (hsyn : IsSyndeticallyTransitive F₁) :
    IsSyndeticallyTransitive F₂ := by
  intro U V hU ⟨u, hu⟩ hV ⟨v, hv⟩
  rw [← hittingTimes_preimage_homeomorph hconj U V]
  exact hsyn (e ⁻¹' U) (e ⁻¹' V) (hU.preimage e.continuous) ⟨e.symm u, by simpa⟩
    (hV.preimage e.continuous) ⟨e.symm v, by simpa⟩

/-- Syndetic transitivity is invariant under conjugacy by a homeomorphism. -/
theorem isSyndeticallyTransitive_iff_of_homeomorph {S₁ S₂ : Type*} [TopologicalSpace S₁]
    [TopologicalSpace S₂] {e : S₁ ≃ₜ S₂} {F₁ : S₁ → S₁} {F₂ : S₂ → S₂}
    (hconj : Function.Semiconj e F₁ F₂) :
    IsSyndeticallyTransitive F₁ ↔ IsSyndeticallyTransitive F₂ :=
  ⟨isSyndeticallyTransitive_of_homeomorph hconj,
    isSyndeticallyTransitive_of_homeomorph (semiconj_symm_of_homeomorph hconj)⟩

private lemma isStronglyTransitive_of_homeomorph {S₁ S₂ : Type*} [TopologicalSpace S₁]
    [TopologicalSpace S₂] {e : S₁ ≃ₜ S₂} {F₁ : S₁ → S₁} {F₂ : S₂ → S₂}
    (hconj : Function.Semiconj e F₁ F₂) (hstr : IsStronglyTransitive F₁) :
    IsStronglyTransitive F₂ := by
  rw [isStronglyTransitive_iff_forall_mem] at hstr ⊢
  intro U hU ⟨u, hu⟩ y
  obtain ⟨x, hx, t, htx⟩ := hstr (e ⁻¹' U) (hU.preimage e.continuous) ⟨e.symm u, by simpa⟩
    (e.symm y)
  refine ⟨e x, hx, t, ?_⟩
  rw [← hconj.iterate_right t x, htx, e.apply_symm_apply]

/-- Strong transitivity is invariant under conjugacy by a homeomorphism. -/
theorem isStronglyTransitive_iff_of_homeomorph {S₁ S₂ : Type*} [TopologicalSpace S₁]
    [TopologicalSpace S₂] {e : S₁ ≃ₜ S₂} {F₁ : S₁ → S₁} {F₂ : S₂ → S₂}
    (hconj : Function.Semiconj e F₁ F₂) :
    IsStronglyTransitive F₁ ↔ IsStronglyTransitive F₂ :=
  ⟨isStronglyTransitive_of_homeomorph hconj,
    isStronglyTransitive_of_homeomorph (semiconj_symm_of_homeomorph hconj)⟩

/-- Total transitivity is invariant under conjugacy by a homeomorphism. -/
theorem isTotallyTransitive_iff_of_homeomorph {S₁ S₂ : Type*} [TopologicalSpace S₁]
    [TopologicalSpace S₂] {e : S₁ ≃ₜ S₂} {F₁ : S₁ → S₁} {F₂ : S₂ → S₂}
    (hconj : Function.Semiconj e F₁ F₂) :
    Dynamics.IsTotallyTransitive F₁ ↔ Dynamics.IsTotallyTransitive F₂ := by
  simp only [Dynamics.isTotallyTransitive_iff]
  exact forall₂_congr fun n _ ↦ isTopologicallyTransitive_iff_of_homeomorph (hconj.iterate_right n)

/-- Topological weak mixing is invariant under conjugacy by a homeomorphism. -/
theorem isTopologicallyWeaklyMixing_iff_of_homeomorph {S₁ S₂ : Type*} [TopologicalSpace S₁]
    [TopologicalSpace S₂] {e : S₁ ≃ₜ S₂} {F₁ : S₁ → S₁} {F₂ : S₂ → S₂}
    (hconj : Function.Semiconj e F₁ F₂) :
    Dynamics.IsTopologicallyWeaklyMixing F₁ ↔ Dynamics.IsTopologicallyWeaklyMixing F₂ := by
  let ee : S₁ × S₁ ≃ₜ S₂ × S₂ := e.prodCongr e
  have hprod : Function.Semiconj ee (Prod.map F₁ F₁) (Prod.map F₂ F₂) := by
    rintro ⟨x, y⟩
    exact Prod.ext (hconj x) (hconj y)
  exact isTopologicallyTransitive_iff_of_homeomorph hprod

private lemma isTopologicallyMixing_of_homeomorph {S₁ S₂ : Type*} [TopologicalSpace S₁]
    [TopologicalSpace S₂] {e : S₁ ≃ₜ S₂} {F₁ : S₁ → S₁} {F₂ : S₂ → S₂}
    (hconj : Function.Semiconj e F₁ F₂) (hmix : Dynamics.IsTopologicallyMixing F₁) :
    Dynamics.IsTopologicallyMixing F₂ := by
  intro U V hU ⟨u, hu⟩ hV ⟨v, hv⟩
  obtain ⟨N, hN⟩ := hmix (e ⁻¹' U) (e ⁻¹' V)
    (hU.preimage e.continuous) ⟨e.symm u, by simpa⟩
    (hV.preimage e.continuous) ⟨e.symm v, by simpa⟩
  refine ⟨N, fun t ht ↦ ?_⟩
  obtain ⟨y, ⟨x, hx, hfx⟩, hy⟩ := hN t ht
  exact ⟨e y, ⟨e x, hx, by rw [← hconj.iterate_right t x, hfx]⟩, hy⟩

/-- Topological mixing is invariant under conjugacy by a homeomorphism. -/
theorem isTopologicallyMixing_iff_of_homeomorph {S₁ S₂ : Type*} [TopologicalSpace S₁]
    [TopologicalSpace S₂] {e : S₁ ≃ₜ S₂} {F₁ : S₁ → S₁} {F₂ : S₂ → S₂}
    (hconj : Function.Semiconj e F₁ F₂) :
    Dynamics.IsTopologicallyMixing F₁ ↔ Dynamics.IsTopologicallyMixing F₂ :=
  ⟨isTopologicallyMixing_of_homeomorph hconj,
    isTopologicallyMixing_of_homeomorph (semiconj_symm_of_homeomorph hconj)⟩

private lemma isMinimalMap_of_homeomorph {S₁ S₂ : Type*} [TopologicalSpace S₁]
    [TopologicalSpace S₂] {e : S₁ ≃ₜ S₂} {F₁ : S₁ → S₁} {F₂ : S₂ → S₂}
    (hconj : Function.Semiconj e F₁ F₂) (hmin : Dynamics.IsMinimalMap F₁) :
    Dynamics.IsMinimalMap F₂ := by
  intro y
  rw [Dynamics.isTransitivePoint_iff, dense_iff_inter_open]
  intro V hV ⟨z, hzV⟩
  obtain ⟨_, hmem, ⟨t, rfl⟩⟩ :=
    (Dynamics.isTransitivePoint_iff.mp (hmin (e.symm y))).inter_open_nonempty
      (e ⁻¹' V) (hV.preimage e.continuous) ⟨e.symm z, by simpa⟩
  refine ⟨F₂^[t] y, ?_, t, rfl⟩
  have hcomp : e (F₁^[t] (e.symm y)) = F₂^[t] y := by
    rw [hconj.iterate_right t (e.symm y), e.apply_symm_apply]
  simpa [hcomp] using hmem

/-- Minimality (`Dynamics.IsMinimalMap`) is invariant under conjugacy by a homeomorphism. -/
theorem isMinimalMap_iff_of_homeomorph {S₁ S₂ : Type*} [TopologicalSpace S₁] [TopologicalSpace S₂]
    {e : S₁ ≃ₜ S₂} {F₁ : S₁ → S₁} {F₂ : S₂ → S₂} (hconj : Function.Semiconj e F₁ F₂) :
    Dynamics.IsMinimalMap F₁ ↔ Dynamics.IsMinimalMap F₂ :=
  ⟨isMinimalMap_of_homeomorph hconj, isMinimalMap_of_homeomorph (semiconj_symm_of_homeomorph hconj)⟩

private lemma equicontinuous_iterate_of_homeomorph_compactSpace {S₁ S₂ : Type*}
    [PseudoMetricSpace S₁] [CompactSpace S₁] [PseudoMetricSpace S₂] [CompactSpace S₂]
    {e : S₁ ≃ₜ S₂} {F₁ : S₁ → S₁} {F₂ : S₂ → S₂} (hconj : Function.Semiconj e F₁ F₂)
    (heq : Equicontinuous (fun n : ℕ ↦ F₁^[n])) : Equicontinuous (fun n : ℕ ↦ F₂^[n]) := by
  have hunif : UniformEquicontinuous (fun n : ℕ ↦ F₁^[n]) :=
    CompactSpace.uniformEquicontinuous_of_equicontinuous heq
  have he_uc : UniformContinuous e := CompactSpace.uniformContinuous_of_continuous e.continuous
  have he_symm_uc : UniformContinuous e.symm :=
    CompactSpace.uniformContinuous_of_continuous e.symm.continuous
  refine (Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦ ?_).equicontinuous
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp he_uc ε hε
  obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.uniformEquicontinuous_iff.mp hunif η hη_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp he_symm_uc δ' hδ'_pos
  refine ⟨δ, hδ_pos, fun x y hxy n ↦ ?_⟩
  have hstep := hη (hδ' (e.symm x) (e.symm y) (hδ hxy) n)
  rwa [hconj.iterate_right n (e.symm x), hconj.iterate_right n (e.symm y),
    e.apply_symm_apply, e.apply_symm_apply] at hstep

/-- Iterate equicontinuity is invariant under conjugacy by a homeomorphism between compact
pseudometric spaces. -/
theorem equicontinuous_iterate_iff_of_homeomorph_compactSpace {S₁ S₂ : Type*}
    [PseudoMetricSpace S₁] [CompactSpace S₁] [PseudoMetricSpace S₂] [CompactSpace S₂]
    {e : S₁ ≃ₜ S₂} {F₁ : S₁ → S₁} {F₂ : S₂ → S₂} (hconj : Function.Semiconj e F₁ F₂) :
    Equicontinuous (fun n : ℕ ↦ F₁^[n]) ↔ Equicontinuous (fun n : ℕ ↦ F₂^[n]) :=
  ⟨equicontinuous_iterate_of_homeomorph_compactSpace hconj,
    equicontinuous_iterate_of_homeomorph_compactSpace (semiconj_symm_of_homeomorph hconj)⟩

end ConjugacyBridges

end Papers.arxiv_2605_22762
