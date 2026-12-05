module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Cocke, Mark L. Lewis, and
   Ryan McCulloch, "The category of centralizer lattices of groups", arXiv:2605.14095 (v1),
   https://arxiv.org/abs/2605.14095. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2605_14095.Defs

/-!
# Central-Kernel Criterion, Single Non-Commutator Quotients, and the Semidirect Quotient onto $Q_8$

This module formalizes the first part of Section 4 (`\label{sec: applications}`), Theorem C
(`\label{prevtheorem: iff}`), the single non-commutator quotient application from Section 1, and
the order-$16$ semidirect-product quotient onto $Q_8$ (`\label{fig:example}`) of William Cocke,
Mark L. Lewis, and Ryan McCulloch, *"The category of centralizer lattices of groups"*
(`arXiv:2605.14095v1`), over arbitrary groups under standard Lean axioms:

- **Right cancellation of centralizer-respecting homomorphisms** (`\label{lem: cancellation}`):
  for $\phi : G \to H$ centralizer-respecting and $\psi : H \to K$ surjective, $\psi \circ \phi$ is
  centralizer-respecting if and only if $\psi$ is centralizer-respecting.
- **Central kernel vs. centralizer lattice isomorphism**: for a centralizer-respecting homomorphism
  $\phi : G \to H$, $\ker(\phi) \le Z(G)$ if and only if the induced centralizer lattice
  homomorphism $\mathcal{C}_\phi : \mathcal{C}(G) \to \mathcal{C}(H)$ is bijective (equivalently,
  underlies a `CentralizerLatticeIso G H`).
- **Commutator criterion for central-kernel surjections** (`\label{prevtheorem: iff}`): for a
  surjective homomorphism $\phi : G \to K$ with $\ker(\phi) \le Z(G)$, $\phi$ is
  centralizer-respecting if and only if $\ker(\phi)$ contains no nontrivial commutators (under both
  $[x, y] = x y x^{-1} y^{-1}$ and $[x, y] = x^{-1} y^{-1} x y$ conventions), in which case
  $\mathcal{C}_\phi$ upgrades to a centralizer lattice isomorphism $\mathcal{C}(G) \simeq
  \mathcal{C}(K)$, together with quotient-group specializations on $G \to G / Z$.
- **Groups with a unique non-commutator**: if $g \in G$ is the unique element not expressible as a
  commutator (`IsUniqueNonCommutator`), then $g \neq 1$, $g \in Z(G)$, $g^2 = 1$,
  $\langle g \rangle \trianglelefteq G$, and $G \to G / \langle g \rangle$ is
  centralizer-respecting and induces $\mathcal{C}(G) \simeq \mathcal{C}(G / \langle g \rangle)$.
- **Concrete non-isomorphism witness onto $Q_8$** (`\label{fig:example}`): the order-$16$
  non-abelian semidirect product `FigThreeGroup` ($(\mathbb{Z}/4\mathbb{Z}) \rtimes
  (\mathbb{Z}/4\mathbb{Z})$ acting by inversion) and nontrivial central subgroup `figThreeKernel`
  ($\langle x^2 y^2 \rangle$) yield a non-injective centralizer-respecting quotient homomorphism
  whose quotient is isomorphic to `QuaternionGroup 2` ($Q_8$), inducing a centralizer lattice
  isomorphism $\mathcal{C}(G) \simeq \mathcal{C}(Q_8)$.

## Main declarations

- `IsCentralizerRespecting.of_comp`,
  `IsCentralizerRespecting.comp_iff_of_surjective`.
- `IsCentralizerRespecting.bijective_centralizerLatticeHom_of_ker_le_center`,
  `IsCentralizerRespecting.ker_le_center_of_injective_centralizerLatticeHom`,
  `IsCentralizerRespecting.ker_le_center_iff_bijective_centralizerLatticeHom`,
  `IsCentralizerRespecting.centralizerLatticeIsoOfKerLeCenter`,
  `IsCentralizerRespecting.ker_le_center_iff_exists_centralizerLatticeIso`.
- `forall_commutatorElement_mem_eq_one_iff_inv_commutator`,
  `isCentralizerRespecting_of_ker_commutator_eq_one`,
  `isCentralizerRespecting_iff_ker_commutator_eq_one`,
  `isCentralizerRespecting_iff_ker_inv_commutator_eq_one`,
  `centralizerLatticeIsoOfSurjectiveOfKerLeCenter`,
  `isCentralizerRespecting_quotientMk'_of_le_center`,
  `quotientCentralizerLatticeIsoOfLeCenter`.
- `IsUniqueNonCommutator`, `IsUniqueNonCommutator.ne_one`,
  `IsUniqueNonCommutator.mem_center`, `IsUniqueNonCommutator.sq_eq_one`,
  `IsUniqueNonCommutator.zpowers_le_center`, `IsUniqueNonCommutator.normal_zpowers`,
  `IsUniqueNonCommutator.mem_zpowers_eq_one_or_self`,
  `IsUniqueNonCommutator.isCentralizerRespecting_mk'`,
  `IsUniqueNonCommutator.centralizerLatticeIso`.
- `invAct`, `FigThreeGroup`, `figThreeKernel`, `FigThreeGroup.nat_card`,
  `FigThreeGroup.not_isMulCommutative`, `FigThreeGroup.figThreeKernel_ne_bot`,
  `FigThreeGroup.figThreeKernel_le_center`, `FigThreeGroup.instNormalFigThreeKernel`,
  `FigThreeGroup.commutatorElement_eq_one_of_mem_figThreeKernel`,
  `FigThreeGroup.isCentralizerRespecting_mk'_figThreeKernel`,
  `FigThreeGroup.not_injective_mk'_figThreeKernel`, `FigThreeGroup.toQuaternionHom`,
  `FigThreeGroup.ker_toQuaternionHom`, `FigThreeGroup.quotientFigThreeKernelMulEquiv`,
  `FigThreeGroup.centralizerLatticeIsoQuaternion`,
  `FigThreeGroup.nonempty_centralizerLatticeIso_quaternion`.

## Source correspondence

- `main.tex` (`\label{lem: cancellation}`, Lemma 4.1):
  `IsCentralizerRespecting.of_comp`,
  `IsCentralizerRespecting.comp_iff_of_surjective`.
- `main.tex` (Section 4, Lemma 4.2):
  `IsCentralizerRespecting.bijective_centralizerLatticeHom_of_ker_le_center`,
  `IsCentralizerRespecting.ker_le_center_of_injective_centralizerLatticeHom`,
  `IsCentralizerRespecting.ker_le_center_iff_bijective_centralizerLatticeHom`,
  `IsCentralizerRespecting.centralizerLatticeIsoOfKerLeCenter`,
  `IsCentralizerRespecting.ker_le_center_iff_exists_centralizerLatticeIso`.
- `main.tex` (`\label{prevtheorem: iff}`, Theorem C):
  `forall_commutatorElement_mem_eq_one_iff_inv_commutator`,
  `isCentralizerRespecting_of_ker_commutator_eq_one`,
  `isCentralizerRespecting_iff_ker_commutator_eq_one`,
  `isCentralizerRespecting_iff_ker_inv_commutator_eq_one`,
  `centralizerLatticeIsoOfSurjectiveOfKerLeCenter`,
  `isCentralizerRespecting_quotientMk'_of_le_center`,
  `quotientCentralizerLatticeIsoOfLeCenter`.
- `main.tex` (Section 1, lines 114–115, Hatem–Siniora / Skresanov
  single non-commutator application):
  `IsUniqueNonCommutator`, `IsUniqueNonCommutator.ne_one`,
  `IsUniqueNonCommutator.mem_center`, `IsUniqueNonCommutator.sq_eq_one`,
  `IsUniqueNonCommutator.normal_zpowers`,
  `IsUniqueNonCommutator.isCentralizerRespecting_mk'`,
  `IsUniqueNonCommutator.centralizerLatticeIso`.
- `main.tex` (`\label{fig:example}`) and
  `hom_example.tex`:
  `invAct`, `FigThreeGroup`, `figThreeKernel`, `FigThreeGroup.nat_card`,
  `FigThreeGroup.not_isMulCommutative`, `FigThreeGroup.figThreeKernel_ne_bot`,
  `FigThreeGroup.figThreeKernel_le_center`,
  `FigThreeGroup.commutatorElement_eq_one_of_mem_figThreeKernel`,
  `FigThreeGroup.isCentralizerRespecting_mk'_figThreeKernel`,
  `FigThreeGroup.not_injective_mk'_figThreeKernel`,
  `FigThreeGroup.quotientFigThreeKernelMulEquiv`,
  `FigThreeGroup.centralizerLatticeIsoQuaternion`,
  `FigThreeGroup.nonempty_centralizerLatticeIso_quaternion`.
-/

namespace Papers.arxiv_2605_14095

@[expose] public section

open Subgroup
open scoped commutatorElement

/-! ### 1. Right Cancellation of Centralizer-Respecting Homomorphisms -/

section Cancellation

variable {G H K : Type*} [Group G] [Group H] [Group K] {ϕ : G →* H} {ψ : H →* K}

/-- **Right cancellation of centralizer-respecting homomorphisms**: if $\phi : G \to H$ is
centralizer-respecting, $\psi : H \to K$ is surjective, and $\psi \circ \phi$ is
centralizer-respecting, then $\psi$ is centralizer-respecting. -/
theorem IsCentralizerRespecting.of_comp (hϕ : IsCentralizerRespecting ϕ)
    (hψ : Function.Surjective ψ) (hcomp : IsCentralizerRespecting (ψ.comp ϕ)) :
    IsCentralizerRespecting ψ := by
  refine isCentralizerRespecting_iff.mpr ⟨hψ, fun A ↦ ?_⟩
  have hmap : (A.comap ϕ).map ϕ = A :=
    Subgroup.map_comap_eq_self_of_surjective hϕ.surjective A
  calc (Subgroup.centralizer (A : Set H)).map ψ
      = (Subgroup.centralizer (((A.comap ϕ).map ϕ : Subgroup H) : Set H)).map ψ := by
          rw [hmap]
    _ = ((Subgroup.centralizer ((A.comap ϕ : Subgroup G) : Set G)).map ϕ).map ψ := by
          rw [hϕ.map_centralizer_subgroup]
    _ = (Subgroup.centralizer ((A.comap ϕ : Subgroup G) : Set G)).map (ψ.comp ϕ) := by
          rw [Subgroup.map_map]
    _ = Subgroup.centralizer (((A.comap ϕ).map (ψ.comp ϕ) : Subgroup K) : Set K) :=
          hcomp.map_centralizer_subgroup (A.comap ϕ)
    _ = Subgroup.centralizer ((A.map ψ : Subgroup K) : Set K) := by
          rw [← Subgroup.map_map, hmap]

/-- Given a centralizer-respecting homomorphism $\phi : G \to H$ and a surjective homomorphism
$\psi : H \to K$, the composite $\psi \circ \phi$ is centralizer-respecting if and only if $\psi$
is centralizer-respecting. -/
theorem IsCentralizerRespecting.comp_iff_of_surjective (hϕ : IsCentralizerRespecting ϕ)
    (hψ : Function.Surjective ψ) :
    IsCentralizerRespecting (ψ.comp ϕ) ↔ IsCentralizerRespecting ψ :=
  ⟨hϕ.of_comp hψ, fun h ↦ h.comp hϕ⟩

end Cancellation

/-! ### 2. Central Kernel vs. Centralizer Lattice Isomorphism -/

namespace IsCentralizerRespecting

section CentralKernelIso

variable {G H : Type*} [Group G] [Group H] {ϕ : G →* H}

/-- If $\phi : G \to H$ is centralizer-respecting and $\ker(\phi) \le Z(G)$, then the induced
centralizer lattice homomorphism $\mathcal{C}_\phi : \mathcal{C}(G) \to \mathcal{C}(H)$ is
bijective. -/
theorem bijective_centralizerLatticeHom_of_ker_le_center (hϕ : IsCentralizerRespecting ϕ)
    (hker : ϕ.ker ≤ Subgroup.center G) :
    Function.Bijective hϕ.centralizerLatticeHom := by
  refine ⟨fun C₁ C₂ hEq ↦ ?_, fun D ↦ ?_⟩
  · apply CentralizerLattice.toSubgroup_injective
    have hmap : C₁.toSubgroup.map ϕ = C₂.toSubgroup.map ϕ := by
      simpa only [toSubgroup_centralizerLatticeHom_apply] using
        congrArg CentralizerLattice.toSubgroup hEq
    have hker₁ : ϕ.ker ≤ C₁.toSubgroup := hker.trans (CentralizerLattice.center_le_toSubgroup C₁)
    have hker₂ : ϕ.ker ≤ C₂.toSubgroup := hker.trans (CentralizerLattice.center_le_toSubgroup C₂)
    calc C₁.toSubgroup
        = (C₁.toSubgroup.map ϕ).comap ϕ := (Subgroup.comap_map_eq_self hker₁).symm
      _ = (C₂.toSubgroup.map ϕ).comap ϕ := by rw [hmap]
      _ = C₂.toSubgroup := Subgroup.comap_map_eq_self hker₂
  · obtain ⟨B, rfl⟩ := CentralizerLattice.exists_ofSubgroup D
    refine ⟨CentralizerLattice.ofSubgroup (B.comap ϕ), ?_⟩
    rw [hϕ.centralizerLatticeHom_ofSubgroup,
      Subgroup.map_comap_eq_self_of_surjective hϕ.surjective B]

/-- If $\phi : G \to H$ is centralizer-respecting and $\mathcal{C}_\phi : \mathcal{C}(G) \to
\mathcal{C}(H)$ is injective, then $\ker(\phi) \le Z(G)$. -/
theorem ker_le_center_of_injective_centralizerLatticeHom (hϕ : IsCentralizerRespecting ϕ)
    (hinj : Function.Injective hϕ.centralizerLatticeHom) :
    ϕ.ker ≤ Subgroup.center G := by
  have hker_map : ϕ.ker.map ϕ = ⊥ :=
    le_bot_iff.mp (Subgroup.map_le_iff_le_comap.mpr le_rfl)
  have htop : hϕ.centralizerLatticeHom (CentralizerLattice.ofSubgroup ϕ.ker) =
      hϕ.centralizerLatticeHom ⊤ := by
    rw [hϕ.centralizerLatticeHom_ofSubgroup, hker_map, hϕ.centralizerLatticeHom_top]
    apply CentralizerLattice.toSubgroup_injective
    rw [CentralizerLattice.toSubgroup_ofSubgroup, CentralizerLattice.toSubgroup_top,
      Subgroup.coe_bot, Subgroup.centralizer_eq_top_iff_subset]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact Subgroup.one_mem _
  have hC : CentralizerLattice.ofSubgroup ϕ.ker = ⊤ := hinj htop
  have hcent : Subgroup.centralizer (ϕ.ker : Set G) = ⊤ := by
    simpa only [CentralizerLattice.toSubgroup_ofSubgroup, CentralizerLattice.toSubgroup_top] using
      congrArg CentralizerLattice.toSubgroup hC
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro g
  have hg : g ∈ Subgroup.centralizer (ϕ.ker : Set G) := by
    rw [hcent]
    exact Subgroup.mem_top g
  exact (Subgroup.mem_centralizer_iff.mp hg x hx).symm

/-- For a centralizer-respecting homomorphism $\phi : G \to H$, the kernel $\ker(\phi)$ is central
if and only if the induced centralizer lattice homomorphism $\mathcal{C}_\phi$ is bijective. -/
theorem ker_le_center_iff_bijective_centralizerLatticeHom (hϕ : IsCentralizerRespecting ϕ) :
    ϕ.ker ≤ Subgroup.center G ↔ Function.Bijective hϕ.centralizerLatticeHom :=
  ⟨hϕ.bijective_centralizerLatticeHom_of_ker_le_center,
    fun h ↦ hϕ.ker_le_center_of_injective_centralizerLatticeHom h.injective⟩

/-- **Central-kernel centralizer lattice isomorphism**: every centralizer-respecting homomorphism
$\phi : G \to H$ with $\ker(\phi) \le Z(G)$ induces an isomorphism of centralizer lattices
$\mathcal{C}(G) \simeq \mathcal{C}(H)$. -/
noncomputable def centralizerLatticeIsoOfKerLeCenter (hϕ : IsCentralizerRespecting ϕ)
    (hker : ϕ.ker ≤ Subgroup.center G) : CentralizerLatticeIso G H :=
  CentralizerLatticeIso.ofBijective hϕ.centralizerLatticeHom
    (hϕ.bijective_centralizerLatticeHom_of_ker_le_center hker)

/-- Definitional expansion of
`IsCentralizerRespecting.centralizerLatticeIsoOfKerLeCenter`. -/
theorem centralizerLatticeIsoOfKerLeCenter_def (hϕ : IsCentralizerRespecting ϕ)
    (hker : ϕ.ker ≤ Subgroup.center G) :
    hϕ.centralizerLatticeIsoOfKerLeCenter hker =
      CentralizerLatticeIso.ofBijective hϕ.centralizerLatticeHom
        (hϕ.bijective_centralizerLatticeHom_of_ker_le_center hker) := rfl

@[simp, grind =]
theorem coe_centralizerLatticeIsoOfKerLeCenter (hϕ : IsCentralizerRespecting ϕ)
    (hker : ϕ.ker ≤ Subgroup.center G) :
    ⇑(hϕ.centralizerLatticeIsoOfKerLeCenter hker) = hϕ.centralizerLatticeHom :=
  CentralizerLatticeIso.coe_ofBijective _ _

@[simp, grind =]
theorem toCentralizerLatticeHom_centralizerLatticeIsoOfKerLeCenter
    (hϕ : IsCentralizerRespecting ϕ) (hker : ϕ.ker ≤ Subgroup.center G) :
    (hϕ.centralizerLatticeIsoOfKerLeCenter hker).toCentralizerLatticeHom =
      hϕ.centralizerLatticeHom :=
  CentralizerLatticeIso.toCentralizerLatticeHom_ofBijective _ _

/-- For a centralizer-respecting homomorphism $\phi : G \to H$, $\ker(\phi) \le Z(G)$ if and only
if $\mathcal{C}_\phi$ is the underlying morphism of some centralizer lattice isomorphism
$\mathcal{C}(G) \simeq \mathcal{C}(H)$. -/
theorem ker_le_center_iff_exists_centralizerLatticeIso (hϕ : IsCentralizerRespecting ϕ) :
    ϕ.ker ≤ Subgroup.center G ↔
      ∃ e : CentralizerLatticeIso G H,
        e.toCentralizerLatticeHom = hϕ.centralizerLatticeHom := by
  refine ⟨fun hker ↦ ⟨hϕ.centralizerLatticeIsoOfKerLeCenter hker,
    hϕ.toCentralizerLatticeHom_centralizerLatticeIsoOfKerLeCenter hker⟩, ?_⟩
  rintro ⟨e, he⟩
  refine hϕ.ker_le_center_of_injective_centralizerLatticeHom ?_
  rw [← he, ← CentralizerLatticeHom.coe_toLatticeHom, CentralizerLatticeHom.coe_toLatticeHom,
    CentralizerLatticeIso.coe_toCentralizerLatticeHom]
  exact e.bijective.injective

end CentralKernelIso

end IsCentralizerRespecting

/-! ### 3. Commutator Criterion for Central-Kernel Surjections -/

section CentralKernelCriterion

/-- Commutator-convention invariance for subgroup triviality of commutators: a subgroup $N \le G$
contains no nontrivial commutators $x y x^{-1} y^{-1}$ (`⁅x, y⁆`) if and only if $N$ contains no
nontrivial inverse-convention commutators $x^{-1} y^{-1} x y$. -/
theorem forall_commutatorElement_mem_eq_one_iff_inv_commutator {G : Type*} [Group G]
    (N : Subgroup G) :
    (∀ x y : G, ⁅x, y⁆ ∈ N → ⁅x, y⁆ = 1) ↔
      (∀ x y : G, x⁻¹ * y⁻¹ * x * y ∈ N → x⁻¹ * y⁻¹ * x * y = 1) := by
  have hconv (x y : G) : x⁻¹ * y⁻¹ * x * y = ⁅x⁻¹, y⁻¹⁆ := by
    rw [commutatorElement_def, inv_inv, inv_inv]
  refine ⟨fun h x y hmem ↦ ?_, fun h x y hmem ↦ ?_⟩
  · rw [hconv] at hmem ⊢
    exact h x⁻¹ y⁻¹ hmem
  · have hmem' : (x⁻¹)⁻¹ * (y⁻¹)⁻¹ * x⁻¹ * y⁻¹ ∈ N := by
      simpa only [inv_inv, ← commutatorElement_def] using hmem
    simpa only [inv_inv, ← commutatorElement_def] using h x⁻¹ y⁻¹ hmem'

variable {G K : Type*} [Group G] [Group K] {ϕ : G →* K}

/-- Any surjective group homomorphism $\phi : G \to K$ whose kernel contains no nontrivial
commutators is centralizer-respecting. -/
theorem isCentralizerRespecting_of_ker_commutator_eq_one (hsurj : Function.Surjective ϕ)
    (hcomm : ∀ x y : G, ⁅x, y⁆ ∈ ϕ.ker → ⁅x, y⁆ = 1) :
    IsCentralizerRespecting ϕ := by
  refine isCentralizerRespecting_iff.mpr ⟨hsurj, fun A ↦ ?_⟩
  refine le_antisymm (by
    rw [Subgroup.coe_map]
    exact Subgroup.map_centralizer_le_centralizer_image (A : Set G) ϕ) fun y hy ↦ ?_
  obtain ⟨b, rfl⟩ := hsurj y
  refine ⟨b, Subgroup.mem_centralizer_iff.mpr fun a ha ↦ ?_, rfl⟩
  have hcommK : ϕ a * ϕ b = ϕ b * ϕ a :=
    Subgroup.mem_centralizer_iff.mp hy (ϕ a) (Subgroup.mem_map_of_mem ϕ ha)
  have hker : ⁅a, b⁆ ∈ ϕ.ker := by
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hcommK
  exact commutatorElement_eq_one_iff_mul_comm.mp (hcomm a b hker)

/-- **Criterion for central-kernel surjections**: a surjective group homomorphism $\phi : G \to K$
with $\ker(\phi) \le Z(G)$ is centralizer-respecting if and only if $\ker(\phi)$ contains no
nontrivial commutators `⁅x, y⁆ ≠ 1`. -/
theorem isCentralizerRespecting_iff_ker_commutator_eq_one (hsurj : Function.Surjective ϕ)
    (hker : ϕ.ker ≤ Subgroup.center G) :
    IsCentralizerRespecting ϕ ↔ ∀ x y : G, ⁅x, y⁆ ∈ ϕ.ker → ⁅x, y⁆ = 1 := by
  refine ⟨fun hϕ x y hxy ↦ ?_, isCentralizerRespecting_of_ker_commutator_eq_one hsurj⟩
  have hcommK : ϕ x * ϕ y = ϕ y * ϕ x := by
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact MonoidHom.mem_ker.mp hxy
  have hy_mem : ϕ y ∈ (Subgroup.centralizer ({x} : Set G)).map ϕ := by
    rw [hϕ.map_centralizer_set, Subgroup.mem_centralizer_iff]
    rintro _ ⟨u, rfl : u = x, rfl⟩
    exact hcommK
  rcases Subgroup.mem_map.mp hy_mem with ⟨c, hc, hcϕ⟩
  have hxc : Commute x c :=
    Subgroup.mem_centralizer_iff.mp hc x (Set.mem_singleton x)
  have hz_ker : c⁻¹ * y ∈ ϕ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hcϕ, inv_mul_cancel]
  have hxz : Commute x (c⁻¹ * y) :=
    Subgroup.mem_center_iff.mp (hker hz_ker) x
  have hxy_comm : Commute x y := by
    simpa only [mul_inv_cancel_left] using hxc.mul_right hxz
  exact hxy_comm.commutator_eq

/-- Inverse-commutator formulation of `isCentralizerRespecting_iff_ker_commutator_eq_one`: a
surjective group homomorphism $\phi : G \to K$ with $\ker(\phi) \le Z(G)$ is
centralizer-respecting if and only if $\ker(\phi)$ contains no nontrivial elements of the form
$x^{-1} y^{-1} x y$. -/
theorem isCentralizerRespecting_iff_ker_inv_commutator_eq_one (hsurj : Function.Surjective ϕ)
    (hker : ϕ.ker ≤ Subgroup.center G) :
    IsCentralizerRespecting ϕ ↔
      ∀ x y : G, x⁻¹ * y⁻¹ * x * y ∈ ϕ.ker → x⁻¹ * y⁻¹ * x * y = 1 :=
  (isCentralizerRespecting_iff_ker_commutator_eq_one hsurj hker).trans
    (forall_commutatorElement_mem_eq_one_iff_inv_commutator ϕ.ker)

/-- Every surjective group homomorphism $\phi : G \to K$ with central kernel containing no
nontrivial commutators induces a centralizer lattice isomorphism $\mathcal{C}(G) \simeq
\mathcal{C}(K)$. -/
noncomputable def centralizerLatticeIsoOfSurjectiveOfKerLeCenter (hsurj : Function.Surjective ϕ)
    (hker : ϕ.ker ≤ Subgroup.center G) (hcomm : ∀ x y : G, ⁅x, y⁆ ∈ ϕ.ker → ⁅x, y⁆ = 1) :
    CentralizerLatticeIso G K :=
  (isCentralizerRespecting_of_ker_commutator_eq_one hsurj hcomm).centralizerLatticeIsoOfKerLeCenter
    hker

/-- Definitional expansion of `centralizerLatticeIsoOfSurjectiveOfKerLeCenter`. -/
theorem centralizerLatticeIsoOfSurjectiveOfKerLeCenter_def (hsurj : Function.Surjective ϕ)
    (hker : ϕ.ker ≤ Subgroup.center G) (hcomm : ∀ x y : G, ⁅x, y⁆ ∈ ϕ.ker → ⁅x, y⁆ = 1) :
    centralizerLatticeIsoOfSurjectiveOfKerLeCenter hsurj hker hcomm =
      (isCentralizerRespecting_of_ker_commutator_eq_one hsurj
        hcomm).centralizerLatticeIsoOfKerLeCenter hker := rfl

@[simp, grind =]
theorem coe_centralizerLatticeIsoOfSurjectiveOfKerLeCenter (hsurj : Function.Surjective ϕ)
    (hker : ϕ.ker ≤ Subgroup.center G) (hcomm : ∀ x y : G, ⁅x, y⁆ ∈ ϕ.ker → ⁅x, y⁆ = 1) :
    ⇑(centralizerLatticeIsoOfSurjectiveOfKerLeCenter hsurj hker hcomm) =
      (isCentralizerRespecting_of_ker_commutator_eq_one hsurj hcomm).centralizerLatticeHom :=
  IsCentralizerRespecting.coe_centralizerLatticeIsoOfKerLeCenter _ _

@[simp, grind =]
theorem toCentralizerLatticeHom_centralizerLatticeIsoOfSurjectiveOfKerLeCenter
    (hsurj : Function.Surjective ϕ) (hker : ϕ.ker ≤ Subgroup.center G)
    (hcomm : ∀ x y : G, ⁅x, y⁆ ∈ ϕ.ker → ⁅x, y⁆ = 1) :
    (centralizerLatticeIsoOfSurjectiveOfKerLeCenter hsurj hker hcomm).toCentralizerLatticeHom =
      (isCentralizerRespecting_of_ker_commutator_eq_one hsurj hcomm).centralizerLatticeHom :=
  IsCentralizerRespecting.toCentralizerLatticeHom_centralizerLatticeIsoOfKerLeCenter _ _

end CentralKernelCriterion

section CentralQuotient

variable {G : Type*} [Group G] {Z : Subgroup G} [Z.Normal]

/-- For a central normal subgroup $Z \le Z(G)$, the canonical quotient homomorphism
`QuotientGroup.mk' Z` is centralizer-respecting if and only if $Z$ contains no nontrivial
commutators. -/
theorem isCentralizerRespecting_quotientMk'_of_le_center (hZ : Z ≤ Subgroup.center G) :
    IsCentralizerRespecting (QuotientGroup.mk' Z) ↔ ∀ x y : G, ⁅x, y⁆ ∈ Z → ⁅x, y⁆ = 1 := by
  simpa only [QuotientGroup.ker_mk'] using
    isCentralizerRespecting_iff_ker_commutator_eq_one
      (QuotientGroup.mk'_surjective Z) (by rwa [QuotientGroup.ker_mk'])

/-- If $Z \le Z(G)$ contains no nontrivial commutators, then the quotient projection $G \to G / Z$
induces an isomorphism of centralizer lattices $\mathcal{C}(G) \simeq \mathcal{C}(G / Z)$. -/
noncomputable def quotientCentralizerLatticeIsoOfLeCenter (hZ : Z ≤ Subgroup.center G)
    (hcomm : ∀ x y : G, ⁅x, y⁆ ∈ Z → ⁅x, y⁆ = 1) :
    CentralizerLatticeIso G (G ⧸ Z) :=
  centralizerLatticeIsoOfSurjectiveOfKerLeCenter
    (QuotientGroup.mk'_surjective Z)
    (by rwa [QuotientGroup.ker_mk'])
    (by simpa only [QuotientGroup.ker_mk'] using hcomm)

/-- Definitional expansion of `quotientCentralizerLatticeIsoOfLeCenter`. -/
theorem quotientCentralizerLatticeIsoOfLeCenter_def (hZ : Z ≤ Subgroup.center G)
    (hcomm : ∀ x y : G, ⁅x, y⁆ ∈ Z → ⁅x, y⁆ = 1) :
    quotientCentralizerLatticeIsoOfLeCenter hZ hcomm =
      centralizerLatticeIsoOfSurjectiveOfKerLeCenter
        (QuotientGroup.mk'_surjective Z)
        (by rwa [QuotientGroup.ker_mk'])
        (by simpa only [QuotientGroup.ker_mk'] using hcomm) := rfl

/-- Underlying subgroup image formula for `quotientCentralizerLatticeIsoOfLeCenter`. -/
@[grind =]
theorem toSubgroup_quotientCentralizerLatticeIsoOfLeCenter_apply (hZ : Z ≤ Subgroup.center G)
    (hcomm : ∀ x y : G, ⁅x, y⁆ ∈ Z → ⁅x, y⁆ = 1) (C : CentralizerLattice G) :
    (quotientCentralizerLatticeIsoOfLeCenter hZ hcomm C).toSubgroup =
      C.toSubgroup.map (QuotientGroup.mk' Z) := rfl

end CentralQuotient

/-! ### 4. Application to Groups with a Unique Non-Commutator -/

section UniqueNonCommutator

variable {G : Type*} [Group G]

/-- An element $g \in G$ is the **unique non-commutator** of $G$ if $g$ is not of the form
`⁅x, y⁆` for any $x, y \in G$ and every element $h \neq g$ in $G$ is of the form `⁅x, y⁆`. -/
def IsUniqueNonCommutator (g : G) : Prop :=
  (∀ x y : G, ⁅x, y⁆ ≠ g) ∧ ∀ h : G, h ≠ g → ∃ x y : G, ⁅x, y⁆ = h

/-- Definitional expansion of `IsUniqueNonCommutator`. -/
theorem isUniqueNonCommutator_def (g : G) :
    IsUniqueNonCommutator g =
      ((∀ x y : G, ⁅x, y⁆ ≠ g) ∧ ∀ h : G, h ≠ g → ∃ x y : G, ⁅x, y⁆ = h) := rfl

/-- Characterization of `IsUniqueNonCommutator`. -/
@[grind =]
theorem isUniqueNonCommutator_iff {g : G} :
    IsUniqueNonCommutator g ↔
      (∀ x y : G, ⁅x, y⁆ ≠ g) ∧ ∀ h : G, h ≠ g → ∃ x y : G, ⁅x, y⁆ = h := Iff.rfl

namespace IsUniqueNonCommutator

variable {g : G}

/-- The unique non-commutator $g$ of a group $G$ is nontrivial ($g \neq 1$), since $1 = ⁅1, 1⁆$. -/
theorem ne_one (hg : IsUniqueNonCommutator g) : g ≠ 1 := by
  rintro rfl
  exact hg.1 1 1 (commutatorElement_self 1)

/-- The unique non-commutator $g$ of a group $G$ lies in the center $Z(G)$, because the set of
commutators is invariant under conjugation. -/
theorem mem_center (hg : IsUniqueNonCommutator g) : g ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro z
  by_contra hcomm_ne
  have hconj_ne : z * g * z⁻¹ ≠ g := fun hEq ↦
    hcomm_ne (by simpa only [inv_mul_cancel_right] using congrArg (· * z) hEq)
  obtain ⟨x, y, hxy⟩ := hg.2 (z * g * z⁻¹) hconj_ne
  have hg_comm : ⁅z⁻¹ * x * (z⁻¹)⁻¹, z⁻¹ * y * (z⁻¹)⁻¹⁆ = g := by
    rw [← conjugate_commutatorElement, hxy, inv_inv]
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  exact hg.1 _ _ hg_comm

/-- The unique non-commutator $g$ of a group $G$ satisfies $g^2 = 1$, because the set of
commutators is closed under inversion ($⁅x, y⁆^{-1} = ⁅y, x⁆$). -/
theorem sq_eq_one (hg : IsUniqueNonCommutator g) : g ^ 2 = 1 := by
  have hinv_eq : g⁻¹ = g := by
    by_contra hne
    obtain ⟨x, y, hxy⟩ := hg.2 g⁻¹ hne
    have hg_comm : ⁅y, x⁆ = g := by
      rw [← commutatorElement_inv, hxy, inv_inv]
    exact hg.1 y x hg_comm
  calc g ^ 2
      = g * g := sq g
    _ = g⁻¹ * g := by nth_rw 1 [← hinv_eq]
    _ = 1 := inv_mul_cancel g

/-- The cyclic subgroup $\langle g \rangle$ generated by a unique non-commutator $g$ is contained
in $Z(G)$. -/
theorem zpowers_le_center (hg : IsUniqueNonCommutator g) :
    Subgroup.zpowers g ≤ Subgroup.center G :=
  Subgroup.zpowers_le.mpr hg.mem_center

/-- The cyclic subgroup $\langle g \rangle$ generated by a unique non-commutator $g$ is normal in
$G$. -/
theorem normal_zpowers (hg : IsUniqueNonCommutator g) : (Subgroup.zpowers g).Normal :=
  ⟨fun x hx y ↦ by
    rw [Subgroup.mem_center_iff.mp (hg.zpowers_le_center hx) y, mul_inv_cancel_right]
    exact hx⟩

/-- Every element of the cyclic subgroup $\langle g \rangle$ generated by a unique non-commutator
$g$ equals $1$ or $g$. -/
theorem mem_zpowers_eq_one_or_self (hg : IsUniqueNonCommutator g) {h : G}
    (hh : h ∈ Subgroup.zpowers g) : h = 1 ∨ h = g := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    rw [show m + m = (2 : ℤ) * m by ring, zpow_mul, zpow_two, ← sq, hg.sq_eq_one, one_zpow]
  · right
    rw [zpow_add, zpow_mul, zpow_two, ← sq, hg.sq_eq_one, one_zpow, one_mul, zpow_one]

/-- If $g \in G$ is the unique non-commutator of $G$, then the quotient homomorphism
$G \to G / \langle g \rangle$ is centralizer-respecting. -/
theorem isCentralizerRespecting_mk' (hg : IsUniqueNonCommutator g) :
    @IsCentralizerRespecting G (G ⧸ Subgroup.zpowers g) _
      (@QuotientGroup.Quotient.group G _ (Subgroup.zpowers g) hg.normal_zpowers)
      (@QuotientGroup.mk' G _ (Subgroup.zpowers g) hg.normal_zpowers) := by
  let _ : (Subgroup.zpowers g).Normal := hg.normal_zpowers
  rw [isCentralizerRespecting_quotientMk'_of_le_center hg.zpowers_le_center]
  intro x y hmem
  exact (hg.mem_zpowers_eq_one_or_self hmem).resolve_right (hg.1 x y)

/-- If $g \in G$ is the unique non-commutator of $G$, then the quotient projection
$G \to G / \langle g \rangle$ induces an isomorphism of centralizer lattices
$\mathcal{C}(G) \simeq \mathcal{C}(G / \langle g \rangle)$. -/
noncomputable def centralizerLatticeIso (hg : IsUniqueNonCommutator g) :
    @CentralizerLatticeIso G (G ⧸ Subgroup.zpowers g) _
      (@QuotientGroup.Quotient.group G _ (Subgroup.zpowers g) hg.normal_zpowers) :=
  @quotientCentralizerLatticeIsoOfLeCenter G _ (Subgroup.zpowers g) hg.normal_zpowers
    hg.zpowers_le_center
    (fun x y hmem ↦ (hg.mem_zpowers_eq_one_or_self hmem).resolve_right (hg.1 x y))

/-- Definitional expansion of `IsUniqueNonCommutator.centralizerLatticeIso`. -/
theorem centralizerLatticeIso_def (hg : IsUniqueNonCommutator g) :
    hg.centralizerLatticeIso =
      @quotientCentralizerLatticeIsoOfLeCenter G _ (Subgroup.zpowers g) hg.normal_zpowers
        hg.zpowers_le_center
        (fun x y hmem ↦ (hg.mem_zpowers_eq_one_or_self hmem).resolve_right (hg.1 x y)) := rfl

end IsUniqueNonCommutator

end UniqueNonCommutator

end -- @[expose] public section

public section

open scoped commutatorElement

/-! ### 5. Order-16 Semidirect Quotient onto $Q_8$ Witness -/

section FigThreeWitness

/-- Homomorphism `Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 4))` sending even
residues to the identity automorphism and odd residues of `Multiplicative.ofAdd 1` to group
inversion. -/
@[expose]
def invAct : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 4)) where
  toFun y :=
    if ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd y) = 0 then
      1
    else
      MulEquiv.inv (Multiplicative (ZMod 4))
  map_one' := rfl
  map_mul' a b := by
    obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective a
    obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective b
    ext x
    obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective x
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

/-- Definitional expansion of `invAct`. -/
theorem invAct_def :
    invAct =
      { toFun := fun y ↦
          if ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd y) = 0 then
            1
          else
            MulEquiv.inv (Multiplicative (ZMod 4))
        map_one' := rfl
        map_mul' := invAct.map_mul' } := rfl

/-- On even powers (`0` and `2`), `invAct` acts trivially; on odd powers (`1` and `3`), `invAct`
acts by inversion. -/
@[simp, grind =]
theorem invAct_ofAdd_apply (j k : ZMod 4) :
    invAct (Multiplicative.ofAdd j) (Multiplicative.ofAdd k) =
      if ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) j = 0 then
        Multiplicative.ofAdd k
      else
        Multiplicative.ofAdd (-k) := by
  fin_cases j <;> fin_cases k <;> rfl

/-- The order-$16$ non-abelian semidirect product $(\mathbb{Z}/4\mathbb{Z}) \rtimes
(\mathbb{Z}/4\mathbb{Z})$ with presentation $\langle x, y \mid x^4 = y^4 = 1,\, x^y = x^{-1}
\rangle$, where the right factor acts on the left factor by inversion via `invAct`. -/
abbrev FigThreeGroup : Type :=
  (Multiplicative (ZMod 4)) ⋊[invAct] (Multiplicative (ZMod 4))

/-- The order-$2$ central subgroup $K = \langle x^2 y^2 \rangle \le \mathrm{FigThreeGroup}$
generated by the diagonal involution `(Multiplicative.ofAdd 2, Multiplicative.ofAdd 2)`. -/
@[expose]
def figThreeKernel : Subgroup FigThreeGroup :=
  Subgroup.zpowers
    (SemidirectProduct.inl (Multiplicative.ofAdd 2) *
      SemidirectProduct.inr (Multiplicative.ofAdd 2))

/-- Definitional expansion of `figThreeKernel`. -/
theorem figThreeKernel_def :
    figThreeKernel =
      Subgroup.zpowers
        (SemidirectProduct.inl (Multiplicative.ofAdd 2) *
          SemidirectProduct.inr (Multiplicative.ofAdd 2)) := rfl

namespace FigThreeGroup

private def kernelGen : FigThreeGroup :=
  SemidirectProduct.inl (Multiplicative.ofAdd 2) *
    SemidirectProduct.inr (Multiplicative.ofAdd 2)

private lemma kernelGen_eq_mk :
    kernelGen = ⟨Multiplicative.ofAdd 2, Multiplicative.ofAdd 2⟩ := by
  ext <;> rfl

private lemma kernelGen_sq : kernelGen ^ 2 = 1 := by
  rw [sq, kernelGen_eq_mk]
  ext <;> decide

private lemma mem_figThreeKernel_iff {u : FigThreeGroup} :
    u ∈ figThreeKernel ↔ u = 1 ∨ u = kernelGen := by
  change u ∈ Subgroup.zpowers kernelGen ↔ u = 1 ∨ u = kernelGen
  refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      rw [show m + m = (2 : ℤ) * m by ring, zpow_mul, zpow_two, ← sq, kernelGen_sq, one_zpow]
    · right
      rw [zpow_add, zpow_mul, zpow_two, ← sq, kernelGen_sq, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

/-- `FigThreeGroup` has cardinality $16$. -/
theorem nat_card : Nat.card FigThreeGroup = 16 := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- `FigThreeGroup` is non-commutative. -/
theorem not_isMulCommutative : ¬ IsMulCommutative FigThreeGroup := by
  intro hcomm
  let x : FigThreeGroup := SemidirectProduct.inl (Multiplicative.ofAdd 1)
  let y : FigThreeGroup := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  have hxy := congrArg SemidirectProduct.left (hcomm.is_comm.comm x y)
  revert hxy
  decide

/-- The subgroup `figThreeKernel` is nontrivial (`figThreeKernel ≠ ⊥`). -/
theorem figThreeKernel_ne_bot : figThreeKernel ≠ ⊥ := by
  intro hbot
  have hmem : kernelGen ∈ (⊥ : Subgroup FigThreeGroup) :=
    hbot ▸ Subgroup.mem_zpowers kernelGen
  have hEq : kernelGen = 1 := Subgroup.mem_bot.mp hmem
  have hright := congrArg SemidirectProduct.right hEq
  rw [kernelGen_eq_mk] at hright
  revert hright
  decide

/-- The subgroup `figThreeKernel` is contained in the center $Z(\mathrm{FigThreeGroup})$. -/
theorem figThreeKernel_le_center : figThreeKernel ≤ Subgroup.center FigThreeGroup := by
  refine Subgroup.zpowers_le.mpr (Subgroup.mem_center_iff.mpr fun u ↦ ?_)
  obtain ⟨x, y⟩ := u
  obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective x
  obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective y
  ext <;> fin_cases i <;> fin_cases j <;> decide

/-- `figThreeKernel` is a normal subgroup of `FigThreeGroup`. -/
instance instNormalFigThreeKernel : figThreeKernel.Normal :=
  ⟨fun x hx y ↦ by
    rw [Subgroup.mem_center_iff.mp (figThreeKernel_le_center hx) y, mul_inv_cancel_right]
    exact hx⟩

/-- `figThreeKernel` contains no nontrivial commutators of `FigThreeGroup`. -/
theorem commutatorElement_eq_one_of_mem_figThreeKernel (x y : FigThreeGroup)
    (hmem : ⁅x, y⁆ ∈ figThreeKernel) : ⁅x, y⁆ = 1 := by
  rcases mem_figThreeKernel_iff.mp hmem with h1 | hgen
  · exact h1
  · exfalso
    have hr : SemidirectProduct.rightHom ⁅x, y⁆ = 1 := by
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm _ _
    rw [hgen, SemidirectProduct.rightHom_eq_right, kernelGen_eq_mk] at hr
    revert hr
    decide

/-- The quotient projection `QuotientGroup.mk' figThreeKernel` is centralizer-respecting. -/
theorem isCentralizerRespecting_mk'_figThreeKernel :
    IsCentralizerRespecting (QuotientGroup.mk' figThreeKernel) :=
  (isCentralizerRespecting_quotientMk'_of_le_center figThreeKernel_le_center).mpr
    commutatorElement_eq_one_of_mem_figThreeKernel

/-- The centralizer-respecting quotient projection `QuotientGroup.mk' figThreeKernel` is not
injective (so it is a genuine non-isomorphism morphism in the category of centralizer-respecting
homomorphisms). -/
theorem not_injective_mk'_figThreeKernel :
    ¬ Function.Injective (QuotientGroup.mk' figThreeKernel) := by
  rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk']
  exact figThreeKernel_ne_bot

private def leftToQuaternion : Multiplicative (ZMod 4) →* QuaternionGroup 2 where
  toFun x := QuaternionGroup.a (Multiplicative.toAdd x)
  map_one' := QuaternionGroup.one_def.symm
  map_mul' x y := by
    change (QuaternionGroup.a (Multiplicative.toAdd x + Multiplicative.toAdd y) :
        QuaternionGroup 2) =
      (QuaternionGroup.a (Multiplicative.toAdd x) : QuaternionGroup 2) *
        QuaternionGroup.a (Multiplicative.toAdd y)
    rw [QuaternionGroup.a_mul_a]

private def rightToQuaternionFun (j : ZMod 4) : QuaternionGroup 2 :=
  if j = 0 then QuaternionGroup.a 0
  else if j = 1 then QuaternionGroup.xa 0
  else if j = 2 then QuaternionGroup.a 2
  else QuaternionGroup.xa 2

private def rightToQuaternion : Multiplicative (ZMod 4) →* QuaternionGroup 2 where
  toFun y := rightToQuaternionFun (Multiplicative.toAdd y)
  map_one' := QuaternionGroup.one_def.symm
  map_mul' a b := by
    obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective a
    obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective b
    fin_cases i <;> fin_cases j <;> decide

private lemma left_right_quaternion_compat (g : Multiplicative (ZMod 4)) :
    leftToQuaternion.comp (invAct g).toMonoidHom =
      (MulAut.conj (rightToQuaternion g)).toMonoidHom.comp leftToQuaternion := by
  obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective g
  ext x
  obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective x
  fin_cases j <;> fin_cases i <;> decide

/-- Explicit surjective homomorphism `FigThreeGroup →* QuaternionGroup 2` sending the left
generator to `QuaternionGroup.a 1` and the right generator to `QuaternionGroup.xa 0`. -/
def toQuaternionHom : FigThreeGroup →* QuaternionGroup 2 :=
  SemidirectProduct.lift leftToQuaternion rightToQuaternion left_right_quaternion_compat

/-- Evaluation of `FigThreeGroup.toQuaternionHom` on a left-factor element. -/
@[simp, grind =]
theorem toQuaternionHom_inl (x : Multiplicative (ZMod 4)) :
    toQuaternionHom (SemidirectProduct.inl x) = QuaternionGroup.a (Multiplicative.toAdd x) := by
  simp [toQuaternionHom, leftToQuaternion]

/-- Evaluation of `FigThreeGroup.toQuaternionHom` on the right-factor generator
`Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem toQuaternionHom_inr_one :
    toQuaternionHom (SemidirectProduct.inr (Multiplicative.ofAdd 1)) =
      QuaternionGroup.xa 0 := by
  decide

private def fromQuaternionRightInv : QuaternionGroup 2 → FigThreeGroup
  | QuaternionGroup.a i => ⟨Multiplicative.ofAdd i, 1⟩
  | QuaternionGroup.xa i => ⟨Multiplicative.ofAdd (-i), Multiplicative.ofAdd 1⟩

private lemma rightInverse_fromQuaternionRightInv :
    Function.RightInverse fromQuaternionRightInv toQuaternionHom := by
  rintro (i | i) <;> fin_cases i <;> decide

/-- The kernel of `FigThreeGroup.toQuaternionHom` is `figThreeKernel`. -/
theorem ker_toQuaternionHom : toQuaternionHom.ker = figThreeKernel := by
  ext ⟨x, y⟩
  rw [MonoidHom.mem_ker, mem_figThreeKernel_iff, kernelGen_eq_mk]
  obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective x
  obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective y
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit group isomorphism `(FigThreeGroup ⧸ figThreeKernel) ≃* QuaternionGroup 2` identifying
the central quotient of `FigThreeGroup` with $Q_8$. -/
def quotientFigThreeKernelMulEquiv :
    (FigThreeGroup ⧸ figThreeKernel) ≃* QuaternionGroup 2 :=
  (QuotientGroup.quotientMulEquivOfEq ker_toQuaternionHom.symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse toQuaternionHom fromQuaternionRightInv
      rightInverse_fromQuaternionRightInv)

/-- Evaluation of `FigThreeGroup.quotientFigThreeKernelMulEquiv` on a coset `QuotientGroup.mk u`. -/
@[simp, grind =]
theorem quotientFigThreeKernelMulEquiv_mk (u : FigThreeGroup) :
    quotientFigThreeKernelMulEquiv (QuotientGroup.mk u) = toQuaternionHom u := by
  simp [quotientFigThreeKernelMulEquiv]

/-- Explicit centralizer lattice isomorphism $\mathcal{C}(\mathrm{FigThreeGroup}) \simeq
\mathcal{C}(Q_8)$ induced by the central-kernel quotient onto `QuaternionGroup 2`. -/
@[expose]
noncomputable def centralizerLatticeIsoQuaternion :
    CentralizerLatticeIso FigThreeGroup (QuaternionGroup 2) :=
  (quotientCentralizerLatticeIsoOfLeCenter figThreeKernel_le_center
    commutatorElement_eq_one_of_mem_figThreeKernel).trans
    (centralizerLatticeIsoOfMulEquiv quotientFigThreeKernelMulEquiv)

/-- Definitional expansion of `FigThreeGroup.centralizerLatticeIsoQuaternion`. -/
theorem centralizerLatticeIsoQuaternion_def :
    centralizerLatticeIsoQuaternion =
      (quotientCentralizerLatticeIsoOfLeCenter figThreeKernel_le_center
        commutatorElement_eq_one_of_mem_figThreeKernel).trans
        (centralizerLatticeIsoOfMulEquiv quotientFigThreeKernelMulEquiv) := rfl

/-- The centralizer lattices of `FigThreeGroup` and `QuaternionGroup 2` ($Q_8$) are isomorphic. -/
theorem nonempty_centralizerLatticeIso_quaternion :
    Nonempty (CentralizerLatticeIso FigThreeGroup (QuaternionGroup 2)) :=
  ⟨centralizerLatticeIsoQuaternion⟩

end FigThreeGroup

end FigThreeWitness

end -- public section

end Papers.arxiv_2605_14095
