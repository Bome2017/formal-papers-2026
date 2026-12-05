module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Cocke, Mark L. Lewis, and
   Ryan McCulloch, "The category of centralizer lattices of groups", arXiv:2605.14095 (v1),
   https://arxiv.org/abs/2605.14095. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.Subgroup.CentralizerLattice

/-!
# Centralizer-Respecting Homomorphisms and Centralizer Lattice Morphisms

This module formalizes Sections 1–2 and Theorem A (`\label{prevtheorem: hom}`) of William Cocke,
Mark L. Lewis, and Ryan McCulloch, *"The category of centralizer lattices of groups"*
(`arXiv:2605.14095v1`), over arbitrary groups under standard Lean axioms:

- **Centralizer-respecting group homomorphisms** (`IsCentralizerRespecting`): surjective
  group homomorphisms $\phi : G \to H$ satisfying $\phi(\mathbf{C}_G(A)) = \mathbf{C}_H(\phi(A))$
  for every subgroup $A \le G$ (equivalently for every subset $s \subseteq G$), together with
  closure under identity, composition, group isomorphisms, and direct-product projections, as well
  as the negative dihedral reflection-parity witness on $D_8$ (`DihedralGroup 4`).
- **Centralizer lattice homomorphisms and isomorphisms** (`CentralizerLatticeHom`,
  `CentralizerLatticeIso`): lattice homomorphisms and order isomorphisms between centralizer
  lattices $\mathcal{C}(G) \to \mathcal{C}(H)$ commuting with the centralizer involution, including
  the generating criterion `CentralizerLatticeHom.ofMapInfAndCentralizer` and upgrading bijective
  centralizer lattice homomorphisms via `CentralizerLatticeIso.ofBijective`.
- **Induced centralizer lattice morphism $\mathcal{C}_\phi$ and functoriality**: every
  centralizer-respecting homomorphism $\phi : G \to H$ induces a centralizer lattice homomorphism
  `IsCentralizerRespecting.centralizerLatticeHom` preserving meets, joins, top, bottom,
  and the centralizer involution, commuting with identity and composition, and agreeing with
  `centralizerLatticeIsoOfMulEquiv` on group isomorphisms.

## Main declarations

- `IsCentralizerRespecting`, `isCentralizerRespecting_iff_forall_set`,
  `IsCentralizerRespecting.map_centralizer_set`,
  `IsCentralizerRespecting.map_isCentralizer`,
  `IsCentralizerRespecting.map_center`,
  `IsCentralizerRespecting.id`, `IsCentralizerRespecting.comp`,
  `isCentralizerRespecting_fst`, `isCentralizerRespecting_snd`,
  `isCentralizerRespecting_of_mulEquiv`.
- `dihedralReflectionSignHom`, `dihedralReflectionSignHom_surjective`,
  `not_isCentralizerRespecting_dihedralReflectionSignHom_four`.
- `CentralizerLatticeHom`, `CentralizerLatticeHom.map_centralizer`,
  `CentralizerLatticeHom.ofMapInfAndCentralizer`, `CentralizerLatticeHom.id`,
  `CentralizerLatticeHom.comp`.
- `CentralizerLatticeIso`, `CentralizerLatticeIso.toCentralizerLatticeHom`,
  `CentralizerLatticeIso.refl`, `CentralizerLatticeIso.symm`, `CentralizerLatticeIso.trans`,
  `CentralizerLatticeIso.ofBijective`.
- `IsCentralizerRespecting.centralizerLatticeHom`,
  `IsCentralizerRespecting.centralizerLatticeHom_preserves_structure`,
  `IsCentralizerRespecting.centralizerLatticeHom_id`,
  `IsCentralizerRespecting.centralizerLatticeHom_comp`,
  `centralizerLatticeIsoOfMulEquiv`,
  `toCentralizerLatticeHom_centralizerLatticeIsoOfMulEquiv`.

## Source correspondence

- `main.tex` (Section 1, Definition 1.1 & negative/positive
  motivation): `IsCentralizerRespecting`,
  `isCentralizerRespecting_iff_forall_set`,
  `IsCentralizerRespecting.map_isCentralizer`,
  `IsCentralizerRespecting.map_center`,
  `IsCentralizerRespecting.id`, `IsCentralizerRespecting.comp`,
  `isCentralizerRespecting_fst`, `isCentralizerRespecting_snd`,
  `isCentralizerRespecting_of_mulEquiv`, `dihedralReflectionSignHom`,
  `dihedralReflectionSignHom_surjective`,
  `not_isCentralizerRespecting_dihedralReflectionSignHom_four`.
- `main.tex` (`\label{sec: groups/lattices}`, Definition 2.4):
  `CentralizerLatticeHom`, `CentralizerLatticeHom.map_centralizer`,
  `CentralizerLatticeHom.ofMapInfAndCentralizer`, `CentralizerLatticeHom.id`,
  `CentralizerLatticeHom.comp`, `CentralizerLatticeIso`,
  `CentralizerLatticeIso.toCentralizerLatticeHom`, `CentralizerLatticeIso.ofBijective`.
- `main.tex` (`\label{prevtheorem: hom}`, Theorem A):
  `IsCentralizerRespecting.centralizerLatticeHom`,
  `IsCentralizerRespecting.toSubgroup_centralizerLatticeHom_apply`,
  `IsCentralizerRespecting.centralizerLatticeHom_ofSubgroup`,
  `IsCentralizerRespecting.centralizerLatticeHom_ofSet`,
  `IsCentralizerRespecting.centralizerLatticeHom_top`,
  `IsCentralizerRespecting.centralizerLatticeHom_bot`,
  `IsCentralizerRespecting.centralizerLatticeHom_preserves_structure`,
  `IsCentralizerRespecting.centralizerLatticeHom_id`,
  `IsCentralizerRespecting.centralizerLatticeHom_comp`,
  `centralizerLatticeIsoOfMulEquiv`,
  `toCentralizerLatticeHom_centralizerLatticeIsoOfMulEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2605_14095

open Subgroup

/-! ### 1. Centralizer-Respecting Group Homomorphisms -/

section CentralizerRespecting

variable {G H : Type*} [Group G] [Group H]

/-- A group homomorphism $\phi : G \to H$ is **centralizer-respecting** if $\phi$ is surjective
and $\phi(C_G(A)) = C_H(\phi(A))$ for every subgroup $A \le G$. -/
def IsCentralizerRespecting (ϕ : G →* H) : Prop :=
  Function.Surjective ϕ ∧
    ∀ A : Subgroup G,
      (Subgroup.centralizer (A : Set G)).map ϕ =
        Subgroup.centralizer ((A.map ϕ : Subgroup H) : Set H)

/-- Definitional expansion of `IsCentralizerRespecting`. -/
theorem isCentralizerRespecting_def (ϕ : G →* H) :
    IsCentralizerRespecting ϕ =
      (Function.Surjective ϕ ∧
        ∀ A : Subgroup G,
          (Subgroup.centralizer (A : Set G)).map ϕ =
            Subgroup.centralizer ((A.map ϕ : Subgroup H) : Set H)) := rfl

/-- Characterization of `IsCentralizerRespecting` by surjectivity and subgroup
centralizer equivariance. -/
@[grind =]
theorem isCentralizerRespecting_iff {ϕ : G →* H} :
    IsCentralizerRespecting ϕ ↔
      Function.Surjective ϕ ∧
        ∀ A : Subgroup G,
          (Subgroup.centralizer (A : Set G)).map ϕ =
            Subgroup.centralizer ((A.map ϕ : Subgroup H) : Set H) := Iff.rfl

/-- Every centralizer-respecting homomorphism is surjective. -/
theorem IsCentralizerRespecting.surjective {ϕ : G →* H} (hϕ : IsCentralizerRespecting ϕ) :
    Function.Surjective ϕ :=
  hϕ.1

/-- A centralizer-respecting homomorphism maps $C_G(A)$ onto $C_H(\phi(A))$ for every subgroup
$A \le G$. -/
theorem IsCentralizerRespecting.map_centralizer_subgroup {ϕ : G →* H}
    (hϕ : IsCentralizerRespecting ϕ) (A : Subgroup G) :
    (Subgroup.centralizer (A : Set G)).map ϕ =
      Subgroup.centralizer ((A.map ϕ : Subgroup H) : Set H) :=
  hϕ.2 A

/-- A centralizer-respecting homomorphism maps $C_G(s)$ onto $C_H(\phi '' s)$ for every subset
$s \subseteq G$. -/
theorem IsCentralizerRespecting.map_centralizer_set {ϕ : G →* H}
    (hϕ : IsCentralizerRespecting ϕ) (s : Set G) :
    (Subgroup.centralizer s).map ϕ = Subgroup.centralizer (ϕ '' s) := by
  rw [← Subgroup.centralizer_closure s, hϕ.map_centralizer_subgroup, MonoidHom.map_closure,
    Subgroup.centralizer_closure]

/-- A group homomorphism $\phi : G \to H$ is centralizer-respecting if and only if $\phi$ is
surjective and $\phi(C_G(s)) = C_H(\phi '' s)$ for every subset $s \subseteq G$. -/
theorem isCentralizerRespecting_iff_forall_set {ϕ : G →* H} :
    IsCentralizerRespecting ϕ ↔
      Function.Surjective ϕ ∧
        ∀ s : Set G, (Subgroup.centralizer s).map ϕ = Subgroup.centralizer (ϕ '' s) := by
  refine ⟨fun hϕ ↦ ⟨hϕ.surjective, hϕ.map_centralizer_set⟩, fun ⟨hsurj, hset⟩ ↦ ⟨hsurj, fun A ↦ ?_⟩⟩
  rw [hset (A : Set G), Subgroup.coe_map]

/-- Centralizer-respecting homomorphisms send centralizer subgroups of $G$ to centralizer subgroups
of $H$. -/
theorem IsCentralizerRespecting.map_isCentralizer {ϕ : G →* H} {C : Subgroup G}
    (hϕ : IsCentralizerRespecting ϕ) (hC : C.IsCentralizer) :
    (C.map ϕ).IsCentralizer := by
  obtain ⟨A, rfl⟩ := Subgroup.isCentralizer_iff_exists_subgroup.mp hC
  rw [hϕ.map_centralizer_subgroup]
  exact Subgroup.isCentralizer_centralizer _

/-- Every centralizer-respecting homomorphism $\phi : G \to H$ maps the center $Z(G)$ surjectively
onto $Z(H)$. -/
theorem IsCentralizerRespecting.map_center {ϕ : G →* H} (hϕ : IsCentralizerRespecting ϕ) :
    (Subgroup.center G).map ϕ = Subgroup.center H := by
  rw [← Subgroup.centralizer_univ, hϕ.map_centralizer_set, Set.image_univ,
    hϕ.surjective.range_eq, Subgroup.centralizer_univ]

end CentralizerRespecting

section ClosureProperties

/-- The identity homomorphism on any group $G$ is centralizer-respecting. -/
theorem IsCentralizerRespecting.id (G : Type*) [Group G] :
    IsCentralizerRespecting (MonoidHom.id G) :=
  ⟨Function.surjective_id, fun A ↦ by rw [Subgroup.map_id, Subgroup.map_id]⟩

/-- The composition of two centralizer-respecting homomorphisms is centralizer-respecting. -/
theorem IsCentralizerRespecting.comp {G H K : Type*} [Group G] [Group H] [Group K]
    {ψ : H →* K} {ϕ : G →* H}
    (hψ : IsCentralizerRespecting ψ) (hϕ : IsCentralizerRespecting ϕ) :
    IsCentralizerRespecting (ψ.comp ϕ) := by
  refine ⟨hψ.surjective.comp hϕ.surjective, fun A ↦ ?_⟩
  rw [← Subgroup.map_map, hϕ.map_centralizer_subgroup, hψ.map_centralizer_subgroup,
    Subgroup.map_map]

/-- Every group isomorphism $e : G \simeq_* H$ is centralizer-respecting as a group homomorphism. -/
theorem isCentralizerRespecting_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : IsCentralizerRespecting (e : G →* H) := by
  refine ⟨e.surjective, fun A ↦ ?_⟩
  refine le_antisymm (by
    rw [Subgroup.coe_map]
    exact Subgroup.map_centralizer_le_centralizer_image (A : Set G) (e : G →* H)) fun y hy ↦ ?_
  refine ⟨e.symm y, Subgroup.mem_centralizer_iff.mpr fun a ha ↦ e.injective ?_,
    e.apply_symm_apply y⟩
  rw [map_mul, map_mul, e.apply_symm_apply]
  exact Subgroup.mem_centralizer_iff.mp hy (e a) (Subgroup.mem_map_of_mem _ ha)

/-- The first projection $G \times H \to_* G$ of a direct product of groups is
centralizer-respecting. -/
theorem isCentralizerRespecting_fst (G H : Type*) [Group G] [Group H] :
    IsCentralizerRespecting (MonoidHom.fst G H) := by
  refine ⟨fun g ↦ ⟨(g, 1), rfl⟩, fun A ↦ ?_⟩
  refine le_antisymm (by
    rw [Subgroup.coe_map]
    exact Subgroup.map_centralizer_le_centralizer_image (A : Set (G × H)) (MonoidHom.fst G H))
    fun g hg ↦ ?_
  refine ⟨(g, 1), Subgroup.mem_centralizer_iff.mpr fun x hx ↦ ?_, rfl⟩
  have hgx : x.1 * g = g * x.1 :=
    Subgroup.mem_centralizer_iff.mp hg x.1 ⟨x, hx, rfl⟩
  ext
  · exact hgx
  · simp

/-- The second projection $G \times H \to_* H$ of a direct product of groups is
centralizer-respecting. -/
theorem isCentralizerRespecting_snd (G H : Type*) [Group G] [Group H] :
    IsCentralizerRespecting (MonoidHom.snd G H) := by
  refine ⟨fun h ↦ ⟨(1, h), rfl⟩, fun A ↦ ?_⟩
  refine le_antisymm (by
    rw [Subgroup.coe_map]
    exact Subgroup.map_centralizer_le_centralizer_image (A : Set (G × H)) (MonoidHom.snd G H))
    fun h hh ↦ ?_
  refine ⟨(1, h), Subgroup.mem_centralizer_iff.mpr fun x hx ↦ ?_, rfl⟩
  have hhx : x.2 * h = h * x.2 :=
    Subgroup.mem_centralizer_iff.mp hh x.2 ⟨x, hx, rfl⟩
  ext
  · simp
  · exact hhx

end ClosureProperties

/-! ### 1b. Dihedral Reflection-Parity Negative Witness -/

section DihedralWitness

open DihedralGroup

/-- Reflection-parity homomorphism on `DihedralGroup n` sending rotations `r _` to `1` and
reflections `sr _` to `Multiplicative.ofAdd 1`. -/
def dihedralReflectionSignHom (n : ℕ) : DihedralGroup n →* Multiplicative (ZMod 2) where
  toFun
    | r _ => 1
    | sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' a b := by
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr]
    · exact (mul_one 1).symm
    · exact (one_mul _).symm
    · exact (mul_one _).symm
    · rw [← ofAdd_add]
      decide

/-- Definitional expansion of `dihedralReflectionSignHom`. -/
theorem dihedralReflectionSignHom_def (n : ℕ) :
    dihedralReflectionSignHom n =
      { toFun := fun g ↦ match g with | r _ => 1 | sr _ => Multiplicative.ofAdd 1
        map_one' := rfl
        map_mul' := (dihedralReflectionSignHom n).map_mul' } := rfl

/-- `dihedralReflectionSignHom` sends every rotation `r i` to `1`. -/
@[simp, grind =]
theorem dihedralReflectionSignHom_r (n : ℕ) (i : ZMod n) :
    dihedralReflectionSignHom n (r i) = 1 := rfl

/-- `dihedralReflectionSignHom` sends every reflection `sr i` to `Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem dihedralReflectionSignHom_sr (n : ℕ) (i : ZMod n) :
    dihedralReflectionSignHom n (sr i) = Multiplicative.ofAdd 1 := rfl

/-- The reflection-parity homomorphism `dihedralReflectionSignHom n` is surjective for every
$n \in \mathbb{N}$. -/
theorem dihedralReflectionSignHom_surjective (n : ℕ) :
    Function.Surjective (dihedralReflectionSignHom n) := by
  intro y
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective y
  fin_cases x
  · exact ⟨r 0, rfl⟩
  · exact ⟨sr 0, rfl⟩

/-- On $D_8$ (`DihedralGroup 4`), the surjective reflection-parity homomorphism onto
$\mathbb{Z}/2\mathbb{Z}$ is **not** centralizer-respecting: $Z(D_8) = \{r\;0, r\;2\}$ maps to the
trivial subgroup whereas $Z(\mathbb{Z}/2\mathbb{Z}) = \top$. -/
theorem not_isCentralizerRespecting_dihedralReflectionSignHom_four :
    ¬ IsCentralizerRespecting (dihedralReflectionSignHom 4) := by
  intro h
  have hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈
      (Subgroup.center (DihedralGroup 4)).map (dihedralReflectionSignHom 4) := by
    rw [h.map_center, Subgroup.mem_center_iff]
    intro y
    exact mul_comm y _
  rcases Subgroup.mem_map.mp hmem with ⟨g, hg, hsign⟩
  rcases g with i | i
  · rw [dihedralReflectionSignHom_r] at hsign
    exact absurd hsign (by decide)
  · have hcomm : r 1 * sr i = sr i * r 1 :=
      Subgroup.mem_center_iff.mp hg (r 1)
    fin_cases i <;> revert hcomm <;> decide

end DihedralWitness

/-! ### 2. Centralizer Lattice Homomorphisms and Isomorphisms -/

/-- A **centralizer lattice homomorphism** from $\mathcal{C}(G)$ to $\mathcal{C}(H)$ is a lattice
homomorphism preserving binary meets and joins together with the centralizer involution on all
subgroup centralizers $f(C_G(C_G(A))) = C_H(f(C_G(A)))$ ($A \le G$). -/
structure CentralizerLatticeHom (G H : Type*) [Group G] [Group H] extends
    LatticeHom (CentralizerLattice G) (CentralizerLattice H) where
  /-- Preservation of the centralizer involution on subgroup centralizers $C_G(A)$ ($A \le G$). -/
  map_centralizer_ofSubgroup' :
    ∀ A : Subgroup G,
      toFun (CentralizerLattice.ofSubgroup A).centralizer =
        (toFun (CentralizerLattice.ofSubgroup A)).centralizer

namespace CentralizerLatticeHom

section Basic

variable {G H : Type*} [Group G] [Group H]

/-- `FunLike` instance on `CentralizerLatticeHom G H`. -/
instance instFunLike :
    FunLike (CentralizerLatticeHom G H) (CentralizerLattice G) (CentralizerLattice H) where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := f
    obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := g
    congr

/-- `LatticeHomClass` instance on `CentralizerLatticeHom G H`. -/
instance instLatticeHomClass :
    LatticeHomClass (CentralizerLatticeHom G H)
      (CentralizerLattice G) (CentralizerLattice H) where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'

/-- Extensionality for `CentralizerLatticeHom`: two morphisms are equal iff they agree pointwise. -/
@[ext]
theorem ext {f g : CentralizerLatticeHom G H} (h : ∀ C, f C = g C) : f = g :=
  DFunLike.ext f g h

/-- Coercing `f.toLatticeHom` to a function agrees with coercing `f`. -/
@[simp, grind =]
theorem coe_toLatticeHom (f : CentralizerLatticeHom G H) :
    ⇑f.toLatticeHom = f := rfl

/-- The forgetful projection from `CentralizerLatticeHom G H` to `LatticeHom` is injective. -/
theorem toLatticeHom_injective :
    Function.Injective (toLatticeHom : CentralizerLatticeHom G H →
      LatticeHom (CentralizerLattice G) (CentralizerLattice H)) := by
  intro f g h
  ext C : 1
  exact DFunLike.congr_fun h C

/-- Centralizer lattice homomorphisms preserve binary meets. -/
@[grind =]
theorem map_inf (f : CentralizerLatticeHom G H) (C D : CentralizerLattice G) :
    f (C ⊓ D) = f C ⊓ f D :=
  InfHomClass.map_inf f C D

/-- Centralizer lattice homomorphisms preserve binary joins. -/
@[grind =]
theorem map_sup (f : CentralizerLatticeHom G H) (C D : CentralizerLattice G) :
    f (C ⊔ D) = f C ⊔ f D :=
  SupHomClass.map_sup f C D

/-- Every centralizer lattice homomorphism is monotone with respect to subgroup inclusion. -/
theorem monotone (f : CentralizerLatticeHom G H) : Monotone f :=
  OrderHomClass.mono f

/-- Every centralizer lattice homomorphism commutes with the centralizer involution on all elements
of `CentralizerLattice G`. -/
@[simp, grind =]
theorem map_centralizer (f : CentralizerLatticeHom G H) (C : CentralizerLattice G) :
    f C.centralizer = (f C).centralizer := by
  obtain ⟨A, rfl⟩ := CentralizerLattice.exists_ofSubgroup C
  exact f.map_centralizer_ofSubgroup' A

/-- **Generating criterion for centralizer lattice homomorphisms**: any map
$f : \mathcal{C}(G) \to \mathcal{C}(H)$ preserving binary meets and the centralizer involution
automatically preserves binary joins $C \sqcup D = (C_G(C) \sqcap C_G(D)).\mathrm{centralizer}$ and
therefore defines a `CentralizerLatticeHom`. -/
def ofMapInfAndCentralizer (f : CentralizerLattice G → CentralizerLattice H)
    (hinf : ∀ C D, f (C ⊓ D) = f C ⊓ f D)
    (hcent : ∀ C, f C.centralizer = (f C).centralizer) :
    CentralizerLatticeHom G H where
  toFun := f
  map_sup' C D := by
    rw [CentralizerLattice.sup_eq_centralizer_inf_centralizer, hcent, hinf, hcent, hcent,
      ← CentralizerLattice.sup_eq_centralizer_inf_centralizer]
  map_inf' := hinf
  map_centralizer_ofSubgroup' A := hcent (CentralizerLattice.ofSubgroup A)

/-- Definitional expansion of `CentralizerLatticeHom.ofMapInfAndCentralizer`. -/
theorem ofMapInfAndCentralizer_def (f : CentralizerLattice G → CentralizerLattice H)
    (hinf : ∀ C D, f (C ⊓ D) = f C ⊓ f D)
    (hcent : ∀ C, f C.centralizer = (f C).centralizer) :
    ofMapInfAndCentralizer f hinf hcent =
      { toFun := f
        map_sup' := (ofMapInfAndCentralizer f hinf hcent).map_sup'
        map_inf' := hinf
        map_centralizer_ofSubgroup' := fun A ↦ hcent (CentralizerLattice.ofSubgroup A) } := rfl

/-- Evaluation of `CentralizerLatticeHom.ofMapInfAndCentralizer` returns `f C`. -/
@[simp, grind =]
theorem ofMapInfAndCentralizer_apply (f : CentralizerLattice G → CentralizerLattice H)
    (hinf : ∀ C D, f (C ⊓ D) = f C ⊓ f D)
    (hcent : ∀ C, f C.centralizer = (f C).centralizer)
    (C : CentralizerLattice G) :
    ofMapInfAndCentralizer f hinf hcent C = f C := rfl

end Basic

section CategoryOps

/-- Identity centralizer lattice homomorphism on $\mathcal{C}(G)$. -/
protected def id (G : Type*) [Group G] : CentralizerLatticeHom G G where
  toLatticeHom := LatticeHom.id (CentralizerLattice G)
  map_centralizer_ofSubgroup' _ := rfl

/-- Definitional expansion of `CentralizerLatticeHom.id`. -/
theorem id_def (G : Type*) [Group G] :
    CentralizerLatticeHom.id G =
      { toLatticeHom := LatticeHom.id (CentralizerLattice G)
        map_centralizer_ofSubgroup' := fun _ ↦ rfl } := rfl

/-- Evaluation of `CentralizerLatticeHom.id` is the identity. -/
@[simp, grind =]
theorem id_apply {G : Type*} [Group G] (C : CentralizerLattice G) :
    CentralizerLatticeHom.id G C = C := rfl

/-- Composition of centralizer lattice homomorphisms. -/
def comp {G H K : Type*} [Group G] [Group H] [Group K]
    (g : CentralizerLatticeHom H K) (f : CentralizerLatticeHom G H) :
    CentralizerLatticeHom G K where
  toLatticeHom := g.toLatticeHom.comp f.toLatticeHom
  map_centralizer_ofSubgroup' A := by
    change g (f (CentralizerLattice.ofSubgroup A).centralizer) =
      (g (f (CentralizerLattice.ofSubgroup A))).centralizer
    rw [f.map_centralizer, g.map_centralizer]

/-- Definitional expansion of `CentralizerLatticeHom.comp`. -/
theorem comp_def {G H K : Type*} [Group G] [Group H] [Group K]
    (g : CentralizerLatticeHom H K) (f : CentralizerLatticeHom G H) :
    g.comp f =
      { toLatticeHom := g.toLatticeHom.comp f.toLatticeHom
        map_centralizer_ofSubgroup' := (g.comp f).map_centralizer_ofSubgroup' } := rfl

/-- Evaluation of `CentralizerLatticeHom.comp`. -/
@[simp, grind =]
theorem comp_apply {G H K : Type*} [Group G] [Group H] [Group K]
    (g : CentralizerLatticeHom H K) (f : CentralizerLatticeHom G H)
    (C : CentralizerLattice G) :
    (g.comp f) C = g (f C) := rfl

/-- Right-identity law for composition of centralizer lattice homomorphisms. -/
@[simp]
theorem comp_id {G H : Type*} [Group G] [Group H] (f : CentralizerLatticeHom G H) :
    f.comp (CentralizerLatticeHom.id G) = f := by
  ext C : 1
  rfl

/-- Left-identity law for composition of centralizer lattice homomorphisms. -/
@[simp]
theorem id_comp {G H : Type*} [Group G] [Group H] (f : CentralizerLatticeHom G H) :
    (CentralizerLatticeHom.id H).comp f = f := by
  ext C : 1
  rfl

/-- Associativity of composition of centralizer lattice homomorphisms. -/
theorem comp_assoc {G H K L : Type*} [Group G] [Group H] [Group K] [Group L]
    (h : CentralizerLatticeHom K L) (g : CentralizerLatticeHom H K)
    (f : CentralizerLatticeHom G H) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end CategoryOps

end CentralizerLatticeHom

/-- A **centralizer lattice isomorphism** between $\mathcal{C}(G)$ and $\mathcal{C}(H)$ is an order
isomorphism $\mathcal{C}(G) \simeq_o \mathcal{C}(H)$ that commutes with the centralizer
involution. -/
structure CentralizerLatticeIso (G H : Type*) [Group G] [Group H] extends
    CentralizerLattice G ≃o CentralizerLattice H where
  /-- Preservation of the centralizer involution on all elements of `CentralizerLattice G`. -/
  map_centralizer' : ∀ C : CentralizerLattice G, toFun C.centralizer = (toFun C).centralizer

namespace CentralizerLatticeIso

section Basic

variable {G H : Type*} [Group G] [Group H]

/-- `EquivLike` instance on `CentralizerLatticeIso G H`. -/
instance instEquivLike :
    EquivLike (CentralizerLatticeIso G H) (CentralizerLattice G) (CentralizerLattice H) where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by
    obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩ := e₁
    obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩ := e₂
    congr

/-- `OrderIsoClass` instance on `CentralizerLatticeIso G H`. -/
instance instOrderIsoClass :
    OrderIsoClass (CentralizerLatticeIso G H)
      (CentralizerLattice G) (CentralizerLattice H) where
  map_le_map_iff e := e.map_rel_iff'

/-- Extensionality for `CentralizerLatticeIso`: two isomorphisms are equal iff they agree
pointwise. -/
@[ext]
theorem ext {e₁ e₂ : CentralizerLatticeIso G H} (h : ∀ C, e₁ C = e₂ C) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Centralizer lattice isomorphisms commute with the centralizer involution. -/
@[simp, grind =]
theorem map_centralizer (e : CentralizerLatticeIso G H) (C : CentralizerLattice G) :
    e C.centralizer = (e C).centralizer :=
  e.map_centralizer' C

/-- Centralizer lattice isomorphisms preserve binary meets. -/
@[grind =]
theorem map_inf (e : CentralizerLatticeIso G H) (C D : CentralizerLattice G) :
    e (C ⊓ D) = e C ⊓ e D :=
  InfHomClass.map_inf e C D

/-- Centralizer lattice isomorphisms preserve binary joins. -/
@[grind =]
theorem map_sup (e : CentralizerLatticeIso G H) (C D : CentralizerLattice G) :
    e (C ⊔ D) = e C ⊔ e D :=
  SupHomClass.map_sup e C D

/-- Centralizer lattice isomorphisms preserve $\top$. -/
@[grind =]
theorem map_top (e : CentralizerLatticeIso G H) :
    e ⊤ = ⊤ :=
  TopHomClass.map_top e

/-- Centralizer lattice isomorphisms preserve $\bot$. -/
@[grind =]
theorem map_bot (e : CentralizerLatticeIso G H) :
    e ⊥ = ⊥ :=
  BotHomClass.map_bot e

/-- Underlying `CentralizerLatticeHom` of a `CentralizerLatticeIso`. -/
def toCentralizerLatticeHom (e : CentralizerLatticeIso G H) : CentralizerLatticeHom G H where
  toFun := e
  map_sup' := e.map_sup
  map_inf' := e.map_inf
  map_centralizer_ofSubgroup' A := e.map_centralizer (CentralizerLattice.ofSubgroup A)

/-- Definitional expansion of `CentralizerLatticeIso.toCentralizerLatticeHom`. -/
theorem toCentralizerLatticeHom_def (e : CentralizerLatticeIso G H) :
    e.toCentralizerLatticeHom =
      { toFun := e
        map_sup' := e.map_sup
        map_inf' := e.map_inf
        map_centralizer_ofSubgroup' :=
          fun A ↦ e.map_centralizer (CentralizerLattice.ofSubgroup A) } := rfl

/-- Coercing `e.toCentralizerLatticeHom` to a function agrees with coercing `e`. -/
@[simp, grind =]
theorem coe_toCentralizerLatticeHom (e : CentralizerLatticeIso G H) :
    ⇑e.toCentralizerLatticeHom = e := rfl

end Basic

section EquivalenceOps

/-- Identity centralizer lattice isomorphism on $\mathcal{C}(G)$. -/
def refl (G : Type*) [Group G] : CentralizerLatticeIso G G where
  toRelIso := OrderIso.refl (CentralizerLattice G)
  map_centralizer' _ := rfl

/-- Definitional expansion of `CentralizerLatticeIso.refl`. -/
theorem refl_def (G : Type*) [Group G] :
    refl G =
      { toRelIso := OrderIso.refl (CentralizerLattice G)
        map_centralizer' := fun _ ↦ rfl } := rfl

/-- Evaluation of `CentralizerLatticeIso.refl` is the identity. -/
@[simp, grind =]
theorem refl_apply {G : Type*} [Group G] (C : CentralizerLattice G) :
    refl G C = C := rfl

/-- Inverse of a centralizer lattice isomorphism. -/
def symm {G H : Type*} [Group G] [Group H]
    (e : CentralizerLatticeIso G H) : CentralizerLatticeIso H G where
  toRelIso := e.toRelIso.symm
  map_centralizer' D := by
    apply EquivLike.injective e
    have h1 : e (e.invFun D.centralizer) = D.centralizer := e.right_inv D.centralizer
    have h2 : e (e.invFun D) = D := e.right_inv D
    change e (e.invFun D.centralizer) = e (CentralizerLattice.centralizer (e.invFun D))
    rw [e.map_centralizer, h1, h2]

/-- Definitional expansion of `CentralizerLatticeIso.symm`. -/
theorem symm_def {G H : Type*} [Group G] [Group H] (e : CentralizerLatticeIso G H) :
    e.symm =
      { toRelIso := e.toRelIso.symm
        map_centralizer' := e.symm.map_centralizer' } := rfl

/-- Evaluation of `e.symm` after `e` returns the input element. -/
@[simp, grind =]
theorem symm_apply_apply {G H : Type*} [Group G] [Group H]
    (e : CentralizerLatticeIso G H) (C : CentralizerLattice G) :
    e.symm (e C) = C :=
  e.left_inv C

/-- Evaluation of `e` after `e.symm` returns the input element. -/
@[simp, grind =]
theorem apply_symm_apply {G H : Type*} [Group G] [Group H]
    (e : CentralizerLatticeIso G H) (D : CentralizerLattice H) :
    e (e.symm D) = D :=
  e.right_inv D

/-- `symm` is involutive on `CentralizerLatticeIso`. -/
@[simp, grind =]
theorem symm_symm {G H : Type*} [Group G] [Group H] (e : CentralizerLatticeIso G H) :
    e.symm.symm = e := rfl

/-- Transitivity (composition) of centralizer lattice isomorphisms. -/
def trans {G H K : Type*} [Group G] [Group H] [Group K]
    (e₁ : CentralizerLatticeIso G H) (e₂ : CentralizerLatticeIso H K) :
    CentralizerLatticeIso G K where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_centralizer' C := by
    change e₂ (e₁ C.centralizer) = (e₂ (e₁ C)).centralizer
    rw [e₁.map_centralizer, e₂.map_centralizer]

/-- Definitional expansion of `CentralizerLatticeIso.trans`. -/
theorem trans_def {G H K : Type*} [Group G] [Group H] [Group K]
    (e₁ : CentralizerLatticeIso G H) (e₂ : CentralizerLatticeIso H K) :
    e₁.trans e₂ =
      { toRelIso := e₁.toRelIso.trans e₂.toRelIso
        map_centralizer' := (e₁.trans e₂).map_centralizer' } := rfl

/-- Every `CentralizerLatticeIso` is bijective. -/
theorem bijective {G H : Type*} [Group G] [Group H] (e : CentralizerLatticeIso G H) :
    Function.Bijective e :=
  EquivLike.bijective e

/-- `symm` fixes `refl`. -/
@[simp, grind =]
theorem symm_refl (G : Type*) [Group G] : (refl G).symm = refl G := rfl

/-- Forgetting the inverse of `refl` yields `CentralizerLatticeHom.id`. -/
@[simp, grind =]
theorem toCentralizerLatticeHom_refl (G : Type*) [Group G] :
    (refl G).toCentralizerLatticeHom = CentralizerLatticeHom.id G := rfl

/-- Evaluation of `CentralizerLatticeIso.trans`. -/
@[simp, grind =]
theorem trans_apply {G H K : Type*} [Group G] [Group H] [Group K]
    (e₁ : CentralizerLatticeIso G H) (e₂ : CentralizerLatticeIso H K)
    (C : CentralizerLattice G) :
    (e₁.trans e₂) C = e₂ (e₁ C) := rfl

/-- `toCentralizerLatticeHom` converts `trans` into reversed `comp`. -/
@[simp, grind =]
theorem toCentralizerLatticeHom_trans {G H K : Type*} [Group G] [Group H] [Group K]
    (e₁ : CentralizerLatticeIso G H) (e₂ : CentralizerLatticeIso H K) :
    (e₁.trans e₂).toCentralizerLatticeHom =
      e₂.toCentralizerLatticeHom.comp e₁.toCentralizerLatticeHom := rfl

/-- Composing `e.toCentralizerLatticeHom` with `e.symm.toCentralizerLatticeHom` yields the
identity morphism on $\mathcal{C}(H)$. -/
@[simp, grind =]
theorem toCentralizerLatticeHom_comp_symm {G H : Type*} [Group G] [Group H]
    (e : CentralizerLatticeIso G H) :
    e.toCentralizerLatticeHom.comp e.symm.toCentralizerLatticeHom =
      CentralizerLatticeHom.id H := by
  ext D : 1
  exact e.apply_symm_apply D

/-- Composing `e.symm.toCentralizerLatticeHom` with `e.toCentralizerLatticeHom` yields the
identity morphism on $\mathcal{C}(G)$. -/
@[simp, grind =]
theorem symm_comp_toCentralizerLatticeHom {G H : Type*} [Group G] [Group H]
    (e : CentralizerLatticeIso G H) :
    e.symm.toCentralizerLatticeHom.comp e.toCentralizerLatticeHom =
      CentralizerLatticeHom.id G := by
  ext C : 1
  exact e.symm_apply_apply C

/-- Every bijective `CentralizerLatticeHom` is a `CentralizerLatticeIso` (whose inverse is
therefore also a `CentralizerLatticeHom`). -/
noncomputable def ofBijective {G H : Type*} [Group G] [Group H]
    (f : CentralizerLatticeHom G H) (hf : Function.Bijective f) :
    CentralizerLatticeIso G H where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' {C D} := by
    change f C ≤ f D ↔ C ≤ D
    rw [← inf_eq_left, ← f.map_inf C D, hf.injective.eq_iff, inf_eq_left]
  map_centralizer' C := f.map_centralizer C

/-- Definitional expansion of `CentralizerLatticeIso.ofBijective`. -/
theorem ofBijective_def {G H : Type*} [Group G] [Group H]
    (f : CentralizerLatticeHom G H) (hf : Function.Bijective f) :
    ofBijective f hf =
      { toEquiv := Equiv.ofBijective f hf
        map_rel_iff' := (ofBijective f hf).map_rel_iff'
        map_centralizer' := fun C ↦ f.map_centralizer C } := rfl

/-- Coercing `CentralizerLatticeIso.ofBijective f hf` to a function recovers `f`. -/
@[simp, grind =]
theorem coe_ofBijective {G H : Type*} [Group G] [Group H]
    (f : CentralizerLatticeHom G H) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := rfl

/-- Forgetting the inverse of `CentralizerLatticeIso.ofBijective f hf` recovers `f`. -/
@[simp, grind =]
theorem toCentralizerLatticeHom_ofBijective {G H : Type*} [Group G] [Group H]
    (f : CentralizerLatticeHom G H) (hf : Function.Bijective f) :
    (ofBijective f hf).toCentralizerLatticeHom = f := by
  ext C : 1
  rfl

end EquivalenceOps

end CentralizerLatticeIso

/-! ### 3. Induced Centralizer Lattice Morphism $\mathcal{C}_\phi$ and Functoriality -/

namespace IsCentralizerRespecting

section InducedHom

variable {G H : Type*} [Group G] [Group H] {ϕ : G →* H}

/-- Every centralizer-respecting group homomorphism $\phi : G \to H$ induces a centralizer lattice
homomorphism $\mathcal{C}_\phi : \mathcal{C}(G) \to \mathcal{C}(H)$ sending each $C \in
\mathcal{C}(G)$ to $\phi(C)$. -/
def centralizerLatticeHom (hϕ : IsCentralizerRespecting ϕ) : CentralizerLatticeHom G H :=
  CentralizerLatticeHom.ofMapInfAndCentralizer
    (fun C ↦ ⟨C.toSubgroup.map ϕ, hϕ.map_isCentralizer C.isCentralizer⟩)
    (fun C D ↦ by
      obtain ⟨X, rfl⟩ := CentralizerLattice.exists_ofSubgroup C
      obtain ⟨Y, rfl⟩ := CentralizerLattice.exists_ofSubgroup D
      apply CentralizerLattice.toSubgroup_injective
      change (CentralizerLattice.ofSubgroup X ⊓ CentralizerLattice.ofSubgroup Y).toSubgroup.map ϕ =
        (CentralizerLattice.ofSubgroup X).toSubgroup.map ϕ ⊓
          (CentralizerLattice.ofSubgroup Y).toSubgroup.map ϕ
      rw [CentralizerLattice.ofSubgroup_inf_ofSubgroup, CentralizerLattice.toSubgroup_ofSubgroup,
        hϕ.map_centralizer_subgroup, Subgroup.map_sup, Subgroup.centralizer_sup_eq,
        ← hϕ.map_centralizer_subgroup, ← hϕ.map_centralizer_subgroup,
        CentralizerLattice.toSubgroup_ofSubgroup, CentralizerLattice.toSubgroup_ofSubgroup])
    (fun C ↦ by
      apply CentralizerLattice.toSubgroup_injective
      change C.centralizer.toSubgroup.map ϕ =
        Subgroup.centralizer ((C.toSubgroup.map ϕ : Subgroup H) : Set H)
      rw [CentralizerLattice.toSubgroup_centralizer, hϕ.map_centralizer_subgroup])

/-- Definitional expansion of `IsCentralizerRespecting.centralizerLatticeHom` via
`CentralizerLatticeHom.ofMapInfAndCentralizer`. -/
theorem centralizerLatticeHom_def (hϕ : IsCentralizerRespecting ϕ) :
    hϕ.centralizerLatticeHom =
      CentralizerLatticeHom.ofMapInfAndCentralizer
        (fun C ↦ ⟨C.toSubgroup.map ϕ, hϕ.map_isCentralizer C.isCentralizer⟩)
        (hϕ.centralizerLatticeHom.map_inf')
        (fun C ↦ hϕ.centralizerLatticeHom.map_centralizer C) := rfl

/-- Underlying subgroup of `hϕ.centralizerLatticeHom C`. -/
@[simp, grind =]
theorem toSubgroup_centralizerLatticeHom_apply
    (hϕ : IsCentralizerRespecting ϕ) (C : CentralizerLattice G) :
    (hϕ.centralizerLatticeHom C).toSubgroup = C.toSubgroup.map ϕ := rfl

/-- `centralizerLatticeHom` commutes with `CentralizerLattice.ofSubgroup` via subgroup image. -/
@[simp, grind =]
theorem centralizerLatticeHom_ofSubgroup
    (hϕ : IsCentralizerRespecting ϕ) (A : Subgroup G) :
    hϕ.centralizerLatticeHom (CentralizerLattice.ofSubgroup A) =
      CentralizerLattice.ofSubgroup (A.map ϕ) := by
  apply CentralizerLattice.toSubgroup_injective
  rw [toSubgroup_centralizerLatticeHom_apply, CentralizerLattice.toSubgroup_ofSubgroup,
    CentralizerLattice.toSubgroup_ofSubgroup, hϕ.map_centralizer_subgroup]

/-- `centralizerLatticeHom` commutes with `CentralizerLattice.ofSet` via set image. -/
@[simp, grind =]
theorem centralizerLatticeHom_ofSet
    (hϕ : IsCentralizerRespecting ϕ) (s : Set G) :
    hϕ.centralizerLatticeHom (CentralizerLattice.ofSet s) =
      CentralizerLattice.ofSet (ϕ '' s) := by
  apply CentralizerLattice.toSubgroup_injective
  rw [toSubgroup_centralizerLatticeHom_apply, CentralizerLattice.toSubgroup_ofSet,
    CentralizerLattice.toSubgroup_ofSet, hϕ.map_centralizer_set]

/-- The induced centralizer lattice homomorphism preserves $\top$ ($G \mapsto H$). -/
@[simp, grind =]
theorem centralizerLatticeHom_top (hϕ : IsCentralizerRespecting ϕ) :
    hϕ.centralizerLatticeHom ⊤ = ⊤ := by
  apply CentralizerLattice.toSubgroup_injective
  rw [toSubgroup_centralizerLatticeHom_apply, CentralizerLattice.toSubgroup_top,
    CentralizerLattice.toSubgroup_top, Subgroup.map_top_of_surjective ϕ hϕ.surjective]

/-- The induced centralizer lattice homomorphism preserves $\bot$ ($Z(G) \mapsto Z(H)$). -/
@[simp, grind =]
theorem centralizerLatticeHom_bot (hϕ : IsCentralizerRespecting ϕ) :
    hϕ.centralizerLatticeHom ⊥ = ⊥ := by
  apply CentralizerLattice.toSubgroup_injective
  rw [toSubgroup_centralizerLatticeHom_apply, CentralizerLattice.toSubgroup_bot,
    CentralizerLattice.toSubgroup_bot, hϕ.map_center]

/-- For every centralizer-respecting homomorphism $\phi : G \to H$, the induced map
$\mathcal{C}_\phi$ (`hϕ.centralizerLatticeHom`) preserves binary meets, binary joins, and the
centralizer involution across $\mathcal{C}(G)$. -/
theorem centralizerLatticeHom_preserves_structure (hϕ : IsCentralizerRespecting ϕ) :
    (∀ C D : CentralizerLattice G,
      hϕ.centralizerLatticeHom (C ⊓ D) =
        hϕ.centralizerLatticeHom C ⊓ hϕ.centralizerLatticeHom D) ∧
    (∀ C D : CentralizerLattice G,
      hϕ.centralizerLatticeHom (C ⊔ D) =
        hϕ.centralizerLatticeHom C ⊔ hϕ.centralizerLatticeHom D) ∧
    (∀ C : CentralizerLattice G,
      hϕ.centralizerLatticeHom C.centralizer =
        (hϕ.centralizerLatticeHom C).centralizer) :=
  ⟨hϕ.centralizerLatticeHom.map_inf, hϕ.centralizerLatticeHom.map_sup,
    hϕ.centralizerLatticeHom.map_centralizer⟩

/-- Commutativity of the intersection-preservation diagram (`\label{fig:hom_map}`): for all
subsets $X, Y \subseteq G$,
$\mathcal{C}_\phi(\mathbf{C}_G(X) \cap \mathbf{C}_G(Y)) =
\mathcal{C}_\phi(\mathbf{C}_G(X)) \cap \mathcal{C}_\phi(\mathbf{C}_G(Y))$. -/
theorem centralizerLatticeHom_inf_ofSet
    (hϕ : IsCentralizerRespecting ϕ) (X Y : Set G) :
    hϕ.centralizerLatticeHom (CentralizerLattice.ofSet X ⊓ CentralizerLattice.ofSet Y) =
      hϕ.centralizerLatticeHom (CentralizerLattice.ofSet X) ⊓
        hϕ.centralizerLatticeHom (CentralizerLattice.ofSet Y) :=
  hϕ.centralizerLatticeHom.map_inf _ _

end InducedHom

section Functoriality

/-- The identity centralizer-respecting homomorphism on $G$ induces the identity centralizer
lattice homomorphism on $\mathcal{C}(G)$. -/
@[simp, grind =]
theorem centralizerLatticeHom_id (G : Type*) [Group G] :
    (IsCentralizerRespecting.id G).centralizerLatticeHom =
      CentralizerLatticeHom.id G := by
  ext C : 1
  apply CentralizerLattice.toSubgroup_injective
  rw [toSubgroup_centralizerLatticeHom_apply, CentralizerLatticeHom.id_apply, Subgroup.map_id]

/-- Composition of centralizer-respecting homomorphisms maps to composition of induced centralizer
lattice homomorphisms: $\mathcal{C}_{\psi \circ \phi} = \mathcal{C}_\psi \circ \mathcal{C}_\phi$. -/
@[simp, grind =]
theorem centralizerLatticeHom_comp {G H K : Type*} [Group G] [Group H] [Group K]
    {ψ : H →* K} {ϕ : G →* H}
    (hψ : IsCentralizerRespecting ψ) (hϕ : IsCentralizerRespecting ϕ) :
    (hψ.comp hϕ).centralizerLatticeHom =
      hψ.centralizerLatticeHom.comp hϕ.centralizerLatticeHom := by
  ext C : 1
  apply CentralizerLattice.toSubgroup_injective
  rw [toSubgroup_centralizerLatticeHom_apply, CentralizerLatticeHom.comp_apply,
    toSubgroup_centralizerLatticeHom_apply, toSubgroup_centralizerLatticeHom_apply,
    Subgroup.map_map]

end Functoriality

end IsCentralizerRespecting

section CentralizerLatticeIsoOfMulEquiv

variable {G H : Type*} [Group G] [Group H]

/-- Every group isomorphism $e : G \simeq_* H$ induces a centralizer lattice isomorphism
$\mathcal{C}(G) \simeq \mathcal{C}(H)$. -/
def centralizerLatticeIsoOfMulEquiv (e : G ≃* H) : CentralizerLatticeIso G H where
  toRelIso := CentralizerLattice.mapMulEquiv e
  map_centralizer' := CentralizerLattice.mapMulEquiv_centralizer e

/-- Definitional expansion of `centralizerLatticeIsoOfMulEquiv`. -/
theorem centralizerLatticeIsoOfMulEquiv_def (e : G ≃* H) :
    centralizerLatticeIsoOfMulEquiv e =
      { toRelIso := CentralizerLattice.mapMulEquiv e
        map_centralizer' := CentralizerLattice.mapMulEquiv_centralizer e } := rfl

/-- Underlying subgroup of `centralizerLatticeIsoOfMulEquiv e C`. -/
@[simp, grind =]
theorem toSubgroup_centralizerLatticeIsoOfMulEquiv_apply (e : G ≃* H) (C : CentralizerLattice G) :
    (centralizerLatticeIsoOfMulEquiv e C).toSubgroup = C.toSubgroup.map (e : G →* H) := rfl

/-- The inverse of `centralizerLatticeIsoOfMulEquiv e` is
`centralizerLatticeIsoOfMulEquiv e.symm`. -/
@[simp, grind =]
theorem symm_centralizerLatticeIsoOfMulEquiv (e : G ≃* H) :
    (centralizerLatticeIsoOfMulEquiv e).symm = centralizerLatticeIsoOfMulEquiv e.symm := rfl

/-- The underlying `CentralizerLatticeHom` of `centralizerLatticeIsoOfMulEquiv e` agrees with the
induced morphism of `isCentralizerRespecting_of_mulEquiv e`. -/
@[simp, grind =]
theorem toCentralizerLatticeHom_centralizerLatticeIsoOfMulEquiv (e : G ≃* H) :
    (centralizerLatticeIsoOfMulEquiv e).toCentralizerLatticeHom =
      (isCentralizerRespecting_of_mulEquiv e).centralizerLatticeHom := by
  ext C : 1
  apply CentralizerLattice.toSubgroup_injective
  rfl

end CentralizerLatticeIsoOfMulEquiv

end Papers.arxiv_2605_14095
