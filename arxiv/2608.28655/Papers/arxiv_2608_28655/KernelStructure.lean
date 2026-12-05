module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliana Coelho, "Type of homomorphisms of
   complex tori", arXiv:2608.28655, https://arxiv.org/abs/2608.28655. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Quotient
public import Papers.arxiv_2608_28655.Homomorphisms

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Algebra.Module.ZLattice.Ker
import TauCeti.Topology.Algebra.Module.DiscretePreimage

/-!
# Kernel Component Group and Stein Factorization of Complex Torus Homomorphisms

Formalization of the rank formulas, identity component $(\ker f)_0$, Stein factorization, and
kernel component-group structure theorem in Section 3 ("Homomorphisms") of Juliana Coelho's
preprint *"Type of homomorphisms of complex tori"* (`arXiv:2608.28655`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_28655.kerAnalyticSubspace`, `Papers.arxiv_2608_28655.kerAnalyticLattice`,
  `Papers.arxiv_2608_28655.kerAnalyticTorusContinuousAddEquiv`: the complex subspace
  $V'' = \ker \rho_a(f)$, its full lattice $L'' = V'' \cap L_1$, and the topological group
  isomorphism identifying the complex subtorus $V'' / L''$ with $(\ker f)_0$.
* `Papers.arxiv_2608_28655.homRank_eq_two_mul_finrank_range`,
  `Papers.arxiv_2608_28655.homRank_eq_two_mul_sub_finrank_ker`,
  `Papers.arxiv_2608_28655.finite_ker_iff_homRank_eq_two_mul_finrank`: dimension formulas
  $r = 2 \dim \mathrm{im}\, f = 2(\dim T_1 - \dim (\ker f)_0)$ and the finite-kernel rank
  characterization.
* `Papers.arxiv_2608_28655.kerAddEquivOfFinite`,
  `Papers.arxiv_2608_28655.ker_equiv_pi_zmod_of_finite`: finite-kernel specialization
  $\ker f \cong \mathbb{Z}_{d_1(f)} \times \cdots \times \mathbb{Z}_{d_r(f)}$.
* `Papers.arxiv_2608_28655.steinSubspace`, `Papers.arxiv_2608_28655.steinQuotientLattice`,
  `Papers.arxiv_2608_28655.steinProj`, `Papers.arxiv_2608_28655.steinInduced`,
  `Papers.arxiv_2608_28655.stein_factorization`, `Papers.arxiv_2608_28655.homType_steinInduced`:
  the Stein factorization $f = g \circ p$ through $T_1 / (\ker f)_0$ and equality of types.
* `Papers.arxiv_2608_28655.kerQuotientKerZeroComponentAddEquiv`,
  `Papers.arxiv_2608_28655.ker_quotient_kerZeroComponent_equiv_pi_zmod`: general kernel
  component-group structure theorem
  $\ker f / (\ker f)_0 \cong \mathbb{Z}_{d_1(f)} \times \cdots \times \mathbb{Z}_{d_r(f)}$.

## Source correspondence

* Section 3 (, dimension formulas and finite-kernel criterion):
  `homRank_eq_two_mul_finrank_range`, `homRank_eq_two_mul_sub_finrank_ker`,
  `finite_ker_iff_homRank_eq_two_mul_finrank`.
* Theorem 6: `kerAnalyticSubspace`, `kerAnalyticLattice`,
  `kerAnalyticTorusContinuousAddEquiv`, `kerAddEquivOfFinite`, `ker_equiv_pi_zmod_of_finite`,
  `steinSubspace`, `steinQuotientLattice`, `steinProj`, `steinInduced`, `stein_factorization`,
  `homType_steinInduced`, `kerQuotientKerZeroComponentAddEquiv`,
  `ker_quotient_kerZeroComponent_equiv_pi_zmod`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_28655

open Function Matrix Set Submodule
open scoped Matrix

section KernelStructureAndStein

private def zmodCongr {m n : ℕ} (h : m = n) : ZMod m ≃+ ZMod n := h ▸ AddEquiv.refl (ZMod m)

private def piZModCongr {r₁ r₂ : ℕ} {d₁ : Fin r₁ → ℕ} {d₂ : Fin r₂ → ℕ}
    (hr : r₁ = r₂) (hd : ∀ i : Fin r₂, d₁ (Fin.cast hr.symm i) = d₂ i) :
    ((j : Fin r₁) → ZMod (d₁ j)) ≃+ ((i : Fin r₂) → ZMod (d₂ i)) := by
  subst hr; exact AddEquiv.piCongrRight fun i ↦ zmodCongr (hd i)

variable {V₁ V₂ : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedSpace ℂ V₁]
  [IsScalarTower ℝ ℂ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedSpace ℂ V₂]
  [IsScalarTower ℝ ℂ V₂] [FiniteDimensional ℝ V₂]
  {L₁ : Submodule ℤ V₁} {L₂ : Submodule ℤ V₂}
  [DiscreteTopology L₁] [DiscreteTopology L₂]

private theorem analyticRep_apply_ofZLatticeBasis_of_smithBlock [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    {n₁ n₂ r : ℕ} (f : Complex.ComplexTorusHom L₁ L₂)
    (b₁ : Module.Basis (Fin n₁) ℤ L₁) (b₂ : Module.Basis (Fin n₂) ℤ L₂)
    {d : Fin r → ℤ} (hmat : LinearMap.toMatrix b₁ b₂ f.rationalRep = smithBlock d)
    (hr₂ : r ≤ n₂) (j : Fin n₁) :
    f.analyticRep ((b₁.ofZLatticeBasis ℝ L₁) j) =
      if hj : (j : ℕ) < r then
        (d ⟨j, hj⟩ : ℝ) • (b₂.ofZLatticeBasis ℝ L₂) (Fin.castLE hr₂ ⟨j, hj⟩)
      else 0 := by
  rw [Module.Basis.ofZLatticeBasis_apply, ← f.coe_rationalRep_apply]
  have hsum : f.rationalRep (b₁ j) = ∑ i : Fin n₂, (Matrix.rectDiagonal n₂ n₁ d i j) • b₂ i := by
    change f.rationalRep (b₁ j) = ∑ i : Fin n₂, (smithBlock d i j) • b₂ i
    rw [← hmat]
    simp_rw [LinearMap.toMatrix_apply]
    exact (b₂.sum_repr (f.rationalRep (b₁ j))).symm
  rw [hsum, Submodule.coe_sum]
  split_ifs with hj
  · have hsingle : ∀ i : Fin n₂, i ≠ Fin.castLE hr₂ ⟨j, hj⟩ →
        ((Matrix.rectDiagonal n₂ n₁ d i j • b₂ i : L₂) : V₂) = 0 := fun i hi ↦ by
      have hne : (i : ℕ) ≠ (j : ℕ) := fun heq ↦ hi (Fin.ext heq)
      rw [Matrix.rectDiagonal_apply_ne _ _ _ hne, zero_smul, ZeroMemClass.coe_zero]
    rw [Finset.sum_eq_single (Fin.castLE hr₂ ⟨j, hj⟩) (fun i _ hi ↦ hsingle i hi)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    have heq : ((Fin.castLE hr₂ ⟨j, hj⟩ : Fin n₂) : ℕ) = (j : ℕ) := rfl
    rw [Matrix.rectDiagonal_apply_same _ _ _ _ _ heq hj, Submodule.coe_smul_of_tower,
      ← Int.cast_smul_eq_zsmul ℝ, Module.Basis.ofZLatticeBasis_apply]
    rfl
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < r
    · rw [Matrix.rectDiagonal_apply_ne _ _ _ (by omega), zero_smul, ZeroMemClass.coe_zero]
    · rw [Matrix.rectDiagonal_apply_of_ge _ _ _ (Nat.le_of_not_lt hi), zero_smul,
        ZeroMemClass.coe_zero]

/-- The complex subspace $V'' = \ker \rho_a(f) \le V_1$. -/
noncomputable def kerAnalyticSubspace (f : Complex.ComplexTorusHom L₁ L₂) : Submodule ℂ V₁ :=
  LinearMap.ker f.analyticRep

theorem kerAnalyticSubspace_def (f : Complex.ComplexTorusHom L₁ L₂) :
    kerAnalyticSubspace f = LinearMap.ker f.analyticRep := by rfl

@[simp, grind =]
theorem mem_kerAnalyticSubspace_iff {f : Complex.ComplexTorusHom L₁ L₂} {x : V₁} :
    x ∈ kerAnalyticSubspace f ↔ f.analyticRep x = 0 := by rfl

instance instIsClosedKerAnalyticSubspace (f : Complex.ComplexTorusHom L₁ L₂) :
    IsClosed (kerAnalyticSubspace f : Set V₁) := by
  have : FiniteDimensional ℂ V₁ := .of_restrictScalars_finite ℝ ℂ V₁
  exact (kerAnalyticSubspace f).isClosed_of_finiteDimensional

instance instFiniteDimensionalRealKerAnalyticSubspace (f : Complex.ComplexTorusHom L₁ L₂) :
    FiniteDimensional ℝ (kerAnalyticSubspace f) :=
  .of_injective ((kerAnalyticSubspace f).subtype.restrictScalars ℝ) Subtype.val_injective

instance instFiniteDimensionalRealQuotientKerAnalyticSubspace
    (f : Complex.ComplexTorusHom L₁ L₂) :
    FiniteDimensional ℝ (V₁ ⧸ kerAnalyticSubspace f) :=
  Module.Finite.equiv ((Submodule.Quotient.restrictScalarsEquiv ℝ (kerAnalyticSubspace f)).symm)

/-- The rank $r$ of $f$ equals the real dimension of $\mathrm{im}\,\rho_a(f)$. -/
theorem homRank_eq_finrank_real_range [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) :
    homRank f = Module.finrank ℝ (LinearMap.range (f.analyticRep.restrictScalars ℝ)) := by
  obtain ⟨b₁, b₂, hmat⟩ := exists_smithNormalForm_bases f
  have hr₁ : homRank f ≤ 2 * Module.finrank ℂ V₁ := homRank_le_two_mul_finrank_domain f
  have hr₂ : homRank f ≤ 2 * Module.finrank ℂ V₂ := homRank_le_two_mul_finrank_codomain f
  let b₁ℝ := b₁.ofZLatticeBasis ℝ L₁
  let b₂ℝ := b₂.ofZLatticeBasis ℝ L₂
  let Fℝ := f.analyticRep.restrictScalars ℝ
  let v : Fin (homRank f) → V₂ := fun k ↦ b₂ℝ (Fin.castLE hr₂ k)
  have hrange : LinearMap.range Fℝ = Submodule.span ℝ (Set.range v) := by
    rw [← Submodule.map_top, b₁ℝ.span_eq.symm, Submodule.map_span]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      change f.analyticRep (b₁ℝ j) ∈ Submodule.span ℝ (Set.range v)
      rw [analyticRep_apply_ofZLatticeBasis_of_smithBlock f b₁ b₂ hmat hr₂ j]
      split_ifs with hj
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
      · exact Submodule.zero_mem _
    · rintro _ ⟨k, rfl⟩
      have hd_ne : (homInvariantFactor f (k.1 + 1) : ℝ) ≠ 0 :=
        Int.cast_ne_zero.mpr (homInvariantFactor_pos f (by omega) (by omega)).ne'
      have hj := analyticRep_apply_ofZLatticeBasis_of_smithBlock f b₁ b₂ hmat hr₂
        (Fin.castLE hr₁ k)
      have hlt : ((Fin.castLE hr₁ k : Fin (2 * Module.finrank ℂ V₁)) : ℕ) < homRank f := k.isLt
      simp only [hlt, ↓reduceDIte] at hj
      have hmem : Fℝ (b₁ℝ (Fin.castLE hr₁ k)) ∈ Submodule.span ℝ (Fℝ '' Set.range b₁ℝ) :=
        Submodule.subset_span ⟨b₁ℝ (Fin.castLE hr₁ k), ⟨Fin.castLE hr₁ k, rfl⟩, rfl⟩
      have hsmul := Submodule.smul_mem _ (homInvariantFactor f (k.1 + 1) : ℝ)⁻¹ hmem
      change (homInvariantFactor f (k.1 + 1) : ℝ)⁻¹ • f.analyticRep (b₁ℝ (Fin.castLE hr₁ k)) ∈ _
        at hsmul
      have hk_val : ((Fin.castLE hr₁ k : Fin (2 * Module.finrank ℂ V₁)) : ℕ) = k.1 := rfl
      have hk_fin : (⟨((Fin.castLE hr₁ k : Fin (2 * Module.finrank ℂ V₁)) : ℕ), hlt⟩ :
          Fin (homRank f)) = k := by ext; rfl
      rw [hk_fin, hk_val] at hj
      rw [hj, smul_smul, inv_mul_cancel₀ hd_ne, one_smul] at hsmul
      exact hsmul
  have hli : LinearIndependent ℝ v :=
    b₂ℝ.linearIndependent.comp (Fin.castLE hr₂) (Fin.castLE_injective hr₂)
  rw [hrange, ← Set.finrank, ← linearIndependent_iff_card_eq_finrank_span.mp hli, Fintype.card_fin]

/-- Dimension formula $r = 2 \dim_{\mathbb{C}} \mathrm{im}\,\rho_a(f)$. -/
theorem homRank_eq_two_mul_finrank_range [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) :
    homRank f = 2 * Module.finrank ℂ (LinearMap.range f.analyticRep) := by
  rw [homRank_eq_finrank_real_range f]
  have : FiniteDimensional ℝ (LinearMap.range f.analyticRep) :=
    inferInstanceAs (FiniteDimensional ℝ ((LinearMap.range f.analyticRep).restrictScalars ℝ))
  exact finrank_real_eq_two_mul_finrank_complex (LinearMap.range f.analyticRep)

/-- The complex dimension of $\ker \rho_a(f)$ is at most $\dim_{\mathbb{C}} V_1$. -/
theorem finrank_kerAnalyticSubspace_le (f : Complex.ComplexTorusHom L₁ L₂) :
    Module.finrank ℂ (kerAnalyticSubspace f) ≤ Module.finrank ℂ V₁ := by
  have : FiniteDimensional ℂ V₁ := .of_restrictScalars_finite ℝ ℂ V₁
  exact Submodule.finrank_le (kerAnalyticSubspace f)

/-- Dimension formula $r = 2 (\dim_{\mathbb{C}} V_1 - \dim_{\mathbb{C}} \ker \rho_a(f))$. -/
theorem homRank_eq_two_mul_sub_finrank_ker [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) :
    homRank f = 2 * (Module.finrank ℂ V₁ - Module.finrank ℂ (kerAnalyticSubspace f)) := by
  have : FiniteDimensional ℂ V₁ := .of_restrictScalars_finite ℝ ℂ V₁
  have hrn := LinearMap.finrank_range_add_finrank_ker f.analyticRep
  rw [← kerAnalyticSubspace_def] at hrn
  rw [homRank_eq_two_mul_finrank_range]
  omega

/-- The sublattice $L'' = V'' \cap L_1$ inside $V'' = \ker \rho_a(f)$. -/
noncomputable abbrev kerAnalyticLattice (f : Complex.ComplexTorusHom L₁ L₂) :
    Submodule ℤ (kerAnalyticSubspace f) :=
  ZLattice.comap ℂ L₁ (kerAnalyticSubspace f).subtype

@[grind =]
theorem mem_kerAnalyticLattice_iff {f : Complex.ComplexTorusHom L₁ L₂}
    {x : kerAnalyticSubspace f} : x ∈ kerAnalyticLattice f ↔ (x : V₁) ∈ L₁ := by rfl

/-- The intersection $L'' = \ker \rho_a(f) \cap L_1$ is a full lattice in $\ker \rho_a(f)$. -/
theorem kerAnalyticLattice_isZLattice [IsZLattice ℝ L₁] (f : Complex.ComplexTorusHom L₁ L₂) :
    IsZLattice ℝ (kerAnalyticLattice f) :=
  ZLattice.isZLattice_comap_ker_subtype L₁ f.analyticRep f.analyticRep_map_le

instance instIsZLatticeKerAnalyticLattice [IsZLattice ℝ L₁] (f : Complex.ComplexTorusHom L₁ L₂) :
    IsZLattice ℝ (kerAnalyticLattice f) := kerAnalyticLattice_isZLattice f

private theorem ker_set_eq_image_preimage (f : Complex.ComplexTorusHom L₁ L₂) :
    (f.toAddMonoidHom.ker : Set (AddAction.orbitRel.Quotient L₁ V₁)) =
      Quotient.mk (AddAction.orbitRel L₁ V₁) '' (f.analyticRep ⁻¹' (L₂ : Set V₂)) := by
  have hf_hom : f.toAddMonoidHom = L₁.orbitRelQuotientMap L₂ (f.analyticRep.restrictScalars ℤ)
      (Submodule.map_le_iff_le_comap.mp f.analyticRep_map_le) := by
    conv_lhs => rw [← f.ofLinearMap_analyticRep]
    exact Complex.ComplexTorusHom.ofLinearMap_toAddMonoidHom _ _
  rw [hf_hom]; simp [Submodule.ker_orbitRelQuotientMap]

/-- In `V₁ / L₁`, the image of `kerZeroComponent f` equals the image of `kerAnalyticSubspace f`
under the quotient map `V₁ → V₁ / L₁`. -/
theorem image_coe_kerZeroComponent (f : Complex.ComplexTorusHom L₁ L₂) :
    Subtype.val '' (kerZeroComponent f : Set f.toAddMonoidHom.ker) =
      Quotient.mk (AddAction.orbitRel L₁ V₁) '' (kerAnalyticSubspace f : Set V₁) := by
  have : FiniteDimensional ℂ V₁ := .of_restrictScalars_finite ℝ ℂ V₁
  have hcont : Continuous f.analyticRep := f.analyticRep.continuous_of_finiteDimensional
  rw [coe_kerZeroComponent, kerAnalyticSubspace_def]
  refine (connectedComponentIn_eq_image (zero_mem f.toAddMonoidHom.ker)).symm.trans ?_
  rw [ker_set_eq_image_preimage f]
  exact Submodule.connectedComponentIn_orbitRelQuotient_mk_image_preimage L₁ f.analyticRep
    hcont f.analyticRep_map_le

/-- The identity component $(\ker f)_0$ is an open subset of $\ker f$. -/
theorem isOpen_kerZeroComponent (f : Complex.ComplexTorusHom L₁ L₂) :
    IsOpen (kerZeroComponent f : Set f.toAddMonoidHom.ker) := by
  have : FiniteDimensional ℂ V₁ := .of_restrictScalars_finite ℝ ℂ V₁
  have hcont : Continuous f.analyticRep := f.analyticRep.continuous_of_finiteDimensional
  obtain ⟨U, hUo, hUeq⟩ := Submodule.exists_isOpen_inter_orbitRelQuotient_mk_image_preimage
    L₁ f.analyticRep hcont f.analyticRep_map_le
  have hpre : (kerZeroComponent f : Set f.toAddMonoidHom.ker) = Subtype.val ⁻¹' U := by
    ext z
    refine ⟨fun hz ↦ ?_, fun hzU ↦ ?_⟩
    · have hmem : (z : AddAction.orbitRel.Quotient L₁ V₁) ∈
          Subtype.val '' (kerZeroComponent f : Set f.toAddMonoidHom.ker) := ⟨z, hz, rfl⟩
      rw [image_coe_kerZeroComponent, kerAnalyticSubspace_def, ← hUeq] at hmem
      exact hmem.1
    · have hmem : (z : AddAction.orbitRel.Quotient L₁ V₁) ∈
          U ∩ Quotient.mk (AddAction.orbitRel L₁ V₁) '' (f.analyticRep ⁻¹' (L₂ : Set V₂)) :=
        ⟨hzU, ker_set_eq_image_preimage f ▸ z.2⟩
      rw [hUeq, ← kerAnalyticSubspace_def, ← image_coe_kerZeroComponent] at hmem
      obtain ⟨w, hw, hwz⟩ := hmem
      rwa [Subtype.ext hwz] at hw
  rw [hpre]; exact hUo.preimage continuous_subtype_val

/-- The identity component $(\ker f)_0$ is a clopen subset of $\ker f$. -/
theorem isClopen_kerZeroComponent (f : Complex.ComplexTorusHom L₁ L₂) :
    IsClopen (kerZeroComponent f : Set f.toAddMonoidHom.ker) :=
  ⟨isClosed_kerZeroComponent f, isOpen_kerZeroComponent f⟩

/-- Topological group isomorphism identifying the complex subtorus
$\ker \rho_a(f) / (\ker \rho_a(f) \cap L_1)$ with the identity component $(\ker f)_0$. -/
noncomputable def kerAnalyticTorusContinuousAddEquiv [IsZLattice ℝ L₁]
    (f : Complex.ComplexTorusHom L₁ L₂) :
    AddAction.orbitRel.Quotient (kerAnalyticLattice f) (kerAnalyticSubspace f) ≃ₜ+
      kerZeroComponent f := by
  let ι := (kerAnalyticLattice f).orbitRelQuotientMap L₁
    ((kerAnalyticSubspace f).subtype.restrictScalars ℤ) le_rfl
  have hclosed : Topology.IsClosedEmbedding ι :=
    Submodule.isClosedEmbedding_orbitRelQuotientMap_subtype L₁ (kerAnalyticSubspace f)
  have hmem : ∀ t, ∃ z : f.toAddMonoidHom.ker, z ∈ kerZeroComponent f ∧ (z : _) = ι t := by
    intro t
    induction t using Quotient.inductionOn with | h v =>
    have hv_img : Quotient.mk (AddAction.orbitRel L₁ V₁) (v : V₁) ∈
        Subtype.val '' (kerZeroComponent f : Set f.toAddMonoidHom.ker) := by
      rw [image_coe_kerZeroComponent]; exact ⟨v.1, v.2, rfl⟩
    obtain ⟨z, hz, hzv⟩ := hv_img
    exact ⟨z, hz, hzv.trans (Submodule.orbitRelQuotientMap_mk (kerAnalyticLattice f) L₁
      ((kerAnalyticSubspace f).subtype.restrictScalars ℤ) le_rfl v).symm⟩
  let φ : AddAction.orbitRel.Quotient (kerAnalyticLattice f) (kerAnalyticSubspace f) →+
      kerZeroComponent f :=
    { toFun t := ⟨⟨ι t, by obtain ⟨z, -, hzt⟩ := hmem t; rw [← hzt]; exact z.2⟩,
        by obtain ⟨z, hz, hzt⟩ := hmem t; rwa [show (⟨ι t, _⟩ : f.toAddMonoidHom.ker) = z from
          Subtype.ext hzt.symm]⟩
      map_zero' := by ext; simp [map_zero]
      map_add' x y := by ext; simp [map_add] }
  have hbij : Bijective φ := by
    refine ⟨fun x y hxy ↦ hclosed.injective (congrArg (fun u : kerZeroComponent f ↦ u.1.1) hxy),
      fun ⟨z, hz⟩ ↦ ?_⟩
    have hz_img : (z : AddAction.orbitRel.Quotient L₁ V₁) ∈
        Quotient.mk (AddAction.orbitRel L₁ V₁) '' (kerAnalyticSubspace f : Set V₁) := by
      rw [← image_coe_kerZeroComponent]; exact ⟨z, hz, rfl⟩
    obtain ⟨v, hv, hvz⟩ := hz_img
    let v' : kerAnalyticSubspace f := ⟨v, hv⟩
    refine ⟨Quotient.mk _ v', ?_⟩
    ext; change ι (Quotient.mk _ v') = z.1
    rw [Submodule.orbitRelQuotientMap_mk (kerAnalyticLattice f) L₁
      ((kerAnalyticSubspace f).subtype.restrictScalars ℤ) le_rfl v']
    exact hvz
  have hφ_emb : Topology.IsEmbedding φ := by
    have hemb_sub : Topology.IsEmbedding (fun u : kerZeroComponent f ↦ u.1.1) :=
      Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
    exact Topology.IsEmbedding.of_comp
      (hclosed.isEmbedding.continuous.subtype_mk _ |>.subtype_mk _)
      hemb_sub.continuous hclosed.isEmbedding
  exact
    { toAddEquiv := AddEquiv.ofBijective φ hbij
      continuous_toFun := hφ_emb.continuous
      continuous_invFun := (hφ_emb.toHomeomorphOfSurjective hbij.surjective).symm.continuous }

/-- If $\ker \rho_a(f) = 0$, then $\ker f$ is isomorphic to $\prod_{i=1}^r \mathbb{Z}_{d_i(f)}$. -/
noncomputable def kerAddEquivOfKerAnalyticSubspaceEqBot [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (hbot : kerAnalyticSubspace f = ⊥) :
    f.toAddMonoidHom.ker ≃+
      ((i : Fin (homRank f)) → ZMod (homInvariantFactor f (i.1 + 1)).natAbs) := by
  let hsnf := exists_smithNormalForm_bases f
  let b₁ := hsnf.choose
  let b₂ := hsnf.choose_spec.choose
  have hmat := hsnf.choose_spec.choose_spec
  have hr_eq : homRank f = 2 * Module.finrank ℂ V₁ := by
    have h0 : Module.finrank ℂ (kerAnalyticSubspace f) = 0 := by rw [hbot, finrank_bot]
    simpa [h0] using homRank_eq_two_mul_sub_finrank_ker f
  have hr₂ : homRank f ≤ 2 * Module.finrank ℂ V₂ := homRank_le_two_mul_finrank_codomain f
  let b₁ℝ := b₁.ofZLatticeBasis ℝ L₁
  let b₂ℝ := b₂.ofZLatticeBasis ℝ L₂
  let M : Submodule ℤ V₁ := L₂.comap (f.analyticRep.restrictScalars ℤ)
  have hcoord : ∀ (v : V₁) (hv : f.analyticRep v ∈ L₂) (i : Fin (homRank f)),
      (b₂.repr ⟨f.analyticRep v, hv⟩ (Fin.castLE hr₂ i) : ℝ) =
        (homInvariantFactor f (i.1 + 1) : ℝ) * b₁ℝ.repr v (Fin.cast hr_eq i) := by
    intro v hv i
    rw [← Module.Basis.ofZLatticeBasis_repr_apply ℝ L₂ b₂ ⟨f.analyticRep v, hv⟩]
    change b₂ℝ.repr (f.analyticRep v) (Fin.castLE hr₂ i) = _
    conv_lhs =>
      rw [← b₁ℝ.sum_repr v, map_sum, map_sum]
      change Finsupp.lapply (R := ℕ) (Fin.castLE hr₂ i) _
      rw [map_sum]
    have hterm : ∀ j : Fin (2 * Module.finrank ℂ V₁),
        b₂ℝ.repr (f.analyticRep (b₁ℝ.repr v j • b₁ℝ j)) (Fin.castLE hr₂ i) =
          if j = Fin.cast hr_eq i then
            (homInvariantFactor f (i.1 + 1) : ℝ) * b₁ℝ.repr v (Fin.cast hr_eq i)
          else 0 := by
      intro j
      have hsmul : f.analyticRep (b₁ℝ.repr v j • b₁ℝ j) =
          b₁ℝ.repr v j • f.analyticRep (b₁ℝ j) :=
        (f.analyticRep.restrictScalars ℝ).map_smul _ _
      rw [hsmul, analyticRep_apply_ofZLatticeBasis_of_smithBlock f b₁ b₂ hmat hr₂ j]
      have hj : (j : ℕ) < homRank f := by have := j.isLt; omega
      simp only [hj, ↓reduceDIte]
      change b₂ℝ.repr
        (b₁ℝ.repr v j • ((homInvariantFactor f (j.1 + 1) : ℝ) • b₂ℝ (Fin.castLE hr₂ ⟨j, hj⟩)))
        (Fin.castLE hr₂ i) = _
      rw [map_smul, map_smul, b₂ℝ.repr_self, Finsupp.smul_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul, smul_eq_mul]
      by_cases hji : j = Fin.cast hr_eq i
      · subst hji
        have heq_val : ((Fin.cast hr_eq i : Fin (2 * Module.finrank ℂ V₁)) : ℕ) = i.1 := rfl
        simp only [↓reduceIte, heq_val, mul_one]
        exact mul_comm _ _
      · have hne_idx : Fin.castLE hr₂ ⟨j, hj⟩ ≠ Fin.castLE hr₂ i := fun h ↦
          hji (Fin.ext (congrArg (@Fin.val (homRank f)) (Fin.castLE_injective hr₂ h)))
        simp only [hji, hne_idx, ↓reduceIte, mul_zero]
    simp only [Finsupp.lapply_apply, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let πM : M →+ f.toAddMonoidHom.ker :=
    { toFun x := ⟨Quotient.mk (AddAction.orbitRel L₁ V₁) x.1, by
        rw [AddMonoidHom.mem_ker, Complex.ComplexTorusHom.coe_toAddMonoidHom,
          f.apply_mk_eq_mk_analyticRep, L₂.orbitRelQuotient_mk_eq_zero_iff]
        exact x.2⟩
      map_zero' := by ext; exact L₁.orbitRelQuotient_mk_zero
      map_add' x y := by ext; exact L₁.orbitRelQuotient_mk_add x.1 y.1 }
  have hπM_surj : Surjective πM := by
    rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with | h v =>
    exact ⟨⟨v, by
      rw [AddMonoidHom.mem_ker, Complex.ComplexTorusHom.coe_toAddMonoidHom,
        f.apply_mk_eq_mk_analyticRep, L₂.orbitRelQuotient_mk_eq_zero_iff] at hq
      exact hq⟩, rfl⟩
  let ψM : M →+ ((i : Fin (homRank f)) → ZMod (homInvariantFactor f (i.1 + 1)).natAbs) :=
    { toFun x i := (b₂.repr ⟨f.analyticRep x.1, x.2⟩ (Fin.castLE hr₂ i) :
        ZMod (homInvariantFactor f (i.1 + 1)).natAbs)
      map_zero' := by
        ext i
        have h0 : (⟨f.analyticRep (0 : M).1, (0 : M).2⟩ : L₂) = 0 := by ext; simp
        rw [h0, map_zero, Finsupp.zero_apply, Int.cast_zero, Pi.zero_apply]
      map_add' x y := by
        ext i
        have hadd : (⟨f.analyticRep (x + y).1, (x + y).2⟩ : L₂) =
            ⟨f.analyticRep x.1, x.2⟩ + ⟨f.analyticRep y.1, y.2⟩ := by
          ext; exact map_add f.analyticRep x.1 y.1
        rw [hadd, map_add, Finsupp.add_apply, Int.cast_add, Pi.add_apply] }
  have hψM_surj : Surjective ψM := by
    intro c
    let v : V₁ := ∑ i : Fin (homRank f),
      (((c i).val : ℝ) / (homInvariantFactor f (i.1 + 1) : ℝ)) • b₁ℝ (Fin.cast hr_eq i)
    have hFv : f.analyticRep v =
        ∑ i : Fin (homRank f), ((c i).val : ℤ) • (b₂ (Fin.castLE hr₂ i) : V₂) := by
      change (f.analyticRep.restrictScalars ℝ) v = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.map_smul, LinearMap.restrictScalars_apply,
        analyticRep_apply_ofZLatticeBasis_of_smithBlock f b₁ b₂ hmat hr₂ (Fin.cast hr_eq i)]
      have hi_lt : ((Fin.cast hr_eq i : Fin (2 * Module.finrank ℂ V₁)) : ℕ) < homRank f := i.isLt
      simp only [hi_lt, ↓reduceDIte]
      have hd_ne : (homInvariantFactor f (i.1 + 1) : ℝ) ≠ 0 :=
        Int.cast_ne_zero.mpr (homInvariantFactor_pos f (by omega) (by omega)).ne'
      have heq_idx : Fin.castLE hr₂ (⟨(Fin.cast hr_eq i : ℕ), hi_lt⟩ : Fin (homRank f)) =
          Fin.castLE hr₂ i := by ext; rfl
      have heq_val : ((Fin.cast hr_eq i : Fin (2 * Module.finrank ℂ V₁)) : ℕ) = i.1 := rfl
      rw [heq_idx, heq_val, smul_smul, div_mul_cancel₀ _ hd_ne,
        Module.Basis.ofZLatticeBasis_apply, Nat.cast_smul_eq_nsmul ℝ, natCast_zsmul]
    have hvL₂ : f.analyticRep v ∈ L₂ := by
      rw [hFv]; exact Submodule.sum_mem L₂ fun i _ ↦ L₂.smul_mem _ (b₂ (Fin.castLE hr₂ i)).2
    refine ⟨⟨v, hvL₂⟩, ?_⟩
    ext i
    have hl₂ : (⟨f.analyticRep v, hvL₂⟩ : L₂) =
        ∑ k : Fin (homRank f), ((c k).val : ℤ) • b₂ (Fin.castLE hr₂ k) := by ext; simp [hFv]
    have hinj : ∀ k : Fin (homRank f), Fin.castLE hr₂ k = Fin.castLE hr₂ i ↔ k = i :=
      fun k ↦ ⟨fun h ↦ Fin.castLE_injective hr₂ h, fun h ↦ h ▸ rfl⟩
    have hrepr : b₂.repr ⟨f.analyticRep v, hvL₂⟩ (Fin.castLE hr₂ i) = ((c i).val : ℤ) := by
      rw [hl₂, map_sum]
      change Finsupp.lapply (R := ℕ) (Fin.castLE hr₂ i) _ = _
      rw [map_sum]
      simp [Finsupp.lapply_apply, Module.Basis.repr_self, Finsupp.single_apply, hinj]
    have : NeZero (homInvariantFactor f (i.1 + 1)).natAbs :=
      ⟨(homInvariantFactor_natAbs_pos f i).ne'⟩
    simp [ψM, hrepr]
  have hker_eq : πM.ker = ψM.ker := by
    ext ⟨v, hv⟩
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, Subtype.ext_iff]
    change Quotient.mk (AddAction.orbitRel L₁ V₁) v = 0 ↔ _
    rw [L₁.orbitRelQuotient_mk_eq_zero_iff]
    refine ⟨fun hvL₁ ↦ ?_, fun h0 ↦ ?_⟩
    · ext i
      change (b₂.repr ⟨f.analyticRep v, hv⟩ (Fin.castLE hr₂ i) :
        ZMod (homInvariantFactor f (i.1 + 1)).natAbs) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, homInvariantFactor_natCast_natAbs f i]
      use b₁.repr ⟨v, hvL₁⟩ (Fin.cast hr_eq i)
      have h1 := hcoord v hv i
      rw [Module.Basis.ofZLatticeBasis_repr_apply ℝ L₁ b₁ ⟨v, hvL₁⟩ (Fin.cast hr_eq i)] at h1
      exact_mod_cast h1
    · rw [(b₁ℝ.sum_repr v).symm, (b₁.ofZLatticeBasis_span ℝ).symm]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      let i : Fin (homRank f) := Fin.cast hr_eq.symm j
      have hij : Fin.cast hr_eq i = j := by ext; rfl
      have hi0 := congrFun h0 i
      change (b₂.repr ⟨f.analyticRep v, hv⟩ (Fin.castLE hr₂ i) :
        ZMod (homInvariantFactor f (i.1 + 1)).natAbs) = 0 at hi0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, homInvariantFactor_natCast_natAbs f i] at hi0
      obtain ⟨k, hk⟩ := hi0
      have h1 := hcoord v hv i
      rw [hk, hij, Int.cast_mul] at h1
      have hd_ne : (homInvariantFactor f (i.1 + 1) : ℝ) ≠ 0 :=
        Int.cast_ne_zero.mpr (homInvariantFactor_pos f (by omega) (by omega)).ne'
      have hrepr_eq : b₁ℝ.repr v j = (k : ℝ) := mul_left_cancel₀ hd_ne h1.symm
      rw [hrepr_eq, Int.cast_smul_eq_zsmul]
      exact Submodule.smul_mem _ k (Submodule.subset_span ⟨j, rfl⟩)
  exact (QuotientAddGroup.quotientKerEquivOfSurjective πM hπM_surj).symm.trans <|
    (QuotientAddGroup.quotientAddEquivOfEq hker_eq).trans <|
      QuotientAddGroup.quotientKerEquivOfSurjective ψM hψM_surj

/-- If $\ker f$ is finite, then $\ker \rho_a(f) = 0$. -/
theorem kerAnalyticSubspace_eq_bot_of_finite_ker [IsZLattice ℝ L₁]
    (f : Complex.ComplexTorusHom L₁ L₂) (hf : Finite f.toAddMonoidHom.ker) :
    kerAnalyticSubspace f = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  by_contra hv0
  let γ : ℝ → f.toAddMonoidHom.ker := fun t ↦
    ⟨Quotient.mk (AddAction.orbitRel L₁ V₁) (t • v), by
      rw [AddMonoidHom.mem_ker, Complex.ComplexTorusHom.coe_toAddMonoidHom,
        f.apply_mk_eq_mk_analyticRep]
      have h0 : f.analyticRep (t • v) = 0 := by
        change (f.analyticRep.restrictScalars ℝ) (t • v) = 0
        rw [LinearMap.map_smul, LinearMap.restrictScalars_apply,
          mem_kerAnalyticSubspace_iff.mp hv, smul_zero]
      rw [h0, L₂.orbitRelQuotient_mk_zero]⟩
  have hfib : ∀ y : f.toAddMonoidHom.ker, Countable {t : ℝ // γ t = y} := fun y ↦ by
    by_cases hne : Nonempty {t : ℝ // γ t = y}
    · obtain ⟨⟨t₀, ht₀⟩⟩ := hne
      have : Countable L₁ := inferInstance
      refine Function.Injective.countable
        (f := fun s : {t : ℝ // γ t = y} ↦ (⟨(s.1 - t₀) • v, by
          have hs : Quotient.mk (AddAction.orbitRel L₁ V₁) (s.1 • v) =
              Quotient.mk (AddAction.orbitRel L₁ V₁) (t₀ • v) := by
            simpa [γ] using congrArg Subtype.val (s.2.trans ht₀.symm)
          rwa [L₁.orbitRelQuotient_mk_eq_mk_iff, ← sub_smul] at hs⟩ : L₁)) ?_
      intro s₁ s₂ h12
      exact Subtype.ext (sub_left_injective (smul_left_injective ℝ hv0 (congrArg Subtype.val h12)))
    · have : IsEmpty {t : ℝ // γ t = y} := not_nonempty_iff.mp hne
      infer_instance
  have : Countable f.toAddMonoidHom.ker := Finite.to_countable
  have : Countable ℝ := Countable.of_equiv _ (Equiv.sigmaFiberEquiv γ)
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr this)

/-- Characterization of finite kernel: $\ker f$ is finite if and only if $\ker \rho_a(f) = 0$. -/
theorem finite_ker_iff_kerAnalyticSubspace_eq_bot [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) :
    Finite f.toAddMonoidHom.ker ↔ kerAnalyticSubspace f = ⊥ := by
  refine ⟨kerAnalyticSubspace_eq_bot_of_finite_ker f, fun hbot ↦ ?_⟩
  have : ∀ i : Fin (homRank f), NeZero (homInvariantFactor f (i.1 + 1)).natAbs :=
    fun i ↦ ⟨(homInvariantFactor_natAbs_pos f i).ne'⟩
  exact Finite.of_equiv _ (kerAddEquivOfKerAnalyticSubspaceEqBot f hbot).symm.toEquiv

/-- Characterization of finite kernel by rank: $\ker f$ is finite if and only if
$r = 2 \dim_{\mathbb{C}} V_1$. -/
theorem finite_ker_iff_homRank_eq_two_mul_finrank [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) :
    Finite f.toAddMonoidHom.ker ↔ homRank f = 2 * Module.finrank ℂ V₁ := by
  have : FiniteDimensional ℂ V₁ := .of_restrictScalars_finite ℝ ℂ V₁
  rw [finite_ker_iff_kerAnalyticSubspace_eq_bot]
  refine ⟨fun hbot ↦ by rw [homRank_eq_two_mul_sub_finrank_ker, hbot, finrank_bot, Nat.sub_zero],
    fun hr ↦ ?_⟩
  have hle := finrank_kerAnalyticSubspace_le f
  have hsub := homRank_eq_two_mul_sub_finrank_ker f
  have h0 : Module.finrank ℂ (kerAnalyticSubspace f) = 0 := by omega
  have : FiniteDimensional ℂ (kerAnalyticSubspace f) := .of_restrictScalars_finite ℝ ℂ _
  let bS := Module.finBasis ℂ (kerAnalyticSubspace f)
  rw [eq_bot_iff]
  intro x hx
  have hsum := (bS.sum_repr ⟨x, hx⟩).symm
  have hemp : (Finset.univ : Finset (Fin (Module.finrank ℂ (kerAnalyticSubspace f)))) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun i _ ↦ Fin.elim0 (Fin.cast h0 i)
  rw [hemp, Finset.sum_empty] at hsum
  exact congrArg Subtype.val hsum

/-- If $\ker f$ is finite, then $\ker f \cong \mathbb{Z}_{d_1(f)} \times \cdots \times
\mathbb{Z}_{d_r(f)}$. -/
noncomputable def kerAddEquivOfFinite [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (hf : Finite f.toAddMonoidHom.ker) :
    f.toAddMonoidHom.ker ≃+
      ((i : Fin (homRank f)) → ZMod (homInvariantFactor f (i.1 + 1)).natAbs) :=
  kerAddEquivOfKerAnalyticSubspaceEqBot f (kerAnalyticSubspace_eq_bot_of_finite_ker f hf)

/-- Existence form of the finite-kernel structure theorem: if $\ker f$ is finite, then $\ker f$
is isomorphic as an additive group to $\prod_{i=1}^r \mathbb{Z}_{d_i(f)}$. -/
theorem ker_equiv_pi_zmod_of_finite [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (hf : Finite f.toAddMonoidHom.ker) :
    Nonempty (f.toAddMonoidHom.ker ≃+
      ((i : Fin (homRank f)) → ZMod (homInvariantFactor f (i.1 + 1)).natAbs)) :=
  ⟨kerAddEquivOfFinite f hf⟩

/-- The complex subspace $V'' = \ker \rho_a(f) \le V_1$ underlying the Stein factorization
$T_1 / (\ker f)_0 = (V_1 / V'') / (L_1 / L'')$. -/
noncomputable abbrev steinSubspace (f : Complex.ComplexTorusHom L₁ L₂) : Submodule ℂ V₁ :=
  kerAnalyticSubspace f

theorem steinSubspace_le_ker (f : Complex.ComplexTorusHom L₁ L₂) :
    steinSubspace f ≤ LinearMap.ker f.analyticRep := by
  rw [steinSubspace, kerAnalyticSubspace_def]

/-- The quotient lattice $L_1 / L'' = \mathrm{im}(L_1 \to V_1 / V'')$ inside $V_1 / V''$. -/
noncomputable def steinQuotientLattice (f : Complex.ComplexTorusHom L₁ L₂) :
    Submodule ℤ (V₁ ⧸ steinSubspace f) :=
  L₁.map ((steinSubspace f).mkQ.restrictScalars ℤ)

theorem steinQuotientLattice_def (f : Complex.ComplexTorusHom L₁ L₂) :
    steinQuotientLattice f = L₁.map ((steinSubspace f).mkQ.restrictScalars ℤ) := by rfl

@[simp, grind =]
theorem mem_steinQuotientLattice_iff {f : Complex.ComplexTorusHom L₁ L₂}
    {y : V₁ ⧸ steinSubspace f} :
    y ∈ steinQuotientLattice f ↔ ∃ x ∈ L₁, (steinSubspace f).mkQ x = y := by rfl

theorem map_mkQ_le_steinQuotientLattice (f : Complex.ComplexTorusHom L₁ L₂) :
    L₁.map ((steinSubspace f).mkQ.restrictScalars ℤ) ≤ steinQuotientLattice f := by
  rw [steinQuotientLattice_def]

theorem map_liftQ_le_steinInduced (f : Complex.ComplexTorusHom L₁ L₂) :
    (steinQuotientLattice f).map
      (((steinSubspace f).liftQ f.analyticRep (steinSubspace_le_ker f)).restrictScalars ℤ) ≤
      L₂ := by
  rw [steinQuotientLattice_def]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact f.analyticRep_map_le ⟨x, hx, rfl⟩

/-- Discreteness of the quotient lattice $L_1 / L''$ inside $V_1 / V''$. -/
instance instDiscreteTopologySteinQuotientLattice (f : Complex.ComplexTorusHom L₁ L₂) :
    DiscreteTopology (steinQuotientLattice f) := by
  have : FiniteDimensional ℂ (V₁ ⧸ steinSubspace f) :=
    .of_restrictScalars_finite ℝ ℂ (V₁ ⧸ steinSubspace f)
  let barF : (V₁ ⧸ steinSubspace f) →ₗ[ℂ] V₂ :=
    (steinSubspace f).liftQ f.analyticRep (steinSubspace_le_ker f)
  have hbarF_inj : Injective barF := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot' (steinSubspace f) f.analyticRep
      (kerAnalyticSubspace_def f)
  have hbarF_cont : Continuous barF := barF.continuous_of_finiteDimensional
  have hbarF_mem : ∀ y : steinQuotientLattice f, barF y.1 ∈ L₂ :=
    fun y ↦ map_liftQ_le_steinInduced f ⟨y.1, y.2, rfl⟩
  exact DiscreteTopology.of_continuous_injective
    (β := L₂) (f := fun y ↦ ⟨barF y.1, hbarF_mem y⟩)
    ((hbarF_cont.comp continuous_subtype_val).subtype_mk hbarF_mem)
    fun y₁ y₂ h12 ↦ Subtype.ext (hbarF_inj (congrArg Subtype.val h12))

/-- Fullness of the quotient lattice $L_1 / L''$ inside $V_1 / V''$. -/
instance instIsZLatticeSteinQuotientLattice [IsZLattice ℝ L₁]
    (f : Complex.ComplexTorusHom L₁ L₂) : IsZLattice ℝ (steinQuotientLattice f) where
  span_top := by
    let πR : V₁ →ₗ[ℝ] (V₁ ⧸ steinSubspace f) := (steinSubspace f).mkQ.restrictScalars ℝ
    have hset : (steinQuotientLattice f : Set (V₁ ⧸ steinSubspace f)) = πR '' (L₁ : Set V₁) :=
      rfl
    rw [hset, ← Submodule.map_span, IsZLattice.span_top (K := ℝ) (L := L₁), Submodule.map_top,
      LinearMap.range_eq_top]
    exact Submodule.mkQ_surjective (steinSubspace f)

/-- The projection $p : T_1 \to T_1 / (\ker f)_0$ of the Stein factorization of $f$. -/
noncomputable def steinProj (f : Complex.ComplexTorusHom L₁ L₂) :
    Complex.ComplexTorusHom L₁ (steinQuotientLattice f) :=
  Complex.ComplexTorusHom.ofLinearMap L₁ (steinQuotientLattice f) (steinSubspace f).mkQ
    (map_mkQ_le_steinQuotientLattice f)

theorem steinProj_def (f : Complex.ComplexTorusHom L₁ L₂) :
    steinProj f =
      Complex.ComplexTorusHom.ofLinearMap L₁ (steinQuotientLattice f) (steinSubspace f).mkQ
        (map_mkQ_le_steinQuotientLattice f) := by rfl

@[simp]
theorem analyticRep_steinProj (f : Complex.ComplexTorusHom L₁ L₂) :
    (steinProj f).analyticRep = (steinSubspace f).mkQ := by
  rw [steinProj_def, Complex.ComplexTorusHom.analyticRep_ofLinearMap]

@[grind =]
theorem steinProj_apply_mk (f : Complex.ComplexTorusHom L₁ L₂) (x : V₁) :
    steinProj f (Quotient.mk (AddAction.orbitRel L₁ V₁) x) =
      Quotient.mk (AddAction.orbitRel (steinQuotientLattice f) (V₁ ⧸ steinSubspace f))
        ((steinSubspace f).mkQ x) := by
  rw [steinProj_def, Complex.ComplexTorusHom.ofLinearMap_apply_mk]

/-- The induced homomorphism $g : T_1 / (\ker f)_0 \to T_2$ of the Stein factorization of $f$. -/
noncomputable def steinInduced (f : Complex.ComplexTorusHom L₁ L₂) :
    Complex.ComplexTorusHom (steinQuotientLattice f) L₂ :=
  Complex.ComplexTorusHom.ofLinearMap (steinQuotientLattice f) L₂
    ((steinSubspace f).liftQ f.analyticRep (steinSubspace_le_ker f))
    (map_liftQ_le_steinInduced f)

theorem steinInduced_def (f : Complex.ComplexTorusHom L₁ L₂) :
    steinInduced f =
      Complex.ComplexTorusHom.ofLinearMap (steinQuotientLattice f) L₂
        ((steinSubspace f).liftQ f.analyticRep (steinSubspace_le_ker f))
        (map_liftQ_le_steinInduced f) := by rfl

@[simp]
theorem analyticRep_steinInduced (f : Complex.ComplexTorusHom L₁ L₂) :
    (steinInduced f).analyticRep =
      (steinSubspace f).liftQ f.analyticRep (steinSubspace_le_ker f) := by
  rw [steinInduced_def, Complex.ComplexTorusHom.analyticRep_ofLinearMap]

@[grind =]
theorem steinInduced_apply_mk (f : Complex.ComplexTorusHom L₁ L₂) (x : V₁) :
    steinInduced f
        (Quotient.mk (AddAction.orbitRel (steinQuotientLattice f) (V₁ ⧸ steinSubspace f))
          ((steinSubspace f).mkQ x)) =
      f (Quotient.mk (AddAction.orbitRel L₁ V₁) x) := by
  rw [steinInduced_def, Complex.ComplexTorusHom.ofLinearMap_apply_mk, Submodule.mkQ_apply,
    Submodule.liftQ_apply, f.apply_mk_eq_mk_analyticRep]

/-- **Stein factorization**: every homomorphism $f : T_1 \to T_2$ factors as $f = g \circ p$
through $T_1 / (\ker f)_0$. -/
theorem stein_factorization (f : Complex.ComplexTorusHom L₁ L₂) :
    f = (steinInduced f).comp (steinProj f) := by
  apply Complex.ComplexTorusHom.analyticRep_injective
  rw [Complex.ComplexTorusHom.analyticRep_comp, analyticRep_steinInduced, analyticRep_steinProj,
    Submodule.liftQ_mkQ]

/-- Surjectivity of the Stein projection $p : T_1 \to T_1 / (\ker f)_0$. -/
theorem steinProj_surjective (f : Complex.ComplexTorusHom L₁ L₂) : Surjective (steinProj f) := by
  intro q
  induction q using Quotient.inductionOn with | h y =>
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (steinSubspace f) y
  exact ⟨Quotient.mk _ x, steinProj_apply_mk f x⟩

/-- The analytic representation of the Stein factor $g : T_1 / (\ker f)_0 \to T_2$ is injective. -/
theorem kerAnalyticSubspace_steinInduced_eq_bot (f : Complex.ComplexTorusHom L₁ L₂) :
    kerAnalyticSubspace (steinInduced f) = ⊥ := by
  rw [kerAnalyticSubspace_def, analyticRep_steinInduced]
  exact Submodule.ker_liftQ_eq_bot' (steinSubspace f) f.analyticRep (kerAnalyticSubspace_def f)

/-- The Stein factor $g : T_1 / (\ker f)_0 \to T_2$ has finite kernel. -/
theorem finite_ker_steinInduced [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) : Finite (steinInduced f).toAddMonoidHom.ker :=
  (finite_ker_iff_kerAnalyticSubspace_eq_bot (steinInduced f)).mpr
    (kerAnalyticSubspace_steinInduced_eq_bot f)

/-- Isomorphism $\ker f / (\ker f)_0 \cong \ker g$ for the Stein factorization $f = g \circ p$. -/
noncomputable def kerQuotientEquivKerSteinInduced (f : Complex.ComplexTorusHom L₁ L₂) :
    (f.toAddMonoidHom.ker ⧸ kerZeroComponent f) ≃+ (steinInduced f).toAddMonoidHom.ker := by
  let pKer : f.toAddMonoidHom.ker →+ (steinInduced f).toAddMonoidHom.ker :=
    { toFun z := ⟨steinProj f z.1, by
        rw [AddMonoidHom.mem_ker, Complex.ComplexTorusHom.coe_toAddMonoidHom,
          ← Complex.ComplexTorusHom.comp_apply, ← stein_factorization f]
        exact z.2⟩
      map_zero' := by ext; exact map_zero (steinProj f)
      map_add' x y := by ext; exact map_add (steinProj f) x.1 y.1 }
  have hp_surj : Surjective pKer := by
    rintro ⟨w, hw⟩
    obtain ⟨z, rfl⟩ := steinProj_surjective f w
    exact ⟨⟨z, by
      rw [AddMonoidHom.mem_ker, Complex.ComplexTorusHom.coe_toAddMonoidHom,
        stein_factorization f, Complex.ComplexTorusHom.comp_apply]
      exact hw⟩, rfl⟩
  have hp_ker : pKer.ker = kerZeroComponent f := by
    ext z
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
    change steinProj f z.1 = 0 ↔ z ∈ kerZeroComponent f
    obtain ⟨x, hx⟩ := Quotient.mk_surjective z.1
    rw [← hx, steinProj_apply_mk, (steinQuotientLattice f).orbitRelQuotient_mk_eq_zero_iff,
      mem_steinQuotientLattice_iff]
    refine ⟨?_, fun hz0 ↦ ?_⟩
    · rintro ⟨l, hl, hlx⟩
      have hx_sub : x - l ∈ kerAnalyticSubspace f := by
        change x - l ∈ steinSubspace f
        rw [← Submodule.ker_mkQ (steinSubspace f), LinearMap.mem_ker, map_sub, hlx, sub_self]
      have hz_img : z.1 ∈ Subtype.val '' (kerZeroComponent f : Set f.toAddMonoidHom.ker) := by
        rw [image_coe_kerZeroComponent, ← hx]
        exact ⟨x - l, hx_sub, L₁.orbitRelQuotient_mk_eq_mk_iff.mpr (by simpa using L₁.neg_mem hl)⟩
      obtain ⟨w, hw, hwz⟩ := hz_img
      rwa [Subtype.ext hwz] at hw
    · have hz_img : z.1 ∈ Quotient.mk (AddAction.orbitRel L₁ V₁) ''
          (kerAnalyticSubspace f : Set V₁) := by
        rw [← image_coe_kerZeroComponent]; exact ⟨z, hz0, rfl⟩
      rw [← hx] at hz_img
      obtain ⟨v, hv, hvx⟩ := hz_img
      rw [L₁.orbitRelQuotient_mk_eq_mk_iff] at hvx
      refine ⟨x - v, by simpa using L₁.neg_mem hvx, ?_⟩
      have hmk0 : (steinSubspace f).mkQ v = 0 :=
        LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact hv)
      rw [map_sub, hmk0, sub_zero]
  exact (QuotientAddGroup.quotientAddEquivOfEq hp_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective pKer hp_surj)

/-- Equality of determinantal divisors across the Stein factorization:
$\delta_k(g) = \delta_k(f)$ for all $k \in \mathbb{N}$. -/
theorem homDetDivisor_steinInduced [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (k : ℕ) :
    homDetDivisor (steinInduced f) k = homDetDivisor f k := by
  let Lbar := steinQuotientLattice f
  let L'' := kerAnalyticLattice f
  let m := 2 * Module.finrank ℂ (V₁ ⧸ steinSubspace f)
  let h := 2 * Module.finrank ℂ (kerAnalyticSubspace f)
  let b_bar : Module.Basis (Fin m) ℤ Lbar := canonicalLatticeBasis Lbar
  let b'' : Module.Basis (Fin h) ℤ L'' := canonicalLatticeBasis L''
  let b₂ := canonicalLatticeBasis L₂
  let qL : L₁ →ₗ[ℤ] Lbar := (steinProj f).rationalRep
  have hqL_apply : ∀ x : L₁, (qL x : V₁ ⧸ steinSubspace f) = (steinSubspace f).mkQ x.1 := fun x ↦ by
    rw [Complex.ComplexTorusHom.coe_rationalRep_apply, analyticRep_steinProj]
  have hqL_surj : Surjective qL := by
    rintro ⟨y, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, hx⟩, Subtype.ext (hqL_apply ⟨x, hx⟩)⟩
  choose l' hl' using fun i : Fin m ↦ hqL_surj (b_bar i)
  let s : Lbar →ₗ[ℤ] L₁ := b_bar.constr ℤ l'
  have hs_sec : ∀ y : Lbar, qL (s y) = y := fun y ↦ by
    have hext : qL.comp s = LinearMap.id := b_bar.ext fun i ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      simp [s, hl']
    exact LinearMap.congr_fun hext y
  let ιL : L'' →ₗ[ℤ] L₁ :=
    { toFun z := ⟨z.1.1, z.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hqL_ιL : ∀ z : L'', qL (ιL z) = 0 := fun z ↦
    Subtype.ext <| by
      rw [hqL_apply, ZeroMemClass.coe_zero]
      exact (Submodule.Quotient.mk_eq_zero (steinSubspace f)).mpr z.1.2
  let e_split : (Lbar × L'') ≃ₗ[ℤ] L₁ :=
    { toFun p := s p.1 + ιL p.2
      map_add' p₁ p₂ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' c p := by simp [smul_add]
      invFun x := (qL x, ⟨⟨x.1 - (s (qL x)).1, by
          rw [← Submodule.Quotient.mk_eq_zero (steinSubspace f)]
          change (steinSubspace f).mkQ (x.1 - (s (qL x)).1) = 0
          rw [map_sub, ← hqL_apply x, ← hqL_apply (s (qL x)), hs_sec (qL x), sub_self]⟩,
        L₁.sub_mem x.2 (s (qL x)).2⟩)
      left_inv := fun ⟨y, z⟩ ↦ by
        have hq : qL (s y + ιL z) = y := by rw [map_add, hs_sec, hqL_ιL, add_zero]
        refine Prod.ext hq ?_
        ext; change (s y + ιL z).1 - (s (qL (s y + ιL z))).1 = z.1.1
        rw [hq, AddMemClass.coe_add]
        change (s y).1 + z.1.1 - (s y).1 = z.1.1; abel
      right_inv x := by
        ext; change (s (qL x)).1 + (x.1 - (s (qL x)).1) = x.1; abel }
  let b₁_ext : Module.Basis (Fin (m + h)) ℤ L₁ :=
    ((b_bar.prod b'').map e_split).reindex finSumFinEquiv
  let Mg := LinearMap.toMatrix b_bar b₂ (steinInduced f).rationalRep
  let Mf := LinearMap.toMatrix b₁_ext b₂ f.rationalRep
  have hMf_apply : ∀ (i : Fin (2 * Module.finrank ℂ V₂)) (j : Fin (m + h)),
      Mf i j = if hj : (j : ℕ) < m then Mg i ⟨j, hj⟩ else 0 := by
    intro i j
    have hcomp_r : f.rationalRep = (steinInduced f).rationalRep.comp qL := by
      conv_lhs => rw [stein_factorization f]
      exact Complex.ComplexTorusHom.rationalRep_comp (steinInduced f) (steinProj f)
    dsimp only [Mf, Mg]
    rw [LinearMap.toMatrix_apply]
    split_ifs with hj
    · let j₁ : Fin m := ⟨j, hj⟩
      have hj_eq : j = Fin.castAdd h j₁ := by ext; rfl
      have hb_eq : b₁_ext j = s (b_bar j₁) := by rw [hj_eq]; simp [b₁_ext, e_split]
      rw [hcomp_r, LinearMap.comp_apply, hb_eq, hs_sec, LinearMap.toMatrix_apply]
    · have hge : m ≤ (j : ℕ) := Nat.le_of_not_lt hj
      let j₂ : Fin h := ⟨(j : ℕ) - m, by have := j.isLt; omega⟩
      have hj_eq : j = Fin.natAdd m j₂ := by ext; simp [j₂, hge]
      have hb_eq : b₁_ext j = ιL (b'' j₂) := by rw [hj_eq]; simp [b₁_ext, e_split]
      rw [hcomp_r, LinearMap.comp_apply, hb_eq, hqL_ιL, map_zero, map_zero, Finsupp.zero_apply]
  rw [homDetDivisor_eq_detDivisor_toMatrix (steinInduced f) b_bar b₂ k,
    homDetDivisor_eq_detDivisor_toMatrix f b₁_ext b₂ k]
  refine Int.dvd_antisymm (Matrix.detDivisor_nonneg Mg k) (Matrix.detDivisor_nonneg Mf k) ?_ ?_
  · rw [Matrix.dvd_detDivisor_iff]
    intro r_emb c_emb
    by_cases hc : ∀ a : Fin k, (c_emb a : ℕ) < m
    · let c' : Fin k ↪ Fin m :=
        ⟨fun a ↦ ⟨c_emb a, hc a⟩, fun a₁ a₂ hab ↦
          c_emb.injective (Fin.ext (congrArg (@Fin.val m) hab))⟩
      have hsub : Mf.submatrix r_emb c_emb = Mg.submatrix r_emb c' := by
        ext a₁ a₂; simp only [Matrix.submatrix_apply, hMf_apply, hc a₂, ↓reduceDIte]; rfl
      rw [hsub]; exact Matrix.detDivisor_dvd Mg r_emb c'
    · push Not at hc
      obtain ⟨a₀, ha₀⟩ := hc
      have hcol : ∀ a₁ : Fin k, (Mf.submatrix r_emb c_emb) a₁ a₀ = 0 := fun a₁ ↦ by
        simp [Matrix.submatrix_apply, hMf_apply, Nat.not_lt.mpr ha₀]
      rw [Matrix.det_eq_zero_of_column_eq_zero a₀ hcol]; exact dvd_zero _
  · rw [Matrix.dvd_detDivisor_iff]
    intro r_emb c_emb
    let c' : Fin k ↪ Fin (m + h) := c_emb.trans (Fin.castAddEmb h)
    have hsub : Mg.submatrix r_emb c_emb = Mf.submatrix r_emb c' := by
      ext a₁ a₂; simp [Matrix.submatrix_apply, hMf_apply, c']
    rw [hsub]; exact Matrix.detDivisor_dvd Mf r_emb c'

/-- Equality of ranks across the Stein factorization: $\mathrm{rank}(g) = \mathrm{rank}(f)$. -/
theorem homRank_steinInduced [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) : homRank (steinInduced f) = homRank f := by
  have h1 := (homRank_eq_iff (steinInduced f) (homRank (steinInduced f))).mp rfl
  rw [homDetDivisor_steinInduced, homDetDivisor_steinInduced] at h1
  exact ((homRank_eq_iff f (homRank (steinInduced f))).mpr h1).symm

/-- Equality of invariant factors across the Stein factorization: $d_k(g) = d_k(f)$. -/
theorem homInvariantFactor_steinInduced [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (k : ℕ) :
    homInvariantFactor (steinInduced f) k = homInvariantFactor f k := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hkr : k ≤ homRank f
    · rw [homInvariantFactor_eq_ediv (steinInduced f) (by omega)
          ((homRank_steinInduced f).symm ▸ hkr),
        homInvariantFactor_eq_ediv f (by omega) hkr,
        homDetDivisor_steinInduced, homDetDivisor_steinInduced]
    · have hlt : homRank f < k := Nat.lt_of_not_le hkr
      rw [homInvariantFactor_eq_zero_of_homRank_lt (steinInduced f)
          ((homRank_steinInduced f).symm ▸ hlt),
        homInvariantFactor_eq_zero_of_homRank_lt f hlt]

/-- Equality of types across the Stein factorization: $g$ and $f$ have the same type. -/
theorem homType_steinInduced [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) : homType (steinInduced f) = homType f := by
  refine List.ext_getElem (by simp [homRank_steinInduced]) fun k hk₁ hk₂ ↦ ?_
  simp [homInvariantFactor_steinInduced]

/-- **Kernel component-group structure theorem**: for any homomorphism $f : T_1 \to T_2$ of
complex tori of type $(d_1(f), \ldots, d_r(f))$,
$$\frac{\ker f}{(\ker f)_0} \cong \mathbb{Z}_{d_1(f)} \times \cdots \times \mathbb{Z}_{d_r(f)}.$$
-/
noncomputable def kerQuotientKerZeroComponentAddEquiv [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) :
    (f.toAddMonoidHom.ker ⧸ kerZeroComponent f) ≃+
      ((i : Fin (homRank f)) → ZMod (homInvariantFactor f (i.1 + 1)).natAbs) :=
  (kerQuotientEquivKerSteinInduced f).trans <|
    (kerAddEquivOfFinite (steinInduced f) (finite_ker_steinInduced f)).trans <|
      piZModCongr (homRank_steinInduced f) fun i ↦ by
        have hval : (Fin.cast (homRank_steinInduced f).symm i).1 = i.1 := rfl
        rw [hval, homInvariantFactor_steinInduced]

/-- Existence form of the kernel component-group structure theorem:
$\ker f / (\ker f)_0$ is isomorphic as an additive group to
$\prod_{i=1}^r \mathbb{Z}_{d_i(f)}$. -/
theorem ker_quotient_kerZeroComponent_equiv_pi_zmod [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) :
    Nonempty ((f.toAddMonoidHom.ker ⧸ kerZeroComponent f) ≃+
      ((i : Fin (homRank f)) → ZMod (homInvariantFactor f (i.1 + 1)).natAbs)) :=
  ⟨kerQuotientKerZeroComponentAddEquiv f⟩

end KernelStructureAndStein

end Papers.arxiv_2608_28655
