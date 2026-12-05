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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2608_28655.KernelStructure

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.ConnectedComponents

/-!
# Degree, Exponent, and Inverse Isogenies of Complex Tori

Formalization of the degree and connected-component formulas, the exponent and inverse-isogeny type
formulas, primitive isogenies, rational matrix criteria for the exponent, composition divisibility,
and the main summary theorem of Juliana Coelho's preprint *"Type of homomorphisms of complex tori"*
(`arXiv:2608.28655`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_28655.isCompact_ker`,
  `Papers.arxiv_2608_28655.card_connectedComponents_ker_eq_index`,
  `Papers.arxiv_2608_28655.finite_connectedComponents_ker`: compactness of $\ker f$ and
  identification of its connected components with the cosets of $(\ker f)_0$.
* `Papers.arxiv_2608_28655.homDegree_eq_homDetDivisor`,
  `Papers.arxiv_2608_28655.index_kerZeroComponent_eq_homDetDivisor`,
  `Papers.arxiv_2608_28655.card_connectedComponents_ker_eq_homDetDivisor`: formulas
  $\deg(f) = \delta_{2g_1}(f)$ and $|\pi_0(\ker f)| = [(\ker f) : (\ker f)_0] =
  \delta_{2(g_1 - h)}(f)$.
* `Papers.arxiv_2608_28655.existsUnique_inverseIsogeny`,
  `Papers.arxiv_2608_28655.inverseIsogeny`,
  `Papers.arxiv_2608_28655.isIsogeny_inverseIsogeny`: existence, uniqueness, and isogeny property
  of the inverse isogeny $f'$ characterized by $f \circ f' = e(f)$ and $f' \circ f = e(f)$.
* `Papers.arxiv_2608_28655.homExponent_eq_homInvariantFactor`,
  `Papers.arxiv_2608_28655.homDegree_eq_homExponent_mul_homDetDivisor_pred`,
  `Papers.arxiv_2608_28655.homInvariantFactor_inverseIsogeny`,
  `Papers.arxiv_2608_28655.homType_inverseIsogeny`,
  `Papers.arxiv_2608_28655.homExponent_eq_homInvariantFactor_one_mul_inverse`: exponent formula
  $e(f) = d_{2g_1}(f)$, degree factorization $\deg(f) = e(f) \cdot \delta_{2g_1 - 1}(f)$, and the
  type and exponent of the inverse isogeny $f'$.
* `Papers.arxiv_2608_28655.IsPrimitive`, `Papers.arxiv_2608_28655.isPrimitive_tfae`,
  `Papers.arxiv_2608_28655.isPrimitive_inverseIsogeny`: characterization of primitive isogenies
  and primitivity of the inverse isogeny.
* `Papers.arxiv_2608_28655.IsIntegralRatMatrix`,
  `Papers.arxiv_2608_28655.isLeast_homExponent_ratMatrix_inv`,
  `Papers.arxiv_2608_28655.isLeast_homExponent_inverseIsogeny_ratMatrix`,
  `Papers.arxiv_2608_28655.homExponent_comp_dvd_mul`: rational-matrix characterization of $e(f)$
  and $e(f')$ and divisibility $e(g \circ f) \mid e(g) \cdot e(f)$ for compositions of isogenies.
* `Papers.arxiv_2608_28655.intro_main_theorem`: combined summary theorem of the introduction.

## Source correspondence

* Section 1 & Subsection 3.1 (compactness and connected components of $\ker f$):
  `isClosed_ker`, `isCompact_ker`, `connectedComponent_ker_eq_vadd`,
  `card_connectedComponents_ker_eq_index`, `finite_connectedComponents_ker`.
* Subsection 3.1, Corollary 7:
  `homDegree_eq_homDetDivisor`, `index_kerZeroComponent_eq_homDetDivisor`,
  `card_connectedComponents_ker_eq_homDetDivisor`.
* Subsection 3.2 (exponent characterization and inverse isogeny):
  `homExponent_pos_of_finite_ker`, `isLeast_homExponent_of_finite_ker`,
  `bijective_analyticRep_of_isIsogeny`, `finrank_eq_of_isIsogeny`,
  `existsUnique_inverseIsogeny`, `inverseIsogeny`, `comp_inverseIsogeny`,
  `inverseIsogeny_comp`, `isIsogeny_inverseIsogeny`.
* Subsection 3.2, Corollary 8:
  `homExponent_eq_homInvariantFactor`, `homDegree_eq_homExponent_mul_homDetDivisor_pred`,
  `homInvariantFactor_inverseIsogeny`, `homInvariantFactor_inverseIsogeny_one`,
  `homType_inverseIsogeny`, `homType_inverseIsogeny_cons`,
  `homExponent_eq_homInvariantFactor_one_mul_inverse`.
* Subsection 3.2 (primitive isogenies remark):
  `IsPrimitive`, `isPrimitive_iff_int`, `isPrimitive_tfae`, `isPrimitive_inverseIsogeny`.
* Subsection 3.2, Corollary 9 and gcd remark:
  `IsIntegralRatMatrix`, `isUnit_det_rationalRep_toMatrix_rat`,
  `isIntegralRatMatrix_nsmul_inv_iff`, `homExponent_dvd_of_isIntegralRatMatrix_inv`,
  `isLeast_homExponent_ratMatrix_inv`, `isLeast_homExponent_inverseIsogeny_ratMatrix`.
* Subsection 3.2, Corollary 10:
  `IsIsogeny.comp`, `homExponent_comp_dvd_mul`.
* Section 1, Introduction Summary Theorem:
  `intro_main_theorem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_28655

open Function Matrix Set Submodule
open scoped Matrix Pointwise

section GeneralKernelProperties

variable {V₁ V₂ : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [LocallyCompactSpace V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [LocallyCompactSpace V₂]
  {L₁ : Submodule ℤ V₁} {L₂ : Submodule ℤ V₂}
  [DiscreteTopology L₁] [DiscreteTopology L₂]

/-- The kernel $\ker f$ of a homomorphism of complex tori is closed in the domain torus. -/
theorem isClosed_ker (f : Complex.ComplexTorusHom L₁ L₂) :
    IsClosed (f.toAddMonoidHom.ker : Set (AddAction.orbitRel.Quotient L₁ V₁)) := by
  have hpre : (f.toAddMonoidHom.ker : Set (AddAction.orbitRel.Quotient L₁ V₁)) =
      f ⁻¹' {(0 : AddAction.orbitRel.Quotient L₂ V₂)} := by
    ext x
    simp [AddMonoidHom.mem_ker]
  rw [hpre]
  exact isClosed_singleton.preimage f.continuous

/-- Every connected component of $\ker f$ is the translate $x + (\ker f)_0$ of the identity
component $(\ker f)_0$. -/
theorem connectedComponent_ker_eq_vadd (f : Complex.ComplexTorusHom L₁ L₂)
    (x : f.toAddMonoidHom.ker) :
    connectedComponent x = x +ᵥ (kerZeroComponent f : Set f.toAddMonoidHom.ker) := by
  have himg :=
    Homeomorph.image_connectedComponent (Homeomorph.addLeft x) (0 : f.toAddMonoidHom.ker)
  change _ = connectedComponent (x + 0) at himg
  rw [add_zero] at himg
  rw [coe_kerZeroComponent, ← himg]
  ext y
  rw [Set.mem_image, Set.mem_vadd_set]
  exact ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨z, hz, by change x + z = y at hzy; rwa [vadd_eq_add]⟩,
    fun ⟨z, hz, hzy⟩ ↦ ⟨z, hz, by change x + z = y; rwa [← vadd_eq_add]⟩⟩

private noncomputable def connectedComponentsKerEquivQuotient
    (f : Complex.ComplexTorusHom L₁ L₂) :
    ConnectedComponents f.toAddMonoidHom.ker ≃
      (f.toAddMonoidHom.ker ⧸ kerZeroComponent f) := by
  refine Equiv.ofBijective
    (Quotient.lift (fun x : f.toAddMonoidHom.ker ↦
        (QuotientAddGroup.mk x : f.toAddMonoidHom.ker ⧸ kerZeroComponent f))
      fun x y hxy ↦ ?_)
    ⟨?_, ?_⟩
  · have hcc : connectedComponent x = connectedComponent y := hxy
    have hy : y ∈ connectedComponent x := hcc ▸ mem_connectedComponent
    rw [connectedComponent_ker_eq_vadd, Set.mem_vadd_set] at hy
    rcases hy with ⟨z, hz, rfl⟩
    rw [QuotientAddGroup.eq, vadd_eq_add, neg_add_cancel_left]
    exact hz
  · intro c₁ c₂
    refine Quotient.inductionOn₂ c₁ c₂ fun x y h12 ↦ ?_
    change QuotientAddGroup.mk x = QuotientAddGroup.mk y at h12
    rw [QuotientAddGroup.eq] at h12
    apply ConnectedComponents.coe_eq_coe.mpr
    have hy : y ∈ connectedComponent x := by
      rw [connectedComponent_ker_eq_vadd, Set.mem_vadd_set]
      exact ⟨-x + y, h12, by simp [vadd_eq_add]⟩
    exact connectedComponent_eq hy
  · intro q
    induction q using QuotientAddGroup.induction_on with | H x =>
    exact ⟨ConnectedComponents.mk x, rfl⟩

/-- The number of connected components of $\ker f$ equals the index of $(\ker f)_0$ in $\ker f$. -/
theorem card_connectedComponents_ker_eq_index (f : Complex.ComplexTorusHom L₁ L₂) :
    Nat.card (ConnectedComponents f.toAddMonoidHom.ker) = (kerZeroComponent f).index := by
  rw [AddSubgroup.index]
  exact Nat.card_congr (connectedComponentsKerEquivQuotient f)

/-- If $\ker f$ is finite, then the exponent $e(f)$ is positive. -/
theorem homExponent_pos_of_finite_ker (f : Complex.ComplexTorusHom L₁ L₂)
    (hf : Finite f.toAddMonoidHom.ker) : 0 < homExponent f := by
  let _ := Fintype.ofFinite f.toAddMonoidHom.ker
  rw [homExponent_def]
  exact AddMonoid.exponent_pos_of_exists (Fintype.card f.toAddMonoidHom.ker) Fintype.card_pos
    fun _ ↦ card_nsmul_eq_zero

/-- For a homomorphism $f$ with finite kernel, $e(f)$ is the smallest positive integer $n$ such
that $n t = 0$ for all $t \in \ker f$. -/
theorem isLeast_homExponent_of_finite_ker (f : Complex.ComplexTorusHom L₁ L₂)
    (hf : Finite f.toAddMonoidHom.ker) :
    IsLeast {n : ℕ | 0 < n ∧ ∀ t ∈ f.toAddMonoidHom.ker, n • t = 0} (homExponent f) := by
  refine ⟨⟨homExponent_pos_of_finite_ker f hf, fun t ht ↦ ?_⟩, fun n ⟨hn, hkill⟩ ↦ ?_⟩
  · have hx := AddMonoid.exponent_nsmul_eq_zero (⟨t, ht⟩ : f.toAddMonoidHom.ker)
    rw [← homExponent_def f] at hx
    exact congrArg Subtype.val hx
  · rw [homExponent_def]
    exact AddMonoid.exponent_min' n hn fun x ↦ Subtype.ext (hkill x.1 x.2)

/-- A homomorphism $f : T_1 \to T_2$ of complex tori is **primitive** if it does not factor as
$f = n \cdot g$ for any integer $n \ge 2$ and homomorphism $g : T_1 \to T_2$. -/
def IsPrimitive (f : Complex.ComplexTorusHom L₁ L₂) : Prop :=
  ¬ ∃ (n : ℕ) (g : Complex.ComplexTorusHom L₁ L₂), 2 ≤ n ∧ f = n • g

theorem isPrimitive_def (f : Complex.ComplexTorusHom L₁ L₂) :
    IsPrimitive f = ¬ ∃ (n : ℕ) (g : Complex.ComplexTorusHom L₁ L₂), 2 ≤ n ∧ f = n • g := by
  rfl

@[simp, grind =]
theorem isPrimitive_iff {f : Complex.ComplexTorusHom L₁ L₂} :
    IsPrimitive f ↔ ¬ ∃ (n : ℕ) (g : Complex.ComplexTorusHom L₁ L₂), 2 ≤ n ∧ f = n • g := by
  rfl

/-- Equivalence between the natural-number and integer formulations of primitivity. -/
theorem isPrimitive_iff_int {f : Complex.ComplexTorusHom L₁ L₂} :
    IsPrimitive f ↔ ¬ ∃ (n : ℤ) (g : Complex.ComplexTorusHom L₁ L₂), 2 ≤ n ∧ f = n • g := by
  rw [isPrimitive_iff]
  refine not_congr ⟨fun ⟨n, g, hn, hf⟩ ↦ ⟨(n : ℤ), g, by exact_mod_cast hn, ?_⟩,
    fun ⟨z, g, hz, hf⟩ ↦ ⟨z.toNat, g, by omega, ?_⟩⟩
  · rwa [natCast_zsmul]
  · have hz_eq : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg (by omega)
    rwa [← natCast_zsmul, hz_eq]

/-- The composition $g \circ f$ of two isogenies of complex tori is an isogeny. -/
theorem IsIsogeny.comp {V₃ : Type*}
    [NormedAddCommGroup V₃] [NormedSpace ℂ V₃] [LocallyCompactSpace V₃]
    {L₃ : Submodule ℤ V₃} [DiscreteTopology L₃]
    {g : Complex.ComplexTorusHom L₂ L₃} {f : Complex.ComplexTorusHom L₁ L₂}
    (hg : IsIsogeny g) (hf : IsIsogeny f) : IsIsogeny (g.comp f) :=
  TauCeti.IsTorusIsogeny.comp hg hf

end GeneralKernelProperties

section TopologicalKernelAndDegree

/-- The kernel $\ker f$ of a homomorphism out of a complex torus $V_1 / L_1$ is compact. -/
theorem isCompact_ker {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [LocallyCompactSpace V₂]
    {L₁ : Submodule ℤ V₁} {L₂ : Submodule ℤ V₂}
    [DiscreteTopology L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₁]
    (f : Complex.ComplexTorusHom L₁ L₂) :
    IsCompact (f.toAddMonoidHom.ker : Set (AddAction.orbitRel.Quotient L₁ V₁)) :=
  (isClosed_ker f).isCompact

variable {V₁ V₂ : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedSpace ℂ V₁]
  [IsScalarTower ℝ ℂ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedSpace ℂ V₂]
  [IsScalarTower ℝ ℂ V₂] [FiniteDimensional ℝ V₂]
  {L₁ : Submodule ℤ V₁} {L₂ : Submodule ℤ V₂}
  [DiscreteTopology L₁] [DiscreteTopology L₂]

/-- For a full lattice $L_1$, the kernel $\ker f$ has finitely many connected components. -/
theorem finite_connectedComponents_ker [IsZLattice ℝ L₁] (f : Complex.ComplexTorusHom L₁ L₂) :
    Finite (ConnectedComponents f.toAddMonoidHom.ker) := by
  have : CompactSpace f.toAddMonoidHom.ker := isCompact_iff_compactSpace.mp (isCompact_ker f)
  let U : f.toAddMonoidHom.ker → Set f.toAddMonoidHom.ker :=
    fun x ↦ (Homeomorph.addLeft (-x)) ⁻¹' (kerZeroComponent f : Set f.toAddMonoidHom.ker)
  have hopen : ∀ x, IsOpen (U x) := fun x ↦
    (isOpen_kerZeroComponent f).preimage (Homeomorph.addLeft (-x)).continuous
  have hcover : (Set.univ : Set f.toAddMonoidHom.ker) ⊆ ⋃ x, U x := fun y _ ↦
    Set.mem_iUnion.mpr ⟨y, by simp [U, mem_connectedComponent]⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  have hsurj : Surjective (fun x : t ↦
      (QuotientAddGroup.mk x.1 : f.toAddMonoidHom.ker ⧸ kerZeroComponent f)) := fun q ↦ by
    induction q using QuotientAddGroup.induction_on with | H y =>
    obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
    refine ⟨⟨x, hxt⟩, ?_⟩
    rw [QuotientAddGroup.eq]
    exact hyx
  have : Finite (f.toAddMonoidHom.ker ⧸ kerZeroComponent f) := Finite.of_surjective _ hsurj
  exact Finite.of_equiv _ (connectedComponentsKerEquivQuotient f).symm

private theorem natCard_pi_zmod_homInvariantFactors [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) :
    (Nat.card ((i : Fin (homRank f)) → ZMod (homInvariantFactor f (i.1 + 1)).natAbs) : ℤ) =
      homDetDivisor f (homRank f) := by
  rw [Nat.card_pi, Nat.cast_prod, homDetDivisor_eq_prod_homInvariantFactors]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have : NeZero (homInvariantFactor f (i.1 + 1)).natAbs :=
    ⟨(homInvariantFactor_natAbs_pos f i).ne'⟩
  rw [Nat.card_zmod, homInvariantFactor_natCast_natAbs]

/-- For any homomorphism $f : T_1 \to T_2$ of complex tori with $g_1 = \dim_{\mathbb{C}} V_1$,
the degree satisfies $\deg(f) = \delta_{2g_1}(f)$. -/
theorem homDegree_eq_homDetDivisor [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) :
    (homDegree f : ℤ) = homDetDivisor f (2 * Module.finrank ℂ V₁) := by
  by_cases hf : Finite f.toAddMonoidHom.ker
  · have hr : homRank f = 2 * Module.finrank ℂ V₁ :=
      (finite_ker_iff_homRank_eq_two_mul_finrank f).mp hf
    rw [homDegree_def, Nat.card_congr (kerAddEquivOfFinite f hf).toEquiv,
      natCard_pi_zmod_homInvariantFactors f, hr]
  · have hinf : Infinite f.toAddMonoidHom.ker := not_finite_iff_infinite.mp hf
    have hne : homRank f ≠ 2 * Module.finrank ℂ V₁ :=
      fun hr ↦ hf ((finite_ker_iff_homRank_eq_two_mul_finrank f).mpr hr)
    have hlt : homRank f < 2 * Module.finrank ℂ V₁ :=
      lt_of_le_of_ne (homRank_le_two_mul_finrank_domain f) hne
    rw [homDegree_eq_zero_of_infinite f hinf, Nat.cast_zero,
      homDetDivisor_eq_zero_of_homRank_lt f hlt]

/-- The index $[(\ker f) : (\ker f)_0]$ equals $\delta_{2(g_1 - h)}(f)$, where
$g_1 = \dim_{\mathbb{C}} V_1$ and $h = \dim_{\mathbb{C}} \ker \rho_a(f)$. -/
theorem index_kerZeroComponent_eq_homDetDivisor [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) :
    ((kerZeroComponent f).index : ℤ) =
      homDetDivisor f
        (2 * (Module.finrank ℂ V₁ - Module.finrank ℂ (kerAnalyticSubspace f))) := by
  rw [AddSubgroup.index, Nat.card_congr (kerQuotientKerZeroComponentAddEquiv f).toEquiv,
    natCard_pi_zmod_homInvariantFactors f, homRank_eq_two_mul_sub_finrank_ker]

/-- The number of connected components of $\ker f$ equals $\delta_{2(g_1 - h)}(f)$, where
$g_1 = \dim_{\mathbb{C}} V_1$ and $h = \dim_{\mathbb{C}} \ker \rho_a(f)$. -/
theorem card_connectedComponents_ker_eq_homDetDivisor [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) :
    (Nat.card (ConnectedComponents f.toAddMonoidHom.ker) : ℤ) =
      homDetDivisor f
        (2 * (Module.finrank ℂ V₁ - Module.finrank ℂ (kerAnalyticSubspace f))) := by
  rw [card_connectedComponents_ker_eq_index, index_kerZeroComponent_eq_homDetDivisor]

end TopologicalKernelAndDegree

section ExponentAndInverseIsogeny

variable {V₁ V₂ : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedSpace ℂ V₁]
  [IsScalarTower ℝ ℂ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedSpace ℂ V₂]
  [IsScalarTower ℝ ℂ V₂] [FiniteDimensional ℝ V₂]
  {L₁ : Submodule ℤ V₁} {L₂ : Submodule ℤ V₂}
  [DiscreteTopology L₁] [DiscreteTopology L₂]

/-- The analytic representation $\rho_a(f) : V_1 \to V_2$ of an isogeny $f$ of complex tori is
bijective. -/
theorem bijective_analyticRep_of_isIsogeny [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    {f : Complex.ComplexTorusHom L₁ L₂} (hf : IsIsogeny f) :
    Bijective f.analyticRep := by
  obtain ⟨hsurj, hfin⟩ := isIsogeny_iff.mp hf
  have hinj : Injective f.analyticRep := by
    rw [← LinearMap.ker_eq_bot, ← kerAnalyticSubspace_def]
    exact kerAnalyticSubspace_eq_bot_of_finite_ker f hfin
  refine ⟨hinj, ?_⟩
  let W : Submodule ℝ V₂ := (LinearMap.range f.analyticRep).restrictScalars ℝ
  by_contra hnsurj
  have hW_ne : W ≠ ⊤ := fun htop ↦ hnsurj fun y ↦ by
    have hy : y ∈ W := htop ▸ Submodule.mem_top
    exact hy
  obtain ⟨v, hvW⟩ : ∃ v : V₂, v ∉ W := by
    by_contra hall
    push Not at hall
    exact hW_ne (Submodule.eq_top_iff'.mpr hall)
  have hcover : ∀ t : ℝ, ∃ l : L₂, t • v - (l : V₂) ∈ W := fun t ↦ by
    obtain ⟨q, hq⟩ := hsurj (Quotient.mk (AddAction.orbitRel L₂ V₂) (t • v))
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    rw [f.apply_mk_eq_mk_analyticRep, L₂.orbitRelQuotient_mk_eq_mk_iff] at hq
    refine ⟨-⟨f.analyticRep x - t • v, hq⟩, ?_⟩
    change t • v - (-(f.analyticRep x - t • v)) ∈ W
    have hsum : t • v - (-(f.analyticRep x - t • v)) = f.analyticRep x := by abel
    rw [hsum]
    exact ⟨x, rfl⟩
  choose l hl using hcover
  have hInj : Injective l := fun s t hst ↦ by
    have hmemW : (s - t) • v ∈ W := by
      have h1 := W.sub_mem (hl s) (hl t)
      rw [hst] at h1
      simpa [sub_smul] using h1
    by_contra hne
    have hvmem := W.smul_mem (s - t)⁻¹ hmemW
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hvmem
    exact hvW hvmem
  have : Countable L₂ := inferInstance
  have : Countable ℝ := hInj.countable
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr this)

/-- Isogenous complex tori have the same complex dimension. -/
theorem finrank_eq_of_isIsogeny [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    {f : Complex.ComplexTorusHom L₁ L₂} (hf : IsIsogeny f) :
    Module.finrank ℂ V₁ = Module.finrank ℂ V₂ :=
  (LinearEquiv.ofBijective f.analyticRep (bijective_analyticRep_of_isIsogeny hf)).finrank_eq

private theorem analyticRep_nsmul (n : ℕ) (f : Complex.ComplexTorusHom L₁ L₂) :
    (n • f).analyticRep = n • f.analyticRep := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul, succ_nsmul, Complex.ComplexTorusHom.analyticRep_add, ih]

private theorem rationalRep_nsmul (n : ℕ) (f : Complex.ComplexTorusHom L₁ L₂) :
    (n • f).rationalRep = n • f.rationalRep := by
  ext x
  simp [Complex.ComplexTorusHom.coe_rationalRep_apply, analyticRep_nsmul]

private theorem orbitRelQuotient_mk_nsmul {M : Type*} [AddCommGroup M] (L : Submodule ℤ M)
    (n : ℕ) (x : M) :
    n • Quotient.mk (AddAction.orbitRel L M) x =
      Quotient.mk (AddAction.orbitRel L M) (n • x) := by
  induction n with
  | zero => simp [L.orbitRelQuotient_mk_zero]
  | succ k ih => rw [succ_nsmul, succ_nsmul, L.orbitRelQuotient_mk_add, ih]

/-- Existence and uniqueness of the **inverse isogeny** $f' : T_2 \to T_1$ of an isogeny
$f : T_1 \to T_2$, satisfying $f \circ f' = e(f) \cdot \mathrm{id}_{T_2}$ and
$f' \circ f = e(f) \cdot \mathrm{id}_{T_1}$. -/
theorem existsUnique_inverseIsogeny [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (hf : IsIsogeny f) :
    ∃! f' : Complex.ComplexTorusHom L₂ L₁,
      f.comp f' = homExponent f • Complex.ComplexTorusHom.id L₂ ∧
      f'.comp f = homExponent f • Complex.ComplexTorusHom.id L₁ := by
  let e := LinearEquiv.ofBijective f.analyticRep (bijective_analyticRep_of_isIsogeny hf)
  let m : ℕ := homExponent f
  let G : V₂ →ₗ[ℂ] V₁ := m • e.symm.toLinearMap
  have hG : L₂.map (G.restrictScalars ℤ) ≤ L₁ := by
    rintro _ ⟨y, hy, rfl⟩
    change m • e.symm y ∈ L₁
    let x : V₁ := e.symm y
    have hfx : f.analyticRep x = y := e.apply_symm_apply y
    have hker : Quotient.mk (AddAction.orbitRel L₁ V₁) x ∈ f.toAddMonoidHom.ker := by
      rw [AddMonoidHom.mem_ker, Complex.ComplexTorusHom.coe_toAddMonoidHom,
        f.apply_mk_eq_mk_analyticRep, hfx, L₂.orbitRelQuotient_mk_eq_zero_iff]
      exact hy
    have hkill := (isLeast_homExponent_of_finite_ker f hf.2).1.2 _ hker
    rwa [orbitRelQuotient_mk_nsmul L₁, L₁.orbitRelQuotient_mk_eq_zero_iff] at hkill
  let f' : Complex.ComplexTorusHom L₂ L₁ := Complex.ComplexTorusHom.ofLinearMap L₂ L₁ G hG
  refine ⟨f', ⟨?_, ?_⟩, fun g' ⟨hg₁, _⟩ ↦ ?_⟩
  · apply Complex.ComplexTorusHom.analyticRep_injective
    rw [Complex.ComplexTorusHom.analyticRep_comp, analyticRep_nsmul,
      Complex.ComplexTorusHom.analyticRep_id]
    ext y
    simp only [f', G, Complex.ComplexTorusHom.analyticRep_ofLinearMap, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
    rw [← Nat.cast_smul_eq_nsmul ℂ, LinearMap.map_smul, Nat.cast_smul_eq_nsmul ℂ]
    change m • e (e.symm y) = m • y
    rw [e.apply_symm_apply]
  · apply Complex.ComplexTorusHom.analyticRep_injective
    rw [Complex.ComplexTorusHom.analyticRep_comp, analyticRep_nsmul,
      Complex.ComplexTorusHom.analyticRep_id]
    ext x
    simp only [f', G, Complex.ComplexTorusHom.analyticRep_ofLinearMap, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
    change m • e.symm (e x) = m • x
    rw [e.symm_apply_apply]
  · apply Complex.ComplexTorusHom.analyticRep_injective
    have hcomp := congrArg Complex.ComplexTorusHom.analyticRep hg₁
    rw [Complex.ComplexTorusHom.analyticRep_comp, analyticRep_nsmul,
      Complex.ComplexTorusHom.analyticRep_id] at hcomp
    ext y
    apply e.injective
    have hy := LinearMap.congr_fun hcomp y
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hy
    simp only [f', G, Complex.ComplexTorusHom.analyticRep_ofLinearMap, LinearMap.smul_apply,
      LinearEquiv.coe_coe]
    rw [← Nat.cast_smul_eq_nsmul ℂ (m) (e.symm y), map_smul, e.apply_symm_apply,
      Nat.cast_smul_eq_nsmul ℂ]
    exact hy

/-- The **inverse isogeny** $f' : T_2 \to T_1$ of an isogeny $f : T_1 \to T_2$. -/
noncomputable def inverseIsogeny [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (hf : IsIsogeny f) :
    Complex.ComplexTorusHom L₂ L₁ :=
  (existsUnique_inverseIsogeny f hf).choose

theorem inverseIsogeny_def [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (hf : IsIsogeny f) :
    inverseIsogeny f hf = (existsUnique_inverseIsogeny f hf).choose := by
  rfl

/-- Composition identity $f \circ f' = e(f) \cdot \mathrm{id}_{T_2}$ for the inverse isogeny. -/
@[simp]
theorem comp_inverseIsogeny [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (hf : IsIsogeny f) :
    f.comp (inverseIsogeny f hf) = homExponent f • Complex.ComplexTorusHom.id L₂ :=
  (existsUnique_inverseIsogeny f hf).choose_spec.1.1

/-- Composition identity $f' \circ f = e(f) \cdot \mathrm{id}_{T_1}$ for the inverse isogeny. -/
@[simp]
theorem inverseIsogeny_comp [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (hf : IsIsogeny f) :
    (inverseIsogeny f hf).comp f = homExponent f • Complex.ComplexTorusHom.id L₁ :=
  (existsUnique_inverseIsogeny f hf).choose_spec.1.2

/-- The inverse isogeny $f' : T_2 \to T_1$ of an isogeny $f : T_1 \to T_2$ is itself an
isogeny. -/
theorem isIsogeny_inverseIsogeny [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (hf : IsIsogeny f) :
    IsIsogeny (inverseIsogeny f hf) := by
  rw [isIsogeny_iff]
  have hm : homExponent f ≠ 0 := (homExponent_pos_of_finite_ker f hf.2).ne'
  refine ⟨fun x ↦ ?_, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := TauCeti.nsmul_orbitRelQuotient_surjective L₁ hm x
    rw [nsmulAddMonoidHom_apply] at hx₀
    refine ⟨f x₀, ?_⟩
    have h := DFunLike.congr_fun (inverseIsogeny_comp f hf) x₀
    simp only [Complex.ComplexTorusHom.comp_apply, Complex.ComplexTorusHom.nsmul_apply,
      Complex.ComplexTorusHom.id_apply] at h
    exact h.trans hx₀
  · have hfin₂ : Finite (nsmulAddMonoidHom
        (α := AddAction.orbitRel.Quotient L₂ V₂) (homExponent f)).ker :=
      (TauCeti.isTorusIsogeny_nsmul L₂ hm).2
    have hsub : (inverseIsogeny f hf).toAddMonoidHom.ker ≤
        (nsmulAddMonoidHom (α := AddAction.orbitRel.Quotient L₂ V₂) (homExponent f)).ker := by
      intro y hy
      rw [AddMonoidHom.mem_ker] at hy ⊢
      have h := DFunLike.congr_fun (comp_inverseIsogeny f hf) y
      simp only [Complex.ComplexTorusHom.comp_apply, Complex.ComplexTorusHom.nsmul_apply,
        Complex.ComplexTorusHom.id_apply] at h
      change homExponent f • y = 0
      rw [← h]
      change f (inverseIsogeny f hf y) = 0
      rw [show inverseIsogeny f hf y = 0 from hy, map_zero]
    exact Finite.of_injective (AddSubgroup.inclusion hsub) (AddSubgroup.inclusion_injective hsub)

/-- For a homomorphism $f : T_1 \to T_2$ of positive-dimensional complex tori with finite kernel,
$e(f) = d_{2g_1}(f)$ where $g_1 = \dim_{\mathbb{C}} V_1$. -/
theorem homExponent_eq_homInvariantFactor [IsZLattice ℝ L₁] [IsZLattice ℝ L₂] [Nontrivial V₁]
    (f : Complex.ComplexTorusHom L₁ L₂) (hf : Finite f.toAddMonoidHom.ker) :
    (homExponent f : ℤ) = homInvariantFactor f (2 * Module.finrank ℂ V₁) := by
  have : FiniteDimensional ℂ V₁ := .of_restrictScalars_finite ℝ ℂ V₁
  have hg₁ : 0 < Module.finrank ℂ V₁ := Module.finrank_pos
  have hr : homRank f = 2 * Module.finrank ℂ V₁ :=
    (finite_ker_iff_homRank_eq_two_mul_finrank f).mp hf
  have hexp : homExponent f =
      Finset.univ.lcm (fun i : Fin (homRank f) ↦ (homInvariantFactor f (i.1 + 1)).natAbs) := by
    rw [homExponent_def, AddMonoid.exponent_eq_of_addEquiv (kerAddEquivOfFinite f hf),
      AddMonoid.exponent_pi]
    exact Finset.lcm_congr rfl fun i _ ↦ ZMod.exponent _
  have hlcm : Finset.univ.lcm (fun i : Fin (homRank f) ↦
      (homInvariantFactor f (i.1 + 1)).natAbs) =
      (homInvariantFactor f (2 * Module.finrank ℂ V₁)).natAbs := by
    refine Nat.dvd_antisymm ?_ ?_
    · refine Finset.lcm_dvd fun i _ ↦ Int.natAbs_dvd_natAbs.mpr ?_
      exact homInvariantFactor_dvd_of_le f (by omega) (by have := i.isLt; omega) (by omega)
    · let imax : Fin (homRank f) := ⟨2 * Module.finrank ℂ V₁ - 1, by omega⟩
      have himax : imax.1 + 1 = 2 * Module.finrank ℂ V₁ := by dsimp [imax]; omega
      have hdvd_max := Finset.dvd_lcm
        (f := fun i : Fin (homRank f) ↦ (homInvariantFactor f (i.1 + 1)).natAbs)
        (Finset.mem_univ imax)
      rwa [himax] at hdvd_max
  rw [hexp, hlcm]
  exact Int.natAbs_of_nonneg (homInvariantFactor_pos f (by omega) (by omega)).le

/-- For a homomorphism $f : T_1 \to T_2$ of positive-dimensional complex tori with finite kernel,
$\deg(f) = e(f) \cdot \delta_{2g_1 - 1}(f)$ where $g_1 = \dim_{\mathbb{C}} V_1$. -/
theorem homDegree_eq_homExponent_mul_homDetDivisor_pred [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    [Nontrivial V₁] (f : Complex.ComplexTorusHom L₁ L₂) (hf : Finite f.toAddMonoidHom.ker) :
    (homDegree f : ℤ) =
      (homExponent f : ℤ) * homDetDivisor f (2 * Module.finrank ℂ V₁ - 1) := by
  have : FiniteDimensional ℂ V₁ := .of_restrictScalars_finite ℝ ℂ V₁
  have hg₁ : 0 < Module.finrank ℂ V₁ := Module.finrank_pos
  have hr : homRank f = 2 * Module.finrank ℂ V₁ :=
    (finite_ker_iff_homRank_eq_two_mul_finrank f).mp hf
  rw [homDegree_eq_homDetDivisor, homExponent_eq_homInvariantFactor f hf,
    homInvariantFactor_eq_ediv f (by omega) (by omega)]
  have hsucc : (2 * Module.finrank ℂ V₁ - 1) + 1 = 2 * Module.finrank ℂ V₁ := by omega
  have hdvd : homDetDivisor f (2 * Module.finrank ℂ V₁ - 1) ∣
      homDetDivisor f (2 * Module.finrank ℂ V₁) := by
    simpa [hsucc] using homDetDivisor_dvd_succ f (2 * Module.finrank ℂ V₁ - 1)
  exact (Int.ediv_mul_cancel hdvd).symm

private theorem ediv_dvd_ediv_of_dvd {a b c : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ∣ b) (hbc : b ∣ c) : c / b ∣ c / a := by
  obtain ⟨u, rfl⟩ := hab
  obtain ⟨v, rfl⟩ := hbc
  rw [Int.mul_ediv_cancel_left v hb.ne', mul_assoc, Int.mul_ediv_cancel_left (u * v) ha.ne']
  exact ⟨u, mul_comm u v⟩

private theorem exists_diagonal_rationalRep_bases [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    {f : Complex.ComplexTorusHom L₁ L₂} (hf : IsIsogeny f) :
    ∃ (b₁ : Module.Basis (Fin (2 * Module.finrank ℂ V₁)) ℤ L₁)
      (b₂ : Module.Basis (Fin (2 * Module.finrank ℂ V₁)) ℤ L₂),
      LinearMap.toMatrix b₁ b₂ f.rationalRep =
        Matrix.diagonal (fun i : Fin (2 * Module.finrank ℂ V₁) ↦
          homInvariantFactor f (i.1 + 1)) := by
  have hdim : Module.finrank ℂ V₁ = Module.finrank ℂ V₂ := finrank_eq_of_isIsogeny hf
  have hrf : homRank f = 2 * Module.finrank ℂ V₁ :=
    (finite_ker_iff_homRank_eq_two_mul_finrank f).mp hf.2
  obtain ⟨b₁, b₂_raw, hmat_raw⟩ := exists_smithNormalForm_bases f
  let e₂ : Fin (2 * Module.finrank ℂ V₂) ≃ Fin (2 * Module.finrank ℂ V₁) :=
    finCongr (by rw [hdim])
  refine ⟨b₁, b₂_raw.reindex e₂, ?_⟩
  ext i j
  have h1 : LinearMap.toMatrix b₁ (b₂_raw.reindex e₂) f.rationalRep i j =
      LinearMap.toMatrix b₁ b₂_raw f.rationalRep (e₂.symm i) j := by
    simp [LinearMap.toMatrix_apply]
  rw [h1, hmat_raw]
  change Matrix.rectDiagonal _ _ _ (e₂.symm i) j = _
  have hi_val : ((e₂.symm i : Fin _) : ℕ) = (i : ℕ) := rfl
  have hi_lt : ((e₂.symm i : Fin _) : ℕ) < homRank f := by rw [hi_val, hrf]; exact i.isLt
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.rectDiagonal_apply_same _ _ _ _ _ hi_val hi_lt]
    rfl
  · have hne : ((e₂.symm i : Fin _) : ℕ) ≠ (j : ℕ) := by
      rw [hi_val]; exact fun h ↦ hij (Fin.ext h)
    rw [Matrix.diagonal_apply_ne _ hij, Matrix.rectDiagonal_apply_ne _ _ _ hne]

/-- For an isogeny $f : T_1 \to T_2$ of positive-dimensional complex tori and $1 \le k \le 2g_1$,
the $k$-th invariant factor of the inverse isogeny $f'$ is
$d_k(f') = d_{2g_1}(f) / d_{2g_1 + 1 - k}(f)$. -/
theorem homInvariantFactor_inverseIsogeny [IsZLattice ℝ L₁] [IsZLattice ℝ L₂] [Nontrivial V₁]
    (f : Complex.ComplexTorusHom L₁ L₂) (hf : IsIsogeny f) {k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k ≤ 2 * Module.finrank ℂ V₁) :
    homInvariantFactor (inverseIsogeny f hf) k =
      homInvariantFactor f (2 * Module.finrank ℂ V₁) /
        homInvariantFactor f (2 * Module.finrank ℂ V₁ + 1 - k) := by
  have : FiniteDimensional ℂ V₁ := .of_restrictScalars_finite ℝ ℂ V₁
  have hg₁ : 0 < Module.finrank ℂ V₁ := Module.finrank_pos
  have hdim : Module.finrank ℂ V₁ = Module.finrank ℂ V₂ := finrank_eq_of_isIsogeny hf
  have hrf : homRank f = 2 * Module.finrank ℂ V₁ :=
    (finite_ker_iff_homRank_eq_two_mul_finrank f).mp hf.2
  have hrf' : homRank (inverseIsogeny f hf) = 2 * Module.finrank ℂ V₁ := by
    rw [(finite_ker_iff_homRank_eq_two_mul_finrank (inverseIsogeny f hf)).mp
      (isIsogeny_inverseIsogeny f hf).2, hdim]
  obtain ⟨b₁, b₂, hmat⟩ := exists_diagonal_rationalRep_bases hf
  let d : Fin (2 * Module.finrank ℂ V₁) → ℤ := fun i ↦ homInvariantFactor f (i.1 + 1)
  have hd_pos : ∀ i : Fin (2 * Module.finrank ℂ V₁), 0 < d i :=
    fun i ↦ homInvariantFactor_pos f (by omega) (by have := i.isLt; omega)
  let f' := inverseIsogeny f hf
  have hprod : LinearMap.toMatrix b₂ b₁ f'.rationalRep * Matrix.diagonal d =
      Matrix.diagonal (fun _ : Fin (2 * Module.finrank ℂ V₁) ↦
        homInvariantFactor f (2 * Module.finrank ℂ V₁)) := by
    rw [← hmat, ← LinearMap.toMatrix_comp, ← Complex.ComplexTorusHom.rationalRep_comp,
      inverseIsogeny_comp, rationalRep_nsmul, Complex.ComplexTorusHom.rationalRep_id,
      map_nsmul, LinearMap.toMatrix_id, ← homExponent_eq_homInvariantFactor f hf.2]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  let d' : Fin (2 * Module.finrank ℂ V₁) → ℤ :=
    fun j ↦ homInvariantFactor f (2 * Module.finrank ℂ V₁) / d j.rev
  have hM' : LinearMap.toMatrix b₂ b₁ f'.rationalRep =
      Matrix.diagonal (fun i ↦ homInvariantFactor f (2 * Module.finrank ℂ V₁) / d i) := by
    ext i j
    have hij_eq := congrFun (congrFun hprod i) j
    rw [Matrix.mul_diagonal] at hij_eq
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq] at hij_eq ⊢
      rw [← hij_eq, Int.mul_ediv_cancel _ (hd_pos i).ne']
    · rw [Matrix.diagonal_apply_ne _ hij] at hij_eq ⊢
      exact (mul_eq_zero.mp hij_eq).resolve_right (hd_pos j).ne'
  let b₁_rev := b₁.reindex Fin.revPerm
  let b₂_rev := b₂.reindex Fin.revPerm
  have hmat_rev : LinearMap.toMatrix b₂_rev b₁_rev f'.rationalRep = smithBlock d' := by
    ext i j
    have h1 : LinearMap.toMatrix b₂_rev b₁_rev f'.rationalRep i j =
        LinearMap.toMatrix b₂ b₁ f'.rationalRep i.rev j.rev := by
      simp [b₁_rev, b₂_rev, LinearMap.toMatrix_apply]
    rw [h1, hM']
    change _ = Matrix.rectDiagonal _ _ d' i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.rectDiagonal_apply_same _ _ _ _ _ rfl i.isLt]
    · have hrev_ne : i.rev ≠ j.rev := fun h ↦ hij (Fin.rev_injective h)
      have hval_ne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      rw [Matrix.diagonal_apply_ne _ hrev_ne, Matrix.rectDiagonal_apply_ne _ _ _ hval_ne]
  have hd'_pos : ∀ j, 0 < d' j := fun j ↦ by
    dsimp only [d', d]
    obtain ⟨q, hq⟩ := homInvariantFactor_dvd_of_le f
      (i := j.rev.1 + 1) (j := 2 * Module.finrank ℂ V₁)
      (by omega) (by have := j.rev.isLt; omega) (by omega)
    have hpos_n := homInvariantFactor_pos f (by omega) (hrf.symm.le)
    have hpos_j : 0 < homInvariantFactor f (j.rev.1 + 1) := hd_pos j.rev
    rw [hq, Int.mul_ediv_cancel_left q hpos_j.ne']
    exact pos_of_mul_pos_right (hq ▸ hpos_n) hpos_j.le
  have hd'_dvd : ∀ i j, i ≤ j → d' i ∣ d' j := fun i j hij ↦ by
    dsimp only [d', d]
    have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
    exact ediv_dvd_ediv_of_dvd (hd_pos j.rev) (hd_pos i.rev)
      (homInvariantFactor_dvd_of_le f (i := j.rev.1 + 1) (j := i.rev.1 + 1)
        (by omega) (by rw [Fin.le_def] at hrev; omega) (by have := i.rev.isLt; omega))
      (homInvariantFactor_dvd_of_le f (i := i.rev.1 + 1) (j := 2 * Module.finrank ℂ V₁)
        (by omega) (by have := i.rev.isLt; omega) (by omega))
  have hdet_eq : ∀ (m : ℕ) (hm : m ≤ 2 * Module.finrank ℂ V₁),
      homDetDivisor f' m = ∏ j : Fin m, d' ⟨j, lt_of_lt_of_le j.isLt hm⟩ :=
    fun m hm ↦ by
      rw [homDetDivisor_eq_detDivisor_toMatrix f' b₂_rev b₁_rev m, hmat_rev]
      exact Matrix.detDivisor_rectDiagonal_of_le le_rfl le_rfl hd'_pos hd'_dvd hm
  rw [homInvariantFactor_eq_ediv f' hk1 (hrf' ▸ hkr), hdet_eq k hkr, hdet_eq (k - 1) (by omega)]
  have hk_split : (∏ j : Fin k, d' ⟨j, lt_of_lt_of_le j.isLt hkr⟩) =
      (∏ j : Fin (k - 1), d' ⟨j, lt_of_lt_of_le j.isLt (by omega)⟩) *
        d' ⟨k - 1, by omega⟩ := by
    let e_fin : Fin k ≃ Fin ((k - 1) + 1) := finCongr (by omega)
    rw [← Equiv.prod_comp e_fin.symm, Fin.prod_univ_castSucc]
    congr 1
  have hprod_ne : (∏ j : Fin (k - 1), d' ⟨j, lt_of_lt_of_le j.isLt (by omega)⟩) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hd'_pos _).ne'
  rw [hk_split, Int.mul_ediv_cancel_left _ hprod_ne]
  dsimp only [d', d]
  congr 2
  rw [Fin.val_rev]
  dsimp
  omega

/-- For an isogeny $f$ of positive-dimensional complex tori, the first invariant factor of its
inverse isogeny $f'$ equals $1$. -/
theorem homInvariantFactor_inverseIsogeny_one [IsZLattice ℝ L₁] [IsZLattice ℝ L₂] [Nontrivial V₁]
    (f : Complex.ComplexTorusHom L₁ L₂) (hf : IsIsogeny f) :
    homInvariantFactor (inverseIsogeny f hf) 1 = 1 := by
  have : FiniteDimensional ℂ V₁ := .of_restrictScalars_finite ℝ ℂ V₁
  have hg₁ : 0 < Module.finrank ℂ V₁ := Module.finrank_pos
  rw [homInvariantFactor_inverseIsogeny f hf le_rfl (by omega)]
  have hsub : 2 * Module.finrank ℂ V₁ + 1 - 1 = 2 * Module.finrank ℂ V₁ := by omega
  have hr : homRank f = 2 * Module.finrank ℂ V₁ :=
    (finite_ker_iff_homRank_eq_two_mul_finrank f).mp hf.2
  rw [hsub]
  exact Int.ediv_self (homInvariantFactor_pos f (by omega) (by omega)).ne'

/-- Formula for the type $(d_1(f'), \ldots, d_{2g_1}(f'))$ of the inverse isogeny $f'$ in terms
of the invariant factors of $f$. -/
theorem homType_inverseIsogeny [IsZLattice ℝ L₁] [IsZLattice ℝ L₂] [Nontrivial V₁]
    (f : Complex.ComplexTorusHom L₁ L₂) (hf : IsIsogeny f) :
    homType (inverseIsogeny f hf) =
      List.ofFn (fun i : Fin (2 * Module.finrank ℂ V₁) ↦
        homInvariantFactor f (2 * Module.finrank ℂ V₁) /
          homInvariantFactor f (2 * Module.finrank ℂ V₁ - i.1)) := by
  have hdim : Module.finrank ℂ V₁ = Module.finrank ℂ V₂ := finrank_eq_of_isIsogeny hf
  have hrf' : homRank (inverseIsogeny f hf) = 2 * Module.finrank ℂ V₁ := by
    rw [(finite_ker_iff_homRank_eq_two_mul_finrank (inverseIsogeny f hf)).mp
      (isIsogeny_inverseIsogeny f hf).2, hdim]
  refine List.ext_getElem (by simp [hrf']) fun k hk₁ hk₂ ↦ ?_
  rw [homType_getElem, List.getElem_ofFn]
  simp only [homType_length, hrf'] at hk₁
  rw [homInvariantFactor_inverseIsogeny f hf (by omega) (by omega)]
  have hidx : 2 * Module.finrank ℂ V₁ + 1 - (k + 1) = 2 * Module.finrank ℂ V₁ - k := by omega
  rw [hidx]

/-- Explicit head-and-tail form of the type of the inverse isogeny $f'$:
$(1, d_{2g_1}(f)/d_{2g_1 - 1}(f), \ldots, d_{2g_1}(f)/d_1(f))$. -/
theorem homType_inverseIsogeny_cons [IsZLattice ℝ L₁] [IsZLattice ℝ L₂] [Nontrivial V₁]
    (f : Complex.ComplexTorusHom L₁ L₂) (hf : IsIsogeny f) :
    homType (inverseIsogeny f hf) =
      1 :: List.ofFn (fun i : Fin (2 * Module.finrank ℂ V₁ - 1) ↦
        homInvariantFactor f (2 * Module.finrank ℂ V₁) /
          homInvariantFactor f (2 * Module.finrank ℂ V₁ - 1 - i.1)) := by
  have : FiniteDimensional ℂ V₁ := .of_restrictScalars_finite ℝ ℂ V₁
  have hg₁ : 0 < Module.finrank ℂ V₁ := Module.finrank_pos
  have hr : homRank f = 2 * Module.finrank ℂ V₁ :=
    (finite_ker_iff_homRank_eq_two_mul_finrank f).mp hf.2
  rw [homType_inverseIsogeny f hf]
  refine List.ext_getElem (by simp; omega) fun k hk₁ hk₂ ↦ ?_
  rw [List.getElem_ofFn]
  cases k with
  | zero =>
    simp only [Nat.sub_zero, List.getElem_cons_zero]
    exact Int.ediv_self (homInvariantFactor_pos f (by omega) (by omega)).ne'
  | succ m =>
    simp only [List.getElem_cons_succ, List.getElem_ofFn]
    have hidx : 2 * Module.finrank ℂ V₁ - (m + 1) = 2 * Module.finrank ℂ V₁ - 1 - m := by omega
    rw [hidx]

/-- Relation $e(f) = d_1(f) \cdot e(f')$ between the exponent of an isogeny $f$ and the exponent
of its inverse isogeny $f'$. -/
theorem homExponent_eq_homInvariantFactor_one_mul_inverse [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    [Nontrivial V₁] (f : Complex.ComplexTorusHom L₁ L₂) (hf : IsIsogeny f) :
    (homExponent f : ℤ) =
      homInvariantFactor f 1 * (homExponent (inverseIsogeny f hf) : ℤ) := by
  have : FiniteDimensional ℂ V₁ := .of_restrictScalars_finite ℝ ℂ V₁
  have : FiniteDimensional ℂ V₂ := .of_restrictScalars_finite ℝ ℂ V₂
  have hg₁ : 0 < Module.finrank ℂ V₁ := Module.finrank_pos
  have hdim : Module.finrank ℂ V₁ = Module.finrank ℂ V₂ := finrank_eq_of_isIsogeny hf
  have : Nontrivial V₂ := Module.finrank_pos_iff.mp (hdim ▸ hg₁)
  have hrf : homRank f = 2 * Module.finrank ℂ V₁ :=
    (finite_ker_iff_homRank_eq_two_mul_finrank f).mp hf.2
  rw [homExponent_eq_homInvariantFactor f hf.2,
    homExponent_eq_homInvariantFactor (inverseIsogeny f hf) (isIsogeny_inverseIsogeny f hf).2,
    ← hdim, homInvariantFactor_inverseIsogeny f hf (by omega) le_rfl]
  have hsub : 2 * Module.finrank ℂ V₁ + 1 - 2 * Module.finrank ℂ V₁ = 1 := by omega
  rw [hsub]
  have hdvd : homInvariantFactor f 1 ∣ homInvariantFactor f (2 * Module.finrank ℂ V₁) :=
    homInvariantFactor_dvd_of_le f le_rfl (by omega) (by omega)
  exact (Int.mul_ediv_cancel' hdvd).symm

end ExponentAndInverseIsogeny

section PrimitiveIsogenies

private theorem detDivisor_one_dvd_entry {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₂) ℤ)
    (i : Fin m₁) (j : Fin m₂) :
    detDivisor A 1 ∣ A i j := by
  have h := Matrix.detDivisor_dvd_det_submatrix A (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ j)
  rwa [Matrix.det_fin_one, Matrix.submatrix_apply] at h

private theorem dvd_detDivisor_one_of_forall_entry {m₁ m₂ : ℕ} {A : Matrix (Fin m₁) (Fin m₂) ℤ}
    {d : ℤ} (h : ∀ i j, d ∣ A i j) :
    d ∣ detDivisor A 1 := by
  rw [Matrix.dvd_detDivisor_iff]
  intro r c
  rw [Matrix.det_fin_one, Matrix.submatrix_apply]
  exact h (r 0) (c 0)

variable {V₁ V₂ : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedSpace ℂ V₁]
  [IsScalarTower ℝ ℂ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedSpace ℂ V₂]
  [IsScalarTower ℝ ℂ V₂] [FiniteDimensional ℝ V₂]
  {L₁ : Submodule ℤ V₁} {L₂ : Submodule ℤ V₂}
  [DiscreteTopology L₁] [DiscreteTopology L₂]

private theorem homDetDivisor_one_eq_homInvariantFactor_one [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) :
    homDetDivisor f 1 = homInvariantFactor f 1 := by
  simpa using homDetDivisor_eq_prod_homInvariantFactors f 1

private theorem isPrimitive_iff_homDetDivisor_one [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) :
    IsPrimitive f ↔ homDetDivisor f 1 = 1 := by
  set b₁ := canonicalLatticeBasis L₁
  set b₂ := canonicalLatticeBasis L₂
  refine ⟨fun hprim ↦ ?_, fun hdet ↦ ?_⟩
  · by_contra hne1
    have hnonneg : 0 ≤ homDetDivisor f 1 := homDetDivisor_nonneg f 1
    rcases eq_or_lt_of_le hnonneg with h0 | hpos
    · have hf0 : f = 0 := by
        apply Complex.ComplexTorusHom.rationalRep_injective
        rw [Complex.ComplexTorusHom.rationalRep_zero]
        refine b₁.ext fun j ↦ b₂.repr.injective ?_
        ext i
        rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply, ← LinearMap.toMatrix_apply]
        have hdvd : homDetDivisor f 1 ∣ LinearMap.toMatrix b₁ b₂ f.rationalRep i j := by
          rw [homDetDivisor_eq_detDivisor_toMatrix f b₁ b₂ 1]
          exact detDivisor_one_dvd_entry _ i j
        rwa [← h0, zero_dvd_iff] at hdvd
      exact hprim ⟨2, 0, le_rfl, by rw [hf0, smul_zero]⟩
    · let n : ℕ := (homDetDivisor f 1).natAbs
      have hn_cast : (n : ℤ) = homDetDivisor f 1 := Int.natAbs_of_nonneg hpos.le
      have hn_ge2 : 2 ≤ n := by omega
      have hn_ne0C : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      let G : V₁ →ₗ[ℂ] V₂ := (n : ℂ)⁻¹ • f.analyticRep
      have hG_basis : ∀ j, G (b₁ j : V₁) ∈ L₂ := fun j ↦ by
        let c : Fin (2 * Module.finrank ℂ V₂) → ℤ :=
          fun i ↦ LinearMap.toMatrix b₁ b₂ f.rationalRep i j
        have hdvd_entry : ∀ i, (n : ℤ) ∣ c i := fun i ↦ by
          dsimp only [c]
          rw [hn_cast, homDetDivisor_eq_detDivisor_toMatrix f b₁ b₂ 1]
          exact detDivisor_one_dvd_entry _ i j
        let w : L₂ := ∑ i, (c i / (n : ℤ)) • b₂ i
        have hw : (n : ℂ) • (w : V₂) = f.analyticRep (b₁ j : V₁) := by
          rw [← f.coe_rationalRep_apply (b₁ j)]
          have hsum : f.rationalRep (b₁ j) = ∑ i, c i • b₂ i := by
            simp_rw [c, LinearMap.toMatrix_apply]
            exact (b₂.sum_repr (f.rationalRep (b₁ j))).symm
          dsimp only [w]
          rw [hsum, Submodule.coe_sum, Submodule.coe_sum, Finset.smul_sum]
          simp only [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℂ, smul_smul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hmul : (n : ℤ) * (c i / (n : ℤ)) = c i := Int.mul_ediv_cancel' (hdvd_entry i)
          have hmulC : (n : ℂ) * ((c i / (n : ℤ) : ℤ) : ℂ) = (c i : ℂ) := by
            exact_mod_cast hmul
          rw [hmulC]
        have hG_eq : G (b₁ j : V₁) = (w : V₂) := by
          change (n : ℂ)⁻¹ • f.analyticRep (b₁ j : V₁) = (w : V₂)
          rw [← hw, smul_smul, inv_mul_cancel₀ hn_ne0C, one_smul]
        rw [hG_eq]
        exact w.2
      have hG : L₁.map (G.restrictScalars ℤ) ≤ L₂ := by
        rintro _ ⟨x, hx, rfl⟩
        change G x ∈ L₂
        have hx_sum : x = ∑ j, b₁.repr ⟨x, hx⟩ j • (b₁ j : V₁) := by
          have h := congrArg Subtype.val (b₁.sum_repr ⟨x, hx⟩).symm
          rwa [Submodule.coe_sum] at h
        rw [hx_sum, map_sum]
        refine L₂.sum_mem fun j _ ↦ ?_
        rw [← Int.cast_smul_eq_zsmul ℂ, map_smul, Int.cast_smul_eq_zsmul ℂ]
        exact L₂.smul_mem _ (hG_basis j)
      let g := Complex.ComplexTorusHom.ofLinearMap L₁ L₂ G hG
      refine hprim ⟨n, g, hn_ge2, ?_⟩
      apply Complex.ComplexTorusHom.analyticRep_injective
      rw [analyticRep_nsmul, Complex.ComplexTorusHom.analyticRep_ofLinearMap]
      ext v
      simp only [G, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hn_ne0C, one_smul]
  · rw [isPrimitive_iff]
    rintro ⟨n, g, hn, rfl⟩
    have hn_dvd : (n : ℤ) ∣ homDetDivisor (n • g) 1 := by
      rw [homDetDivisor_eq_detDivisor_toMatrix (n • g) b₁ b₂ 1]
      refine dvd_detDivisor_one_of_forall_entry fun i j ↦ ?_
      rw [rationalRep_nsmul, map_nsmul, Matrix.smul_apply, ← Nat.cast_smul_eq_nsmul ℤ,
        smul_eq_mul]
      exact dvd_mul_right (n : ℤ) _
    rw [hdet] at hn_dvd
    have hle : (n : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hn_dvd
    omega

/-- For an isogeny $f : T_1 \to T_2$ of positive-dimensional complex tori with inverse isogeny
$f'$, the following are equivalent: $e(f) = e(f')$, $f$ is primitive, $\delta_1(f) = 1$, and
$d_1(f) = 1$. -/
theorem isPrimitive_tfae [IsZLattice ℝ L₁] [IsZLattice ℝ L₂] [Nontrivial V₁]
    (f : Complex.ComplexTorusHom L₁ L₂) (hf : IsIsogeny f) :
    List.TFAE
      [ homExponent f = homExponent (inverseIsogeny f hf),
        IsPrimitive f,
        homDetDivisor f 1 = 1,
        homInvariantFactor f 1 = 1 ] := by
  tfae_have 2 ↔ 3 := isPrimitive_iff_homDetDivisor_one f
  tfae_have 3 ↔ 4 := by rw [homDetDivisor_one_eq_homInvariantFactor_one]
  tfae_have 1 ↔ 4 := by
    have hrel := homExponent_eq_homInvariantFactor_one_mul_inverse f hf
    have hpos' : 0 < homExponent (inverseIsogeny f hf) :=
      homExponent_pos_of_finite_ker _ (isIsogeny_inverseIsogeny f hf).2
    have hne' : (homExponent (inverseIsogeny f hf) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hpos'.ne'
    refine ⟨fun heq ↦ ?_, fun hd1 ↦ ?_⟩
    · rw [heq] at hrel
      exact mul_right_cancel₀ hne' (by linarith)
    · rw [hd1, one_mul] at hrel
      exact Int.ofNat.inj hrel
  tfae_finish

/-- The inverse isogeny $f'$ of any isogeny $f$ of positive-dimensional complex tori is always
primitive. -/
theorem isPrimitive_inverseIsogeny [IsZLattice ℝ L₁] [IsZLattice ℝ L₂] [Nontrivial V₁]
    (f : Complex.ComplexTorusHom L₁ L₂) (hf : IsIsogeny f) :
    IsPrimitive (inverseIsogeny f hf) := by
  rw [isPrimitive_iff_homDetDivisor_one, homDetDivisor_one_eq_homInvariantFactor_one]
  exact homInvariantFactor_inverseIsogeny_one f hf

end PrimitiveIsogenies

section MatrixExponentAndComposition

/-- A rational matrix has integral entries if every entry lies in the image of
$\mathbb{Z} \to \mathbb{Q}$. -/
def IsIntegralRatMatrix {ι κ : Type*} (M : Matrix ι κ ℚ) : Prop :=
  ∀ i j, ∃ z : ℤ, M i j = z

theorem isIntegralRatMatrix_def {ι κ : Type*} (M : Matrix ι κ ℚ) :
    IsIntegralRatMatrix M = ∀ i j, ∃ z : ℤ, M i j = z := by
  rfl

@[simp, grind =]
theorem isIntegralRatMatrix_iff {ι κ : Type*} {M : Matrix ι κ ℚ} :
    IsIntegralRatMatrix M ↔ ∀ i j, ∃ z : ℤ, M i j = z := by
  rfl

private theorem isIntegralRatMatrix_map_int {ι κ : Type*} (A : Matrix ι κ ℤ) :
    IsIntegralRatMatrix (A.map (Int.castRingHom ℚ)) :=
  fun i j ↦ ⟨A i j, rfl⟩

private theorem isIntegralRatMatrix_mul {ι κ τ : Type*} [Fintype κ]
    {M : Matrix ι κ ℚ} {N : Matrix κ τ ℚ}
    (hM : IsIntegralRatMatrix M) (hN : IsIntegralRatMatrix N) :
    IsIntegralRatMatrix (M * N) := by
  intro i k
  choose zM hzM using hM i
  choose zN hzN using fun j ↦ hN j k
  refine ⟨∑ j : κ, zM j * zN j, ?_⟩
  rw [Matrix.mul_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hzM j, hzN j, Int.cast_mul]

private theorem map_mul_intCast_rat {ι κ τ : Type*} [Fintype κ]
    (A : Matrix ι κ ℤ) (B : Matrix κ τ ℤ) :
    (A * B).map (Int.castRingHom ℚ) =
      A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ) := by
  ext i k
  simp [Matrix.mul_apply]

private def piZModCast {r₁ r₂ : ℕ} (d : ℕ → ℕ) (h : r₁ = r₂) :
    ((i : Fin r₁) → ZMod (d (i.1 + 1))) ≃+ ((i : Fin r₂) → ZMod (d (i.1 + 1))) :=
  h ▸ AddEquiv.refl _

variable {V₁ V₂ : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedSpace ℂ V₁]
  [IsScalarTower ℝ ℂ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedSpace ℂ V₂]
  [IsScalarTower ℝ ℂ V₂] [FiniteDimensional ℝ V₂]
  {L₁ : Submodule ℤ V₁} {L₂ : Submodule ℤ V₂}
  [DiscreteTopology L₁] [DiscreteTopology L₂]

private theorem ratMatrix_mul_inverseIsogeny [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ : Module.Basis ι ℤ L₁) (b₂ : Module.Basis ι ℤ L₂)
    {f : Complex.ComplexTorusHom L₁ L₂} (hf : IsIsogeny f) :
    let R : Matrix ι ι ℚ := (LinearMap.toMatrix b₁ b₂ f.rationalRep).map (Int.castRingHom ℚ)
    let R' : Matrix ι ι ℚ :=
      (LinearMap.toMatrix b₂ b₁ (inverseIsogeny f hf).rationalRep).map (Int.castRingHom ℚ)
    R' * R = (homExponent f : ℚ) • (1 : Matrix ι ι ℚ) ∧
      R * R' = (homExponent f : ℚ) • (1 : Matrix ι ι ℚ) := by
  have h1 : LinearMap.toMatrix b₂ b₁ (inverseIsogeny f hf).rationalRep *
      LinearMap.toMatrix b₁ b₂ f.rationalRep =
      homExponent f • (1 : Matrix ι ι ℤ) := by
    rw [← LinearMap.toMatrix_comp, ← Complex.ComplexTorusHom.rationalRep_comp,
      inverseIsogeny_comp, rationalRep_nsmul, Complex.ComplexTorusHom.rationalRep_id,
      map_nsmul, LinearMap.toMatrix_id]
  have h2 : LinearMap.toMatrix b₁ b₂ f.rationalRep *
      LinearMap.toMatrix b₂ b₁ (inverseIsogeny f hf).rationalRep =
      homExponent f • (1 : Matrix ι ι ℤ) := by
    rw [← LinearMap.toMatrix_comp, ← Complex.ComplexTorusHom.rationalRep_comp,
      comp_inverseIsogeny, rationalRep_nsmul, Complex.ComplexTorusHom.rationalRep_id,
      map_nsmul, LinearMap.toMatrix_id]
  refine ⟨?_, ?_⟩
  · rw [← map_mul_intCast_rat, h1]
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]
  · rw [← map_mul_intCast_rat, h2]
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]

/-- For an isogeny $f : T_1 \to T_2$ and any $\mathbb{Z}$-bases $b_1$ of $L_1$ and $b_2$ of $L_2$,
the rational matrix $[\rho_r(f)]_{b_1, b_2}$ has invertible determinant over $\mathbb{Q}$. -/
theorem isUnit_det_rationalRep_toMatrix_rat [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ : Module.Basis ι ℤ L₁) (b₂ : Module.Basis ι ℤ L₂)
    {f : Complex.ComplexTorusHom L₁ L₂} (hf : IsIsogeny f) :
    IsUnit ((LinearMap.toMatrix b₁ b₂ f.rationalRep).map (Int.castRingHom ℚ)).det := by
  let R : Matrix ι ι ℚ := (LinearMap.toMatrix b₁ b₂ f.rationalRep).map (Int.castRingHom ℚ)
  let R' : Matrix ι ι ℚ :=
    (LinearMap.toMatrix b₂ b₁ (inverseIsogeny f hf).rationalRep).map (Int.castRingHom ℚ)
  have hm_ne : (homExponent f : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (homExponent_pos_of_finite_ker f hf.2).ne'
  have hmul : R * ((homExponent f : ℚ)⁻¹ • R') = 1 := by
    rw [Matrix.mul_smul, (ratMatrix_mul_inverseIsogeny b₁ b₂ hf).2, smul_smul,
      inv_mul_cancel₀ hm_ne, one_smul]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩

private theorem ratMatrix_inv_eq_smul_inverseIsogeny [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ : Module.Basis ι ℤ L₁) (b₂ : Module.Basis ι ℤ L₂)
    {f : Complex.ComplexTorusHom L₁ L₂} (hf : IsIsogeny f) :
    ((LinearMap.toMatrix b₁ b₂ f.rationalRep).map (Int.castRingHom ℚ))⁻¹ =
      (homExponent f : ℚ)⁻¹ •
        (LinearMap.toMatrix b₂ b₁ (inverseIsogeny f hf).rationalRep).map (Int.castRingHom ℚ) := by
  have hm_ne : (homExponent f : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (homExponent_pos_of_finite_ker f hf.2).ne'
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, (ratMatrix_mul_inverseIsogeny b₁ b₂ hf).1, smul_smul,
    inv_mul_cancel₀ hm_ne, one_smul]

/-- For an isogeny $f : T_1 \to T_2$, any $\mathbb{Z}$-bases $b_1, b_2$, and any $n \in
\mathbb{N}$, the rational matrix $n [\rho_r(f)]^{-1}$ is integral if and only if $e(f) \mid n$. -/
theorem isIntegralRatMatrix_nsmul_inv_iff [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ : Module.Basis ι ℤ L₁) (b₂ : Module.Basis ι ℤ L₂)
    {f : Complex.ComplexTorusHom L₁ L₂} (hf : IsIsogeny f) (n : ℕ) :
    IsIntegralRatMatrix
        ((n : ℚ) • ((LinearMap.toMatrix b₁ b₂ f.rationalRep).map (Int.castRingHom ℚ))⁻¹) ↔
      homExponent f ∣ n := by
  let R : Matrix ι ι ℚ := (LinearMap.toMatrix b₁ b₂ f.rationalRep).map (Int.castRingHom ℚ)
  let R' : Matrix ι ι ℚ :=
    (LinearMap.toMatrix b₂ b₁ (inverseIsogeny f hf).rationalRep).map (Int.castRingHom ℚ)
  refine ⟨fun hint ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · by_cases hnt : Nontrivial V₁
    · have : Nontrivial V₁ := hnt
      have : FiniteDimensional ℂ V₁ := .of_restrictScalars_finite ℝ ℂ V₁
      have hg₁ : 0 < Module.finrank ℂ V₁ := Module.finrank_pos
      have hrf : homRank f = 2 * Module.finrank ℂ V₁ :=
        (finite_ker_iff_homRank_eq_two_mul_finrank f).mp hf.2
      obtain ⟨b₁_snf, b₂_snf, hmat_snf⟩ := exists_diagonal_rationalRep_bases hf
      let d : Fin (2 * Module.finrank ℂ V₁) → ℤ := fun i ↦ homInvariantFactor f (i.1 + 1)
      let R_snf := (LinearMap.toMatrix b₁_snf b₂_snf f.rationalRep).map (Int.castRingHom ℚ)
      have hchange : LinearMap.toMatrix b₁_snf b₂_snf f.rationalRep =
          b₂_snf.toMatrix b₂ * LinearMap.toMatrix b₁ b₂ f.rationalRep *
            b₁.toMatrix b₁_snf := by
        rw [← LinearMap.toMatrix_id_eq_basis_toMatrix b₂ b₂_snf,
          ← LinearMap.toMatrix_id_eq_basis_toMatrix b₁_snf b₁,
          ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
        rfl
      let B₁Q := (b₁.toMatrix b₁_snf).map (Int.castRingHom ℚ)
      let B₁invQ := (b₁_snf.toMatrix b₁).map (Int.castRingHom ℚ)
      let B₂Q := (b₂_snf.toMatrix b₂).map (Int.castRingHom ℚ)
      let B₂invQ := (b₂.toMatrix b₂_snf).map (Int.castRingHom ℚ)
      have hB₁_mul : B₁invQ * B₁Q = 1 := by
        rw [← map_mul_intCast_rat, b₁_snf.toMatrix_mul_toMatrix_flip b₁]
        ext i j
        rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
        by_cases hij : i = j <;> simp [hij]
      have hB₂_mul : B₂invQ * B₂Q = 1 := by
        rw [← map_mul_intCast_rat, b₂.toMatrix_mul_toMatrix_flip b₂_snf]
        ext i j
        rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
        by_cases hij : i = j <;> simp [hij]
      have hR_snf_inv : R_snf⁻¹ = B₁invQ * R⁻¹ * B₂invQ := by
        apply Matrix.inv_eq_left_inv
        have hchangeQ : R_snf = B₂Q * R * B₁Q := by
          dsimp only [R_snf, R, B₁Q, B₂Q]
          rw [hchange, map_mul_intCast_rat, map_mul_intCast_rat]
        have hR_det : IsUnit R.det := isUnit_det_rationalRep_toMatrix_rat b₁ b₂ hf
        calc
          (B₁invQ * R⁻¹ * B₂invQ) * R_snf
              = B₁invQ * (R⁻¹ * ((B₂invQ * B₂Q) * (R * B₁Q))) := by
                rw [hchangeQ]; simp only [Matrix.mul_assoc]
          _ = B₁invQ * ((R⁻¹ * R) * B₁Q) := by
                rw [hB₂_mul, Matrix.one_mul, ← Matrix.mul_assoc R⁻¹ R B₁Q]
          _ = B₁invQ * B₁Q := by
                rw [Matrix.nonsing_inv_mul _ hR_det, Matrix.one_mul]
          _ = 1 := hB₁_mul
      have hnsmul_snf : (n : ℚ) • R_snf⁻¹ = B₁invQ * ((n : ℚ) • R⁻¹) * B₂invQ := by
        rw [hR_snf_inv, Matrix.mul_smul, Matrix.smul_mul]
      have hint_snf : IsIntegralRatMatrix ((n : ℚ) • R_snf⁻¹) := by
        rw [hnsmul_snf]
        exact isIntegralRatMatrix_mul
          (isIntegralRatMatrix_mul (isIntegralRatMatrix_map_int _) hint)
          (isIntegralRatMatrix_map_int _)
      have hd_neQ : ∀ i : Fin (2 * Module.finrank ℂ V₁), (d i : ℚ) ≠ 0 := fun i ↦
        Int.cast_ne_zero.mpr
          (homInvariantFactor_pos f (by omega) (by rw [hrf]; have := i.isLt; omega)).ne'
      have hR_snf_inv_diag : R_snf⁻¹ =
          Matrix.diagonal (fun i : Fin (2 * Module.finrank ℂ V₁) ↦ (d i : ℚ)⁻¹) := by
        apply Matrix.inv_eq_left_inv
        have hR_snf_diag : R_snf =
            Matrix.diagonal (fun i : Fin (2 * Module.finrank ℂ V₁) ↦ (d i : ℚ)) := by
          dsimp [R_snf]
          rw [hmat_snf]
          ext i j
          by_cases hij : i = j <;> simp [d, hij]
        rw [hR_snf_diag, Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij; simp [inv_mul_cancel₀ (hd_neQ i)]
        · simp [hij]
      let imax : Fin (2 * Module.finrank ℂ V₁) := ⟨2 * Module.finrank ℂ V₁ - 1, by omega⟩
      have himax : imax.1 + 1 = 2 * Module.finrank ℂ V₁ := by dsimp [imax]; omega
      obtain ⟨z, hz⟩ := hint_snf imax imax
      rw [hR_snf_inv_diag, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
        ← div_eq_mul_inv] at hz
      have hmul_eq : (n : ℚ) = (z : ℚ) * (d imax : ℚ) := (div_eq_iff (hd_neQ imax)).mp hz
      have hmulZ : (n : ℤ) = z * d imax := by exact_mod_cast hmul_eq
      have hd_exp : d imax = (homExponent f : ℤ) := by
        dsimp [d]
        rw [himax, homExponent_eq_homInvariantFactor f hf.2]
      rw [hd_exp] at hmulZ
      exact Int.ofNat_dvd.mp ⟨z, by linarith⟩
    · have : Subsingleton V₁ := not_nontrivial_iff_subsingleton.mp hnt
      have : Subsingleton (AddAction.orbitRel.Quotient L₁ V₁) :=
        Quotient.instSubsingletonQuotient _
      have hexp1 : homExponent f = 1 := by
        rw [homExponent_def]
        exact AddMonoid.exp_eq_one_of_subsingleton
      rw [hexp1]
      exact one_dvd n
  · have hm_ne : (homExponent f : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (homExponent_pos_of_finite_ker f hf.2).ne'
    have hsmul : (n : ℚ) • R⁻¹ = (q : ℚ) • R' := by
      rw [ratMatrix_inv_eq_smul_inverseIsogeny b₁ b₂ hf, smul_smul, hq, Nat.cast_mul,
        mul_comm (homExponent f : ℚ) (q : ℚ), mul_assoc, mul_inv_cancel₀ hm_ne, mul_one]
    change IsIntegralRatMatrix ((n : ℚ) • R⁻¹)
    rw [hsmul]
    intro i j
    refine ⟨q * LinearMap.toMatrix b₂ b₁ (inverseIsogeny f hf).rationalRep i j, ?_⟩
    simp [R']

/-- Divisibility form of the rational-matrix exponent criterion: if $n [\rho_r(f)]^{-1}$ is
integral, then $e(f) \mid n$. -/
theorem homExponent_dvd_of_isIntegralRatMatrix_inv [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ : Module.Basis ι ℤ L₁) (b₂ : Module.Basis ι ℤ L₂)
    {f : Complex.ComplexTorusHom L₁ L₂} (hf : IsIsogeny f) (n : ℕ)
    (hint : IsIntegralRatMatrix
      ((n : ℚ) • ((LinearMap.toMatrix b₁ b₂ f.rationalRep).map (Int.castRingHom ℚ))⁻¹)) :
    homExponent f ∣ n :=
  (isIntegralRatMatrix_nsmul_inv_iff b₁ b₂ hf n).mp hint

/-- For an isogeny $f : T_1 \to T_2$ and any $\mathbb{Z}$-bases $b_1$ of $L_1$ and $b_2$ of $L_2$,
$e(f) = \min \{n \in \mathbb{Z}_{>0} \mid n [\rho_r(f)]^{-1} \text{ is integral}\}$. -/
theorem isLeast_homExponent_ratMatrix_inv [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ : Module.Basis ι ℤ L₁) (b₂ : Module.Basis ι ℤ L₂)
    {f : Complex.ComplexTorusHom L₁ L₂} (hf : IsIsogeny f) :
    IsLeast
      {n : ℕ | 0 < n ∧ IsIntegralRatMatrix
        ((n : ℚ) • ((LinearMap.toMatrix b₁ b₂ f.rationalRep).map (Int.castRingHom ℚ))⁻¹)}
      (homExponent f) :=
  ⟨⟨homExponent_pos_of_finite_ker f hf.2,
    (isIntegralRatMatrix_nsmul_inv_iff b₁ b₂ hf (homExponent f)).mpr dvd_rfl⟩,
    fun n ⟨hn, hint⟩ ↦
      Nat.le_of_dvd hn (homExponent_dvd_of_isIntegralRatMatrix_inv b₁ b₂ hf n hint)⟩

/-- For an isogeny $f : T_1 \to T_2$ with inverse isogeny $f'$ and any $\mathbb{Z}$-bases $b_1$ of
$L_1$ and $b_2$ of $L_2$,
$e(f') = \min \{n \in \mathbb{Z}_{>0} \mid \frac{n}{e(f)} [\rho_r(f)] \text{ is integral}\}$. -/
theorem isLeast_homExponent_inverseIsogeny_ratMatrix [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ : Module.Basis ι ℤ L₁) (b₂ : Module.Basis ι ℤ L₂)
    {f : Complex.ComplexTorusHom L₁ L₂} (hf : IsIsogeny f) :
    IsLeast
      {n : ℕ | 0 < n ∧ IsIntegralRatMatrix
        (((n : ℚ) / (homExponent f : ℚ)) •
          (LinearMap.toMatrix b₁ b₂ f.rationalRep).map (Int.castRingHom ℚ))}
      (homExponent (inverseIsogeny f hf)) := by
  let R : Matrix ι ι ℚ := (LinearMap.toMatrix b₁ b₂ f.rationalRep).map (Int.castRingHom ℚ)
  let R' : Matrix ι ι ℚ :=
    (LinearMap.toMatrix b₂ b₁ (inverseIsogeny f hf).rationalRep).map (Int.castRingHom ℚ)
  have hm_ne : (homExponent f : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (homExponent_pos_of_finite_ker f hf.2).ne'
  have hR'_inv : R'⁻¹ = (homExponent f : ℚ)⁻¹ • R := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, (ratMatrix_mul_inverseIsogeny b₁ b₂ hf).2, smul_smul,
      inv_mul_cancel₀ hm_ne, one_smul]
  have hsmul_eq : ∀ n : ℕ,
      ((n : ℚ) / (homExponent f : ℚ)) • R = (n : ℚ) • R'⁻¹ := fun n ↦ by
    rw [hR'_inv, smul_smul, div_eq_mul_inv]
  have hset : {n : ℕ | 0 < n ∧ IsIntegralRatMatrix (((n : ℚ) / (homExponent f : ℚ)) • R)} =
      {n : ℕ | 0 < n ∧ IsIntegralRatMatrix ((n : ℚ) • R'⁻¹)} := by
    ext n
    simp only [Set.mem_ofPred, hsmul_eq]
  change IsLeast {n : ℕ | 0 < n ∧ IsIntegralRatMatrix (((n : ℚ) / (homExponent f : ℚ)) • R)} _
  rw [hset]
  exact isLeast_homExponent_ratMatrix_inv b₂ b₁ (isIsogeny_inverseIsogeny f hf)

/-- For isogenies $f : T_1 \to T_2$ and $g : T_2 \to T_3$ of complex tori, the exponent of the
composition satisfies $e(g \circ f) \mid e(g) \cdot e(f)$. -/
theorem homExponent_comp_dvd_mul {V₃ : Type*}
    [NormedAddCommGroup V₃] [NormedSpace ℝ V₃] [NormedSpace ℂ V₃]
    [IsScalarTower ℝ ℂ V₃] [FiniteDimensional ℝ V₃]
    {L₃ : Submodule ℤ V₃} [DiscreteTopology L₃]
    [IsZLattice ℝ L₁] [IsZLattice ℝ L₂] [IsZLattice ℝ L₃]
    {g : Complex.ComplexTorusHom L₂ L₃} {f : Complex.ComplexTorusHom L₁ L₂}
    (hf : IsIsogeny f) (hg : IsIsogeny g) :
    homExponent (g.comp f) ∣ homExponent g * homExponent f := by
  have hdim₁₂ : Module.finrank ℂ V₁ = Module.finrank ℂ V₂ := finrank_eq_of_isIsogeny hf
  have hdim₂₃ : Module.finrank ℂ V₂ = Module.finrank ℂ V₃ := finrank_eq_of_isIsogeny hg
  let b₁ := canonicalLatticeBasis L₁
  let b₂ := (canonicalLatticeBasis L₂).reindex (finCongr (by rw [← hdim₁₂]))
  let b₃ := (canonicalLatticeBasis L₃).reindex (finCongr (by rw [← hdim₂₃, ← hdim₁₂]))
  let Rf := (LinearMap.toMatrix b₁ b₂ f.rationalRep).map (Int.castRingHom ℚ)
  let Rg := (LinearMap.toMatrix b₂ b₃ g.rationalRep).map (Int.castRingHom ℚ)
  let Rgf := (LinearMap.toMatrix b₁ b₃ (g.comp f).rationalRep).map (Int.castRingHom ℚ)
  have hRgf : Rgf = Rg * Rf := by
    dsimp only [Rgf, Rg, Rf]
    rw [Complex.ComplexTorusHom.rationalRep_comp, LinearMap.toMatrix_comp b₁ b₂ b₃,
      map_mul_intCast_rat]
  have hinv : Rgf⁻¹ = Rf⁻¹ * Rg⁻¹ := by
    rw [hRgf]
    apply Matrix.inv_eq_left_inv
    have hdetf : IsUnit Rf.det := isUnit_det_rationalRep_toMatrix_rat b₁ b₂ hf
    have hdetg : IsUnit Rg.det := isUnit_det_rationalRep_toMatrix_rat b₂ b₃ hg
    calc
      (Rf⁻¹ * Rg⁻¹) * (Rg * Rf)
          = Rf⁻¹ * (Rg⁻¹ * Rg) * Rf := by simp only [Matrix.mul_assoc]
      _ = Rf⁻¹ * Rf := by rw [Matrix.nonsing_inv_mul _ hdetg, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul _ hdetf
  have hsmul : ((homExponent g * homExponent f : ℕ) : ℚ) • Rgf⁻¹ =
      ((homExponent f : ℚ) • Rf⁻¹) * ((homExponent g : ℚ) • Rg⁻¹) := by
    rw [hinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul,
      mul_comm (homExponent g : ℚ) (homExponent f : ℚ)]
  apply homExponent_dvd_of_isIntegralRatMatrix_inv b₁ b₃ (hg.comp hf)
  change IsIntegralRatMatrix (((homExponent g * homExponent f : ℕ) : ℚ) • Rgf⁻¹)
  rw [hsmul]
  exact isIntegralRatMatrix_mul
    (isLeast_homExponent_ratMatrix_inv b₁ b₂ hf).1.2
    (isLeast_homExponent_ratMatrix_inv b₂ b₃ hg).1.2

/-- **Summary theorem**: for any homomorphism $f : T_1 \to T_2$ of complex tori with
$g_1 = \dim_{\mathbb{C}} V_1$ and $h = \dim_{\mathbb{C}} (\ker f)_0$,
$\ker f / (\ker f)_0 \cong \prod_{i=1}^{2(g_1 - h)} \mathbb{Z}_{d_i(f)}$, the number of connected
components of $\ker f$ equals $\delta_{2(g_1 - h)}(f)$, and when $\ker f$ is finite,
$\deg(f) = \delta_{2g_1}(f)$ and (for $g_1 \ge 1$) $e(f) = d_{2g_1}(f)$. -/
theorem intro_main_theorem [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) :
    let g₁ := Module.finrank ℂ V₁
    let h := Module.finrank ℂ (kerAnalyticSubspace f)
    Nonempty ((f.toAddMonoidHom.ker ⧸ kerZeroComponent f) ≃+
      ((i : Fin (2 * (g₁ - h))) → ZMod (homInvariantFactor f (i.1 + 1)).natAbs)) ∧
    (Nat.card (ConnectedComponents f.toAddMonoidHom.ker) : ℤ) =
      homDetDivisor f (2 * (g₁ - h)) ∧
    (Finite f.toAddMonoidHom.ker →
      (homDegree f : ℤ) = homDetDivisor f (2 * g₁) ∧
      (Nontrivial V₁ → (homExponent f : ℤ) = homInvariantFactor f (2 * g₁))) := by
  intro g₁ h
  have hr : homRank f = 2 * (g₁ - h) := homRank_eq_two_mul_sub_finrank_ker f
  refine ⟨⟨(kerQuotientKerZeroComponentAddEquiv f).trans
      (piZModCast (fun m ↦ (homInvariantFactor f m).natAbs) hr)⟩,
    card_connectedComponents_ker_eq_homDetDivisor f,
    fun hf ↦ ⟨homDegree_eq_homDetDivisor f,
      fun hnt ↦ by have := hnt; exact homExponent_eq_homInvariantFactor f hf⟩⟩

end MatrixExponentAndComposition

end Papers.arxiv_2608_28655
