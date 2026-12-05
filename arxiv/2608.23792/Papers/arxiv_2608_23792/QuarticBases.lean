module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "Collapsing Fifty
   Dilogarithm Arguments to Five Terms over $\mathbb{Q}\bigl(u,\sqrt{4-3u^{2}}\bigr)$",
   arXiv:2608.23792 (v1), https://arxiv.org/abs/2608.23792. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.FieldTheory.GaloisGroups.Quartic.Basic

import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.FieldTheory.GaloisGroups.Reduction
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Cyclic
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.KleinFour
import TauCeti.RingTheory.Polynomial.FactorDegrees
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Totally Real Quartic Base Equations, Galois Groups, and Trigonometric Ladders

This module formalizes Section 8 of `arXiv:2608.23792` in Lean with standard axioms:
* irreducibility over $\mathbb{Q}$, explicit resolvents and discriminants, total reality (four
  distinct real roots), transitive-group labels (`4T3`, `4T2`, `4T1`), and Galois group
  isomorphisms ($D_4$, $V_4$, $C_4$) for $\rho^4 \mp \rho^3 - 6\rho^2 \mp \rho + 1$,
  $x^4 + 2x^3 - 7x^2 + 2x + 1$, and $x^4 + 4x^3 - 14x^2 + 4x + 1$;
* the Gordon--McIntosh base $\delta = \frac{1}{2}(\sqrt{3 + 2\sqrt{5}} - 1)$ of minimal polynomial
  $x^4 + 2x^3 - x - 1$ (discriminant $-275$, exactly two real roots) and Campbell's trinomial
  telescoping reductions $x^{2n+1} - 2x^n + 1$ and $x^{2n+2} - 2x^n + 1$;
* the $\mathbb{Q}(\sqrt{33})$ quartic ladder parameters $u_{1,2} = \sqrt{(15 \pm \sqrt{33}) / 6}$,
  nonsingularity bounds, and radii $\rho_1, \rho_2 \in (0, 1)$ with reciprocals $> 1$;
* the trigonometric roots in $(-1, 1)$ of the $V_4$ and $C_4$ palindromic quartics, normality and
  Galois groups of $\mathbb{Q}(u) / \mathbb{Q}$, $\mathbb{Q}(\sqrt{10}) \subseteq \mathbb{Q}(u)$
  in the $V_4$ case, and uniqueness of $\mathbb{Q}(\sqrt{5})$ in the cyclic $C_4$ case.

## Main declarations

* `Papers.arxiv_2608_23792.quarticBaseD4Minus`, `Papers.arxiv_2608_23792.quarticBaseD4Plus`,
  `Papers.arxiv_2608_23792.quarticBaseV4`, `Papers.arxiv_2608_23792.quarticBaseC4`,
  `Papers.arxiv_2608_23792.quartic_bases_irreducible_real_galois`
* `Papers.arxiv_2608_23792.gordonMcIntoshBase`, `Papers.arxiv_2608_23792.gordonMcIntoshDelta`,
  `Papers.arxiv_2608_23792.discr_gordonMcIntoshBase`,
  `Papers.arxiv_2608_23792.natCard_rootSet_real_gordonMcIntoshBase`,
  `Papers.arxiv_2608_23792.campbell_base_odd`, `Papers.arxiv_2608_23792.campbell_base_even`
* `Papers.arxiv_2608_23792.ladderParamU1`, `Papers.arxiv_2608_23792.ladderParamU2`,
  `Papers.arxiv_2608_23792.ladderRadiusRho1`, `Papers.arxiv_2608_23792.ladderRadiusRho2`,
  `Papers.arxiv_2608_23792.ladder_quartic_elimination`
* `Papers.arxiv_2608_23792.quarticV4RootU`, `Papers.arxiv_2608_23792.quarticV4RootV`,
  `Papers.arxiv_2608_23792.quarticC4RootU`, `Papers.arxiv_2608_23792.quarticC4RootV`,
  `Papers.arxiv_2608_23792.isGalois_adjoin_quarticV4RootU`,
  `Papers.arxiv_2608_23792.isGalois_adjoin_quarticC4RootU`,
  `Papers.arxiv_2608_23792.finrank_eq_two_iff_eq_adjoin_sqrt_five`

## Source correspondence

* Section 8.1, Section 8.3, and Section 8.4 (lines 898--1125 of `main.tex`).

## Formalization notes

* In Section 8.1 (`arXiv:2608.23792v1`, line 912), the prose states that $x^4 + 2x^3 - x - 1$ has
  discriminant $-1728$; its actual discriminant is $-275 = -5^2 \cdot 11$ (still negative, with
  two real roots); see `discr_gordonMcIntoshBase` and `discr_gordonMcIntoshBase_ne_neg_1728`.
-/

public section

namespace Papers.arxiv_2608_23792

open Polynomial Equiv Equiv.Perm
open scoped IntermediateField

/-! ### Private Polynomial, Root-Counting, and Galois Group Helpers -/

private lemma lt_sqrt_of_sq_lt {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 2 < b) : a < Real.sqrt b :=
  Real.sqrt_sq ha ▸ Real.sqrt_lt_sqrt (sq_nonneg a) h

private lemma sqrt_lt_of_lt_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a < b ^ 2) :
    Real.sqrt a < b :=
  Real.sqrt_sq hb ▸ Real.sqrt_lt_sqrt ha h

private lemma X_sq_add_C_mul_X_add_C_dvd_quartic_iff {R : Type*} [CommRing R]
    (a b c₃ c₂ c₁ c₀ : R) :
    X ^ 2 + C a * X + C b ∣ X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀ ↔
      c₁ = a * (c₂ - b - a * (c₃ - a)) + b * (c₃ - a) ∧
        c₀ = b * (c₂ - b - a * (c₃ - a)) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact iff_of_true ⟨1, Subsingleton.elim _ _⟩ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  let q₁ : R := c₃ - a
  let q₀ : R := c₂ - b - a * (c₃ - a)
  let r₁ : R := c₁ - a * q₀ - b * q₁
  let r₀ : R := c₀ - b * q₀
  have hdiv : (X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀ : R[X]) =
      (X ^ 2 + C a * X + C b) * (X ^ 2 + C q₁ * X + C q₀) + (C r₁ * X + C r₀) := by
    dsimp only [q₁, q₀, r₁, r₀]; simp only [map_sub, map_mul]; ring
  constructor
  · intro hdvd
    have hrem : X ^ 2 + C a * X + C b ∣ C r₁ * X + C r₀ := by
      have := dvd_sub hdvd (dvd_mul_right (X ^ 2 + C a * X + C b) (X ^ 2 + C q₁ * X + C q₀))
      rwa [hdiv, add_sub_cancel_left] at this
    have hmonic : (X ^ 2 + C a * X + C b : R[X]).Monic := by monicity!
    have hzero : C r₁ * X + C r₀ = 0 := by
      by_contra hne
      refine hmonic.not_dvd_of_natDegree_lt hne ?_ hrem
      calc (C r₁ * X + C r₀).natDegree ≤ 1 := by compute_degree
        _ < 2 := one_lt_two
        _ = (X ^ 2 + C a * X + C b : R[X]).natDegree := by symm; compute_degree!
    have h1 := congrArg (fun g : R[X] ↦ g.coeff 1) hzero
    have h0 := congrArg (fun g : R[X] ↦ g.coeff 0) hzero
    simp only [coeff_add, coeff_C_mul_X, coeff_C, coeff_zero, one_ne_zero, zero_ne_one,
      ite_true, ite_false, add_zero, zero_add] at h1 h0
    dsimp only [q₁, q₀, r₁, r₀] at h1 h0
    exact ⟨by linear_combination h1, by linear_combination h0⟩
  · rintro ⟨hc1, hc0⟩
    have hr1 : r₁ = 0 := by dsimp only [r₁, q₁, q₀]; rw [hc1]; ring
    have hr0 : r₀ = 0 := by dsimp only [r₀, q₀]; rw [hc0]; ring
    exact ⟨X ^ 2 + C q₁ * X + C q₀, by rw [hdiv, hr1, hr0, C_0, zero_mul, zero_add, add_zero]⟩

private lemma irreducible_quartic_of_zmod (p : ℕ) (c₃ c₂ c₁ c₀ : ℤ)
    (hlin : ∀ y : ZMod p, y ^ 4 + (c₃ : ZMod p) * y ^ 3 + (c₂ : ZMod p) * y ^ 2 +
      (c₁ : ZMod p) * y + (c₀ : ZMod p) ≠ 0)
    (hquad : ∀ x y : ZMod p, ¬ ((c₁ : ZMod p) = x * ((c₂ : ZMod p) - y - x * ((c₃ : ZMod p) - x)) +
      y * ((c₃ : ZMod p) - x) ∧
      (c₀ : ZMod p) = y * ((c₂ : ZMod p) - y - x * ((c₃ : ZMod p) - x)))) :
    Irreducible (X ^ 4 + C (c₃ : ℚ) * X ^ 3 + C (c₂ : ℚ) * X ^ 2 +
      C (c₁ : ℚ) * X + C (c₀ : ℚ)) := by
  let g : ℤ[X] := X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀
  have hg_mon : g.Monic := by dsimp only [g]; monicity!
  have hg_deg : g.natDegree = 4 := by dsimp only [g]; compute_degree!
  have h := hg_mon.irreducible_map_of_natDegree_eq_four (K := ℚ) hg_deg
    (fun m hm ↦ hlin (m : ZMod p) <| by
      have hp := congrArg (Int.cast : ℤ → ZMod p) hm
      dsimp only [g] at hp; push_cast [eval_add, eval_pow, eval_mul, eval_X, eval_C] at hp
      exact hp)
    (fun a b hab ↦ by
      rw [X_sq_add_C_mul_X_add_C_dvd_quartic_iff] at hab
      have h1 := congrArg (Int.cast : ℤ → ZMod p) hab.1
      have h0 := congrArg (Int.cast : ℤ → ZMod p) hab.2
      push_cast at h1 h0; exact hquad (a : ZMod p) (b : ZMod p) ⟨h1, h0⟩)
  simpa [g] using h

private lemma splits_and_card_roots_of_four_sign_changes {f : ℚ[X]}
    (hmon : f.Monic) (hdeg : f.natDegree = 4)
    {x₀ x₁ x₂ x₃ x₄ : ℝ} (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄)
    (he0 : 0 < (f.map (algebraMap ℚ ℝ)).eval x₀) (he1 : (f.map (algebraMap ℚ ℝ)).eval x₁ < 0)
    (he2 : 0 < (f.map (algebraMap ℚ ℝ)).eval x₂) (he3 : (f.map (algebraMap ℚ ℝ)).eval x₃ < 0)
    (he4 : 0 < (f.map (algebraMap ℚ ℝ)).eval x₄) :
    (f.map (algebraMap ℚ ℝ)).Splits ∧
      (f.map (algebraMap ℚ ℝ)).roots.card = 4 ∧ Nat.card (f.rootSet ℝ) = 4 := by
  classical
  let p : ℝ[X] := f.map (algebraMap ℚ ℝ)
  have hp_deg : p.natDegree = 4 := by rw [natDegree_map, hdeg]
  have hp_ne : p ≠ 0 := (hmon.map (algebraMap ℚ ℝ)).ne_zero
  obtain ⟨r₁, hr₁, hz₁⟩ := intermediate_value_Ioo' h01.le p.continuous.continuousOn ⟨he1, he0⟩
  obtain ⟨r₂, hr₂, hz₂⟩ := intermediate_value_Ioo h12.le p.continuous.continuousOn ⟨he1, he2⟩
  obtain ⟨r₃, hr₃, hz₃⟩ := intermediate_value_Ioo' h23.le p.continuous.continuousOn ⟨he3, he2⟩
  obtain ⟨r₄, hr₄, hz₄⟩ := intermediate_value_Ioo h34.le p.continuous.continuousOn ⟨he3, he4⟩
  have hlt12 : r₁ < r₂ := hr₁.2.trans hr₂.1
  have hlt23 : r₂ < r₃ := hr₂.2.trans hr₃.1
  have hlt34 : r₃ < r₄ := hr₃.2.trans hr₄.1
  let S : Finset ℝ := {r₁, r₂, r₃, r₄}
  have hScard : S.card = 4 := by
    have h1 : r₁ ∉ ({r₂, r₃, r₄} : Finset ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by linarith, by linarith, by linarith⟩
    dsimp only [S]; rw [Finset.card_insert_of_notMem h1,
      Finset.card_insert_of_notMem (by simp; constructor <;> linarith),
      Finset.card_insert_of_notMem (by simp; linarith), Finset.card_singleton]
  have hSsub : S ⊆ p.roots.toFinset := by
    intro r hr; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
    rw [Multiset.mem_toFinset, mem_roots hp_ne, IsRoot.def]
    rcases hr with rfl | rfl | rfl | rfl <;> assumption
  have hle1 : 4 ≤ p.roots.toFinset.card := hScard ▸ Finset.card_le_card hSsub
  have hle2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le p.roots
  have hle3 : p.roots.card ≤ 4 := hp_deg ▸ card_roots' p
  have hrcard : p.roots.card = 4 := le_antisymm hle3 (hle1.trans hle2)
  have htfcard : p.roots.toFinset.card = 4 := le_antisymm (hle2.trans hle3) hle1
  have hrootSet : f.rootSet ℝ = (p.roots.toFinset : Set ℝ) := by
    ext x; rw [mem_rootSet_of_ne hmon.ne_zero, Finset.mem_coe, Multiset.mem_toFinset,
      mem_roots hp_ne, IsRoot.def, aeval_def, eval₂_eq_eval_map]
  exact ⟨splits_iff_card_roots.mpr (hrcard.trans hp_deg.symm), hrcard,
    by rw [hrootSet, Nat.card_coe_set_eq, Set.ncard_coe_finset, htfcard]⟩

private lemma minpoly_eq_of_monic_irreducible_aeval {f : ℚ[X]} {x : ℝ}
    (hmon : f.Monic) (hirr : Irreducible f) (hx : aeval x f = 0) : minpoly ℚ x = f :=
  (minpoly.eq_of_irreducible_of_monic hirr hx hmon).symm

private def dihedralFourFun : DihedralGroup 4 → Perm (Fin 4)
  | .r i => finRotate 4 ^ i.val
  | .sr i => Equiv.swap 0 2 * finRotate 4 ^ i.val

private lemma dihedralFourFun_mem (g : DihedralGroup 4) :
    dihedralFourFun g ∈ TauCeti.referenceSubgroup 4 ⟨2, by simp⟩ := by
  rw [TauCeti.referenceSubgroup_four_two]
  have hr : finRotate 4 ∈ Subgroup.closure ({finRotate 4, Equiv.swap 0 2} : Set (Perm (Fin 4))) :=
    Subgroup.subset_closure (by simp)
  have hs : Equiv.swap (0 : Fin 4) 2 ∈ Subgroup.closure {finRotate 4, Equiv.swap 0 2} :=
    Subgroup.subset_closure (by simp)
  cases g with
  | r i => exact pow_mem hr i.val
  | sr i => exact mul_mem hs (pow_mem hr i.val)

private noncomputable def referenceSubgroupFourTwoMulEquivDihedral :
    TauCeti.referenceSubgroup 4 ⟨2, by simp⟩ ≃* DihedralGroup 4 := by
  let φ : DihedralGroup 4 →* TauCeti.referenceSubgroup 4 ⟨2, by simp⟩ :=
    { toFun := fun g ↦ ⟨dihedralFourFun g, dihedralFourFun_mem g⟩
      map_one' := Subtype.ext (by decide)
      map_mul' := fun g h ↦ Subtype.ext ((by decide : ∀ a b : DihedralGroup 4,
        dihedralFourFun (a * b) = dihedralFourFun a * dihedralFourFun b) g h) }
  have hφ_inj : Function.Injective φ := fun g h hgh ↦
    (by decide : Function.Injective dihedralFourFun) (congrArg Subtype.val hgh)
  have hcard : Nat.card (DihedralGroup 4) =
      Nat.card (TauCeti.referenceSubgroup 4 ⟨2, by simp⟩) := by
    rw [DihedralGroup.nat_card, TauCeti.natCard_referenceSubgroup_four_two]
  exact (MulEquiv.ofBijective φ ((Nat.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩)).symm

private lemma hasGaloisLabel_nonempty_mulEquiv_referenceSubgroup {f : ℚ[X]}
    {j : TauCeti.TransitiveGroupIndex 4} (h : TauCeti.HasGaloisLabel f j) :
    Nonempty (f.Gal ≃* TauCeti.referenceSubgroup 4 j) := by
  let _ : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  let e : f.rootSet f.SplittingField ≃ Fin 4 := Fintype.equivFinOfCardEq
    ((card_rootSet_eq_natDegree h.separable (SplittingField.splits f)).trans h.natDegree_eq)
  exact (h.transitiveGroupLabel e).nonempty_mulEquiv_referenceSubgroup.map fun e_ref ↦
    ((MonoidHom.ofInjective (Gal.galActionHom_injective f f.SplittingField)).trans
      (e.permCongrHom.subgroupMap _)).trans e_ref

private instance factPrimeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

private lemma factorDegrees_quartic_seventeen {g : ℤ[X]} (r₁ r₂ a : ZMod 17)
    (hquad : ∀ x : ZMod 17, ¬ (X ^ 2 + C a * X + C 1 : (ZMod 17)[X]).IsRoot x)
    (hmap : g.map (Int.castRingHom (ZMod 17)) =
      ({X - C r₁, X - C r₂, X ^ 2 + C a * X + C 1} : Multiset (ZMod 17)[X]).prod) :
    g.factorDegrees 17 = {1, 1, 2} := by
  have hquaddeg : (X ^ 2 + C a * X + C 1 : (ZMod 17)[X]).natDegree = 2 := by compute_degree!
  have hirr : ∀ q ∈ ({X - C r₁, X - C r₂, X ^ 2 + C a * X + C 1} : Multiset (ZMod 17)[X]),
      Irreducible q := fun q hq ↦ by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact irreducible_X_sub_C r₁
    · exact irreducible_X_sub_C r₂
    · exact irreducible_of_degree_le_three_of_not_isRoot (by rw [hquaddeg]; decide) hquad
  rw [factorDegrees_eq_map_natDegree_of_map_eq_prod hirr hmap]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    natDegree_X_sub_C, hquaddeg]

private lemma not_hasGaloisLabel_four_zero_of_factorDegrees_seventeen {g : ℤ[X]}
    (hg_mon : g.Monic) (hg_deg : g.natDegree = 4)
    (hdiscr_ne : g.discr ≠ 0) (hndvd : ¬ (17 : ℤ) ∣ g.discr)
    (hfac : g.factorDegrees 17 = {1, 1, 2}) :
    ¬ TauCeti.HasGaloisLabel (g.map (Int.castRingHom ℚ))
        (⟨0, by simp⟩ : TauCeti.TransitiveGroupIndex 4) := by
  classical
  let _ : Fact (((g.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)).Splits) := Gal.splits_ℚ_ℂ
  intro h
  obtain ⟨τ, ⟨σ, rfl⟩, hτ⟩ := TauCeti.exists_isSwap_mem_range_galActionHom hg_mon 17 hndvd
    (by rw [hfac]; decide) (by rw [hfac]; decide)
  have hcard : Fintype.card ((g.map (Int.castRingHom ℚ)).rootSet ℂ) = 4 := by
    rw [← Nat.card_eq_fintype_card, TauCeti.natCard_rootSet_complex_eq_natDegree hdiscr_ne, hg_deg]
  have hne : (Gal.galActionHom _ ℂ σ).support ≠ Finset.univ := fun huniv ↦ by
    have h2 := card_support_eq_two.mpr hτ; rw [huniv, Finset.card_univ, hcard] at h2; omega
  obtain ⟨x, hx⟩ : ∃ x, x ∉ (Gal.galActionHom _ ℂ σ).support := by
    simpa [Finset.eq_univ_iff_forall] using hne
  have hfix : σ • x = x := by
    simpa [Gal.galActionHom, MulAction.toPermHom_apply, MulAction.toPerm_apply] using
      notMem_support.mp hx
  have hσ : σ = 1 := h.eq_one_of_smul_eq_self TauCeti.natCard_referenceSubgroup_four_zero hfix
  exact hτ.isCycle.ne_one (by rw [hσ, map_one])

/-! ### Section 8.1: The Four Totally Real Quartic Base Polynomials -/

/-- The first totally real $D_4$ quartic base polynomial
$\rho^4 - \rho^3 - 6\rho^2 - \rho + 1 \in \mathbb{Q}[X]$. -/
noncomputable def quarticBaseD4Minus : ℚ[X] := X ^ 4 - X ^ 3 - 6 * X ^ 2 - X + 1

/-- Definitional unfolding of `quarticBaseD4Minus`. -/
theorem quarticBaseD4Minus_def : quarticBaseD4Minus = X ^ 4 - X ^ 3 - 6 * X ^ 2 - X + 1 := by rfl

/-- The second totally real $D_4$ quartic base polynomial
$\rho^4 + \rho^3 - 6\rho^2 + \rho + 1 \in \mathbb{Q}[X]$. -/
noncomputable def quarticBaseD4Plus : ℚ[X] := X ^ 4 + X ^ 3 - 6 * X ^ 2 + X + 1

/-- Definitional unfolding of `quarticBaseD4Plus`. -/
theorem quarticBaseD4Plus_def : quarticBaseD4Plus = X ^ 4 + X ^ 3 - 6 * X ^ 2 + X + 1 := by rfl

/-- The totally real $V_4$ palindromic quartic base polynomial
$x^4 + 2x^3 - 7x^2 + 2x + 1 \in \mathbb{Q}[X]$. -/
noncomputable def quarticBaseV4 : ℚ[X] := X ^ 4 + 2 * X ^ 3 - 7 * X ^ 2 + 2 * X + 1

/-- Definitional unfolding of `quarticBaseV4`. -/
theorem quarticBaseV4_def : quarticBaseV4 = X ^ 4 + 2 * X ^ 3 - 7 * X ^ 2 + 2 * X + 1 := by rfl

/-- The totally real $C_4$ palindromic quartic base polynomial
$x^4 + 4x^3 - 14x^2 + 4x + 1 \in \mathbb{Q}[X]$. -/
noncomputable def quarticBaseC4 : ℚ[X] := X ^ 4 + 4 * X ^ 3 - 14 * X ^ 2 + 4 * X + 1

/-- Definitional unfolding of `quarticBaseC4`. -/
theorem quarticBaseC4_def : quarticBaseC4 = X ^ 4 + 4 * X ^ 3 - 14 * X ^ 2 + 4 * X + 1 := by rfl

/-- `quarticBaseD4Minus` is monic. -/
theorem monic_quarticBaseD4Minus : quarticBaseD4Minus.Monic := by
  rw [quarticBaseD4Minus_def]; monicity!

/-- `quarticBaseD4Minus` has degree $4$. -/
theorem natDegree_quarticBaseD4Minus : quarticBaseD4Minus.natDegree = 4 := by
  rw [quarticBaseD4Minus_def]; compute_degree!

/-- `quarticBaseD4Plus` is monic. -/
theorem monic_quarticBaseD4Plus : quarticBaseD4Plus.Monic := by
  rw [quarticBaseD4Plus_def]; monicity!

/-- `quarticBaseD4Plus` has degree $4$. -/
theorem natDegree_quarticBaseD4Plus : quarticBaseD4Plus.natDegree = 4 := by
  rw [quarticBaseD4Plus_def]; compute_degree!

/-- `quarticBaseV4` is monic. -/
theorem monic_quarticBaseV4 : quarticBaseV4.Monic := by rw [quarticBaseV4_def]; monicity!

/-- `quarticBaseV4` has degree $4$. -/
theorem natDegree_quarticBaseV4 : quarticBaseV4.natDegree = 4 := by
  rw [quarticBaseV4_def]; compute_degree!

/-- `quarticBaseC4` is monic. -/
theorem monic_quarticBaseC4 : quarticBaseC4.Monic := by rw [quarticBaseC4_def]; monicity!

/-- `quarticBaseC4` has degree $4$. -/
theorem natDegree_quarticBaseC4 : quarticBaseC4.natDegree = 4 := by
  rw [quarticBaseC4_def]; compute_degree!

/-- `quarticBaseD4Minus` is irreducible over $\mathbb{Q}$. -/
theorem irreducible_quarticBaseD4Minus : Irreducible quarticBaseD4Minus :=
  (show X ^ 4 + C ((-1 : ℤ) : ℚ) * X ^ 3 + C ((-6 : ℤ) : ℚ) * X ^ 2 + C ((-1 : ℤ) : ℚ) * X +
      C ((1 : ℤ) : ℚ) = quarticBaseD4Minus by
    rw [quarticBaseD4Minus_def]; norm_num [C_neg, C_1, C_ofNat]; ring) ▸
    irreducible_quartic_of_zmod 5 (-1) (-6) (-1) 1 (by decide) (by decide)

/-- `quarticBaseD4Plus` is irreducible over $\mathbb{Q}$. -/
theorem irreducible_quarticBaseD4Plus : Irreducible quarticBaseD4Plus :=
  (show X ^ 4 + C ((1 : ℤ) : ℚ) * X ^ 3 + C ((-6 : ℤ) : ℚ) * X ^ 2 + C ((1 : ℤ) : ℚ) * X +
      C ((1 : ℤ) : ℚ) = quarticBaseD4Plus by
    rw [quarticBaseD4Plus_def]; norm_num [C_neg, C_1, C_ofNat]; ring) ▸
    irreducible_quartic_of_zmod 5 1 (-6) 1 1 (by decide) (by decide)

/-- `quarticBaseV4` is irreducible over $\mathbb{Q}$. -/
theorem irreducible_quarticBaseV4 : Irreducible quarticBaseV4 := by
  have h := Monic.irreducible_map_of_natDegree_eq_four (K := ℚ)
    (g := (X ^ 4 + 2 * X ^ 3 - 7 * X ^ 2 + 2 * X + 1 : ℤ[X])) (by monicity!) (by compute_degree!)
    (fun m hm ↦ by
      have h5 := congrArg (Int.cast : ℤ → ZMod 5) hm
      push_cast [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_one, eval_ofNat] at h5
      generalize (m : ZMod 5) = y at h5; revert y; decide)
    (fun a b hab ↦ by
      have hform : (X ^ 4 + 2 * X ^ 3 - 7 * X ^ 2 + 2 * X + 1 : ℤ[X]) =
          X ^ 4 + C 2 * X ^ 3 + C (-7) * X ^ 2 + C 2 * X + C 1 := by
        simp only [C_neg, C_1, C_ofNat]; ring
      rw [hform, X_sq_add_C_mul_X_add_C_dvd_quartic_iff] at hab
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hab.2.symm with rfl | rfl
      · have hmod := congrArg (Int.cast : ℤ → ZMod 4) (show (a - 1) ^ 2 = 10 by
          linear_combination -hab.2)
        push_cast at hmod; generalize (a : ZMod 4) = x at hmod; revert x; decide
      · have hlin : 2 + a = a - 2 := by linear_combination hab.1 + a * hab.2
        omega)
  simpa [quarticBaseV4_def] using h

/-- `quarticBaseC4` is irreducible over $\mathbb{Q}$. -/
theorem irreducible_quarticBaseC4 : Irreducible quarticBaseC4 :=
  (show X ^ 4 + C ((4 : ℤ) : ℚ) * X ^ 3 + C ((-14 : ℤ) : ℚ) * X ^ 2 + C ((4 : ℤ) : ℚ) * X +
      C ((1 : ℤ) : ℚ) = quarticBaseC4 by
    rw [quarticBaseC4_def]; norm_num [C_neg, C_1, C_ofNat]; ring) ▸
    irreducible_quartic_of_zmod 3 4 (-14) 4 1 (by decide) (by decide)

/-- The $D_4$ resolvent cubic of `quarticBaseD4Minus` is $X^3 + 6X^2 - 3X - 26$. -/
theorem quarticD4Spec_specialize_quarticBaseD4Minus :
    TauCeti.quarticD4Spec.specialize ℚ quarticBaseD4Minus = X ^ 3 + 6 * X ^ 2 - 3 * X - 26 := by
  rw [quarticBaseD4Minus_def, TauCeti.quarticD4Spec_specialize]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one, coeff_ofNat_mul]
  norm_num [map_ofNat]; ring

/-- The discriminant of `quarticBaseD4Minus` is $13068 = 3 \cdot 66^2$. -/
theorem discr_quarticBaseD4Minus : quarticBaseD4Minus.discr = 13068 := by
  rw [TauCeti.discr_quarticD4Spec_specialize monic_quarticBaseD4Minus natDegree_quarticBaseD4Minus,
    quarticD4Spec_specialize_quarticBaseD4Minus, discr_of_degree_eq_three (by compute_degree!)]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_ofNat_mul, coeff_X, coeff_ofNat_zero,
    coeff_ofNat_succ]; norm_num

/-- The $D_4$ resolvent cubic of `quarticBaseD4Plus` is $X^3 + 6X^2 - 3X - 26$. -/
theorem quarticD4Spec_specialize_quarticBaseD4Plus :
    TauCeti.quarticD4Spec.specialize ℚ quarticBaseD4Plus = X ^ 3 + 6 * X ^ 2 - 3 * X - 26 := by
  rw [quarticBaseD4Plus_def, TauCeti.quarticD4Spec_specialize]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one, coeff_ofNat_mul]
  norm_num [map_ofNat]; ring

/-- The discriminant of `quarticBaseD4Plus` is $13068 = 3 \cdot 66^2$. -/
theorem discr_quarticBaseD4Plus : quarticBaseD4Plus.discr = 13068 := by
  rw [TauCeti.discr_quarticD4Spec_specialize monic_quarticBaseD4Plus natDegree_quarticBaseD4Plus,
    quarticD4Spec_specialize_quarticBaseD4Plus, discr_of_degree_eq_three (by compute_degree!)]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_ofNat_mul, coeff_X, coeff_ofNat_zero,
    coeff_ofNat_succ]; norm_num

/-- The $D_4$ resolvent cubic of `quarticBaseV4` is $X^3 + 7X^2 - 36$. -/
theorem quarticD4Spec_specialize_quarticBaseV4 :
    TauCeti.quarticD4Spec.specialize ℚ quarticBaseV4 = X ^ 3 + 7 * X ^ 2 - 36 := by
  rw [quarticBaseV4_def, TauCeti.quarticD4Spec_specialize]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one, coeff_ofNat_mul]
  norm_num [map_ofNat]

/-- The discriminant of `quarticBaseV4` is $14400 = 120^2$. -/
theorem discr_quarticBaseV4 : quarticBaseV4.discr = 14400 := by
  rw [TauCeti.discr_quarticD4Spec_specialize monic_quarticBaseV4 natDegree_quarticBaseV4,
    quarticD4Spec_specialize_quarticBaseV4, discr_of_degree_eq_three (by compute_degree!)]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_ofNat_mul, coeff_ofNat_zero,
    coeff_ofNat_succ]; norm_num

/-- The $D_4$ resolvent cubic of `quarticBaseC4` is $X^3 + 14X^2 + 12X - 88$. -/
theorem quarticD4Spec_specialize_quarticBaseC4 :
    TauCeti.quarticD4Spec.specialize ℚ quarticBaseC4 = X ^ 3 + 14 * X ^ 2 + 12 * X - 88 := by
  rw [quarticBaseC4_def, TauCeti.quarticD4Spec_specialize]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one, coeff_ofNat_mul]
  norm_num [map_ofNat]

/-- The discriminant of `quarticBaseC4` is $512000 = 5 \cdot 320^2$. -/
theorem discr_quarticBaseC4 : quarticBaseC4.discr = 512000 := by
  rw [TauCeti.discr_quarticD4Spec_specialize monic_quarticBaseC4 natDegree_quarticBaseC4,
    quarticD4Spec_specialize_quarticBaseC4, discr_of_degree_eq_three (by compute_degree!)]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_ofNat_mul, coeff_X, coeff_ofNat_zero,
    coeff_ofNat_succ]; norm_num

private lemma splits_and_roots_quarticBaseD4Minus :
    (quarticBaseD4Minus.map (algebraMap ℚ ℝ)).Splits ∧
      (quarticBaseD4Minus.map (algebraMap ℚ ℝ)).roots.card = 4 ∧
      Nat.card (quarticBaseD4Minus.rootSet ℝ) = 4 := by
  refine splits_and_card_roots_of_four_sign_changes monic_quarticBaseD4Minus
    natDegree_quarticBaseD4Minus (x₀ := -2) (x₁ := -1) (x₂ := 0) (x₃ := 1) (x₄ := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ <;>
  · simp only [quarticBaseD4Minus_def, eval_map_algebraMap, map_add, map_sub, map_pow, map_mul,
      aeval_X, map_one, map_ofNat]; norm_num

/-- `quarticBaseD4Minus` splits completely over $\mathbb{R}$. -/
theorem splits_real_quarticBaseD4Minus : (quarticBaseD4Minus.map (algebraMap ℚ ℝ)).Splits :=
  splits_and_roots_quarticBaseD4Minus.1

/-- `quarticBaseD4Minus` has $4$ real roots counted with multiplicity. -/
theorem card_roots_real_quarticBaseD4Minus :
    (quarticBaseD4Minus.map (algebraMap ℚ ℝ)).roots.card = 4 :=
  splits_and_roots_quarticBaseD4Minus.2.1

/-- `quarticBaseD4Minus` has $4$ distinct real roots. -/
theorem natCard_rootSet_real_quarticBaseD4Minus : Nat.card (quarticBaseD4Minus.rootSet ℝ) = 4 :=
  splits_and_roots_quarticBaseD4Minus.2.2

private lemma splits_and_roots_quarticBaseD4Plus :
    (quarticBaseD4Plus.map (algebraMap ℚ ℝ)).Splits ∧
      (quarticBaseD4Plus.map (algebraMap ℚ ℝ)).roots.card = 4 ∧
      Nat.card (quarticBaseD4Plus.rootSet ℝ) = 4 := by
  refine splits_and_card_roots_of_four_sign_changes monic_quarticBaseD4Plus
    natDegree_quarticBaseD4Plus (x₀ := -4) (x₁ := -1) (x₂ := 0) (x₃ := 1) (x₄ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ <;>
  · simp only [quarticBaseD4Plus_def, eval_map_algebraMap, map_add, map_sub, map_pow, map_mul,
      aeval_X, map_one, map_ofNat]; norm_num

/-- `quarticBaseD4Plus` splits completely over $\mathbb{R}$. -/
theorem splits_real_quarticBaseD4Plus : (quarticBaseD4Plus.map (algebraMap ℚ ℝ)).Splits :=
  splits_and_roots_quarticBaseD4Plus.1

/-- `quarticBaseD4Plus` has $4$ real roots counted with multiplicity. -/
theorem card_roots_real_quarticBaseD4Plus :
    (quarticBaseD4Plus.map (algebraMap ℚ ℝ)).roots.card = 4 :=
  splits_and_roots_quarticBaseD4Plus.2.1

/-- `quarticBaseD4Plus` has $4$ distinct real roots. -/
theorem natCard_rootSet_real_quarticBaseD4Plus : Nat.card (quarticBaseD4Plus.rootSet ℝ) = 4 :=
  splits_and_roots_quarticBaseD4Plus.2.2

private lemma splits_and_roots_quarticBaseV4 :
    (quarticBaseV4.map (algebraMap ℚ ℝ)).Splits ∧
      (quarticBaseV4.map (algebraMap ℚ ℝ)).roots.card = 4 ∧
      Nat.card (quarticBaseV4.rootSet ℝ) = 4 := by
  refine splits_and_card_roots_of_four_sign_changes monic_quarticBaseV4
    natDegree_quarticBaseV4 (x₀ := -5) (x₁ := -1) (x₂ := 0) (x₃ := 1) (x₄ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ <;>
  · simp only [quarticBaseV4_def, eval_map_algebraMap, map_add, map_sub, map_pow, map_mul,
      aeval_X, map_one, map_ofNat]; norm_num

/-- `quarticBaseV4` splits completely over $\mathbb{R}$. -/
theorem splits_real_quarticBaseV4 : (quarticBaseV4.map (algebraMap ℚ ℝ)).Splits :=
  splits_and_roots_quarticBaseV4.1

/-- `quarticBaseV4` has $4$ real roots counted with multiplicity. -/
theorem card_roots_real_quarticBaseV4 :
    (quarticBaseV4.map (algebraMap ℚ ℝ)).roots.card = 4 := splits_and_roots_quarticBaseV4.2.1

/-- `quarticBaseV4` has $4$ distinct real roots. -/
theorem natCard_rootSet_real_quarticBaseV4 : Nat.card (quarticBaseV4.rootSet ℝ) = 4 :=
  splits_and_roots_quarticBaseV4.2.2

private lemma splits_and_roots_quarticBaseC4 :
    (quarticBaseC4.map (algebraMap ℚ ℝ)).Splits ∧
      (quarticBaseC4.map (algebraMap ℚ ℝ)).roots.card = 4 ∧
      Nat.card (quarticBaseC4.rootSet ℝ) = 4 := by
  refine splits_and_card_roots_of_four_sign_changes monic_quarticBaseC4
    natDegree_quarticBaseC4 (x₀ := -7) (x₁ := -1) (x₂ := 0) (x₃ := 1) (x₄ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ <;>
  · simp only [quarticBaseC4_def, eval_map_algebraMap, map_add, map_sub, map_pow, map_mul,
      aeval_X, map_one, map_ofNat]; norm_num

/-- `quarticBaseC4` splits completely over $\mathbb{R}$. -/
theorem splits_real_quarticBaseC4 : (quarticBaseC4.map (algebraMap ℚ ℝ)).Splits :=
  splits_and_roots_quarticBaseC4.1

/-- `quarticBaseC4` has $4$ real roots counted with multiplicity. -/
theorem card_roots_real_quarticBaseC4 :
    (quarticBaseC4.map (algebraMap ℚ ℝ)).roots.card = 4 := splits_and_roots_quarticBaseC4.2.1

/-- `quarticBaseC4` has $4$ distinct real roots. -/
theorem natCard_rootSet_real_quarticBaseC4 : Nat.card (quarticBaseC4.rootSet ℝ) = 4 :=
  splits_and_roots_quarticBaseC4.2.2

/-! #### Galois Groups of the Four Base Quartics -/

private lemma hasGaloisLabel_four_two_of_seventeen {f : ℚ[X]} {g : ℤ[X]}
    (hf_mon : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 4)
    (hf_discr : f.discr = 13068)
    (hres : ∃ a : ℚ, (TauCeti.quarticD4Spec.specialize ℚ f).IsRoot a)
    (hg_mon : g.Monic) (hg_deg : g.natDegree = 4) (hg_map : g.map (Int.castRingHom ℚ) = f)
    (hfac : g.factorDegrees 17 = {1, 1, 2}) :
    TauCeti.HasGaloisLabel f (⟨2, by simp⟩ : TauCeti.TransitiveGroupIndex 4) := by
  have hor := (TauCeti.hasGaloisLabel_four_zero_or_two_iff (by simp) hf_mon).mpr
    ⟨hf_irr, hf_deg, by rw [hf_discr]; norm_num, hres⟩
  have hg_discr : g.discr = 13068 := by
    have h := hg_mon.discr_map (Int.castRingHom ℚ)
    rw [hg_map, hf_discr, eq_intCast] at h; exact_mod_cast h.symm
  refine hor.resolve_left (hg_map ▸ ?_)
  exact not_hasGaloisLabel_four_zero_of_factorDegrees_seventeen hg_mon hg_deg
    (by rw [hg_discr]; decide) (by rw [hg_discr]; decide) hfac

/-- `quarticBaseD4Minus` carries the transitive-group label `4T3` ($D_4$). -/
theorem hasGaloisLabel_quarticBaseD4Minus :
    TauCeti.HasGaloisLabel quarticBaseD4Minus (⟨2, by simp⟩ : TauCeti.TransitiveGroupIndex 4) :=
  hasGaloisLabel_four_two_of_seventeen (g := (X ^ 4 - X ^ 3 - 6 * X ^ 2 - X + 1 : ℤ[X]))
    monic_quarticBaseD4Minus irreducible_quarticBaseD4Minus natDegree_quarticBaseD4Minus
    discr_quarticBaseD4Minus
    ⟨2, by rw [quarticD4Spec_specialize_quarticBaseD4Minus, IsRoot.def]; simp; norm_num⟩
    (by monicity!) (by compute_degree!) (by simp [quarticBaseD4Minus_def])
    (factorDegrees_quartic_seventeen 2 9 10
      (fun x ↦ by
        rw [IsRoot.def]; simp only [eval_add, eval_pow, eval_mul, eval_X, eval_C]
        fin_cases x <;> decide)
      (by simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton,
            Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
            Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat, map_ofNat, map_one]
          have h17 : (17 : (ZMod 17)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 17)[X] 17
          linear_combination (5 * X ^ 2 - 10 * X - 1) * h17))

/-- The Galois group of `quarticBaseD4Minus` over $\mathbb{Q}$ is isomorphic to $D_4$. -/
theorem nonempty_gal_mulEquiv_quarticBaseD4Minus :
    Nonempty (quarticBaseD4Minus.Gal ≃* DihedralGroup 4) :=
  (hasGaloisLabel_nonempty_mulEquiv_referenceSubgroup hasGaloisLabel_quarticBaseD4Minus).map
    fun e ↦ e.trans referenceSubgroupFourTwoMulEquivDihedral

/-- The Galois group of `quarticBaseD4Minus` over $\mathbb{Q}$ has order $8$. -/
theorem natCard_gal_quarticBaseD4Minus : Nat.card quarticBaseD4Minus.Gal = 8 := by
  rw [hasGaloisLabel_quarticBaseD4Minus.natCard_gal, TauCeti.natCard_referenceSubgroup_four_two]

/-- `quarticBaseD4Plus` carries the transitive-group label `4T3` ($D_4$). -/
theorem hasGaloisLabel_quarticBaseD4Plus :
    TauCeti.HasGaloisLabel quarticBaseD4Plus (⟨2, by simp⟩ : TauCeti.TransitiveGroupIndex 4) :=
  hasGaloisLabel_four_two_of_seventeen (g := (X ^ 4 + X ^ 3 - 6 * X ^ 2 + X + 1 : ℤ[X]))
    monic_quarticBaseD4Plus irreducible_quarticBaseD4Plus natDegree_quarticBaseD4Plus
    discr_quarticBaseD4Plus
    ⟨2, by rw [quarticD4Spec_specialize_quarticBaseD4Plus, IsRoot.def]; simp; norm_num⟩
    (by monicity!) (by compute_degree!) (by simp [quarticBaseD4Plus_def])
    (factorDegrees_quartic_seventeen 8 15 7
      (fun x ↦ by
        rw [IsRoot.def]; simp only [eval_add, eval_pow, eval_mul, eval_X, eval_C]
        fin_cases x <;> decide)
      (by simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton,
            Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
            Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat, map_ofNat, map_one]
          have h17 : (17 : (ZMod 17)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 17)[X] 17
          linear_combination (X ^ 3 + 2 * X ^ 2 - 48 * X - 7) * h17))

/-- The Galois group of `quarticBaseD4Plus` over $\mathbb{Q}$ is isomorphic to $D_4$. -/
theorem nonempty_gal_mulEquiv_quarticBaseD4Plus :
    Nonempty (quarticBaseD4Plus.Gal ≃* DihedralGroup 4) :=
  (hasGaloisLabel_nonempty_mulEquiv_referenceSubgroup hasGaloisLabel_quarticBaseD4Plus).map
    fun e ↦ e.trans referenceSubgroupFourTwoMulEquivDihedral

/-- The Galois group of `quarticBaseD4Plus` over $\mathbb{Q}$ has order $8$. -/
theorem natCard_gal_quarticBaseD4Plus : Nat.card quarticBaseD4Plus.Gal = 8 := by
  rw [hasGaloisLabel_quarticBaseD4Plus.natCard_gal, TauCeti.natCard_referenceSubgroup_four_two]

/-- `quarticBaseV4` carries the transitive-group label `4T2` ($V_4$). -/
theorem hasGaloisLabel_quarticBaseV4 :
    TauCeti.HasGaloisLabel quarticBaseV4 (⟨1, by simp⟩ : TauCeti.TransitiveGroupIndex 4) :=
  (TauCeti.hasGaloisLabel_four_one_iff (by simp) monic_quarticBaseV4).mpr
    ⟨irreducible_quarticBaseV4, natDegree_quarticBaseV4,
      by rw [discr_quarticBaseV4]; exact ⟨120, by norm_num⟩,
      ⟨2, by rw [quarticD4Spec_specialize_quarticBaseV4, IsRoot.def]; simp; norm_num⟩⟩

/-- The Galois group of `quarticBaseV4` over $\mathbb{Q}$ is isomorphic to the Klein four-group
$\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z})$. -/
theorem nonempty_gal_mulEquiv_quarticBaseV4 :
    Nonempty (quarticBaseV4.Gal ≃* Multiplicative (ZMod 2 × ZMod 2)) :=
  (hasGaloisLabel_nonempty_mulEquiv_referenceSubgroup hasGaloisLabel_quarticBaseV4).elim
    fun e₁ ↦ IsKleinFour.nonempty_mulEquiv.map fun e₂ ↦ e₁.trans e₂

/-- The Galois group of `quarticBaseV4` over $\mathbb{Q}$ has order $4$. -/
theorem natCard_gal_quarticBaseV4 : Nat.card quarticBaseV4.Gal = 4 := by
  rw [hasGaloisLabel_quarticBaseV4.natCard_gal, TauCeti.natCard_referenceSubgroup_four_one]

/-- The Galois group of `quarticBaseV4` over $\mathbb{Q}$ is not cyclic. -/
theorem not_isCyclic_gal_quarticBaseV4 : ¬ IsCyclic quarticBaseV4.Gal :=
  (hasGaloisLabel_nonempty_mulEquiv_referenceSubgroup hasGaloisLabel_quarticBaseV4).elim
    fun e hcyc ↦ TauCeti.not_isCyclic_referenceSubgroup_four_one ((MulEquiv.isCyclic e).mp hcyc)

/-- `quarticBaseC4` carries the transitive-group label `4T1` ($C_4$). -/
theorem hasGaloisLabel_quarticBaseC4 :
    TauCeti.HasGaloisLabel quarticBaseC4 (⟨0, by simp⟩ : TauCeti.TransitiveGroupIndex 4) := by
  have hδ : (320 * Real.sqrt 5) ^ 2 = algebraMap ℚ ℝ quarticBaseC4.discr := by
    rw [discr_quarticBaseC4, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine (TauCeti.hasGaloisLabel_four_zero_iff (F := ℚ) (E := ℝ) (by simp) hδ).mpr
    ⟨irreducible_quarticBaseC4, natDegree_quarticBaseC4, fun hirr_K ↦ ?_⟩
  let K := TauCeti.discrField quarticBaseC4 ℝ
  have hδ_mem : 320 * Real.sqrt 5 ∈ K := by
    dsimp only [K]; rw [TauCeti.discrField_eq_adjoin_simple hδ]
    exact IntermediateField.mem_adjoin_simple_self ℚ _
  let s5 : K := (1 / 320 : K) * ⟨320 * Real.sqrt 5, hδ_mem⟩
  have hs5_sq : s5 ^ 2 = 5 := Subtype.ext <| by
    change ((1 / 320 : ℝ) * (320 * Real.sqrt 5)) ^ 2 = (5 : ℝ)
    rw [show (1 / 320 : ℝ) * (320 * Real.sqrt 5) = Real.sqrt 5 by ring, Real.sq_sqrt (by norm_num)]
  let q₁ : K[X] := X ^ 2 + C (2 + 2 * s5) * X + 1
  let q₂ : K[X] := X ^ 2 + C (2 - 2 * s5) * X + 1
  have hfac : quarticBaseC4.map (algebraMap ℚ K) = q₁ * q₂ := by
    rw [quarticBaseC4_def]
    simp only [q₁, q₂, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat,
      C_add, C_sub, C_mul, map_ofNat]
    have hs5C : (C s5 : K[X]) ^ 2 = 5 := by rw [← C_pow, hs5_sq, map_ofNat]
    linear_combination 4 * X ^ 2 * hs5C
  have hq1_deg : q₁.natDegree = 2 := by dsimp [q₁]; compute_degree!
  have hq2_deg : q₂.natDegree = 2 := by dsimp [q₂]; compute_degree!
  rcases hirr_K.isUnit_or_isUnit hfac with hu1 | hu2 <;>
    exact absurd (natDegree_eq_zero_of_isUnit ‹_›) (by omega)

/-- The Galois group of `quarticBaseC4` over $\mathbb{Q}$ is isomorphic to the cyclic group
$\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$. -/
theorem nonempty_gal_mulEquiv_quarticBaseC4 :
    Nonempty (quarticBaseC4.Gal ≃* Multiplicative (ZMod 4)) :=
  (hasGaloisLabel_nonempty_mulEquiv_referenceSubgroup hasGaloisLabel_quarticBaseC4).map
    fun e ↦ e.trans (TauCeti.referenceSubgroupIndexZeroMulEquivZMod (by simp))

/-- The Galois group of `quarticBaseC4` over $\mathbb{Q}$ is cyclic. -/
theorem isCyclic_gal_quarticBaseC4 : IsCyclic quarticBaseC4.Gal :=
  nonempty_gal_mulEquiv_quarticBaseC4.elim fun e ↦ (MulEquiv.isCyclic e.symm).mp inferInstance

/-- The Galois group of `quarticBaseC4` over $\mathbb{Q}$ has order $4$. -/
theorem natCard_gal_quarticBaseC4 : Nat.card quarticBaseC4.Gal = 4 := by
  rw [hasGaloisLabel_quarticBaseC4.natCard_gal, TauCeti.natCard_referenceSubgroup_four_zero]

/-- Combined irreducibility, total reality, and Galois-group theorem for the four palindromic
quartic base equations: $\rho^4 \mp \rho^3 - 6\rho^2 \mp \rho + 1$,
$x^4 + 2x^3 - 7x^2 + 2x + 1$, and $x^4 + 4x^3 - 14x^2 + 4x + 1$ are irreducible over $\mathbb{Q}$,
have four distinct real roots, and have Galois groups $D_4$, $V_4$, and $C_4$ respectively. -/
theorem quartic_bases_irreducible_real_galois :
    (Irreducible quarticBaseD4Minus ∧ Nat.card (quarticBaseD4Minus.rootSet ℝ) = 4 ∧
      Nonempty (quarticBaseD4Minus.Gal ≃* DihedralGroup 4)) ∧
    (Irreducible quarticBaseD4Plus ∧ Nat.card (quarticBaseD4Plus.rootSet ℝ) = 4 ∧
      Nonempty (quarticBaseD4Plus.Gal ≃* DihedralGroup 4)) ∧
    (Irreducible quarticBaseV4 ∧ Nat.card (quarticBaseV4.rootSet ℝ) = 4 ∧
      Nonempty (quarticBaseV4.Gal ≃* Multiplicative (ZMod 2 × ZMod 2))) ∧
    (Irreducible quarticBaseC4 ∧ Nat.card (quarticBaseC4.rootSet ℝ) = 4 ∧
      Nonempty (quarticBaseC4.Gal ≃* Multiplicative (ZMod 4))) :=
  ⟨⟨irreducible_quarticBaseD4Minus, natCard_rootSet_real_quarticBaseD4Minus,
      nonempty_gal_mulEquiv_quarticBaseD4Minus⟩,
   ⟨irreducible_quarticBaseD4Plus, natCard_rootSet_real_quarticBaseD4Plus,
      nonempty_gal_mulEquiv_quarticBaseD4Plus⟩,
   ⟨irreducible_quarticBaseV4, natCard_rootSet_real_quarticBaseV4,
      nonempty_gal_mulEquiv_quarticBaseV4⟩,
   ⟨irreducible_quarticBaseC4, natCard_rootSet_real_quarticBaseC4,
      nonempty_gal_mulEquiv_quarticBaseC4⟩⟩

/-! ### Gordon--McIntosh Comparison Quartic and Campbell Ladder Reductions -/

/-- The minimal polynomial $x^4 + 2x^3 - x - 1 \in \mathbb{Q}[X]$ of the Gordon--McIntosh quartic
dilogarithm ladder base $\delta = \frac{1}{2}(\sqrt{3 + 2\sqrt{5}} - 1)$. -/
noncomputable def gordonMcIntoshBase : ℚ[X] := X ^ 4 + 2 * X ^ 3 - X - 1

/-- Definitional unfolding of `gordonMcIntoshBase`. -/
theorem gordonMcIntoshBase_def : gordonMcIntoshBase = X ^ 4 + 2 * X ^ 3 - X - 1 := by rfl

/-- The Gordon--McIntosh quartic ladder base $\delta = \frac{1}{2}(\sqrt{3 + 2\sqrt{5}} - 1)$. -/
noncomputable def gordonMcIntoshDelta : ℝ := (Real.sqrt (3 + 2 * Real.sqrt 5) - 1) / 2

/-- Definitional unfolding of `gordonMcIntoshDelta`. -/
theorem gordonMcIntoshDelta_def :
    gordonMcIntoshDelta = (Real.sqrt (3 + 2 * Real.sqrt 5) - 1) / 2 := by rfl

/-- `gordonMcIntoshBase` is monic. -/
theorem monic_gordonMcIntoshBase : gordonMcIntoshBase.Monic := by
  rw [gordonMcIntoshBase_def]; monicity!

/-- `gordonMcIntoshBase` has degree $4$. -/
theorem natDegree_gordonMcIntoshBase : gordonMcIntoshBase.natDegree = 4 := by
  rw [gordonMcIntoshBase_def]; compute_degree!

/-- `gordonMcIntoshBase` is irreducible over $\mathbb{Q}$. -/
theorem irreducible_gordonMcIntoshBase : Irreducible gordonMcIntoshBase :=
  (show X ^ 4 + C ((2 : ℤ) : ℚ) * X ^ 3 + C ((0 : ℤ) : ℚ) * X ^ 2 + C ((-1 : ℤ) : ℚ) * X +
      C ((-1 : ℤ) : ℚ) = gordonMcIntoshBase by
    rw [gordonMcIntoshBase_def]; norm_num [C_neg, C_1, C_0, C_ofNat]; ring) ▸
    irreducible_quartic_of_zmod 2 2 0 (-1) (-1) (by decide) (by decide)

/-- The Gordon--McIntosh base $\delta$ lies strictly between $0$ and $1$. -/
theorem gordonMcIntoshDelta_mem_Ioo : gordonMcIntoshDelta ∈ Set.Ioo 0 1 := by
  rw [gordonMcIntoshDelta_def, Set.mem_Ioo]
  have hs5_gt : (2 : ℝ) < Real.sqrt 5 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hs5_lt : Real.sqrt 5 < 5 / 2 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have h1_lt : 1 < Real.sqrt (3 + 2 * Real.sqrt 5) := lt_sqrt_of_sq_lt (by norm_num) (by linarith)
  have h_lt3 : Real.sqrt (3 + 2 * Real.sqrt 5) < 3 :=
    sqrt_lt_of_lt_sq (by linarith) (by norm_num) (by linarith)
  constructor <;> linarith

/-- `gordonMcIntoshDelta` is a root of `gordonMcIntoshBase`. -/
theorem aeval_gordonMcIntoshDelta : aeval gordonMcIntoshDelta gordonMcIntoshBase = 0 := by
  rw [gordonMcIntoshBase_def]
  simp only [map_sub, map_add, map_pow, map_mul, aeval_X, map_one, map_ofNat]
  have hsq : (2 * gordonMcIntoshDelta + 1) ^ 2 = 3 + 2 * Real.sqrt 5 := by
    rw [gordonMcIntoshDelta_def, show 2 * ((Real.sqrt (3 + 2 * Real.sqrt 5) - 1) / 2) + 1 =
      Real.sqrt (3 + 2 * Real.sqrt 5) by ring, Real.sq_sqrt (by positivity)]
  have hq2 : (2 * gordonMcIntoshDelta ^ 2 + 2 * gordonMcIntoshDelta - 1) ^ 2 = 5 := by
    rw [show 2 * gordonMcIntoshDelta ^ 2 + 2 * gordonMcIntoshDelta - 1 = Real.sqrt 5 by linarith]
    exact Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * hq2

/-- The minimal polynomial of `gordonMcIntoshDelta` over $\mathbb{Q}$ is `gordonMcIntoshBase`. -/
theorem minpoly_gordonMcIntoshDelta : minpoly ℚ gordonMcIntoshDelta = gordonMcIntoshBase :=
  minpoly_eq_of_monic_irreducible_aeval monic_gordonMcIntoshBase irreducible_gordonMcIntoshBase
    aeval_gordonMcIntoshDelta

/-- The $D_4$ resolvent cubic of `gordonMcIntoshBase` is $X^3 + 2X + 3$. -/
theorem quarticD4Spec_specialize_gordonMcIntoshBase :
    TauCeti.quarticD4Spec.specialize ℚ gordonMcIntoshBase = X ^ 3 + 2 * X + 3 := by
  rw [gordonMcIntoshBase_def, TauCeti.quarticD4Spec_specialize]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one, coeff_ofNat_mul]
  norm_num [map_ofNat]

/-- The discriminant of `gordonMcIntoshBase` ($x^4 + 2x^3 - x - 1$) is $-275 = -5^2 \cdot 11$. -/
theorem discr_gordonMcIntoshBase : gordonMcIntoshBase.discr = -275 := by
  rw [TauCeti.discr_quarticD4Spec_specialize monic_gordonMcIntoshBase natDegree_gordonMcIntoshBase,
    quarticD4Spec_specialize_gordonMcIntoshBase, discr_of_degree_eq_three (by compute_degree!)]
  simp only [coeff_add, coeff_X_pow, coeff_ofNat_mul, coeff_X, coeff_ofNat_zero,
    coeff_ofNat_succ]; norm_num

/-- The discriminant of $x^4 + 2x^3 - x - 1$ equals $-275$ and is therefore distinct from
$-1728$. -/
theorem discr_gordonMcIntoshBase_ne_neg_1728 : gordonMcIntoshBase.discr ≠ -1728 := by
  rw [discr_gordonMcIntoshBase]; norm_num

/-- `gordonMcIntoshBase` has exactly $2$ real roots:
$\frac{1}{2}(\pm\sqrt{3 + 2\sqrt{5}} - 1)$. -/
theorem natCard_rootSet_real_gordonMcIntoshBase :
    Nat.card (gordonMcIntoshBase.rootSet ℝ) = 2 := by
  classical
  let δ₂ : ℝ := (-Real.sqrt (3 + 2 * Real.sqrt 5) - 1) / 2
  have hs5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrad_pos : 0 < 3 + 2 * Real.sqrt 5 := by positivity
  have hrad_sq : (Real.sqrt (3 + 2 * Real.sqrt 5)) ^ 2 = 3 + 2 * Real.sqrt 5 :=
    Real.sq_sqrt hrad_pos.le
  have hs5_gt : 3 < 2 * Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hroot_iff : ∀ x : ℝ, x ∈ gordonMcIntoshBase.rootSet ℝ ↔
      x = gordonMcIntoshDelta ∨ x = δ₂ := fun x ↦ by
    rw [mem_rootSet_of_ne monic_gordonMcIntoshBase.ne_zero, gordonMcIntoshBase_def]
    simp only [map_sub, map_add, map_pow, map_mul, aeval_X, map_one, map_ofNat]
    have hq1 : (x - gordonMcIntoshDelta) * (x - δ₂) =
        (x + 1 / 2) ^ 2 - (3 + 2 * Real.sqrt 5) / 4 := by
      dsimp only [gordonMcIntoshDelta, δ₂]; linear_combination -(1 / 4 : ℝ) * hrad_sq
    have hfac : x ^ 4 + 2 * x ^ 3 - x - 1 = (x - gordonMcIntoshDelta) * (x - δ₂) *
        ((x + 1 / 2) ^ 2 + (2 * Real.sqrt 5 - 3) / 4) := by
      rw [hq1]; linear_combination (1 / 4 : ℝ) * hs5
    have hpos_quad : 0 < (x + 1 / 2) ^ 2 + (2 * Real.sqrt 5 - 3) / 4 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (by linarith)
    rw [hfac, mul_eq_zero, or_iff_left hpos_quad.ne', mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hset : gordonMcIntoshBase.rootSet ℝ = ({gordonMcIntoshDelta, δ₂} : Finset ℝ) := by
    ext x; simp [hroot_iff]
  have hne : gordonMcIntoshDelta ≠ δ₂ := by
    dsimp only [gordonMcIntoshDelta, δ₂]; linarith [Real.sqrt_pos.mpr hrad_pos]
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hne]

private lemma mul_X_sub_one_sum_range {R : Type*} [CommRing R] (m : ℕ) :
    (X - 1 : R[X]) * ∑ k ∈ Finset.range m, X ^ k = X ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma sum_Icc_eq_sum_range_sub {R : Type*} [CommRing R] (n m : ℕ) (h : n ≤ m + 1) :
    (∑ k ∈ Finset.Icc n m, (X : R[X]) ^ k) =
      (∑ k ∈ Finset.range (m + 1), X ^ k) - ∑ k ∈ Finset.range n, X ^ k := by
  have hcon := Finset.sum_Ico_consecutive (fun k ↦ (X : R[X]) ^ k) (Nat.zero_le n) h
  rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico, Finset.Ico_add_one_right_eq_Icc] at hcon
  exact eq_sub_of_add_eq' hcon

/-- Telescoping identity reducing Campbell's first ladder base family to the trinomial
$X^{2n+1} - 2X^n + 1$. -/
theorem campbell_base_odd {R : Type*} [CommRing R] (n : ℕ) :
    (X - 1 : R[X]) * (∑ k ∈ Finset.Icc n (2 * n), X ^ k - ∑ k ∈ Finset.range n, X ^ k) =
      X ^ (2 * n + 1) - 2 * X ^ n + 1 := by
  rw [sum_Icc_eq_sum_range_sub n (2 * n) (by omega), mul_sub, mul_sub,
    mul_X_sub_one_sum_range, mul_X_sub_one_sum_range]; ring

/-- Telescoping identity reducing Campbell's second ladder base family to the trinomial
$X^{2n+2} - 2X^n + 1$. -/
theorem campbell_base_even {R : Type*} [CommRing R] (n : ℕ) :
    (X - 1 : R[X]) * (∑ k ∈ Finset.Icc n (2 * n + 1), X ^ k - ∑ k ∈ Finset.range n, X ^ k) =
      X ^ (2 * n + 2) - 2 * X ^ n + 1 := by
  rw [sum_Icc_eq_sum_range_sub n (2 * n + 1) (by omega), mul_sub, mul_sub,
    mul_X_sub_one_sum_range, mul_X_sub_one_sum_range]; ring

/-! ### Section 8.3: $\mathbb{Q}(\sqrt{33})$ Quartic Ladder Parameters and Radii -/

/-- The larger positive parameter root $u_1 = \sqrt{(15 + \sqrt{33}) / 6}$ of
$3u^4 - 15u^2 + 16 = 0$. -/
noncomputable def ladderParamU1 : ℝ := Real.sqrt ((15 + Real.sqrt 33) / 6)

/-- Definitional unfolding of `ladderParamU1`. -/
theorem ladderParamU1_def : ladderParamU1 = Real.sqrt ((15 + Real.sqrt 33) / 6) := by rfl

/-- The smaller positive parameter root $u_2 = \sqrt{(15 - \sqrt{33}) / 6}$ of
$3u^4 - 15u^2 + 16 = 0$. -/
noncomputable def ladderParamU2 : ℝ := Real.sqrt ((15 - Real.sqrt 33) / 6)

/-- Definitional unfolding of `ladderParamU2`. -/
theorem ladderParamU2_def : ladderParamU2 = Real.sqrt ((15 - Real.sqrt 33) / 6) := by rfl

/-- The first $\mathbb{Q}(\sqrt{33})$ quartic ladder radius
$\rho_1 = \frac{1}{4}\bigl(-1 + \sqrt{33} - \sqrt{2(9 - \sqrt{33})}\bigr)$. -/
noncomputable def ladderRadiusRho1 : ℝ :=
  (-1 + Real.sqrt 33 - Real.sqrt (2 * (9 - Real.sqrt 33))) / 4

/-- Definitional unfolding of `ladderRadiusRho1`. -/
theorem ladderRadiusRho1_def :
    ladderRadiusRho1 = (-1 + Real.sqrt 33 - Real.sqrt (2 * (9 - Real.sqrt 33))) / 4 := by rfl

/-- The second $\mathbb{Q}(\sqrt{33})$ quartic ladder radius
$\rho_2 = \frac{1}{4}\bigl(1 + \sqrt{33} - \sqrt{2(9 + \sqrt{33})}\bigr)$. -/
noncomputable def ladderRadiusRho2 : ℝ :=
  (1 + Real.sqrt 33 - Real.sqrt (2 * (9 + Real.sqrt 33))) / 4

/-- Definitional unfolding of `ladderRadiusRho2`. -/
theorem ladderRadiusRho2_def :
    ladderRadiusRho2 = (1 + Real.sqrt 33 - Real.sqrt (2 * (9 + Real.sqrt 33))) / 4 := by rfl

private lemma sqrt_thirty_three_bounds : 5 < Real.sqrt 33 ∧ Real.sqrt 33 < 6 :=
  ⟨lt_sqrt_of_sq_lt (by norm_num) (by norm_num),
   sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)⟩

/-- `ladderParamU1` satisfies the biquadratic parameter equation $3u^4 - 15u^2 + 16 = 0$. -/
theorem ladderParamU1_quartic : 3 * ladderParamU1 ^ 4 - 15 * ladderParamU1 ^ 2 + 16 = 0 := by
  have hu : ladderParamU1 ^ 2 = (15 + Real.sqrt 33) / 6 :=
    Real.sq_sqrt (by linarith [sqrt_thirty_three_bounds.1])
  rw [show ladderParamU1 ^ 4 = (ladderParamU1 ^ 2) ^ 2 by ring, hu]
  linear_combination (1 / 12 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)

/-- `ladderParamU2` satisfies the biquadratic parameter equation $3u^4 - 15u^2 + 16 = 0$. -/
theorem ladderParamU2_quartic : 3 * ladderParamU2 ^ 4 - 15 * ladderParamU2 ^ 2 + 16 = 0 := by
  have hu : ladderParamU2 ^ 2 = (15 - Real.sqrt 33) / 6 :=
    Real.sq_sqrt (by linarith [sqrt_thirty_three_bounds.2])
  rw [show ladderParamU2 ^ 4 = (ladderParamU2 ^ 2) ^ 2 by ring, hu]
  linear_combination (1 / 12 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)

/-- `ladderParamU2` exceeds the real-discriminant threshold $2 / \sqrt{3}$. -/
theorem two_div_sqrt_three_lt_ladderParamU2 : 2 / Real.sqrt 3 < ladderParamU2 := by
  have hu2_sq : ladderParamU2 ^ 2 = (15 - Real.sqrt 33) / 6 :=
    Real.sq_sqrt (by linarith [sqrt_thirty_three_bounds.2])
  refine lt_of_pow_lt_pow_left₀ 2 (by rw [ladderParamU2_def]; positivity) ?_
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hu2_sq]
  linarith [sqrt_thirty_three_bounds.2]

/-- `ladderParamU1` exceeds the real-discriminant threshold $2 / \sqrt{3}$. -/
theorem two_div_sqrt_three_lt_ladderParamU1 : 2 / Real.sqrt 3 < ladderParamU1 :=
  two_div_sqrt_three_lt_ladderParamU2.trans <| by
    rw [ladderParamU2_def, ladderParamU1_def]
    exact Real.sqrt_lt_sqrt (by linarith [sqrt_thirty_three_bounds.2])
      (by linarith [sqrt_thirty_three_bounds.1])

/-- Nonsingularity inequality $|u_1(1 - u_1^2)| > 2 / (3\sqrt{3})$ for `ladderParamU1`. -/
theorem nonsingular_bound_ladderParamU1 :
    2 / (3 * Real.sqrt 3) < |ladderParamU1 * (1 - ladderParamU1 ^ 2)| := by
  have hs33 : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hu1_sq : ladderParamU1 ^ 2 = (15 + Real.sqrt 33) / 6 :=
    Real.sq_sqrt (by linarith [sqrt_thirty_three_bounds.1])
  refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
  rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_pow, hu1_sq,
    show (15 + Real.sqrt 33) / 6 * (1 - (15 + Real.sqrt 33) / 6) ^ 2 =
      (96 + 16 * Real.sqrt 33) / 9 by linear_combination ((Real.sqrt 33 + 33) / 216) * hs33]
  linarith [sqrt_thirty_three_bounds.1]

/-- Nonsingularity inequality $|u_2(1 - u_2^2)| > 2 / (3\sqrt{3})$ for `ladderParamU2`. -/
theorem nonsingular_bound_ladderParamU2 :
    2 / (3 * Real.sqrt 3) < |ladderParamU2 * (1 - ladderParamU2 ^ 2)| := by
  have hs33 : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hu2_sq : ladderParamU2 ^ 2 = (15 - Real.sqrt 33) / 6 :=
    Real.sq_sqrt (by linarith [sqrt_thirty_three_bounds.2])
  have hs33_upper : Real.sqrt 33 < 23 / 4 :=
    sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
  rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_pow, hu2_sq,
    show (15 - Real.sqrt 33) / 6 * (1 - (15 - Real.sqrt 33) / 6) ^ 2 =
      (96 - 16 * Real.sqrt 33) / 9 by linear_combination ((-Real.sqrt 33 + 33) / 216) * hs33]
  linarith

/-- Polynomial elimination identity between $\rho^2 (u + 1) = u - 1$ and the product of the two
$D_4$ quartic base polynomials:
$(u + 1)^4 (\rho^4 - \rho^3 - 6\rho^2 - \rho + 1)(\rho^4 + \rho^3 - 6\rho^2 + \rho + 1)
= 4(3u^4 - 15u^2 + 16)$. -/
theorem ladder_quartic_elimination {R : Type*} [CommRing R] {u ρ : R}
    (h : ρ ^ 2 * (u + 1) = u - 1) :
    (u + 1) ^ 4 * ((ρ ^ 4 - ρ ^ 3 - 6 * ρ ^ 2 - ρ + 1) *
        (ρ ^ 4 + ρ ^ 3 - 6 * ρ ^ 2 + ρ + 1)) = 4 * (3 * u ^ 4 - 15 * u ^ 2 + 16) := by
  calc (u + 1) ^ 4 * ((ρ ^ 4 - ρ ^ 3 - 6 * ρ ^ 2 - ρ + 1) * (ρ ^ 4 + ρ ^ 3 - 6 * ρ ^ 2 + ρ + 1))
      = (ρ ^ 2 * (u + 1)) ^ 4 - 13 * (ρ ^ 2 * (u + 1)) ^ 3 * (u + 1) +
          36 * (ρ ^ 2 * (u + 1)) ^ 2 * (u + 1) ^ 2 -
          13 * (ρ ^ 2 * (u + 1)) * (u + 1) ^ 3 + (u + 1) ^ 4 := by ring
    _ = (u - 1) ^ 4 - 13 * (u - 1) ^ 3 * (u + 1) + 36 * (u - 1) ^ 2 * (u + 1) ^ 2 -
          13 * (u - 1) * (u + 1) ^ 3 + (u + 1) ^ 4 := by rw [h]
    _ = 4 * (3 * u ^ 4 - 15 * u ^ 2 + 16) := by ring

private lemma rho1_quadratic :
    ladderRadiusRho1 ^ 2 - ((-1 + Real.sqrt 33) / 2) * ladderRadiusRho1 + 1 = 0 := by
  have hs : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hw : (Real.sqrt (2 * (9 - Real.sqrt 33))) ^ 2 = 2 * (9 - Real.sqrt 33) :=
    Real.sq_sqrt (by linarith [sqrt_thirty_three_bounds.2])
  rw [ladderRadiusRho1_def]; linear_combination -(1 / 16 : ℝ) * hs + (1 / 16 : ℝ) * hw

private lemma rho2_quadratic :
    ladderRadiusRho2 ^ 2 - ((1 + Real.sqrt 33) / 2) * ladderRadiusRho2 + 1 = 0 := by
  have hs : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hw : (Real.sqrt (2 * (9 + Real.sqrt 33))) ^ 2 = 2 * (9 + Real.sqrt 33) :=
    Real.sq_sqrt (by linarith [sqrt_thirty_three_bounds.1])
  rw [ladderRadiusRho2_def]; linear_combination -(1 / 16 : ℝ) * hs + (1 / 16 : ℝ) * hw

private lemma sq_radius_eq_div_of_quadratic {ρ u : ℝ} (t w : ℝ) (hw : 0 ≤ w) (hu : 0 < u)
    (ht : 0 ≤ t) (hwu_sq : (w * u) ^ 2 = t ^ 2) (hquad : ρ ^ 2 - (t / 2) * ρ + 1 = 0)
    (hdef : 4 * ρ = t - w) : ρ ^ 2 = (u - 1) / (u + 1) := by
  have hwu : w * u = t := by nlinarith [sq_nonneg (w * u - t), mul_nonneg hw hu.le]
  have h1p : 1 + ρ ^ 2 = (t / 2) * ρ := by linarith
  have h1m : 1 - ρ ^ 2 = (w / 2) * ρ := by
    have h2 : ρ * (t / 2 - 2 * ρ) = (w / 2) * ρ := by linear_combination -(ρ / 2) * hdef
    linarith
  rw [eq_div_iff (by linarith : u + 1 ≠ 0)]
  calc ρ ^ 2 * (u + 1) = u - (u * (1 - ρ ^ 2) - (1 + ρ ^ 2)) - 1 := by ring
    _ = u - (u * ((w / 2) * ρ) - (t / 2) * ρ) - 1 := by rw [h1m, h1p]
    _ = u - 1 := by linear_combination -(ρ / 2) * hwu

/-- The first $\mathbb{Q}(\sqrt{33})$ ladder radius `ladderRadiusRho1` lies in $(0, 1)$. -/
theorem ladderRadiusRho1_mem_Ioo : ladderRadiusRho1 ∈ Set.Ioo 0 1 := by
  rw [ladderRadiusRho1_def, Set.mem_Ioo]; have hb := sqrt_thirty_three_bounds
  have hs : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hw_lt : Real.sqrt (2 * (9 - Real.sqrt 33)) < -1 + Real.sqrt 33 :=
    sqrt_lt_of_lt_sq (by linarith) (by linarith) (by nlinarith)
  have hw_gt : Real.sqrt 33 - 5 < Real.sqrt (2 * (9 - Real.sqrt 33)) :=
    lt_sqrt_of_sq_lt (by linarith) (by nlinarith)
  constructor <;> linarith

/-- The square of `ladderRadiusRho1` satisfies $\rho_1^2 = (u_1 - 1) / (u_1 + 1)$. -/
theorem sq_ladderRadiusRho1 :
    ladderRadiusRho1 ^ 2 = (ladderParamU1 - 1) / (ladderParamU1 + 1) := by
  have hb := sqrt_thirty_three_bounds
  refine sq_radius_eq_div_of_quadratic (-1 + Real.sqrt 33) (Real.sqrt (2 * (9 - Real.sqrt 33)))
    (Real.sqrt_nonneg _)
    ((by positivity : 0 < 2 / Real.sqrt 3).trans two_div_sqrt_three_lt_ladderParamU1)
    (by linarith) ?_ rho1_quadratic (by rw [ladderRadiusRho1_def]; ring)
  rw [mul_pow, ladderParamU1_def, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  linear_combination -(4 / 3 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)

/-- `ladderRadiusRho1` is a root of `quarticBaseD4Plus`. -/
theorem aeval_ladderRadiusRho1 : aeval ladderRadiusRho1 quarticBaseD4Plus = 0 := by
  rw [quarticBaseD4Plus_def]
  simp only [map_add, map_sub, map_pow, map_mul, aeval_X, map_one, map_ofNat]
  linear_combination
    (ladderRadiusRho1 ^ 2 + ((1 + Real.sqrt 33) / 2) * ladderRadiusRho1 + 1) * rho1_quadratic +
      (ladderRadiusRho1 ^ 2 / 4) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)

/-- The minimal polynomial of `ladderRadiusRho1` over $\mathbb{Q}$ is `quarticBaseD4Plus`. -/
theorem minpoly_ladderRadiusRho1 : minpoly ℚ ladderRadiusRho1 = quarticBaseD4Plus :=
  minpoly_eq_of_monic_irreducible_aeval monic_quarticBaseD4Plus irreducible_quarticBaseD4Plus
    aeval_ladderRadiusRho1

/-- The reciprocal `ladderRadiusRho1⁻¹` exceeds $1$. -/
theorem one_lt_inv_ladderRadiusRho1 : 1 < ladderRadiusRho1⁻¹ :=
  (one_lt_inv₀ ladderRadiusRho1_mem_Ioo.1).mpr ladderRadiusRho1_mem_Ioo.2

/-- The reciprocal `ladderRadiusRho1⁻¹` is the other positive root of `quarticBaseD4Plus`. -/
theorem aeval_inv_ladderRadiusRho1 : aeval ladderRadiusRho1⁻¹ quarticBaseD4Plus = 0 := by
  have h0 := aeval_ladderRadiusRho1
  rw [quarticBaseD4Plus_def] at h0 ⊢
  simp only [map_add, map_sub, map_pow, map_mul, aeval_X, map_one, map_ofNat] at h0 ⊢
  field_simp [ladderRadiusRho1_mem_Ioo.1.ne']; linear_combination h0

/-- The second $\mathbb{Q}(\sqrt{33})$ ladder radius `ladderRadiusRho2` lies in $(0, 1)$. -/
theorem ladderRadiusRho2_mem_Ioo : ladderRadiusRho2 ∈ Set.Ioo 0 1 := by
  rw [ladderRadiusRho2_def, Set.mem_Ioo]; have hb := sqrt_thirty_three_bounds
  have hs : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hw_lt : Real.sqrt (2 * (9 + Real.sqrt 33)) < 1 + Real.sqrt 33 :=
    sqrt_lt_of_lt_sq (by linarith) (by linarith) (by nlinarith)
  have hw_gt : 5 < Real.sqrt (2 * (9 + Real.sqrt 33)) :=
    lt_sqrt_of_sq_lt (by norm_num) (by linarith)
  constructor <;> linarith

/-- The square of `ladderRadiusRho2` satisfies $\rho_2^2 = (u_2 - 1) / (u_2 + 1)$. -/
theorem sq_ladderRadiusRho2 :
    ladderRadiusRho2 ^ 2 = (ladderParamU2 - 1) / (ladderParamU2 + 1) := by
  have hb := sqrt_thirty_three_bounds
  refine sq_radius_eq_div_of_quadratic (1 + Real.sqrt 33) (Real.sqrt (2 * (9 + Real.sqrt 33)))
    (Real.sqrt_nonneg _)
    ((by positivity : 0 < 2 / Real.sqrt 3).trans two_div_sqrt_three_lt_ladderParamU2)
    (by linarith) ?_ rho2_quadratic (by rw [ladderRadiusRho2_def]; ring)
  rw [mul_pow, ladderParamU2_def, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  linear_combination -(4 / 3 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)

/-- `ladderRadiusRho2` is a root of `quarticBaseD4Minus`. -/
theorem aeval_ladderRadiusRho2 : aeval ladderRadiusRho2 quarticBaseD4Minus = 0 := by
  rw [quarticBaseD4Minus_def]
  simp only [map_add, map_sub, map_pow, map_mul, aeval_X, map_one, map_ofNat]
  linear_combination
    (ladderRadiusRho2 ^ 2 + ((-1 + Real.sqrt 33) / 2) * ladderRadiusRho2 + 1) * rho2_quadratic +
      (ladderRadiusRho2 ^ 2 / 4) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)

/-- The minimal polynomial of `ladderRadiusRho2` over $\mathbb{Q}$ is `quarticBaseD4Minus`. -/
theorem minpoly_ladderRadiusRho2 : minpoly ℚ ladderRadiusRho2 = quarticBaseD4Minus :=
  minpoly_eq_of_monic_irreducible_aeval monic_quarticBaseD4Minus irreducible_quarticBaseD4Minus
    aeval_ladderRadiusRho2

/-- The reciprocal `ladderRadiusRho2⁻¹` exceeds $1$. -/
theorem one_lt_inv_ladderRadiusRho2 : 1 < ladderRadiusRho2⁻¹ :=
  (one_lt_inv₀ ladderRadiusRho2_mem_Ioo.1).mpr ladderRadiusRho2_mem_Ioo.2

/-- The reciprocal `ladderRadiusRho2⁻¹` is the other positive root of `quarticBaseD4Minus`. -/
theorem aeval_inv_ladderRadiusRho2 : aeval ladderRadiusRho2⁻¹ quarticBaseD4Minus = 0 := by
  have h0 := aeval_ladderRadiusRho2
  rw [quarticBaseD4Minus_def] at h0 ⊢
  simp only [map_add, map_sub, map_pow, map_mul, aeval_X, map_one, map_ofNat] at h0 ⊢
  field_simp [ladderRadiusRho2_mem_Ioo.1.ne']; linear_combination h0

/-! ### Section 8.4: Trigonometric Roots and Galois Subfields of the $V_4$ and $C_4$ Quartics -/

/-- The positive root $u = 2 \tan(\pi / 8) \cos(\pi / 5)$ of `quarticBaseV4` in $(-1, 1)$. -/
noncomputable def quarticV4RootU : ℝ := 2 * Real.tan (Real.pi / 8) * Real.cos (Real.pi / 5)

/-- Definitional unfolding of `quarticV4RootU`. -/
theorem quarticV4RootU_def :
    quarticV4RootU = 2 * Real.tan (Real.pi / 8) * Real.cos (Real.pi / 5) := by rfl

/-- The negative root $v = -2 \tan(\pi / 8) \cos(2\pi / 5)$ of `quarticBaseV4` in $(-1, 1)$. -/
noncomputable def quarticV4RootV : ℝ := -2 * Real.tan (Real.pi / 8) * Real.cos (2 * Real.pi / 5)

/-- Definitional unfolding of `quarticV4RootV`. -/
theorem quarticV4RootV_def :
    quarticV4RootV = -2 * Real.tan (Real.pi / 8) * Real.cos (2 * Real.pi / 5) := by rfl

/-- The positive root $u = \tan(3\pi / 20)$ of `quarticBaseC4` in $(-1, 1)$. -/
noncomputable def quarticC4RootU : ℝ := Real.tan (3 * Real.pi / 20)

/-- Definitional unfolding of `quarticC4RootU`. -/
theorem quarticC4RootU_def : quarticC4RootU = Real.tan (3 * Real.pi / 20) := by rfl

/-- The negative root $v = -\tan(\pi / 20)$ of `quarticBaseC4` in $(-1, 1)$. -/
noncomputable def quarticC4RootV : ℝ := -Real.tan (Real.pi / 20)

/-- Definitional unfolding of `quarticC4RootV`. -/
theorem quarticC4RootV_def : quarticC4RootV = -Real.tan (Real.pi / 20) := by rfl

private lemma tan_pi_div_eight : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt : 1 < Real.sqrt 2 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hs2_lt : Real.sqrt 2 < 2 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_eight, Real.cos_pi_div_eight,
    div_eq_iff (by positivity : Real.sqrt (2 + Real.sqrt 2) / 2 ≠ 0)]
  have hsq : (Real.sqrt (2 - Real.sqrt 2) / 2) ^ 2 =
      ((Real.sqrt 2 - 1) * (Real.sqrt (2 + Real.sqrt 2) / 2)) ^ 2 := by
    rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]
    linear_combination -(Real.sqrt 2 / 4) * hs2
  have hlhs : 0 ≤ Real.sqrt (2 - Real.sqrt 2) / 2 := by positivity
  have hrhs : 0 ≤ (Real.sqrt 2 - 1) * (Real.sqrt (2 + Real.sqrt 2) / 2) :=
    mul_nonneg (by linarith) (by positivity)
  nlinarith [sq_nonneg (Real.sqrt (2 - Real.sqrt 2) / 2 -
    (Real.sqrt 2 - 1) * (Real.sqrt (2 + Real.sqrt 2) / 2))]

private lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  linear_combination (1 / 8 : ℝ) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5))

private lemma quarticV4RootU_radical :
    quarticV4RootU = (Real.sqrt 2 - 1) * (1 + Real.sqrt 5) / 2 := by
  rw [quarticV4RootU_def, tan_pi_div_eight, Real.cos_pi_div_five]; ring

private lemma quarticV4RootV_radical :
    quarticV4RootV = -(Real.sqrt 2 - 1) * (Real.sqrt 5 - 1) / 2 := by
  rw [quarticV4RootV_def, tan_pi_div_eight, cos_two_pi_div_five]; ring

private lemma palindromic_quartic_eq_zero_of_add_inv {x c d : ℝ} (hx : x ≠ 0)
    (h : (x + x⁻¹ + c) ^ 2 = d) :
    x ^ 4 + 2 * c * x ^ 3 + (c ^ 2 + 2 - d) * x ^ 2 + 2 * c * x + 1 = 0 := by
  have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  linear_combination x ^ 2 * h - (2 * x ^ 2 + 2 * c * x + 1 + x * x⁻¹) * hmul

/-- `quarticV4RootU` lies in $(0, 1)$, hence in $(-1, 1)$. -/
theorem quarticV4RootU_mem_Ioo_zero_one : quarticV4RootU ∈ Set.Ioo 0 1 := by
  rw [quarticV4RootU_radical, Set.mem_Ioo]
  have hs2_gt : 1 < Real.sqrt 2 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hs2_lt : Real.sqrt 2 < 3 / 2 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hs5_lt : Real.sqrt 5 < 5 / 2 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> nlinarith

/-- `quarticV4RootU` lies in $(-1, 1)$. -/
theorem quarticV4RootU_mem_Ioo : quarticV4RootU ∈ Set.Ioo (-1) 1 :=
  ⟨by linarith [quarticV4RootU_mem_Ioo_zero_one.1], quarticV4RootU_mem_Ioo_zero_one.2⟩

/-- `quarticV4RootV` lies in $(-1, 0)$, hence in $(-1, 1)$. -/
theorem quarticV4RootV_mem_Ioo : quarticV4RootV ∈ Set.Ioo (-1) 0 := by
  rw [quarticV4RootV_radical, Set.mem_Ioo]
  have hs2_gt : 1 < Real.sqrt 2 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hs2_lt : Real.sqrt 2 < 3 / 2 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  have hs5_gt : 2 < Real.sqrt 5 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hs5_lt : Real.sqrt 5 < 5 / 2 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)
  constructor <;> nlinarith

private lemma quarticV4RootU_add_inv :
    quarticV4RootU + quarticV4RootU⁻¹ = Real.sqrt 10 - 1 := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs10 : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hinv : quarticV4RootU * ((Real.sqrt 2 + 1) * (Real.sqrt 5 - 1) / 2) = 1 := by
    rw [quarticV4RootU_radical]
    linear_combination ((Real.sqrt 5 ^ 2 - 1) / 4) * hs2 + (1 / 4 : ℝ) * hs5
  rw [inv_eq_of_mul_eq_one_right hinv, quarticV4RootU_radical]; linear_combination hs10

/-- `quarticV4RootU` is a root of `quarticBaseV4`. -/
theorem aeval_quarticV4RootU : aeval quarticV4RootU quarticBaseV4 = 0 := by
  rw [quarticBaseV4_def]
  simp only [map_add, map_sub, map_pow, map_mul, aeval_X, map_one, map_ofNat]
  linarith [palindromic_quartic_eq_zero_of_add_inv (c := 1) (d := 10)
    quarticV4RootU_mem_Ioo_zero_one.1.ne' (by
      rw [show quarticV4RootU + quarticV4RootU⁻¹ + 1 = Real.sqrt 10 by
        linarith [quarticV4RootU_add_inv], Real.sq_sqrt (by norm_num)])]

/-- The minimal polynomial of `quarticV4RootU` over $\mathbb{Q}$ is `quarticBaseV4`. -/
theorem minpoly_quarticV4RootU : minpoly ℚ quarticV4RootU = quarticBaseV4 :=
  minpoly_eq_of_monic_irreducible_aeval monic_quarticBaseV4 irreducible_quarticBaseV4
    aeval_quarticV4RootU

/-- `quarticV4RootV` is a root of `quarticBaseV4`. -/
theorem aeval_quarticV4RootV : aeval quarticV4RootV quarticBaseV4 = 0 := by
  rw [quarticBaseV4_def]
  simp only [map_add, map_sub, map_pow, map_mul, aeval_X, map_one, map_ofNat]
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs10 : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hinv : quarticV4RootV * (-(Real.sqrt 2 + 1) * (Real.sqrt 5 + 1) / 2) = 1 := by
    rw [quarticV4RootV_radical]
    linear_combination ((Real.sqrt 5 ^ 2 - 1) / 4) * hs2 + (1 / 4 : ℝ) * hs5
  have hv_sum : quarticV4RootV + quarticV4RootV⁻¹ + 1 = -Real.sqrt 10 := by
    rw [inv_eq_of_mul_eq_one_right hinv, quarticV4RootV_radical]; linear_combination -hs10
  linarith [palindromic_quartic_eq_zero_of_add_inv (c := 1) (d := 10) quarticV4RootV_mem_Ioo.2.ne
    (by rw [hv_sum, neg_sq, Real.sq_sqrt (by norm_num)])]

/-- The minimal polynomial of `quarticV4RootV` over $\mathbb{Q}$ is `quarticBaseV4`. -/
theorem minpoly_quarticV4RootV : minpoly ℚ quarticV4RootV = quarticBaseV4 :=
  minpoly_eq_of_monic_irreducible_aeval monic_quarticBaseV4 irreducible_quarticBaseV4
    aeval_quarticV4RootV

private lemma tan_add_inv_tan {θ : ℝ} (hsin : Real.sin θ ≠ 0) (hcos : Real.cos θ ≠ 0) :
    Real.tan θ + (Real.tan θ)⁻¹ = 2 / Real.sin (2 * θ) := by
  rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]
  field_simp [hsin, hcos]; rw [Real.sin_sq_add_cos_sq]

/-- `quarticC4RootU` lies in $(0, 1)$, hence in $(-1, 1)$. -/
theorem quarticC4RootU_mem_Ioo : quarticC4RootU ∈ Set.Ioo 0 1 := by
  rw [quarticC4RootU_def, Set.mem_Ioo]; have hpi := Real.pi_pos
  have hmem0 : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hmemu : 3 * Real.pi / 20 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have hmem4 : Real.pi / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  exact ⟨by simpa using Real.strictMonoOn_tan hmem0 hmemu (by linarith),
    by simpa [Real.tan_pi_div_four] using Real.strictMonoOn_tan hmemu hmem4 (by linarith)⟩

/-- `quarticC4RootU` lies in $(-1, 1)$. -/
theorem quarticC4RootU_mem_Ioo_neg_one_one : quarticC4RootU ∈ Set.Ioo (-1) 1 :=
  ⟨by linarith [quarticC4RootU_mem_Ioo.1], quarticC4RootU_mem_Ioo.2⟩

/-- `quarticC4RootV` lies in $(-1, 0)$, hence in $(-1, 1)$. -/
theorem quarticC4RootV_mem_Ioo : quarticC4RootV ∈ Set.Ioo (-1) 0 := by
  rw [quarticC4RootV_def, Set.mem_Ioo]; have hpi := Real.pi_pos
  have hmem0 : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hmemv : Real.pi / 20 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hmem4 : Real.pi / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have ht_pos : 0 < Real.tan (Real.pi / 20) := by
    simpa using Real.strictMonoOn_tan hmem0 hmemv (by linarith)
  have ht_lt1 : Real.tan (Real.pi / 20) < 1 := by
    simpa [Real.tan_pi_div_four] using Real.strictMonoOn_tan hmemv hmem4 (by linarith)
  constructor <;> linarith

private lemma quarticC4RootU_add_inv :
    quarticC4RootU + quarticC4RootU⁻¹ = 2 * Real.sqrt 5 - 2 := by
  have hpi := Real.pi_pos
  have hsin : Real.sin (3 * Real.pi / 20) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hcos : Real.cos (3 * Real.pi / 20) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hs5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2θ : Real.sin (2 * (3 * Real.pi / 20)) = (1 + Real.sqrt 5) / 4 := by
    rw [show 2 * (3 * Real.pi / 20) = Real.pi / 2 - Real.pi / 5 by ring,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_five]
  rw [quarticC4RootU_def, tan_add_inv_tan hsin hcos, h2θ,
    div_eq_iff (by positivity : (1 + Real.sqrt 5) / 4 ≠ 0)]
  linear_combination -(1 / 2 : ℝ) * hs5

/-- `quarticC4RootU` is a root of `quarticBaseC4`. -/
theorem aeval_quarticC4RootU : aeval quarticC4RootU quarticBaseC4 = 0 := by
  rw [quarticBaseC4_def]
  simp only [map_add, map_sub, map_pow, map_mul, aeval_X, map_one, map_ofNat]
  linarith [palindromic_quartic_eq_zero_of_add_inv (c := 2) (d := 20) quarticC4RootU_mem_Ioo.1.ne'
    (by rw [show quarticC4RootU + quarticC4RootU⁻¹ + 2 = 2 * Real.sqrt 5 by
          linarith [quarticC4RootU_add_inv], mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)]

/-- The minimal polynomial of `quarticC4RootU` over $\mathbb{Q}$ is `quarticBaseC4`. -/
theorem minpoly_quarticC4RootU : minpoly ℚ quarticC4RootU = quarticBaseC4 :=
  minpoly_eq_of_monic_irreducible_aeval monic_quarticBaseC4 irreducible_quarticBaseC4
    aeval_quarticC4RootU

/-- `quarticC4RootV` is a root of `quarticBaseC4`. -/
theorem aeval_quarticC4RootV : aeval quarticC4RootV quarticBaseC4 = 0 := by
  rw [quarticBaseC4_def]
  simp only [map_add, map_sub, map_pow, map_mul, aeval_X, map_one, map_ofNat]
  have hpi := Real.pi_pos
  have hsin : Real.sin (Real.pi / 20) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hcos : Real.cos (Real.pi / 20) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hs5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt : 1 < Real.sqrt 5 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have h2θ : Real.sin (2 * (Real.pi / 20)) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 2 * (Real.pi / 20) = Real.pi / 2 - 2 * Real.pi / 5 by ring,
      Real.sin_pi_div_two_sub, cos_two_pi_div_five]
  have htan_sum : Real.tan (Real.pi / 20) + (Real.tan (Real.pi / 20))⁻¹ = 2 * Real.sqrt 5 + 2 := by
    rw [tan_add_inv_tan hsin hcos, h2θ, div_eq_iff (by linarith : (Real.sqrt 5 - 1) / 4 ≠ 0)]
    linear_combination -(1 / 2 : ℝ) * hs5
  have hv_sum : quarticC4RootV + quarticC4RootV⁻¹ + 2 = -2 * Real.sqrt 5 := by
    rw [quarticC4RootV_def, inv_neg]; linarith
  linarith [palindromic_quartic_eq_zero_of_add_inv (c := 2) (d := 20) quarticC4RootV_mem_Ioo.2.ne
    (by rw [hv_sum, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)]

/-- The minimal polynomial of `quarticC4RootV` over $\mathbb{Q}$ is `quarticBaseC4`. -/
theorem minpoly_quarticC4RootV : minpoly ℚ quarticC4RootV = quarticBaseC4 :=
  minpoly_eq_of_monic_irreducible_aeval monic_quarticBaseC4 irreducible_quarticBaseC4
    aeval_quarticC4RootV

/-! #### Normal Quartic Extensions $\mathbb{Q}(u) / \mathbb{Q}$ and Quadratic Subfields -/

private lemma isSplittingField_adjoin_of_natCard_gal_eq_four {f : ℚ[X]} {u : ℝ}
    (hmon : f.Monic) (hirr : Irreducible f) (hdeg : f.natDegree = 4)
    (hsplits : (f.map (algebraMap ℚ ℝ)).Splits) (hu_eval : aeval u f = 0)
    (hgal : Nat.card f.Gal = 4) :
    IsSplittingField ℚ ℚ⟮u⟯ f ∧ IsGalois ℚ ℚ⟮u⟯ ∧
      Module.finrank ℚ ℚ⟮u⟯ = 4 ∧ Nonempty ((ℚ⟮u⟯ ≃ₐ[ℚ] ℚ⟮u⟯) ≃* f.Gal) := by
  have hsep : f.Separable := hirr.separable
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (f.rootSet ℝ)
  let _ : IsSplittingField ℚ K f := IntermediateField.adjoin_rootSet_isSplittingField hsplits
  let _ : IsGalois ℚ K := IsGalois.of_separable_splitting_field hsep
  let _ : IsGalois ℚ f.SplittingField := IsGalois.of_separable_splitting_field hsep
  let eK : K ≃ₐ[ℚ] f.SplittingField := IsSplittingField.algEquiv K f
  have hK_finrank : Module.finrank ℚ K = 4 := by
    rw [eK.toLinearEquiv.finrank_eq, ← IsGalois.card_aut_eq_finrank ℚ f.SplittingField]; exact hgal
  let _ : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by omega)
  have hu_int : IsIntegral ℚ u := ⟨f, hmon, hu_eval⟩
  have hle : ℚ⟮u⟯ ≤ K := IntermediateField.adjoin_simple_le_iff.mpr
    (IntermediateField.subset_adjoin ℚ (f.rootSet ℝ) ((mem_rootSet_of_ne hmon.ne_zero).mpr hu_eval))
  have hu_finrank : Module.finrank ℚ ℚ⟮u⟯ = 4 := by
    rw [IntermediateField.adjoin.finrank hu_int,
      minpoly_eq_of_monic_irreducible_aeval hmon hirr hu_eval, hdeg]
  have heq : ℚ⟮u⟯ = K :=
    IntermediateField.eq_of_le_of_finrank_eq hle (hu_finrank.trans hK_finrank.symm)
  rw [heq]; exact ⟨inferInstance, inferInstance, hK_finrank, ⟨eK.autCongr⟩⟩

private lemma finrank_adjoin_sqrt_of_not_isSquare {n : ℕ} (hn_pos : 0 < (n : ℝ))
    (hnsq : ¬ IsSquare (n : ℚ)) : Module.finrank ℚ ℚ⟮Real.sqrt n⟯ = 2 := by
  have haeval : aeval (Real.sqrt n) (X ^ 2 - C (n : ℚ)) = 0 := by simp [Real.sq_sqrt hn_pos.le]
  have hmon : (X ^ 2 - C (n : ℚ)).Monic := monic_X_pow_sub_C (n : ℚ) two_ne_zero
  have hint : IsIntegral ℚ (Real.sqrt n) := ⟨X ^ 2 - C (n : ℚ), hmon, haeval⟩
  have hrank : Module.finrank ℚ ℚ⟮Real.sqrt n⟯ = (minpoly ℚ (Real.sqrt n)).natDegree :=
    IntermediateField.adjoin.finrank hint
  have hle : (minpoly ℚ (Real.sqrt n)).natDegree ≤ 2 := by
    have hdvd := natDegree_le_of_dvd (minpoly.dvd ℚ (Real.sqrt n) haeval) hmon.ne_zero
    rwa [natDegree_X_pow_sub_C] at hdvd
  have hpos : 0 < (minpoly ℚ (Real.sqrt n)).natDegree := minpoly.natDegree_pos hint
  have hne1 : (minpoly ℚ (Real.sqrt n)).natDegree ≠ 1 := fun h1 ↦ by
    have hbot : ℚ⟮Real.sqrt n⟯ = ⊥ := IntermediateField.finrank_eq_one_iff.mp (hrank.trans h1)
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp
      (hbot ▸ IntermediateField.mem_adjoin_simple_self ℚ (Real.sqrt n))
    change (q : ℝ) = Real.sqrt n at hq
    exact hnsq ⟨q, by exact_mod_cast (show ((q * q : ℚ) : ℝ) = ((n : ℚ) : ℝ) from by
      push_cast; rw [hq, ← sq, Real.sq_sqrt hn_pos.le]).symm⟩
  omega

/-- The quartic field $\mathbb{Q}(u)$ generated by `quarticV4RootU` is Galois over $\mathbb{Q}$. -/
theorem isGalois_adjoin_quarticV4RootU : IsGalois ℚ ℚ⟮quarticV4RootU⟯ :=
  (isSplittingField_adjoin_of_natCard_gal_eq_four monic_quarticBaseV4 irreducible_quarticBaseV4
    natDegree_quarticBaseV4 splits_real_quarticBaseV4 aeval_quarticV4RootU
    natCard_gal_quarticBaseV4).2.1

/-- The Galois group $\mathrm{Gal}(\mathbb{Q}(u)/\mathbb{Q})$ for `quarticV4RootU` is isomorphic to
the Klein four-group
$\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z})$. -/
theorem nonempty_aut_adjoin_quarticV4RootU_mulEquiv :
    Nonempty ((ℚ⟮quarticV4RootU⟯ ≃ₐ[ℚ] ℚ⟮quarticV4RootU⟯) ≃* Multiplicative (ZMod 2 × ZMod 2)) :=
  (isSplittingField_adjoin_of_natCard_gal_eq_four monic_quarticBaseV4
    irreducible_quarticBaseV4 natDegree_quarticBaseV4 splits_real_quarticBaseV4
    aeval_quarticV4RootU natCard_gal_quarticBaseV4).2.2.2.elim fun e₁ ↦
      nonempty_gal_mulEquiv_quarticBaseV4.map fun e₂ ↦ e₁.trans e₂

/-- $\sqrt{10}$ lies in $\mathbb{Q}(u)$ for $u =$ `quarticV4RootU`. -/
theorem sqrt_ten_mem_adjoin_quarticV4RootU : Real.sqrt 10 ∈ ℚ⟮quarticV4RootU⟯ := by
  have hu : quarticV4RootU ∈ ℚ⟮quarticV4RootU⟯ :=
    IntermediateField.mem_adjoin_simple_self ℚ quarticV4RootU
  rw [show Real.sqrt 10 = quarticV4RootU + quarticV4RootU⁻¹ + 1 by
    linarith [quarticV4RootU_add_inv]]
  exact add_mem (add_mem hu (inv_mem hu)) (one_mem _)

/-- $\mathbb{Q}(\sqrt{10})$ is an intermediate subfield of $\mathbb{Q}(u)$ for
$u =$ `quarticV4RootU`. -/
theorem adjoin_sqrt_ten_le_adjoin_quarticV4RootU : ℚ⟮Real.sqrt 10⟯ ≤ ℚ⟮quarticV4RootU⟯ :=
  IntermediateField.adjoin_simple_le_iff.mpr sqrt_ten_mem_adjoin_quarticV4RootU

/-- $\mathbb{Q}(\sqrt{10})$ has degree $2$ over $\mathbb{Q}$. -/
theorem finrank_adjoin_sqrt_ten : Module.finrank ℚ ℚ⟮Real.sqrt 10⟯ = 2 :=
  finrank_adjoin_sqrt_of_not_isSquare (n := 10) (by norm_num) (by norm_num)

/-- The quartic field $\mathbb{Q}(u)$ generated by `quarticC4RootU` is Galois over $\mathbb{Q}$. -/
theorem isGalois_adjoin_quarticC4RootU : IsGalois ℚ ℚ⟮quarticC4RootU⟯ :=
  (isSplittingField_adjoin_of_natCard_gal_eq_four monic_quarticBaseC4 irreducible_quarticBaseC4
    natDegree_quarticBaseC4 splits_real_quarticBaseC4 aeval_quarticC4RootU
    natCard_gal_quarticBaseC4).2.1

/-- The Galois group $\mathrm{Gal}(\mathbb{Q}(u)/\mathbb{Q})$ for `quarticC4RootU` is isomorphic to
the cyclic group $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$. -/
theorem nonempty_aut_adjoin_quarticC4RootU_mulEquiv :
    Nonempty ((ℚ⟮quarticC4RootU⟯ ≃ₐ[ℚ] ℚ⟮quarticC4RootU⟯) ≃* Multiplicative (ZMod 4)) :=
  (isSplittingField_adjoin_of_natCard_gal_eq_four monic_quarticBaseC4
    irreducible_quarticBaseC4 natDegree_quarticBaseC4 splits_real_quarticBaseC4
    aeval_quarticC4RootU natCard_gal_quarticBaseC4).2.2.2.elim fun e₁ ↦
      nonempty_gal_mulEquiv_quarticBaseC4.map fun e₂ ↦ e₁.trans e₂

/-- The Galois group $\mathrm{Gal}(\mathbb{Q}(u)/\mathbb{Q})$ for `quarticC4RootU` is cyclic. -/
theorem isCyclic_aut_adjoin_quarticC4RootU :
    IsCyclic (ℚ⟮quarticC4RootU⟯ ≃ₐ[ℚ] ℚ⟮quarticC4RootU⟯) :=
  nonempty_aut_adjoin_quarticC4RootU_mulEquiv.elim fun e ↦ (MulEquiv.isCyclic e.symm).mp
    inferInstance

/-- $\sqrt{5}$ lies in $\mathbb{Q}(u)$ for $u =$ `quarticC4RootU`. -/
theorem sqrt_five_mem_adjoin_quarticC4RootU : Real.sqrt 5 ∈ ℚ⟮quarticC4RootU⟯ := by
  have hu : quarticC4RootU ∈ ℚ⟮quarticC4RootU⟯ :=
    IntermediateField.mem_adjoin_simple_self ℚ quarticC4RootU
  rw [show Real.sqrt 5 = (quarticC4RootU + quarticC4RootU⁻¹ + 2) / 2 by
    linarith [quarticC4RootU_add_inv]]
  exact div_mem (add_mem (add_mem hu (inv_mem hu)) (ofNat_mem _ 2)) (ofNat_mem _ 2)

/-- $\mathbb{Q}(\sqrt{5})$ is an intermediate subfield of $\mathbb{Q}(u)$ for
$u =$ `quarticC4RootU`. -/
theorem adjoin_sqrt_five_le_adjoin_quarticC4RootU : ℚ⟮Real.sqrt 5⟯ ≤ ℚ⟮quarticC4RootU⟯ :=
  IntermediateField.adjoin_simple_le_iff.mpr sqrt_five_mem_adjoin_quarticC4RootU

/-- $\mathbb{Q}(\sqrt{5})$ has degree $2$ over $\mathbb{Q}$. -/
theorem finrank_adjoin_sqrt_five : Module.finrank ℚ ℚ⟮Real.sqrt 5⟯ = 2 :=
  finrank_adjoin_sqrt_of_not_isSquare (n := 5) (by norm_num) (by norm_num)

private def zmodFourIndexTwoSubgroup : Subgroup (Multiplicative (ZMod 4)) where
  carrier := {x | x = 1 ∨ x = Multiplicative.ofAdd (2 : ZMod 4)}
  mul_mem' := by decide
  one_mem' := Or.inl rfl
  inv_mem' := by decide

private lemma eq_zmodFourIndexTwoSubgroup_of_natCard_eq_two
    (M : Subgroup (Multiplicative (ZMod 4))) (hcard : Nat.card M = 2) :
    M = zmodFourIndexTwoSubgroup := by
  have hsq : ∀ m : Multiplicative (ZMod 4),
      m ^ 2 = 1 → m = 1 ∨ m = Multiplicative.ofAdd (2 : ZMod 4) := by decide
  have hle : M ≤ zmodFourIndexTwoSubgroup := fun m hm ↦
    hsq m (congrArg Subtype.val (show (⟨m, hm⟩ : M) ^ 2 = 1 by
      rw [← hcard]; exact pow_card_eq_one'))
  have hcard_z : Nat.card zmodFourIndexTwoSubgroup = 2 := by
    let _ : DecidablePred (· ∈ zmodFourIndexTwoSubgroup) := fun x ↦
      inferInstanceAs (Decidable (x = 1 ∨ x = Multiplicative.ofAdd (2 : ZMod 4)))
    rw [Nat.card_eq_fintype_card]; decide
  exact Subgroup.eq_of_le_of_card_ge hle (by omega)

/-- $\mathbb{Q}(\sqrt{5})$ is the unique quadratic subfield of $\mathbb{Q}(u)$ for
$u =$ `quarticC4RootU`: an intermediate field $K \subseteq \mathbb{Q}(u)$ has degree $2$ over
$\mathbb{Q}$ if and only if $K = \mathbb{Q}(\sqrt{5})$. -/
theorem finrank_eq_two_iff_eq_adjoin_sqrt_five {K : IntermediateField ℚ ℝ}
    (hKL : K ≤ ℚ⟮quarticC4RootU⟯) :
    Module.finrank ℚ K = 2 ↔ K = ℚ⟮Real.sqrt 5⟯ := by
  refine ⟨fun hK2 ↦ ?_, fun hEq ↦ hEq ▸ finrank_adjoin_sqrt_five⟩
  have hdata := isSplittingField_adjoin_of_natCard_gal_eq_four monic_quarticBaseC4
    irreducible_quarticBaseC4 natDegree_quarticBaseC4 splits_real_quarticBaseC4
    aeval_quarticC4RootU natCard_gal_quarticBaseC4
  let _ : IsGalois ℚ ℚ⟮quarticC4RootU⟯ := hdata.2.1
  have hL4 : Module.finrank ℚ ℚ⟮quarticC4RootU⟯ = 4 := hdata.2.2.1
  let _ : FiniteDimensional ℚ ℚ⟮quarticC4RootU⟯ := Module.finite_of_finrank_pos (by omega)
  obtain ⟨eG⟩ := nonempty_aut_adjoin_quarticC4RootU_mulEquiv
  have hS_le : ℚ⟮Real.sqrt 5⟯ ≤ ℚ⟮quarticC4RootU⟯ := adjoin_sqrt_five_le_adjoin_quarticC4RootU
  have hG_card : Nat.card (ℚ⟮quarticC4RootU⟯ ≃ₐ[ℚ] ℚ⟮quarticC4RootU⟯) = 4 := by
    rw [IsGalois.card_aut_eq_finrank ℚ ℚ⟮quarticC4RootU⟯, hL4]
  have hcard_fix : ∀ {M : IntermediateField ℚ ℝ} (hM : M ≤ ℚ⟮quarticC4RootU⟯),
      Module.finrank ℚ M = 2 →
      (IntermediateField.restrict hM).fixingSubgroup.map eG.toMonoidHom =
        zmodFourIndexTwoSubgroup := fun {M} hM hM2 ↦ by
    have hM'2 : Module.finrank ℚ (IntermediateField.restrict hM) = 2 :=
      (IntermediateField.restrictAlgEquiv hM).toLinearEquiv.symm.finrank_eq.trans hM2
    have h1 : 2 = (IntermediateField.restrict hM).fixingSubgroup.index :=
      hM'2.symm.trans (IntermediateField.finrank_eq_fixingSubgroup_index
        ℚ⟮quarticC4RootU⟯ (IntermediateField.restrict hM))
    have h2 : 2 * Nat.card (IntermediateField.restrict hM).fixingSubgroup = 4 := by
      rw [h1]; exact (IntermediateField.restrict hM).fixingSubgroup.index_mul_card.trans hG_card
    exact eq_zmodFourIndexTwoSubgroup_of_natCard_eq_two _
      ((Subgroup.card_map_of_injective eG.injective).trans (by omega))
  have hfix_eq : (IntermediateField.restrict hKL).fixingSubgroup =
      (IntermediateField.restrict hS_le).fixingSubgroup :=
    Subgroup.map_injective eG.injective
      ((hcard_fix hKL hK2).trans (hcard_fix hS_le finrank_adjoin_sqrt_five).symm)
  have hK'S' : IntermediateField.restrict hKL = IntermediateField.restrict hS_le := by
    rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.restrict hKL),
      ← IsGalois.fixedField_fixingSubgroup (IntermediateField.restrict hS_le), hfix_eq]
  rw [← IntermediateField.lift_restrict hKL, ← IntermediateField.lift_restrict hS_le, hK'S']

end Papers.arxiv_2608_23792
