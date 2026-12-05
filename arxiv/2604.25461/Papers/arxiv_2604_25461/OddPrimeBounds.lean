module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayaki Kudo, Yuto Nogata, "Cyclotomic
   Numbers of Order $q-1$ over $\mathbb{F}_{q^r}$", arXiv:2604.25461,
   https://arxiv.org/abs/2604.25461. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2604_25461.Defs
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.AdjoinRoot
import Papers.arxiv_2604_25461.PolynomialPrelims
import TauCeti.FieldTheory.Finite.MinpolyOrbit

/-!
# Odd-Prime Layer Decomposition and Upper Bounds for Cyclotomic Numbers

This module formalizes the odd-prime-degree decomposition and general upper bounds for cyclotomic
numbers $(a, b)_{q - 1}$ over a finite-field extension $L / K$ of odd prime degree $\ell$, using
the base-field layer $T_\ell(a, b)$, the irreducible-polynomial layer $I_\ell(a, b)$, and the
ambient monic-polynomial layer $P_\ell(a, b)$.

## Main declarations

* `baseLayer`, `irredLayer`, `monicLayer`: the finite sets $T_\ell(a, b) \subseteq K$,
  $I_\ell(a, b) \subseteq K[X]$, and $P_\ell(a, b) \subseteq K[X]$, together with `_def`,
  `@[simp, grind =]` membership APIs, algebraic-closure characterization
  `mem_irredLayer_iff_exists_algClosure`, and inclusion `irredLayer_subset_monicLayer`.
* `cyclotomicNumber_eq_card_baseLayer_add_mul_irredLayer`: the structural identity
  $(a, b)_{|K| - 1} = \#T_\ell(a, b) + \ell \cdot \#I_\ell(a, b)$ when $[L : K] = \ell$ is an
  odd prime and $\langle \omega \rangle = L^\times$.
* `card_baseLayer_of_ringChar_eq`, `card_baseLayer_le_of_ringChar_ne`: exact evaluation of
  $\#T_\ell(a, b)$ when $\mathrm{char}(K) = \ell$ and upper bound $\#T_\ell(a, b) \le \ell - 1$
  when $\mathrm{char}(K) \neq \ell$.
* `coeff_one_eq_of_mem_monicLayer`, `card_monicLayer`, `card_irredLayer_le`: the exact count
  $\#P_\ell(a, b) = |K|^{\ell - 2}$ and resulting upper bound $\#I_\ell(a, b) \le |K|^{\ell - 2}$.
* `cyclotomicNumber_le_of_odd_prime`: combined upper bound
  $(a, b)_{|K| - 1} \le \ell |K|^{\ell - 2} + 1$ if $\mathrm{char}(K) = \ell$ and
  $(a, b)_{|K| - 1} \le \ell |K|^{\ell - 2} + \ell - 1$ otherwise.

## Source correspondence

* `arXiv:2604.25461` (`main.tex`, Section 5):
  * Lines 859–862, 904–906: `baseLayer`, `irredLayer`, `mem_irredLayer_iff_exists_algClosure`,
    `monicLayer`, `irredLayer_subset_monicLayer`.
  * Proposition 5.1:
    `cyclotomicNumber_eq_card_baseLayer_add_mul_irredLayer`.
  * Proposition 5.2:
    `card_baseLayer_of_ringChar_eq`, `card_baseLayer_le_of_ringChar_ne`.
  * Proposition 5.3:
    `coeff_one_eq_of_mem_monicLayer`, `card_monicLayer`, `card_irredLayer_le`.
  * Corollary 5.4:
    `cyclotomicNumber_le_of_odd_prime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_25461

open IntermediateField Polynomial
open scoped Finset

/-! ### 1. Base, Irreducible, and Monic Layers -/

section LayerDefs

/-- The base-field layer
$T_\ell(a, b) := \{x \in K \mid x^\ell = \mathrm{N}_{L/K}(\omega)^a,\
(x + 1)^\ell = \mathrm{N}_{L/K}(\omega)^b\}$. -/
noncomputable def baseLayer (K : Type*) {L : Type*} [Field K] [Fintype K] [Field L]
    [Algebra K L] (ω : Lˣ) (ℓ a b : ℕ) : Finset K :=
  let _ := Classical.decEq K
  Finset.univ.filter fun x : K ↦
    x ^ ℓ = ((normGen K ω ^ a : Kˣ) : K) ∧ (x + 1) ^ ℓ = ((normGen K ω ^ b : Kˣ) : K)

/-- Definitional unfolding of `baseLayer`. -/
theorem baseLayer_def (K : Type*) {L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    (ω : Lˣ) (ℓ a b : ℕ) :
    baseLayer K ω ℓ a b =
      let _ := Classical.decEq K
      Finset.univ.filter fun x : K ↦
        x ^ ℓ = ((normGen K ω ^ a : Kˣ) : K) ∧ (x + 1) ^ ℓ = ((normGen K ω ^ b : Kˣ) : K) := by
  rfl

/-- Membership characterization for `baseLayer`. -/
@[simp, grind =]
theorem mem_baseLayer {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {ω : Lˣ} {ℓ a b : ℕ} {x : K} :
    x ∈ baseLayer K ω ℓ a b ↔
      x ^ ℓ = ((normGen K ω ^ a : Kˣ) : K) ∧ (x + 1) ^ ℓ = ((normGen K ω ^ b : Kˣ) : K) := by
  rw [baseLayer_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The irreducible-polynomial layer $I_\ell(a, b)$ of monic irreducible degree-$\ell$ polynomials
$f \in K[X]$ satisfying $f(0) = -\mathrm{N}_{L/K}(\omega)^a$ and
$f(-1) = -\mathrm{N}_{L/K}(\omega)^b$. -/
noncomputable def irredLayer (K : Type*) {L : Type*} [Field K] [Fintype K] [Field L]
    [Algebra K L] (ω : Lˣ) (ℓ a b : ℕ) : Finset K[X] :=
  let _ := Classical.decEq K
  (Polynomial.finite_monicIrreduciblesOfDegree K ℓ).toFinset.filter fun f ↦
    f.eval 0 = -((normGen K ω ^ a : Kˣ) : K) ∧ f.eval (-1) = -((normGen K ω ^ b : Kˣ) : K)

/-- Definitional unfolding of `irredLayer`. -/
theorem irredLayer_def (K : Type*) {L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    (ω : Lˣ) (ℓ a b : ℕ) :
    irredLayer K ω ℓ a b =
      let _ := Classical.decEq K
      (Polynomial.finite_monicIrreduciblesOfDegree K ℓ).toFinset.filter fun f ↦
        f.eval 0 = -((normGen K ω ^ a : Kˣ) : K) ∧
        f.eval (-1) = -((normGen K ω ^ b : Kˣ) : K) := by
  rfl

/-- Membership characterization for `irredLayer`. -/
@[simp, grind =]
theorem mem_irredLayer {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {ω : Lˣ} {ℓ a b : ℕ} {f : K[X]} :
    f ∈ irredLayer K ω ℓ a b ↔
      f.Monic ∧ Irreducible f ∧ f.natDegree = ℓ ∧
      f.eval 0 = -((normGen K ω ^ a : Kˣ) : K) ∧
      f.eval (-1) = -((normGen K ω ^ b : Kˣ) : K) := by
  rw [irredLayer_def]
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset,
    Polynomial.mem_monicIrreduciblesOfDegree_iff, and_assoc]

/-- Algebraic-closure characterization of `irredLayer`: membership in $I_\ell(a, b)$ holds iff
$f$ is the minimal polynomial over $K$ of an element $x \in \overline{K}$ with
$[K(x) : K] = \ell$, $f(0) = -\mathrm{N}_{L/K}(\omega)^a$, and
$f(-1) = -\mathrm{N}_{L/K}(\omega)^b$. -/
theorem mem_irredLayer_iff_exists_algClosure {K L : Type*} [Field K] [Fintype K] [Field L]
    [Algebra K L] {ω : Lˣ} {ℓ a b : ℕ} {f : K[X]} :
    f ∈ irredLayer K ω ℓ a b ↔
      ∃ x : AlgebraicClosure K,
        Module.finrank K ↥K⟮x⟯ = ℓ ∧
        f = minpoly K x ∧
        f.eval 0 = -((normGen K ω ^ a : Kˣ) : K) ∧
        f.eval (-1) = -((normGen K ω ^ b : Kˣ) : K) := by
  rw [mem_irredLayer]
  constructor
  · rintro ⟨hf_monic, hf_irred, hf_deg, hf0, hf1⟩
    have hdeg_ne : f.degree ≠ 0 := by
      rw [degree_eq_natDegree hf_monic.ne_zero]
      exact_mod_cast hf_irred.natDegree_pos.ne'
    obtain ⟨x, hx_root⟩ := IsAlgClosed.exists_aeval_eq_zero (k := AlgebraicClosure K) f hdeg_ne
    have hx_int : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    have hmin : f = minpoly K x := minpoly.eq_of_irreducible_of_monic hf_irred hx_root hf_monic
    refine ⟨x, ?_, hmin, hf0, hf1⟩
    rw [IntermediateField.adjoin.finrank hx_int, ← hmin, hf_deg]
  · rintro ⟨x, hrank, rfl, hf0, hf1⟩
    have hx_int : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    refine ⟨minpoly.monic hx_int, minpoly.irreducible hx_int, ?_, hf0, hf1⟩
    rw [← IntermediateField.adjoin.finrank hx_int, hrank]

/-- The ambient monic-polynomial layer $P_\ell(a, b)$ of monic degree-$\ell$ polynomials
$f \in K[X]$ satisfying $f(0) = -\mathrm{N}_{L/K}(\omega)^a$ and
$f(-1) = -\mathrm{N}_{L/K}(\omega)^b$. -/
noncomputable def monicLayer (K : Type*) {L : Type*} [Field K] [Fintype K] [Field L]
    [Algebra K L] (ω : Lˣ) (ℓ a b : ℕ) : Finset K[X] :=
  let _ := Classical.decEq K
  (Finset.univ.map ⟨TauCeti.Polynomial.monicOfCoeff (R := K) (n := ℓ), fun _ _ h ↦
    (TauCeti.Polynomial.monicOfCoeff_inj _ _).mp h⟩).filter fun f ↦
    f.eval 0 = -((normGen K ω ^ a : Kˣ) : K) ∧ f.eval (-1) = -((normGen K ω ^ b : Kˣ) : K)

/-- Definitional unfolding of `monicLayer`. -/
theorem monicLayer_def (K : Type*) {L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    (ω : Lˣ) (ℓ a b : ℕ) :
    monicLayer K ω ℓ a b =
      let _ := Classical.decEq K
      (Finset.univ.map ⟨TauCeti.Polynomial.monicOfCoeff (R := K) (n := ℓ), fun _ _ h ↦
        (TauCeti.Polynomial.monicOfCoeff_inj _ _).mp h⟩).filter fun f ↦
        f.eval 0 = -((normGen K ω ^ a : Kˣ) : K) ∧
        f.eval (-1) = -((normGen K ω ^ b : Kˣ) : K) := by
  rfl

/-- Membership characterization for `monicLayer`. -/
@[simp, grind =]
theorem mem_monicLayer {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {ω : Lˣ} {ℓ a b : ℕ} {f : K[X]} :
    f ∈ monicLayer K ω ℓ a b ↔
      f.Monic ∧ f.natDegree = ℓ ∧
      f.eval 0 = -((normGen K ω ^ a : Kˣ) : K) ∧
      f.eval (-1) = -((normGen K ω ^ b : Kˣ) : K) := by
  rw [monicLayer_def]
  simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨c, rfl⟩, hf0, hf1⟩
    exact ⟨TauCeti.Polynomial.monic_monicOfCoeff c, TauCeti.Polynomial.natDegree_monicOfCoeff c,
      hf0, hf1⟩
  · rintro ⟨hf_monic, hf_deg, hf0, hf1⟩
    exact ⟨⟨fun i : Fin ℓ ↦ f.coeff (i : ℕ),
      TauCeti.Polynomial.monicOfCoeff_coeff hf_monic hf_deg⟩, hf0, hf1⟩

/-- Every polynomial in `irredLayer` belongs to `monicLayer`. -/
theorem irredLayer_subset_monicLayer (K : Type*) {L : Type*} [Field K] [Fintype K] [Field L]
    [Algebra K L] (ω : Lˣ) (ℓ a b : ℕ) :
    irredLayer K ω ℓ a b ⊆ monicLayer K ω ℓ a b := by
  intro f hf
  rw [mem_irredLayer] at hf
  rw [mem_monicLayer]
  exact ⟨hf.1, hf.2.2.1, hf.2.2.2⟩

end LayerDefs

/-! ### 2. Odd-Prime Structural Decomposition -/

section OddPrimeStructure

private lemma adjoin_eq_top_of_notMem_range_of_prime_finrank {K L : Type*} [Field K] [Field L]
    [Finite L] [Algebra K L] {ℓ : ℕ} (hℓ_prime : Nat.Prime ℓ) (hr : Module.finrank K L = ℓ)
    {x : L} (hx : x ∉ Set.range (algebraMap K L)) :
    K⟮x⟯ = ⊤ := by
  have hdvd : Module.finrank K ↥K⟮x⟯ ∣ ℓ := by
    rw [← hr, ← IntermediateField.finrank_top' (F := K) (E := L)]
    exact (IntermediateField.le_iff_finrank_dvd K⟮x⟯ ⊤).mp le_top
  have hne1 : Module.finrank K ↥K⟮x⟯ ≠ 1 := by
    intro h1
    have hbot : K⟮x⟯ = ⊥ := (IntermediateField.eq_iff_finrank_eq K⟮x⟯ ⊥).mpr
      (h1.trans IntermediateField.finrank_bot.symm)
    have hmem : x ∈ (⊥ : IntermediateField K L) :=
      hbot ▸ IntermediateField.mem_adjoin_simple_self K x
    exact hx (IntermediateField.mem_bot.mp hmem)
  have hrank : Module.finrank K ↥K⟮x⟯ = ℓ := ((hℓ_prime.dvd_iff_eq hne1).mp hdvd).symm
  exact (IntermediateField.eq_iff_finrank_eq K⟮x⟯ ⊤).mpr <| by
    rw [IntermediateField.finrank_top', hr, hrank]

private lemma exists_root_in_of_monic_irreducible_natDegree_eq_finrank
    {K L : Type*} [Field K] [Finite K] [Field L] [Finite L] [Algebra K L]
    {f : K[X]} (hf_monic : f.Monic) (hf_irred : Irreducible f)
    (hf_deg : f.natDegree = Module.finrank K L) :
    ∃ y : L, minpoly K y = f := by
  have : Fact (Irreducible f) := ⟨hf_irred⟩
  have hchar_ne : ringChar K ≠ 0 := CharP.ringChar_ne_zero_of_finite K
  have : NeZero (ringChar K) := ⟨hchar_ne⟩
  have : Fact (Nat.Prime (ringChar K)) := CharP.char_is_prime_of_pos K (ringChar K)
  have : NeZero (Module.finrank K L) := ⟨Module.finrank_pos.ne'⟩
  have hfin_adj : Module.finrank K (AdjoinRoot f) = Module.finrank K L := by
    rw [(AdjoinRoot.powerBasis hf_monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hf_deg]
  let e₁ := FiniteField.algEquivExtension K (ringChar K) (Module.finrank K L) (AdjoinRoot f)
    hfin_adj
  let e₂ := FiniteField.algEquivExtension K (ringChar K) (Module.finrank K L) L rfl
  let e : AdjoinRoot f ≃ₐ[K] L := e₁.trans e₂.symm
  refine ⟨e (AdjoinRoot.root f), ?_⟩
  have hroot : aeval (e (AdjoinRoot.root f)) f = 0 := by
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  exact (minpoly.eq_of_irreducible_of_monic hf_irred hroot hf_monic).symm

/-- When $L / K$ is a finite-field extension of odd prime degree $\ell$ and
$\langle \omega \rangle = L^\times$, the cyclotomic number $(a, b)_{|K| - 1}$ decomposes as
$\#T_\ell(a, b) + \ell \cdot \#I_\ell(a, b)$. -/
theorem cyclotomicNumber_eq_card_baseLayer_add_mul_irredLayer
    {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {ω : Lˣ} {ℓ : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hr : Module.finrank K L = ℓ) (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    cyclotomicNumber ω (Fintype.card K - 1) a b =
      #(baseLayer K ω ℓ a b) + ℓ * #(irredLayer K ω ℓ a b) := by
  classical
  set u : K := ((normGen K ω ^ a : Kˣ) : K)
  set v : K := ((normGen K ω ^ b : Kˣ) : K)
  set S : Finset L := Finset.univ.filter fun x : L ↦
    Algebra.norm K x = u ∧ Algebra.norm K (x + 1) = v
  set S_base : Finset L := S.filter fun x : L ↦ x ∈ Set.range (algebraMap K L)
  set S_ext : Finset L := S.filter fun x : L ↦ x ∉ Set.range (algebraMap K L)
  have hS_card : cyclotomicNumber ω (Fintype.card K - 1) a b = #S :=
    cyclotomicNumber_order_card_sub_one_eq_card_norm_fibers hω a b
  have hsplit : #S = #S_base + #S_ext :=
    (Finset.card_filter_add_card_filter_not (s := S)
      (p := fun x : L ↦ x ∈ Set.range (algebraMap K L))).symm
  have hneg1 : (-1 : K) ^ ℓ = -1 := hℓ_odd.neg_one_pow
  have hbase : #S_base = #(baseLayer K ω ℓ a b) := by
    refine (Finset.card_bij (fun (x : K) _ ↦ algebraMap K L x) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ (algebraMap K L).injective h) (fun y hy ↦ ?_)).symm
    · rw [mem_baseLayer] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, x, rfl⟩
      · rw [Algebra.norm_algebraMap, hr]; exact hx.1
      · rw [← map_one (algebraMap K L), ← map_add, Algebra.norm_algebraMap, hr]; exact hx.2
    · obtain ⟨hyS, x, rfl⟩ := Finset.mem_filter.mp hy
      obtain ⟨_, hxu, hxv⟩ := Finset.mem_filter.mp hyS
      rw [Algebra.norm_algebraMap, hr] at hxu
      rw [← map_one (algebraMap K L), ← map_add, Algebra.norm_algebraMap, hr] at hxv
      exact ⟨x, mem_baseLayer.mpr ⟨hxu, hxv⟩, rfl⟩
  have hmaps : ∀ x ∈ S_ext, minpoly K x ∈ irredLayer K ω ℓ a b := by
    intro x hx
    obtain ⟨hxS, hx_not⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hxu, hxv⟩ := Finset.mem_filter.mp hxS
    have htop : K⟮x⟯ = ⊤ := adjoin_eq_top_of_notMem_range_of_prime_finrank hℓ_prime hr hx_not
    have hx_int : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    rw [mem_irredLayer]
    refine ⟨minpoly.monic hx_int, minpoly.irreducible hx_int, ?_, ?_, ?_⟩
    · rw [← IntermediateField.adjoin.finrank hx_int, htop, IntermediateField.finrank_top', hr]
    · rw [← coeff_zero_eq_eval_zero, minpoly_coeff_zero_eq_sign_mul_norm_of_adjoin_eq_top htop,
        hr, hneg1, hxu, neg_one_mul]
    · rw [minpoly_eval_neg_one_eq_sign_mul_norm_add_one_of_adjoin_eq_top htop, hr, hneg1, hxv,
        neg_one_mul]
  have hfiber : ∀ f ∈ irredLayer K ω ℓ a b, #(S_ext.filter fun x ↦ minpoly K x = f) = ℓ := by
    intro f hf
    obtain ⟨hf_monic, hf_irred, hf_deg, hf0, hf1⟩ := mem_irredLayer.mp hf
    obtain ⟨y₀, hy₀⟩ := exists_root_in_of_monic_irreducible_natDegree_eq_finrank
      hf_monic hf_irred (hf_deg.trans hr.symm)
    have hset : ((S_ext.filter fun x ↦ minpoly K x = f : Finset L) : Set L) =
        MulAction.orbit (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic K L)) y₀ := by
      ext y
      simp only [Finset.mem_coe, Finset.mem_filter,
        TauCeti.FiniteField.mem_orbit_iff_minpoly_eq, hy₀]
      constructor
      · exact fun h ↦ h.2
      · intro hmy
        have hdeg_y : (minpoly K y).natDegree = Module.finrank K L := by rw [hmy, hf_deg, hr]
        have hy_not : y ∉ Set.range (algebraMap K L) := by
          rintro ⟨c, rfl⟩
          have hc : minpoly K (algebraMap K L c) = X - C c := minpoly.eq_X_sub_C L c
          rw [hc, natDegree_X_sub_C, hr] at hdeg_y
          exact hℓ_prime.ne_one hdeg_y.symm
        have hnorm_y : Algebra.norm K y = u := by
          have h0 := minpoly_coeff_zero_eq_sign_mul_norm_of_natDegree_eq_finrank hdeg_y
          rw [hmy, coeff_zero_eq_eval_zero, hf0, hr, hneg1, neg_one_mul] at h0
          exact neg_inj.mp h0.symm
        have hnorm_y1 : Algebra.norm K (y + 1) = v := by
          have h1 := minpoly_eval_neg_one_eq_sign_mul_norm_add_one_of_natDegree_eq_finrank hdeg_y
          rw [hmy, hf1, hr, hneg1, neg_one_mul] at h1
          exact neg_inj.mp h1.symm
        exact ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnorm_y, hnorm_y1⟩, hy_not⟩, hmy⟩
    have hcard_eq : #(S_ext.filter fun x ↦ minpoly K x = f) =
        Nat.card (MulAction.orbit
          (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic K L)) y₀) := by
      rw [← hset, Finset.coe_sort_coe, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hcard_eq, TauCeti.FiniteField.natCard_orbit_eq_natDegree_minpoly K y₀, hy₀, hf_deg]
  have hext : #S_ext = ℓ * #(irredLayer K ω ℓ a b) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber, Finset.sum_const,
      smul_eq_mul, mul_comm]
  rw [hS_card, hsplit, hbase, hext]

end OddPrimeStructure

/-! ### 3. Bounds on the Base Layer $T_\ell(a, b)$ -/

section BaseLayerBounds

/-- When $\mathrm{char}(K) = \ell$ is prime, $\#T_\ell(a, b)$ equals $1$ if
$1 + \mathrm{N}_{L/K}(\omega)^a - \mathrm{N}_{L/K}(\omega)^b = 0$ and $0$ otherwise. -/
theorem card_baseLayer_of_ringChar_eq
    {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {ω : Lˣ} {ℓ : ℕ} (hℓ_prime : Nat.Prime ℓ) (hchar : ringChar K = ℓ) (a b : ℕ)
    [Decidable (1 + ((normGen K ω ^ a : Kˣ) : K) - ((normGen K ω ^ b : Kˣ) : K) = 0)] :
    #(baseLayer K ω ℓ a b) =
      if 1 + ((normGen K ω ^ a : Kˣ) : K) - ((normGen K ω ^ b : Kˣ) : K) = 0 then 1 else 0 := by
  have : Fact (Nat.Prime ℓ) := ⟨hℓ_prime⟩
  have : CharP K ℓ := hchar ▸ ringChar.charP K
  set u : K := ((normGen K ω ^ a : Kˣ) : K)
  set v : K := ((normGen K ω ^ b : Kˣ) : K)
  have hadd : ∀ x : K, (x + 1) ^ ℓ = x ^ ℓ + 1 := fun x ↦ by
    rw [add_pow_char, one_pow]
  split_ifs with h0
  · have h0' : 1 + u - v = 0 := h0
    have hbij : Function.Bijective (frobenius K ℓ) :=
      ⟨frobenius_inj K ℓ, Finite.injective_iff_surjective.mp (frobenius_inj K ℓ)⟩
    obtain ⟨x₀, hx₀⟩ := hbij.2 u
    have hx₀_pow : x₀ ^ ℓ = u := hx₀
    have hset : baseLayer K ω ℓ a b = {x₀} := by
      ext x
      rw [mem_baseLayer, Finset.mem_singleton, hadd]
      constructor
      · rintro ⟨hx, -⟩
        exact hbij.1 (hx.trans hx₀_pow.symm)
      · rintro rfl
        exact ⟨hx₀_pow, by change x ^ ℓ + 1 = v; rw [hx₀_pow]; linear_combination h0'⟩
    rw [hset, Finset.card_singleton]
  · have hset : baseLayer K ω ℓ a b = ∅ := by
      ext x
      simp only [mem_baseLayer, hadd, Finset.notMem_empty, iff_false]
      rintro ⟨hx, hx1⟩
      exact h0 (by linear_combination hx1 - hx)
    rw [hset, Finset.card_empty]

/-- When $\ell$ is prime and $\mathrm{char}(K) \neq \ell$, $\#T_\ell(a, b) \le \ell - 1$. -/
theorem card_baseLayer_le_of_ringChar_ne
    {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {ω : Lˣ} {ℓ : ℕ} (hℓ_prime : Nat.Prime ℓ) (hchar : ringChar K ≠ ℓ) (a b : ℕ) :
    #(baseLayer K ω ℓ a b) ≤ ℓ - 1 := by
  classical
  set u : K := ((normGen K ω ^ a : Kˣ) : K)
  set v : K := ((normGen K ω ^ b : Kˣ) : K)
  set P : K[X] := (X + 1) ^ ℓ - X ^ ℓ + C u - C v
  have hℓ_two : 2 ≤ ℓ := hℓ_prime.two_le
  have hℓ_ne_zero : (ℓ : K) ≠ 0 := by
    intro hzero
    have hdvd : ringChar K ∣ ℓ := (ringChar.spec K ℓ).mp hzero
    have hchar_ne : ringChar K ≠ 0 := CharP.ringChar_ne_zero_of_finite K
    have : NeZero (ringChar K) := ⟨hchar_ne⟩
    have hchar_prime : Nat.Prime (ringChar K) := (CharP.char_is_prime_of_pos K (ringChar K)).out
    exact hchar ((hℓ_prime.dvd_iff_eq hchar_prime.ne_one).mp hdvd).symm
  have hcoeff_top : P.coeff (ℓ - 1) = (ℓ : K) := by
    have hchoose : ℓ.choose (ℓ - 1) = ℓ := by
      rw [Nat.choose_symm_of_eq_add (show ℓ = ℓ - 1 + 1 by omega), Nat.choose_one_right]
    have hne_ℓ : ℓ - 1 ≠ ℓ := by omega
    have hne_0 : ℓ - 1 ≠ 0 := by omega
    simp only [P, coeff_sub, coeff_add, coeff_X_add_one_pow, coeff_X_pow, coeff_C, hchoose,
      ite_eq_right_iff.mpr fun h ↦ (hne_ℓ h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hne_0 h).elim]
    ring
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hcoeff_top
    exact hℓ_ne_zero hcoeff_top.symm
  have hdeg_le : P.natDegree ≤ ℓ - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by omega
    simp only [P, coeff_sub, coeff_add, coeff_X_add_one_pow, coeff_X_pow, coeff_C,
      ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim]
    by_cases hkℓ : k = ℓ
    · subst hkℓ
      simp [Nat.choose_self]
    · rw [Nat.choose_eq_zero_of_lt (by omega), ite_eq_right_iff.mpr fun h ↦ (hkℓ h).elim]
      simp
  have hsub : baseLayer K ω ℓ a b ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨hxu, hxv⟩ := mem_baseLayer.mp hx
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
    simp only [P, eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_C, hxu, hxv]
    ring
  calc
    #(baseLayer K ω ℓ a b) ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ ℓ - 1 := hdeg_le

end BaseLayerBounds

/-! ### 4. Exact Count of $P_\ell(a, b)$ and Upper Bound on $I_\ell(a, b)$ -/

section IrredLayerBounds

private lemma sum_fin_add_two {M : Type*} [AddCommMonoid M] {m : ℕ} (g : Fin (m + 2) → M) :
    ∑ i : Fin (m + 2), g i = g 0 + g 1 + ∑ j : Fin m, g j.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  rfl

private def liftLayerCoeff {K : Type*} [CommRing K] (u v : K) {m : ℕ} (c : Fin m → K) :
    Fin (m + 2) → K :=
  Fin.cons (-u)
    (Fin.cons ((-1 : K) ^ (m + 2) + (∑ j : Fin m, c j * (-1 : K) ^ ((j : ℕ) + 2)) - u + v) c)

private lemma eval_neg_one_monicOfCoeff_add_two {K : Type*} [CommRing K] {m : ℕ}
    (d : Fin (m + 2) → K) :
    (TauCeti.Polynomial.monicOfCoeff d).eval (-1) =
      (-1 : K) ^ (m + 2) + d 0 - d 1 + ∑ j : Fin m, d j.succ.succ * (-1 : K) ^ ((j : ℕ) + 2) := by
  rw [TauCeti.Polynomial.eval_monicOfCoeff, sum_fin_add_two]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, mul_neg_one, Fin.val_succ]
  ring

/-- For an odd degree $\ell \ge 2$, the linear coefficient of every $f \in P_\ell(a, b)$ is
determined by the higher coefficients $c_2, \dots, c_{\ell - 1}$ via
$c_1 = \sum_{j = 2}^{\ell - 1} (-1)^j c_j - (1 + \mathrm{N}_{L/K}(\omega)^a -
\mathrm{N}_{L/K}(\omega)^b)$. -/
theorem coeff_one_eq_of_mem_monicLayer {K L : Type*} [Field K] [Fintype K] [Field L]
    [Algebra K L] {ω : Lˣ} {ℓ a b : ℕ} (hℓ_odd : Odd ℓ) (hℓ_ge : 2 ≤ ℓ)
    {f : K[X]} (hf : f ∈ monicLayer K ω ℓ a b) :
    f.coeff 1 =
      (∑ j : Fin (ℓ - 2), (-1 : K) ^ ((j : ℕ) + 2) * f.coeff ((j : ℕ) + 2)) -
        (1 + ((normGen K ω ^ a : Kˣ) : K) - ((normGen K ω ^ b : Kˣ) : K)) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨hf_monic, hf_deg, hf0, hf1⟩ := mem_monicLayer.mp hf
  have hf_eq : TauCeti.Polynomial.monicOfCoeff (fun i : Fin (m + 2) ↦ f.coeff (i : ℕ)) = f :=
    TauCeti.Polynomial.monicOfCoeff_coeff hf_monic hf_deg
  have hev := eval_neg_one_monicOfCoeff_add_two (fun i : Fin (m + 2) ↦ f.coeff (i : ℕ))
  rw [hf_eq, hf1, hℓ_odd.neg_one_pow] at hev
  simp only [Fin.val_zero, Fin.val_one, Fin.val_succ, coeff_zero_eq_eval_zero, hf0] at hev
  have hsum : (∑ j : Fin m, f.coeff ((j : ℕ) + 2) * (-1 : K) ^ ((j : ℕ) + 2)) =
      ∑ j : Fin m, (-1 : K) ^ ((j : ℕ) + 2) * f.coeff ((j : ℕ) + 2) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hsum] at hev
  linear_combination hev

/-- For every $\ell \ge 2$, the monic-polynomial layer $P_\ell(a, b)$ has exact cardinality
$|K|^{\ell - 2}$. -/
theorem card_monicLayer {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {ω : Lˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a b : ℕ) :
    #(monicLayer K ω ℓ a b) = Fintype.card K ^ (ℓ - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
  set u : K := ((normGen K ω ^ a : Kˣ) : K)
  set v : K := ((normGen K ω ^ b : Kˣ) : K)
  have h1_eq : (1 : Fin (m + 2)) = Fin.succ (0 : Fin (m + 1)) := rfl
  have hcard : #(monicLayer K ω (m + 2) a b) = #(Finset.univ : Finset (Fin m → K)) := by
    refine (Finset.card_bij (fun (c : Fin m → K) _ ↦
        TauCeti.Polynomial.monicOfCoeff (liftLayerCoeff u v c))
      (fun c _ ↦ ?_) (fun c₁ _ c₂ _ h ↦ ?_) (fun f hf ↦ ?_)).symm
    · rw [mem_monicLayer]
      refine ⟨TauCeti.Polynomial.monic_monicOfCoeff _,
        TauCeti.Polynomial.natDegree_monicOfCoeff _, ?_, ?_⟩
      · rw [← coeff_zero_eq_eval_zero]
        exact TauCeti.Polynomial.coeff_monicOfCoeff (liftLayerCoeff u v c) 0
      · rw [eval_neg_one_monicOfCoeff_add_two, h1_eq]
        change (-1 : K) ^ (m + 2) + liftLayerCoeff u v c 0 -
          liftLayerCoeff u v c (Fin.succ 0) +
          ∑ j : Fin m, liftLayerCoeff u v c j.succ.succ * (-1 : K) ^ ((j : ℕ) + 2) = -v
        simp only [liftLayerCoeff, Fin.cons_zero, Fin.cons_succ]
        ring
    · have hcoeff : liftLayerCoeff u v c₁ = liftLayerCoeff u v c₂ :=
        (TauCeti.Polynomial.monicOfCoeff_inj _ _).mp h
      funext j
      simpa only [liftLayerCoeff, Fin.cons_succ] using congrFun hcoeff j.succ.succ
    · obtain ⟨hf_monic, hf_deg, hf0, hf1⟩ := mem_monicLayer.mp hf
      have hf0' : f.eval 0 = -u := hf0
      have hf1' : f.eval (-1) = -v := hf1
      refine ⟨fun j : Fin m ↦ f.coeff ((j : ℕ) + 2), Finset.mem_univ _, ?_⟩
      have hf_eq : TauCeti.Polynomial.monicOfCoeff (fun i : Fin (m + 2) ↦ f.coeff (i : ℕ)) = f :=
        TauCeti.Polynomial.monicOfCoeff_coeff hf_monic hf_deg
      have hfun : liftLayerCoeff u v (fun j : Fin m ↦ f.coeff ((j : ℕ) + 2)) =
          fun i : Fin (m + 2) ↦ f.coeff (i : ℕ) := by
        funext i
        refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j ↦ ?_) i') i
        · simp only [liftLayerCoeff, Fin.cons_zero, Fin.val_zero, coeff_zero_eq_eval_zero, hf0']
        · have hev := eval_neg_one_monicOfCoeff_add_two (fun k : Fin (m + 2) ↦ f.coeff (k : ℕ))
          rw [hf_eq, hf1'] at hev
          simp only [Fin.val_zero, Fin.val_one, Fin.val_succ, coeff_zero_eq_eval_zero,
            hf0'] at hev
          simp only [liftLayerCoeff, Fin.cons_succ, Fin.cons_zero, Fin.val_succ, Fin.val_zero,
            Nat.zero_add]
          linear_combination -hev
        · simp only [liftLayerCoeff, Fin.cons_succ, Fin.val_succ]
      rw [hfun, hf_eq]
  rw [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.add_sub_cancel]

/-- For every $\ell \ge 2$, the irreducible-polynomial layer $I_\ell(a, b)$ has cardinality at
most $|K|^{\ell - 2}$. -/
theorem card_irredLayer_le {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {ω : Lˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a b : ℕ) :
    #(irredLayer K ω ℓ a b) ≤ Fintype.card K ^ (ℓ - 2) := by
  calc
    #(irredLayer K ω ℓ a b) ≤ #(monicLayer K ω ℓ a b) :=
      Finset.card_le_card (irredLayer_subset_monicLayer K ω ℓ a b)
    _ = Fintype.card K ^ (ℓ - 2) := card_monicLayer hℓ a b

end IrredLayerBounds

/-! ### 5. General Odd-Prime Upper Bound for $(a, b)_{|K| - 1}$ -/

section OddPrimeUpperBound

/-- Upper bound for cyclotomic numbers of order $|K| - 1$ over a finite-field extension $L / K$ of
odd prime degree $\ell$: $(a, b)_{|K| - 1} \le \ell |K|^{\ell - 2} + 1$ when
$\mathrm{char}(K) = \ell$, and $(a, b)_{|K| - 1} \le \ell |K|^{\ell - 2} + \ell - 1$ when
$\mathrm{char}(K) \neq \ell$. -/
theorem cyclotomicNumber_le_of_odd_prime
    {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
    {ω : Lˣ} {ℓ : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hr : Module.finrank K L = ℓ) (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    cyclotomicNumber ω (Fintype.card K - 1) a b ≤
      if ringChar K = ℓ then ℓ * Fintype.card K ^ (ℓ - 2) + 1
      else ℓ * Fintype.card K ^ (ℓ - 2) + ℓ - 1 := by
  rw [cyclotomicNumber_eq_card_baseLayer_add_mul_irredLayer hℓ_prime hℓ_odd hr hω a b]
  have hI : ℓ * #(irredLayer K ω ℓ a b) ≤ ℓ * Fintype.card K ^ (ℓ - 2) :=
    Nat.mul_le_mul_left ℓ (card_irredLayer_le hℓ_prime.two_le a b)
  have hℓ_one : 1 ≤ ℓ := hℓ_prime.one_le
  split_ifs with hchar
  · classical
    have hT := card_baseLayer_of_ringChar_eq (ω := ω) hℓ_prime hchar a b
    have hT_le : #(baseLayer K ω ℓ a b) ≤ 1 := by rw [hT]; split_ifs <;> omega
    omega
  · have hT := card_baseLayer_le_of_ringChar_ne (ω := ω) hℓ_prime hchar a b
    omega

end OddPrimeUpperBound

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section Examples

private lemma exists_zpowers_eq_top_of_finite (F : Type*) [Field F] [Finite F] :
    ∃ ω : Fˣ, Subgroup.zpowers ω = ⊤ := by
  obtain ⟨ω, hω⟩ := IsCyclic.exists_zpow_surjective (G := Fˣ)
  exact ⟨ω, top_unique fun u _ ↦ Subgroup.mem_zpowers_iff.mpr (hω u)⟩

-- Non-vacuity witness in the `p ≠ ℓ` regime: `GaloisField 2 3 / ZMod 2` (`q = 2, ℓ = 3`).
example :
    let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
    ∃ ω : (GaloisField 2 3)ˣ,
      Subgroup.zpowers ω = ⊤ ∧
      #(baseLayer (ZMod 2) ω 3 0 0) = 0 ∧
      #(irredLayer (ZMod 2) ω 3 0 0) = 2 ∧
      #(monicLayer (ZMod 2) ω 3 0 0) = 2 ∧
      cyclotomicNumber ω (Fintype.card (ZMod 2) - 1) 0 0 =
        #(baseLayer (ZMod 2) ω 3 0 0) + 3 * #(irredLayer (ZMod 2) ω 3 0 0) ∧
      cyclotomicNumber ω (Fintype.card (ZMod 2) - 1) 0 0 ≤
        if ringChar (ZMod 2) = 3 then 3 * Fintype.card (ZMod 2) ^ (3 - 2) + 1
        else 3 * Fintype.card (ZMod 2) ^ (3 - 2) + 3 - 1 := by
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  obtain ⟨ω, hω⟩ := exists_zpowers_eq_top_of_finite (GaloisField 2 3)
  have h3_prime : Nat.Prime 3 := Nat.prime_three
  have h3_odd : Odd 3 := ⟨1, rfl⟩
  have hr : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 := GaloisField.finrank 2 (by decide)
  have hdecomp := cyclotomicNumber_eq_card_baseLayer_add_mul_irredLayer h3_prime h3_odd hr hω 0 0
  have hbound := cyclotomicNumber_le_of_odd_prime h3_prime h3_odd hr hω 0 0
  have hbase : #(baseLayer (ZMod 2) ω 3 0 0) = 0 := by
    have hempty : baseLayer (ZMod 2) ω 3 0 0 = ∅ := by
      ext x
      simp only [mem_baseLayer, pow_zero, Units.val_one, Finset.notMem_empty, iff_false]
      revert x; decide
    rw [hempty, Finset.card_empty]
  have hcyc : cyclotomicNumber ω (Fintype.card (ZMod 2) - 1) 0 0 = 6 := by
    rw [cyclotomicNumber_of_card_eq_two (ZMod.card 2) hω, hr]; norm_num
  have hirred : #(irredLayer (ZMod 2) ω 3 0 0) = 2 := by omega
  have hmonic : #(monicLayer (ZMod 2) ω 3 0 0) = 2 := by
    rw [card_monicLayer (by omega : 2 ≤ 3), ZMod.card 2]; norm_num
  exact ⟨ω, hω, hbase, hirred, hmonic, hdecomp, hbound⟩

-- Non-vacuity witness in the `p = ℓ` regime: `GaloisField 3 3 / ZMod 3` (`q = 3, ℓ = 3`).
example :
    let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
    ∃ ω : (GaloisField 3 3)ˣ,
      Subgroup.zpowers ω = ⊤ ∧
      #(baseLayer (ZMod 3) ω 3 0 0) = 0 ∧
      #(baseLayer (ZMod 3) ω 3 0 1) = 1 ∧
      #(monicLayer (ZMod 3) ω 3 0 1) = 3 ∧
      cyclotomicNumber ω (Fintype.card (ZMod 3) - 1) 0 1 =
        #(baseLayer (ZMod 3) ω 3 0 1) + 3 * #(irredLayer (ZMod 3) ω 3 0 1) ∧
      cyclotomicNumber ω (Fintype.card (ZMod 3) - 1) 0 1 ≤ 10 := by
  let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
  obtain ⟨ω, hω⟩ := exists_zpowers_eq_top_of_finite (GaloisField 3 3)
  have h3_prime : Nat.Prime 3 := Nat.prime_three
  have h3_odd : Odd 3 := ⟨1, rfl⟩
  have hr : Module.finrank (ZMod 3) (GaloisField 3 3) = 3 := GaloisField.finrank 3 (by decide)
  have hchar : ringChar (ZMod 3) = 3 := ZMod.ringChar_zmod_n 3
  have hq : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hneg1 : ((normGen (ZMod 3) ω ^ 1 : (ZMod 3)ˣ) : ZMod 3) = -1 := by
    simpa [hq] using normGen_pow_eq_neg_one (K := ZMod 3) hω (by rw [hq]; exact ⟨1, rfl⟩)
  have hbase00 : #(baseLayer (ZMod 3) ω 3 0 0) = 0 := by
    rw [card_baseLayer_of_ringChar_eq h3_prime hchar 0 0]
    simp only [pow_zero, Units.val_one]
    decide
  have hbase01 : #(baseLayer (ZMod 3) ω 3 0 1) = 1 := by
    rw [card_baseLayer_of_ringChar_eq h3_prime hchar 0 1]
    rw [pow_zero, Units.val_one, hneg1]
    decide
  have hmonic : #(monicLayer (ZMod 3) ω 3 0 1) = 3 := by
    rw [card_monicLayer (by omega : 2 ≤ 3), hq]; norm_num
  have hdecomp := cyclotomicNumber_eq_card_baseLayer_add_mul_irredLayer h3_prime h3_odd hr hω 0 1
  have hbound : cyclotomicNumber ω (Fintype.card (ZMod 3) - 1) 0 1 ≤ 10 := by
    have hb := cyclotomicNumber_le_of_odd_prime h3_prime h3_odd hr hω 0 1
    rw [hchar, hq] at hb
    simpa using hb
  exact ⟨ω, hω, hbase00, hbase01, hmonic, hdecomp, hbound⟩

end Examples

end Papers.arxiv_2604_25461
