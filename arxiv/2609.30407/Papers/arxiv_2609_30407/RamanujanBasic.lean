module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Nguyen Duy Tân, Enrique
   Treviño, "Supercharacter theory and applications to Ramanujan sums over a finite Frobenius
   ring", arXiv:2609.30407, https://arxiv.org/abs/2609.30407. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30407.FrobeniusRing
public import Papers.arxiv_2609_30407.SupercharacterTable
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.RingTheory.Ideal.Prod

/-!
# Generalized Ramanujan Sums and Unit-Orbit Supercharacter Theory on Finite Frobenius Rings

This module formalizes:
* The generalized Euler totient $\varphi(R) = |R^\times|$ (`ringTotient`) and generalized Möbius
  function $\mu(R)$ (`ringMobius`), together with their multiplicativity over direct products and
  explicit evaluation on finite local rings and fields.
* The generalized Ramanujan sum $c_\psi(g, R) = \sum_{a \in R^\times} \chi_g(a)$ (`ramanujanSum`)
  over a finite commutative Frobenius ring $R$, the explicit formula
  $$c_\psi(g, R) = \frac{\varphi(R)}{\varphi(R/\mathrm{Ann}_R(g))} \mu(R/\mathrm{Ann}_R(g)),$$
  and its independence from the choice of non-degenerate linear functional $\psi$
  (`ramanujanSum_eq_ringRamanujanSum`).
* The unit-orbit supercharacter theory $(\mathcal{K}, \mathcal{X})$ on $(R, +)$
  (`unitSupercharacterTheory`), dual constancy and symmetry, orbit/block cardinalities
  $|K_g| = |X_g| = \varphi(R/\mathrm{Ann}_R(g))$, and the identification
  $c(g, R) = \Omega_{R^\times}(X_g)$.
* Classical Ramanujan sums $c_n(m)$ (`classicalRamanujanSum`), Fekete polynomials $F_n(x)$
  (`feketePolynomial`), the evaluation $c_n(m) = F_n(\zeta_n^m)$, and the specialization
  $c_n(m) = c(m, \mathbb{Z}/n)$.

## Main declarations

* `Papers.arxiv_2609_30407.ringTotient`, `Papers.arxiv_2609_30407.ringMobius`: generalized Euler
  totient $\varphi(R)$ and Möbius function $\mu(R)$ on finite commutative rings.
* `Papers.arxiv_2609_30407.ramanujanSum`, `Papers.arxiv_2609_30407.ringRamanujanSum`,
  `Papers.arxiv_2609_30407.ramanujanSum_eq_ringRamanujanSum`: generalized Ramanujan sum
  $c_\psi(g, R)$ and its $\psi$-independent closed formula.
* `Papers.arxiv_2609_30407.unitSuperclasses`, `Papers.arxiv_2609_30407.numUnitOrbits`,
  `Papers.arxiv_2609_30407.unitSupercharBlocks`,
  `Papers.arxiv_2609_30407.unitSupercharacterTheory`: supercharacter theory of $(R, +)$ induced by
  the action of $R^\times$.
* `Papers.arxiv_2609_30407.classicalRamanujanSum`, `Papers.arxiv_2609_30407.feketePolynomial`,
  `Papers.arxiv_2609_30407.classicalRamanujanSum_eq_ramanujanSum_zmod`: classical Ramanujan sums,
  Fekete polynomials, and reduction to $\mathbb{Z}/n$.

## Source correspondence

`arXiv:2609.30407v1`, Section 1 (lines 262–273) and Section 2.2
(, lines 390–430 of `main_arxiv.tex`):
*  (line 262) and Fekete polynomial $F_n(x)$ (line 271):
  `classicalRamanujanSum`, `feketePolynomial`, `feketePolynomial_eval_zmodRootOfUnity_pow`,
  `classicalRamanujanSum_eq_ramanujanSum_zmod`.
*  (line 392): `ramanujanSum`.
*  (line 398) and generalized $\varphi(R), \mu(R)$ (lines 403–412):
  `ringTotient`, `ringMobius`, `ringMobius_local_iff`, `ringMobius_prod`, `ringMobius_pi`,
  `ringRamanujanSum`, `ramanujanSum_eq_ringRamanujanSum`.
*  (line 416) and $\tau(R)$ (line 413):
  `unitSuperclasses`, `numUnitOrbits`, `unitSupercharBlocks`, `unitSupercharacterTheory`,
  `unitSupercharacterTheory_isDualConstant`, `unitSupercharacterTheory_isSymmetric`,
  `card_unitOrbit_eq`, `card_unitSupercharBlock_eq`.
* Connection $c(g, R) = \Omega_1(X_g)$ (line 429):
  `dualSuperclassSum_units_eq_ramanujanSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_30407

open scoped Pointwise

/-! ### Generalized Euler Totient and Generalized Möbius Function -/

section TotientAndMobius

/-- The generalized Euler totient `φ(R) = |Rˣ|` of a finite ring `R`. -/
noncomputable def ringTotient (R : Type*) [Ring R] : ℕ :=
  Nat.card Rˣ

/-- Definitional formula for `ringTotient`. -/
theorem ringTotient_def (R : Type*) [Ring R] :
    ringTotient R = Nat.card Rˣ :=
  (rfl)

/-- `ringTotient R` is strictly positive for any finite ring `R`. -/
theorem ringTotient_pos (R : Type*) [Ring R] [Finite R] :
    0 < ringTotient R :=
  Nat.card_pos

/-- Ring equivalences preserve `ringTotient`. -/
theorem ringEquiv_ringTotient {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) :
    ringTotient R = ringTotient S :=
  Nat.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv

/-- Multiplicativity of `ringTotient` over binary products: `φ(R₁ × R₂) = φ(R₁) * φ(R₂)`. -/
theorem ringTotient_prod (R₁ R₂ : Type*) [Ring R₁] [Ring R₂] :
    ringTotient (R₁ × R₂) = ringTotient R₁ * ringTotient R₂ := by
  rw [ringTotient_def, ringTotient_def, ringTotient_def,
    Nat.card_congr MulEquiv.prodUnits.toEquiv, Nat.card_prod]

/-- Multiplicativity of `ringTotient` over finite indexed products: `φ(∏ i, R i) = ∏ i, φ(R i)`. -/
theorem ringTotient_pi {ι : Type*} [Fintype ι] (R : ι → Type*)
    [∀ i, Ring (R i)] [∀ i, Finite (R i)] :
    ringTotient (∀ i, R i) = ∏ i : ι, ringTotient (R i) := by
  classical
  let _ : ∀ i, Fintype (R i)ˣ := fun _ ↦ Fintype.ofFinite _
  rw [ringTotient_def, Nat.card_congr MulEquiv.piUnits.toEquiv, Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ringTotient_def]

/-- For an ideal `I` of a finite commutative ring `R`, `φ(R ⧸ I)` divides `φ(R)`. -/
theorem ringTotient_quotient_dvd {R : Type*} [CommRing R] [Finite R] (I : Ideal R) :
    let _ : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    ringTotient (R ⧸ I) ∣ ringTotient R := by
  have : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  let f : Rˣ →* (R ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I).toMonoidHom
  have hsurj : Function.Surjective f := unitsMap_quotientMk_surjective I
  have hcard : Nat.card (Rˣ ⧸ f.ker) * Nat.card f.ker = Nat.card Rˣ := by
    rw [← Subgroup.index_eq_card]
    exact Subgroup.index_mul_card f.ker
  have hquot : Nat.card (Rˣ ⧸ f.ker) = ringTotient (R ⧸ I) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv
  exact ⟨Nat.card f.ker, by rw [ringTotient_def, ← hcard, hquot]⟩

/-- For a finite field `K`, `φ(K) = |K| - 1`. -/
theorem ringTotient_field (K : Type*) [Field K] [Finite K] :
    ringTotient K = Nat.card K - 1 := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  rw [ringTotient_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]

/-- For a finite commutative local ring `R` with maximal ideal `𝔪`,
`φ(R) = |R| - |𝔪|` and `|R| = φ(R) + |𝔪|`. -/
theorem ringTotient_add_card_maximalIdeal (R : Type*) [CommRing R] [Finite R] [IsLocalRing R] :
    ringTotient R + Nat.card (IsLocalRing.maximalIdeal R) = Nat.card R := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let sU : Finset R := Finset.univ.filter (· ∈ Set.range (Units.val : Rˣ → R))
  let sM : Finset R := Finset.univ.filter (· ∈ IsLocalRing.maximalIdeal R)
  have hdisj : Disjoint sU sM := by
    rw [Finset.disjoint_left]
    rintro x hxU hxM
    rcases (Finset.mem_filter.mp hxU).2 with ⟨u, rfl⟩
    exact IsLocalRing.notMem_maximalIdeal.mpr u.isUnit (Finset.mem_filter.mp hxM).2
  have hunion : sU ∪ sM = Finset.univ := by
    ext x
    simp only [sU, sM, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_range, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, iff_true]
    by_cases hx : IsUnit x
    · exact Or.inl ⟨hx.unit, rfl⟩
    · exact Or.inr hx
  have hcard_u : sU.card = ringTotient R := by
    rw [ringTotient_def, Nat.card_eq_fintype_card]
    refine Finset.card_bij (fun (r : R) (hr : r ∈ sU) ↦
        (Set.mem_range.mp (Finset.mem_filter.mp hr).2).choose) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Set.mem_range.mp (Finset.mem_filter.mp hr₁).2).choose_spec
      have h2 := (Set.mem_range.mp (Finset.mem_filter.mp hr₂).2).choose_spec
      rw [← h1, ← h2, heq]
    · intro u _
      have hu : (u : R) ∈ sU := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, rfl⟩⟩
      refine ⟨(u : R), hu, Units.ext ?_⟩
      exact (Set.mem_range.mp (Finset.mem_filter.mp hu).2).choose_spec
  have hcard_m : sM.card = Nat.card (IsLocalRing.maximalIdeal R) := by
    rw [Nat.card_eq_fintype_card]
    refine Finset.card_bij (fun (r : R) (hr : r ∈ sM) ↦
        (⟨r, (Finset.mem_filter.mp hr).2⟩ : IsLocalRing.maximalIdeal R)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro y _; exact ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard_u, hcard_m] at hsum
  exact hsum.symm

/-- For a finite commutative local ring `R` with residue field `k = R ⧸ 𝔪`,
`φ(R) * |k| = |R| * (|k| - 1)`. -/
theorem ringTotient_mul_card_residueField (R : Type*) [CommRing R] [Finite R] [IsLocalRing R] :
    ringTotient R * Nat.card (IsLocalRing.ResidueField R) =
      Nat.card R * (Nat.card (IsLocalRing.ResidueField R) - 1) := by
  have hidx := AddSubgroup.index_mul_card (IsLocalRing.maximalIdeal R).toAddSubgroup
  have heq : (IsLocalRing.maximalIdeal R).toAddSubgroup.index =
      Nat.card (IsLocalRing.ResidueField R) :=
    AddSubgroup.index_eq_card _
  have hR : Nat.card (IsLocalRing.ResidueField R) * Nat.card (IsLocalRing.maximalIdeal R) =
      Nat.card R := by
    rw [← hidx, heq]
    rfl
  have htot := ringTotient_add_card_maximalIdeal R
  have hkpos : 1 ≤ Nat.card (IsLocalRing.ResidueField R) := by
    have : Finite (IsLocalRing.ResidueField R) :=
      Finite.of_surjective _ Ideal.Quotient.mk_surjective
    exact Nat.card_pos
  zify [hkpos] at htot hR ⊢
  linear_combination (Nat.card (IsLocalRing.ResidueField R) : ℤ) * htot - hR

/-- The generalized Möbius function `μ(R)` of a finite commutative ring `R`:
`(-1)^d` where `d` is the number of maximal ideals (local factors) when `R` is reduced
(every local factor is a field), and `0` otherwise. -/
noncomputable def ringMobius (R : Type*) [CommRing R] : ℤ :=
  let _ := Classical.propDecidable
  if IsReduced R then (-1 : ℤ) ^ Nat.card (MaximalSpectrum R) else 0

/-- When `R` is reduced, `ringMobius R = (-1) ^ Nat.card (MaximalSpectrum R)`. -/
theorem ringMobius_of_isReduced (R : Type*) [CommRing R] [IsReduced R] :
    ringMobius R = (-1 : ℤ) ^ Nat.card (MaximalSpectrum R) := by
  unfold ringMobius
  exact ite_eq_left ‹IsReduced R›

/-- When `R` is not reduced, `ringMobius R = 0`. -/
theorem ringMobius_of_not_isReduced {R : Type*} [CommRing R] (h : ¬ IsReduced R) :
    ringMobius R = 0 := by
  unfold ringMobius
  exact ite_eq_right h

/-- On a trivial (`|R| = 1`) commutative ring `R`, `μ(R) = 1`. -/
theorem ringMobius_of_subsingleton (R : Type*) [CommRing R] [Subsingleton R] :
    ringMobius R = 1 := by
  have : IsReduced R := ⟨fun x _ ↦ Subsingleton.elim x 0⟩
  have hempty : IsEmpty (MaximalSpectrum R) :=
    ⟨fun m ↦ m.isMaximal.ne_top (Subsingleton.elim m.asIdeal ⊤)⟩
  have hcard0 : Nat.card (MaximalSpectrum R) = 0 := Nat.card_of_isEmpty
  rw [ringMobius_of_isReduced, hcard0, pow_zero]

/-- On a finite field `K`, `μ(K) = -1`. -/
theorem ringMobius_field (K : Type*) [Field K] :
    ringMobius K = -1 := by
  have huniq : Unique (MaximalSpectrum K) :=
    { default := ⟨⊥, Ideal.bot_isMaximal⟩
      uniq := fun m ↦ MaximalSpectrum.ext
        ((Ideal.eq_bot_or_top m.asIdeal).resolve_right m.isMaximal.ne_top) }
  rw [ringMobius_of_isReduced, Nat.card_unique, pow_one]

/-- A finite commutative local ring `R` is reduced if and only if it is a field. -/
theorem isReduced_iff_isField_of_isLocalRing (R : Type*) [CommRing R] [Finite R] [IsLocalRing R] :
    IsReduced R ↔ IsField R := by
  refine ⟨fun hred ↦ ?_, fun hF ↦ let _ := hF.toField; inferInstance⟩
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, eq_bot_iff]
  intro x hx
  have hnil : x ∈ nilradical R := by
    rwa [Ring.KrullDimLE.nilradical_eq_maximalIdeal R]
  exact Ideal.mem_bot.mp (IsNilpotent.eq_zero hnil)

/-- On a finite commutative local ring `R`, `μ(R) = -1` if `R` is a field and `0` otherwise. -/
theorem ringMobius_local_iff (R : Type*) [CommRing R] [Finite R] [IsLocalRing R] :
    let _ := Classical.propDecidable
    ringMobius R = if IsField R then -1 else 0 := by
  dsimp only
  by_cases hF : IsField R
  · let _ := hF.toField
    rw [ite_eq_left hF, ringMobius_field]
  · have hnot : ¬ IsReduced R := fun h ↦ hF ((isReduced_iff_isField_of_isLocalRing R).mp h)
    rw [ite_eq_right hF, ringMobius_of_not_isReduced hnot]

/-- Ring equivalences preserve `ringMobius`. -/
theorem ringEquiv_ringMobius {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) :
    ringMobius R = ringMobius S := by
  have hred : IsReduced R ↔ IsReduced S :=
    ⟨fun ⟨h⟩ ↦ ⟨fun s ⟨n, hsn⟩ ↦ by
      have hr : IsNilpotent (e.symm s) := ⟨n, by rw [← map_pow, hsn, map_zero]⟩
      exact e.symm.injective ((h _ hr).trans (map_zero e.symm).symm)⟩,
     fun ⟨h⟩ ↦ ⟨fun r ⟨n, hrn⟩ ↦ by
      have hs : IsNilpotent (e r) := ⟨n, by rw [← map_pow, hrn, map_zero]⟩
      exact e.injective ((h _ hs).trans (map_zero e).symm)⟩⟩
  have hspec : MaximalSpectrum R ≃ MaximalSpectrum S :=
    { toFun := fun m ↦ ⟨Ideal.comap e.symm m.asIdeal,
        Ideal.comap_isMaximal_of_surjective e.symm e.symm.surjective⟩
      invFun := fun m ↦ ⟨Ideal.comap e m.asIdeal,
        Ideal.comap_isMaximal_of_surjective e e.surjective⟩
      left_inv := fun m ↦ MaximalSpectrum.ext (by
        ext x
        dsimp only
        rw [Ideal.mem_comap, Ideal.mem_comap]
        exact ⟨fun h ↦ by simpa using h, fun h ↦ by simpa using h⟩)
      right_inv := fun m ↦ MaximalSpectrum.ext (by
        ext x
        dsimp only
        rw [Ideal.mem_comap, Ideal.mem_comap]
        exact ⟨fun h ↦ by simpa using h, fun h ↦ by simpa using h⟩) }
  unfold ringMobius
  by_cases hR : IsReduced R
  · rw [ite_eq_left hR, ite_eq_left (hred.mp hR), Nat.card_congr hspec]
  · rw [ite_eq_right hR, ite_eq_right (mt hred.mpr hR)]

private theorem isMaximal_prod_top_iff {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (I : Ideal R₁) :
    (I.prod (⊤ : Ideal R₂)).IsMaximal ↔ I.IsMaximal := by
  have hcomap : I.comap (RingHom.fst R₁ R₂) = I.prod (⊤ : Ideal R₂) := by
    ext ⟨a, b⟩; simp
  refine ⟨fun hmax ↦ ⟨⟨fun hItop ↦ hmax.ne_top (by rw [hItop]; ext ⟨a, b⟩; simp),
    fun K hIK ↦ ?_⟩⟩, fun hmax ↦ hcomap ▸
      Ideal.comap_isMaximal_of_surjective (RingHom.fst R₁ R₂) Prod.fst_surjective⟩
  have htop : K.prod (⊤ : Ideal R₂) = ⊤ := by
    by_contra hne
    have heq := hmax.eq_of_le hne (fun ⟨a, b⟩ hab ↦ ⟨hIK.le hab.1, trivial⟩)
    obtain ⟨_, x, hxK, hxI⟩ := IsConcreteLE.lt_iff_le_and_exists.mp hIK
    have hmem : (x, (0 : R₂)) ∈ K.prod (⊤ : Ideal R₂) := ⟨hxK, trivial⟩
    rw [← heq] at hmem
    exact hxI hmem.1
  have h1 : ((1 : R₁), (0 : R₂)) ∈ K.prod (⊤ : Ideal R₂) := by
    rw [htop]
    exact Submodule.mem_top
  exact (Ideal.eq_top_iff_one K).mpr h1.1

private theorem isMaximal_top_prod_iff {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (J : Ideal R₂) :
    ((⊤ : Ideal R₁).prod J).IsMaximal ↔ J.IsMaximal := by
  have hcomap : J.comap (RingHom.snd R₁ R₂) = (⊤ : Ideal R₁).prod J := by
    ext ⟨a, b⟩; simp
  refine ⟨fun hmax ↦ ⟨⟨fun hJtop ↦ hmax.ne_top (by rw [hJtop]; ext ⟨a, b⟩; simp),
    fun K hJK ↦ ?_⟩⟩, fun hmax ↦ hcomap ▸
      Ideal.comap_isMaximal_of_surjective (RingHom.snd R₁ R₂) Prod.snd_surjective⟩
  have htop : (⊤ : Ideal R₁).prod K = ⊤ := by
    by_contra hne
    have heq := hmax.eq_of_le hne (fun ⟨a, b⟩ hab ↦ ⟨trivial, hJK.le hab.2⟩)
    obtain ⟨_, y, hyK, hyJ⟩ := IsConcreteLE.lt_iff_le_and_exists.mp hJK
    have hmem : ((0 : R₁), y) ∈ (⊤ : Ideal R₁).prod K := ⟨trivial, hyK⟩
    rw [← heq] at hmem
    exact hyJ hmem.2
  have h1 : ((0 : R₁), (1 : R₂)) ∈ (⊤ : Ideal R₁).prod K := by
    rw [htop]
    exact Submodule.mem_top
  exact (Ideal.eq_top_iff_one K).mpr h1.2

private noncomputable def maximalSpectrumProdEquiv (R₁ R₂ : Type*) [CommRing R₁] [CommRing R₂] :
    MaximalSpectrum (R₁ × R₂) ≃ MaximalSpectrum R₁ ⊕ MaximalSpectrum R₂ where
  toFun m :=
    let _ := Classical.propDecidable
    if h1 : m.asIdeal.map (RingHom.fst R₁ R₂) = ⊤ then
      Sum.inr ⟨m.asIdeal.map (RingHom.snd R₁ R₂),
        (isMaximal_top_prod_iff _).mp (by
          have heq : (⊤ : Ideal R₁).prod (m.asIdeal.map (RingHom.snd R₁ R₂)) = m.asIdeal := by
            rw [← h1, ← Ideal.ideal_prod_eq m.asIdeal]
          rw [heq]
          exact m.isMaximal)⟩
    else
      Sum.inl ⟨m.asIdeal.map (RingHom.fst R₁ R₂),
        (isMaximal_prod_top_iff _).mp (by
          have hor : ((1 : R₁), (0 : R₂)) ∈ m.asIdeal ∨ ((0 : R₁), (1 : R₂)) ∈ m.asIdeal :=
            m.isMaximal.isPrime.mem_or_mem (by
              have h0 : ((1 : R₁), (0 : R₂)) * ((0 : R₁), (1 : R₂)) = 0 := by ext <;> simp
              rw [h0]
              exact m.asIdeal.zero_mem)
          have h2 : m.asIdeal.map (RingHom.snd R₁ R₂) = ⊤ := by
            rcases hor with h10 | h01
            · exact absurd ((Ideal.eq_top_iff_one _).mpr (Ideal.mem_map_of_mem _ h10)) h1
            · exact (Ideal.eq_top_iff_one _).mpr (Ideal.mem_map_of_mem _ h01)
          have heq : (m.asIdeal.map (RingHom.fst R₁ R₂)).prod (⊤ : Ideal R₂) = m.asIdeal := by
            rw [← h2, ← Ideal.ideal_prod_eq m.asIdeal]
          rw [heq]
          exact m.isMaximal)⟩
  invFun
    | Sum.inl m₁ => ⟨m₁.asIdeal.prod ⊤, (isMaximal_prod_top_iff m₁.asIdeal).mpr m₁.isMaximal⟩
    | Sum.inr m₂ => ⟨(⊤ : Ideal R₁).prod m₂.asIdeal,
        (isMaximal_top_prod_iff m₂.asIdeal).mpr m₂.isMaximal⟩
  left_inv m := by
    dsimp only
    split_ifs with h1
    · have heq := Ideal.ideal_prod_eq m.asIdeal
      rw [h1] at heq
      exact MaximalSpectrum.ext heq.symm
    · have hor : ((1 : R₁), (0 : R₂)) ∈ m.asIdeal ∨ ((0 : R₁), (1 : R₂)) ∈ m.asIdeal :=
        m.isMaximal.isPrime.mem_or_mem (by
          have h0 : ((1 : R₁), (0 : R₂)) * ((0 : R₁), (1 : R₂)) = 0 := by ext <;> simp
          rw [h0]
          exact m.asIdeal.zero_mem)
      have h2 : m.asIdeal.map (RingHom.snd R₁ R₂) = ⊤ := by
        rcases hor with h10 | h01
        · exact absurd ((Ideal.eq_top_iff_one _).mpr (Ideal.mem_map_of_mem _ h10)) h1
        · exact (Ideal.eq_top_iff_one _).mpr (Ideal.mem_map_of_mem _ h01)
      have heq := Ideal.ideal_prod_eq m.asIdeal
      rw [h2] at heq
      exact MaximalSpectrum.ext heq.symm
  right_inv
    | Sum.inl m₁ => by
        dsimp only
        have h1 : (m₁.asIdeal.prod (⊤ : Ideal R₂)).map (RingHom.fst R₁ R₂) = m₁.asIdeal := by
          ext a
          simp only [Ideal.mem_map_iff_of_surjective (RingHom.fst R₁ R₂) Prod.fst_surjective,
            Ideal.mem_prod, Submodule.mem_top, and_true]
          exact ⟨by rintro ⟨⟨x₁, x₂⟩, hx₁, rfl⟩; exact hx₁, fun ha ↦ ⟨(a, 0), ha, rfl⟩⟩
        have hne1 : (m₁.asIdeal.prod (⊤ : Ideal R₂)).map (RingHom.fst R₁ R₂) ≠ ⊤ := by
          rw [h1]
          exact m₁.isMaximal.ne_top
        rw [dite_eq_right hne1]
        exact congrArg Sum.inl (MaximalSpectrum.ext h1)
    | Sum.inr m₂ => by
        dsimp only
        have hmem10 : ((1 : R₁), (0 : R₂)) ∈ (⊤ : Ideal R₁).prod m₂.asIdeal :=
          ⟨Submodule.mem_top, m₂.asIdeal.zero_mem⟩
        have h1 : ((⊤ : Ideal R₁).prod m₂.asIdeal).map (RingHom.fst R₁ R₂) = ⊤ :=
          (Ideal.eq_top_iff_one _).mpr (Ideal.mem_map_of_mem (RingHom.fst R₁ R₂) hmem10)
        have h2 : ((⊤ : Ideal R₁).prod m₂.asIdeal).map (RingHom.snd R₁ R₂) = m₂.asIdeal := by
          ext b
          simp only [Ideal.mem_map_iff_of_surjective (RingHom.snd R₁ R₂) Prod.snd_surjective,
            Ideal.mem_prod, Submodule.mem_top, true_and]
          exact ⟨by rintro ⟨⟨x₁, x₂⟩, hx₂, rfl⟩; exact hx₂, fun hb ↦ ⟨(0, b), hb, rfl⟩⟩
        rw [dite_eq_left h1]
        exact congrArg Sum.inr (MaximalSpectrum.ext h2)

/-- Multiplicativity of `ringMobius` over binary products: `μ(R₁ × R₂) = μ(R₁) * μ(R₂)`. -/
theorem ringMobius_prod (R₁ R₂ : Type*) [CommRing R₁] [Finite R₁] [CommRing R₂] [Finite R₂] :
    ringMobius (R₁ × R₂) = ringMobius R₁ * ringMobius R₂ := by
  have hred : IsReduced (R₁ × R₂) ↔ IsReduced R₁ ∧ IsReduced R₂ :=
    ⟨fun ⟨h⟩ ↦ ⟨⟨fun a ⟨n, han⟩ ↦ congrArg Prod.fst
      (h (a, 0) ⟨n + 1, by
        have hpow : ∀ k : ℕ, ((a, (0 : R₂)) ^ k) = (a ^ k, (0 : R₂) ^ k) := fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ, ih, Prod.mk_mul_mk, ← pow_succ, ← pow_succ]
        rw [hpow, pow_succ a n, han, zero_mul, zero_pow (Nat.succ_ne_zero n)]
        rfl⟩)⟩,
      ⟨fun b ⟨n, hbn⟩ ↦ congrArg Prod.snd
      (h (0, b) ⟨n + 1, by
        have hpow : ∀ k : ℕ, (((0 : R₁), b) ^ k) = ((0 : R₁) ^ k, b ^ k) := fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ, ih, Prod.mk_mul_mk, ← pow_succ, ← pow_succ]
        rw [hpow, pow_succ b n, hbn, zero_mul, zero_pow (Nat.succ_ne_zero n)]
        rfl⟩)⟩⟩,
     fun ⟨h₁, h₂⟩ ↦ inferInstance⟩
  unfold ringMobius
  by_cases h1 : IsReduced R₁ <;> by_cases h2 : IsReduced R₂
  · have h12 : IsReduced (R₁ × R₂) := hred.mpr ⟨h1, h2⟩
    rw [ite_eq_left h12, ite_eq_left h1, ite_eq_left h2,
      Nat.card_congr (maximalSpectrumProdEquiv R₁ R₂), Nat.card_sum, pow_add]
  · have h12 : ¬ IsReduced (R₁ × R₂) := fun h ↦ h2 (hred.mp h).2
    rw [ite_eq_right h12, ite_eq_right h2, mul_zero]
  · have h12 : ¬ IsReduced (R₁ × R₂) := fun h ↦ h1 (hred.mp h).1
    rw [ite_eq_right h12, ite_eq_right h1, zero_mul]
  · have h12 : ¬ IsReduced (R₁ × R₂) := fun h ↦ h1 (hred.mp h).1
    rw [ite_eq_right h12, ite_eq_right h1, zero_mul]

/-- Multiplicativity of `ringMobius` over finite indexed products: `μ(∏ i, R i) = ∏ i, μ(R i)`. -/
theorem ringMobius_pi.{u, v} {ι : Type u} [Fintype ι] (R : ι → Type v)
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] :
    ringMobius (∀ i, R i) = ∏ i : ι, ringMobius (R i) := by
  classical
  let P : Type u → Prop := fun α ↦ [Fintype α] → ∀ {A : α → Type v} [∀ i, CommRing (A i)]
    [∀ i, Finite (A i)], ringMobius (∀ i, A i) = ∏ i : α, ringMobius (A i)
  refine (Finite.induction_empty_option (P := P) ?_ ?_ ?_ ι)
  · intro α β e ih _ A _ _
    have : Fintype α := Fintype.ofEquiv β e.symm
    rw [ringEquiv_ringMobius (RingEquiv.piCongrLeft A e).symm, ih,
      Fintype.prod_equiv e (fun i ↦ ringMobius (A (e i))) (fun j ↦ ringMobius (A j))
        fun _ ↦ rfl]
  · intro _ A _ _
    simp [ringMobius_of_subsingleton]
  · intro α _ ih _ A _ _
    have : Fintype α := Fintype.ofInjective Option.some (Option.some_injective α)
    rw [ringEquiv_ringMobius RingEquiv.piOptionEquivProd, ringMobius_prod, ih,
      ← Fintype.prod_option fun i ↦ ringMobius (A i)]
    congr 1
    ext x
    simp

end TotientAndMobius

/-! ### Generalized Ramanujan Sums and Closed Formula -/

section GeneralizedRamanujan

/-- The **generalized Ramanujan sum** `c_ψ(g, R) = ∑ a ∈ Rˣ, χ_g(a)` attached to a
`ZMod n`-linear functional `ψ : R →ₗ[ZMod n] ZMod n` and `g : R`. -/
noncomputable def ramanujanSum {n : ℕ} [NeZero n] {R : Type*} [CommRing R] [Finite R]
    [Algebra (ZMod n) R] (ψ : R →ₗ[ZMod n] ZMod n) (g : R) : ℂ :=
  ∑ a ∈ (Set.toFinite (Set.univ : Set Rˣ)).toFinset, frobTwistChar ψ g a.1

/-- Definitional sum formula for `ramanujanSum` with respect to an arbitrary `Fintype Rˣ`. -/
theorem ramanujanSum_def {n : ℕ} [NeZero n] {R : Type*} [CommRing R] [Finite R]
    [Algebra (ZMod n) R] (ψ : R →ₗ[ZMod n] ZMod n) (g : R) [Fintype Rˣ] :
    ramanujanSum ψ g = ∑ a : Rˣ, frobTwistChar ψ g a.1 := by
  unfold ramanujanSum
  exact Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl

/-- The intrinsic (`ψ`-independent) integer Ramanujan sum formula
`c(g, R) = (φ(R) / φ(R ⧸ Ann_R(g))) * μ(R ⧸ Ann_R(g))`. -/
noncomputable def ringRamanujanSum (R : Type*) [CommRing R] [Finite R] (g : R) : ℤ :=
  let I : Ideal R := (Ideal.span ({g} : Set R)).annihilator
  have : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  ((ringTotient R / ringTotient (R ⧸ I) : ℕ) : ℤ) * ringMobius (R ⧸ I)

/-- Definitional formula for `ringRamanujanSum`. -/
theorem ringRamanujanSum_def (R : Type*) [CommRing R] [Finite R] (g : R) :
    ringRamanujanSum R g =
      let I : Ideal R := (Ideal.span ({g} : Set R)).annihilator
      have : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
      ((ringTotient R / ringTotient (R ⧸ I) : ℕ) : ℤ) * ringMobius (R ⧸ I) :=
  (rfl)

private theorem sum_units_eq_ringMobius_of_isLocalRing {S : Type*} [CommRing S] [Finite S]
    [IsLocalRing S] (χ : AddChar S ℂ)
    (hχ : ∀ J : Ideal S, (∀ x ∈ J, χ x = 1) → J = ⊥) :
    ∑ u ∈ (Set.toFinite (Set.univ : Set Sˣ)).toFinset, χ u.1 = (ringMobius S : ℂ) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype Sˣ := Fintype.ofFinite Sˣ
  have hsum_u : ∑ u ∈ (Set.toFinite (Set.univ : Set Sˣ)).toFinset, χ u.1 =
      ∑ u : Sˣ, χ u.1 :=
    Finset.sum_congr (by ext u; simp) fun _ _ ↦ rfl
  rw [hsum_u, ringMobius_local_iff]
  have hχ_ne : χ ≠ 0 := by
    intro h0
    have htop : (⊤ : Ideal S) = ⊥ := hχ ⊤ fun x _ ↦ by simp [h0]
    exact top_ne_bot htop
  have htot : ∑ x : S, χ x = 0 := by
    rw [AddChar.sum_eq_ite, ite_eq_right hχ_ne]
  by_cases hF : IsField S
  · rw [ite_eq_left hF, Int.cast_neg, Int.cast_one]
    let _ : Field S := hF.toField
    have hsplit : ∑ x : S, χ x = χ 0 + ∑ u : Sˣ, χ u.1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : S))]
      congr 1
      symm
      refine Finset.sum_bij (M := ℂ) (s := (Finset.univ : Finset Sˣ))
        (t := Finset.univ.erase (0 : S)) (fun u _ ↦ (u : S)) ?_ ?_ ?_ ?_
      · intro u _
        exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
      · intro u₁ _ u₂ _ h
        exact Units.ext h
      · intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        exact ⟨Units.mk0 x hx0, Finset.mem_univ _, Units.val_mk0 hx0⟩
      · intro _ _
        rfl
    rw [htot, AddChar.map_zero_eq_one] at hsplit
    linear_combination -hsplit
  · rw [ite_eq_right hF, Int.cast_zero]
    let 𝔪 := IsLocalRing.maximalIdeal S
    have h𝔪_ne : 𝔪 ≠ ⊥ := mt IsLocalRing.isField_iff_maximalIdeal_eq.mpr hF
    let χ𝔪 : AddChar 𝔪.toAddSubgroup ℂ := χ.compAddMonoidHom 𝔪.toAddSubgroup.subtype
    have hχ𝔪_ne : χ𝔪 ≠ 0 := by
      intro h0
      apply h𝔪_ne
      refine hχ 𝔪 fun x hx ↦ ?_
      exact DFunLike.congr_fun h0 ⟨x, hx⟩
    have hsum_𝔪 : ∑ x ∈ Finset.univ.filter (· ∈ 𝔪), χ x = 0 := by
      have h1 : ∑ x ∈ Finset.univ.filter (· ∈ 𝔪), χ x = ∑ y : 𝔪.toAddSubgroup, χ𝔪 y := by
        refine Finset.sum_bij (fun (x : S) (hx : x ∈ Finset.univ.filter (· ∈ 𝔪)) ↦
            (⟨x, (Finset.mem_filter.mp hx).2⟩ : 𝔪.toAddSubgroup)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
        · intro y _
          exact ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩
        · intro _ _; rfl
      rw [h1, AddChar.sum_eq_ite, ite_eq_right hχ𝔪_ne]
    have hsplit : ∑ x : S, χ x = (∑ u : Sˣ, χ u.1) + ∑ x ∈ Finset.univ.filter (· ∈ 𝔪), χ x := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ 𝔪), add_comm]
      congr 1
      symm
      refine Finset.sum_bij (s := (Finset.univ : Finset Sˣ))
        (t := Finset.univ.filter (fun x : S ↦ x ∉ 𝔪)) (fun u _ ↦ (u : S)) ?_ ?_ ?_ ?_
      · intro u _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          IsLocalRing.notMem_maximalIdeal.mpr u.isUnit⟩
      · intro u₁ _ u₂ _ h
        exact Units.ext h
      · intro x hx
        have hxu : IsUnit x := IsLocalRing.notMem_maximalIdeal.mp (Finset.mem_filter.mp hx).2
        exact ⟨hxu.unit, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [htot, hsum_𝔪, add_zero] at hsplit
    exact hsplit.symm

private theorem sum_units_eq_ringMobius {S : Type*} [CommRing S] [Finite S]
    (χ : AddChar S ℂ) (hχ : ∀ J : Ideal S, (∀ x ∈ J, χ x = 1) → J = ⊥) :
    ∑ u ∈ (Set.toFinite (Set.univ : Set Sˣ)).toFinset, χ u.1 = (ringMobius S : ℂ) := by
  classical
  let _ : Fintype (MaximalSpectrum S) := Fintype.ofFinite (MaximalSpectrum S)
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_nilradical (R := S)
  have hk_succ : nilradical S ^ (k + 1) = ⊥ := by
    rw [pow_succ, hk, zero_mul, Ideal.zero_eq_bot]
  let A : MaximalSpectrum S → Type _ := fun m ↦ S ⧸ m.asIdeal ^ (k + 1)
  have : ∀ m : MaximalSpectrum S, Finite (A m) := fun _ ↦
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have hloc : ∀ m : MaximalSpectrum S, IsLocalRing (A m) := fun m ↦ by
    let _ : m.asIdeal.IsMaximal := m.isMaximal
    exact Ideal.isLocalRing_quotient_pow_of_isMaximal m.asIdeal (k + 1) (Nat.succ_ne_zero k)
  let e : S ≃+* ∀ m : MaximalSpectrum S, A m :=
    ((RingEquiv.quotientBot S).symm.trans (Ideal.quotEquivOfEq hk_succ.symm)).trans
      (IsArtinianRing.quotNilradicalPowEquivPi S (k + 1)).toRingEquiv
  let χA : AddChar (∀ m : MaximalSpectrum S, A m) ℂ := χ.compAddMonoidHom e.symm.toAddMonoidHom
  let χm : ∀ m : MaximalSpectrum S, AddChar (A m) ℂ := fun m ↦
    χA.compAddMonoidHom (AddMonoidHom.single A m)
  have hχA_prod : ∀ x : ∀ m : MaximalSpectrum S, A m,
      χA x = ∏ m : MaximalSpectrum S, χm m (x m) := by
    intro x
    have hfin : ∀ s : Finset (MaximalSpectrum S),
        χA (∑ m ∈ s, Pi.single m (x m)) = ∏ m ∈ s, χm m (x m) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [AddChar.map_zero_eq_one]
      | @insert m s hm ih =>
        rw [Finset.sum_insert hm, AddChar.map_add_eq_mul, ih, Finset.prod_insert hm]
        rfl
    have hx : x = ∑ m : MaximalSpectrum S, Pi.single m (x m) := (Finset.univ_sum_single x).symm
    rw [← hfin Finset.univ, ← hx]
  have hχm_nondeg : ∀ m : MaximalSpectrum S, ∀ J : Ideal (A m), (∀ y ∈ J, χm m y = 1) → J = ⊥ := by
    intro m J hJ
    let J' : Ideal (∀ i : MaximalSpectrum S, A i) :=
      { carrier := { x | x m ∈ J ∧ ∀ j ≠ m, x j = 0 }
        add_mem' := fun hx hy ↦ ⟨J.add_mem hx.1 hy.1, fun j hj ↦ by
          simp [hx.2 j hj, hy.2 j hj]⟩
        zero_mem' := ⟨J.zero_mem, fun _ _ ↦ rfl⟩
        smul_mem' := fun r x hx ↦ ⟨J.smul_mem (r m) hx.1, fun j hj ↦ by
          simp [hx.2 j hj]⟩ }
    let I : Ideal S := J'.comap e.toRingHom
    have hI : I = ⊥ := by
      refine hχ I fun s hs ↦ ?_
      have hes : e s ∈ J' := hs
      have hsingle : e s = Pi.single m (e s m) := by
        ext j
        by_cases hjm : j = m
        · subst hjm; simp
        · simp [hjm, hes.2 j hjm]
      have h1 : χm m (e s m) = 1 := hJ (e s m) hes.1
      have h2 : χA (e s) = 1 := by
        rw [hsingle]
        exact h1
      simpa [χA] using h2
    ext y
    simp only [Ideal.mem_bot]
    refine ⟨fun hy ↦ ?_, fun hy0 ↦ hy0 ▸ J.zero_mem⟩
    let x : ∀ i : MaximalSpectrum S, A i := Pi.single m y
    have hxJ' : x ∈ J' := ⟨by simpa [x] using hy, fun j hj ↦ by simp [x, hj]⟩
    have hesymm : e.symm x ∈ I := by
      change e (e.symm x) ∈ J'
      rwa [e.apply_symm_apply]
    rw [hI, Ideal.mem_bot] at hesymm
    have hx0 : x = 0 := by
      simpa using congrArg e hesymm
    exact Pi.single_eq_same m y ▸ congrFun hx0 m
  let _ : Fintype Sˣ := Fintype.ofFinite Sˣ
  let _ : ∀ m : MaximalSpectrum S, Fintype (A m)ˣ := fun _ ↦ Fintype.ofFinite _
  let φ : Sˣ ≃ ∀ m : MaximalSpectrum S, (A m)ˣ :=
    (Units.mapEquiv e.toMulEquiv).toEquiv.trans MulEquiv.piUnits.toEquiv
  have h1 : ∑ u ∈ (Set.toFinite (Set.univ : Set Sˣ)).toFinset, χ u.1 =
      ∑ u : Sˣ, χ u.1 :=
    Finset.sum_congr (by ext u; simp) fun _ _ ↦ rfl
  have hsum_φ : ∑ u : Sˣ, χ u.1 = ∑ w : ∀ m : MaximalSpectrum S, (A m)ˣ,
      ∏ m : MaximalSpectrum S, χm m (w m).1 := by
    refine Fintype.sum_bijective φ φ.bijective _ _ fun u ↦ ?_
    change χ u.1 = ∏ m : MaximalSpectrum S, χm m ((e u.1) m)
    rw [← hχA_prod]
    simp [χA]
  rw [h1, hsum_φ, ← Fintype.prod_sum (fun m (w : (A m)ˣ) ↦ χm m w.1),
    ringEquiv_ringMobius e, ringMobius_pi, Int.cast_prod]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  have hloc_m := sum_units_eq_ringMobius_of_isLocalRing (χm m) (hχm_nondeg m)
  have hfin_m : ∑ w ∈ (Set.toFinite (Set.univ : Set (A m)ˣ)).toFinset, χm m w.1 =
      ∑ w : (A m)ˣ, χm m w.1 :=
    Finset.sum_congr (by ext w; simp) fun _ _ ↦ rfl
  rwa [← hfin_m]

/-- **Closed formula for generalized Ramanujan sums**: for any non-degenerate `ZMod n`-linear
functional `ψ : R →ₗ[ZMod n] ZMod n` and `g : R`,
`c_ψ(g, R) = (φ(R) / φ(R ⧸ Ann_R(g))) * μ(R ⧸ Ann_R(g))`. In particular, `c_ψ(g, R)` is
independent of `ψ`. -/
theorem ramanujanSum_eq_ringRamanujanSum {n : ℕ} [NeZero n] {R : Type*} [CommRing R] [Finite R]
    [Algebra (ZMod n) R] {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNondegFunctional ψ) (g : R) :
    ramanujanSum ψ g = (ringRamanujanSum R g : ℂ) := by
  classical
  let I : Ideal R := (Ideal.span ({g} : Set R)).annihilator
  have : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have hgI : ∀ r ∈ I, g * r = 0 := fun r hr ↦ by
    simpa [I, Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm] using hr
  let χbar : AddChar (R ⧸ I) ℂ :=
    { toFun := Quotient.lift (fun r : R ↦ frobTwistChar ψ g r) fun r₁ r₂ hrel ↦ by
        have hsub : r₁ - r₂ ∈ I := Ideal.Quotient.eq.mp (Quotient.sound hrel)
        have h0 : g * (r₁ - r₂) = 0 := hgI (r₁ - r₂) hsub
        have heq : g * r₁ = g * r₂ := sub_eq_zero.mp (by rw [← mul_sub, h0])
        simp [frobTwistChar_apply, heq]
      map_zero_eq_one' := by
        change frobTwistChar ψ g 0 = 1
        simp
      map_add_eq_mul' := fun x y ↦ by
        obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective y
        change frobTwistChar ψ g (r₁ + r₂) = frobTwistChar ψ g r₁ * frobTwistChar ψ g r₂
        simp [AddChar.map_add_eq_mul] }
  have hχbar_nondeg : ∀ J : Ideal (R ⧸ I), (∀ y ∈ J, χbar y = 1) → J = ⊥ := by
    intro J hJ
    let J' : Ideal R := J.comap (Ideal.Quotient.mk I)
    have hJ' : ∀ x ∈ J', x ∈ I := fun x hx ↦ by
      rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm]
      refine hψ.eq_zero_of_forall_mul_eq_zero fun r ↦ ?_
      have hrx : r * x ∈ J' := J'.mul_mem_left r hx
      have h1 : χbar (Ideal.Quotient.mk I (r * x)) = 1 := hJ _ hrx
      change frobTwistChar ψ g (r * x) = 1 at h1
      rw [frobTwistChar_apply, frobAddChar_apply] at h1
      have h0 : ψ (g * (r * x)) = 0 := (zmodPrimAddChar_eq_one_iff n _).mp h1
      have h0' : ψ ((g * x) * r) = 0 := by
        convert h0 using 2
        ring
      exact h0'
    ext y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun hy ↦ hJ' x hy, fun hx ↦ by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact J.zero_mem⟩
  let f : Rˣ →* (R ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I).toMonoidHom
  have hsurj : Function.Surjective f := unitsMap_quotientMk_surjective I
  let _ : Fintype Rˣ := Fintype.ofFinite Rˣ
  let _ : Fintype (R ⧸ I)ˣ := Fintype.ofFinite (R ⧸ I)ˣ
  have hfib_card : ∀ u : (R ⧸ I)ˣ,
      (Finset.univ.filter fun a : Rˣ ↦ f a = u).card = ringTotient R / ringTotient (R ⧸ I) := by
    intro u
    obtain ⟨a₀, rfl⟩ := hsurj u
    have hbij : (Finset.univ.filter fun a : Rˣ ↦ f a = f a₀).card = Nat.card f.ker := by
      rw [Nat.card_eq_fintype_card]
      refine Finset.card_bij (fun (a : Rˣ) (ha : a ∈ Finset.univ.filter fun a : Rˣ ↦ f a = f a₀) ↦
          (⟨a₀⁻¹ * a, by
            rw [MonoidHom.mem_ker, map_mul, map_inv, (Finset.mem_filter.mp ha).2,
              inv_mul_cancel]⟩ : f.ker)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ _ a₂ _ h
        exact mul_left_cancel (congrArg Subtype.val h)
      · intro k _
        refine ⟨a₀ * k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [map_mul, k.2, mul_one]
        · ext; simp [← mul_assoc]
    have htot : ringTotient R = ringTotient (R ⧸ I) * Nat.card f.ker := by
      rw [ringTotient_def, ringTotient_def,
        ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv,
        ← Subgroup.index_eq_card]
      exact (Subgroup.index_mul_card f.ker).symm
    rw [hbij, htot, Nat.mul_div_cancel_left _ (ringTotient_pos (R ⧸ I))]
  rw [ramanujanSum_def, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := f)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hfiber_sum : ∀ u : (R ⧸ I)ˣ,
      ∑ a ∈ Finset.univ.filter (fun a : Rˣ ↦ f a = u), frobTwistChar ψ g a.1 =
        ((ringTotient R / ringTotient (R ⧸ I) : ℕ) : ℂ) * χbar u.1 := fun u ↦ by
    have hconst : ∀ a ∈ Finset.univ.filter (fun a : Rˣ ↦ f a = u),
        frobTwistChar ψ g a.1 = χbar u.1 := fun a ha ↦ by
      have hfa : Ideal.Quotient.mk I a.1 = u.1 := congrArg Units.val (Finset.mem_filter.mp ha).2
      rw [← hfa]
      rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib_card u]
  simp_rw [hfiber_sum, ← Finset.mul_sum]
  have hsum_bar := sum_units_eq_ringMobius χbar hχbar_nondeg
  have hfin_bar : ∑ u ∈ (Set.toFinite (Set.univ : Set (R ⧸ I)ˣ)).toFinset, χbar u.1 =
      ∑ u : (R ⧸ I)ˣ, χbar u.1 :=
    Finset.sum_congr (by ext u; simp) fun _ _ ↦ rfl
  rw [← hfin_bar, hsum_bar, ringRamanujanSum_def]
  dsimp only [I]
  simp only [Int.cast_mul, Int.cast_natCast]

/-- `ringRamanujanSum` at `1` equals `ringMobius R`. -/
@[simp]
theorem ringRamanujanSum_one (R : Type*) [CommRing R] [Finite R] :
    ringRamanujanSum R 1 = ringMobius R := by
  have hann : (Ideal.span ({(1 : R)} : Set R)).annihilator = ⊥ := by
    ext x
    simp only [Submodule.mem_annihilator_span_singleton, Ideal.mem_bot, smul_eq_mul]
    exact ⟨fun h ↦ by simpa using h, fun h ↦ by simp [h]⟩
  have : Finite (R ⧸ (Ideal.span ({(1 : R)} : Set R)).annihilator) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have e : R ⧸ (Ideal.span ({(1 : R)} : Set R)).annihilator ≃+* R :=
    (Ideal.quotEquivOfEq hann).trans (RingEquiv.quotientBot R)
  rw [ringRamanujanSum_def]
  dsimp only
  rw [ringEquiv_ringTotient e, ringEquiv_ringMobius e,
    Nat.div_self (ringTotient_pos R), Nat.cast_one, one_mul]

/-- `ringRamanujanSum` at `0` equals `ringTotient R`. -/
@[simp]
theorem ringRamanujanSum_zero (R : Type*) [CommRing R] [Finite R] :
    ringRamanujanSum R 0 = (ringTotient R : ℤ) := by
  have hann : (Ideal.span ({(0 : R)} : Set R)).annihilator = ⊤ := by
    ext x
    simp [Submodule.mem_annihilator]
  have : Finite (R ⧸ (Ideal.span ({(0 : R)} : Set R)).annihilator) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : Subsingleton (R ⧸ (Ideal.span ({(0 : R)} : Set R)).annihilator) := by
    rw [hann]
    infer_instance
  rw [ringRamanujanSum_def]
  dsimp only
  have htot1 : ringTotient (R ⧸ (Ideal.span ({(0 : R)} : Set R)).annihilator) = 1 := by
    rw [ringTotient_def, Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, inferInstance⟩
  rw [htot1, Nat.div_one, ringMobius_of_subsingleton, mul_one]

/-- Multiplicativity of `ringRamanujanSum` over binary products:
`c((r₁, r₂), R₁ × R₂) = c(r₁, R₁) * c(r₂, R₂)`. -/
theorem ringRamanujanSum_prod (R₁ R₂ : Type*) [CommRing R₁] [Finite R₁]
    [CommRing R₂] [Finite R₂] (r₁ : R₁) (r₂ : R₂) :
    ringRamanujanSum (R₁ × R₂) (r₁, r₂) =
      ringRamanujanSum R₁ r₁ * ringRamanujanSum R₂ r₂ := by
  let I₁ : Ideal R₁ := (Ideal.span ({r₁} : Set R₁)).annihilator
  let I₂ : Ideal R₂ := (Ideal.span ({r₂} : Set R₂)).annihilator
  let I : Ideal (R₁ × R₂) := (Ideal.span ({(r₁, r₂)} : Set (R₁ × R₂))).annihilator
  have : Finite (R₁ ⧸ I₁) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : Finite (R₂ ⧸ I₂) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : Finite ((R₁ × R₂) ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have hI : I = I₁.prod I₂ := by
    ext ⟨x₁, x₂⟩
    simp only [I, I₁, I₂, Submodule.mem_annihilator_span_singleton, Ideal.mem_prod, smul_eq_mul,
      Prod.mk_mul_mk, Prod.mk_eq_zero]
  let φ : R₁ × R₂ →+* (R₁ ⧸ I₁) × (R₂ ⧸ I₂) :=
    RingHom.prodMap (Ideal.Quotient.mk I₁) (Ideal.Quotient.mk I₂)
  have hker : RingHom.ker φ = I := by
    ext ⟨x₁, x₂⟩
    simp [φ, hI, Ideal.mem_prod]
  have hsurj : Function.Surjective φ :=
    Prod.map_surjective.mpr ⟨Ideal.Quotient.mk_surjective, Ideal.Quotient.mk_surjective⟩
  let e : (R₁ × R₂) ⧸ I ≃+* (R₁ ⧸ I₁) × (R₂ ⧸ I₂) :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  change ((ringTotient (R₁ × R₂) / ringTotient ((R₁ × R₂) ⧸ I) : ℕ) : ℤ) *
      ringMobius ((R₁ × R₂) ⧸ I) =
    (((ringTotient R₁ / ringTotient (R₁ ⧸ I₁) : ℕ) : ℤ) * ringMobius (R₁ ⧸ I₁)) *
      (((ringTotient R₂ / ringTotient (R₂ ⧸ I₂) : ℕ) : ℤ) * ringMobius (R₂ ⧸ I₂))
  rw [ringEquiv_ringTotient e, ringEquiv_ringMobius e, ringTotient_prod, ringTotient_prod,
    ringMobius_prod, Nat.mul_div_mul_comm (ringTotient_quotient_dvd I₁)
      (ringTotient_quotient_dvd I₂), Nat.cast_mul]
  ring

end GeneralizedRamanujan

/-! ### Unit-Orbit Supercharacter Theory on Finite Frobenius Rings -/

section UnitSupercharacter

/-- The orbit equivalence relation on a commutative ring `R` induced by multiplication by `Rˣ`. -/
def unitOrbitSetoid (R : Type*) [CommRing R] : Setoid R :=
  MulAction.orbitRel Rˣ R

/-- The partition `mathcal{K} = {K_1, ..., K_m}` of `R` into `Rˣ`-orbits (associate classes). -/
def unitSuperclasses (R : Type*) [CommRing R] : Set (Set R) :=
  Setoid.classes (unitOrbitSetoid R)

/-- `unitSuperclasses R` is a set-partition of `R`. -/
theorem isPartition_unitSuperclasses (R : Type*) [CommRing R] :
    Setoid.IsPartition (unitSuperclasses R) :=
  Setoid.isPartition_classes (unitOrbitSetoid R)

/-- `unitSuperclasses R` is finite when `R` is finite. -/
instance instFiniteUnitSuperclasses (R : Type*) [CommRing R] [Finite R] :
    Finite (unitSuperclasses R) :=
  Subtype.finite

/-- The number `τ(R) = |mathcal{K}|` of `Rˣ`-orbits on a finite commutative ring `R`. -/
noncomputable def numUnitOrbits (R : Type*) [CommRing R] : ℕ :=
  Nat.card (unitSuperclasses R)

/-- Definitional formula for `numUnitOrbits`. -/
theorem numUnitOrbits_def (R : Type*) [CommRing R] :
    numUnitOrbits R = Nat.card (unitSuperclasses R) :=
  (rfl)

/-- Every `Rˣ`-orbit `MulAction.orbit Rˣ g` belongs to `unitSuperclasses R`. -/
theorem orbit_mem_unitSuperclasses (R : Type*) [CommRing R] (g : R) :
    MulAction.orbit Rˣ g ∈ unitSuperclasses R :=
  ⟨g, rfl⟩

/-- The unit group `Rˣ` (as a subset of `R`) belongs to `unitSuperclasses R`. -/
theorem range_units_mem_unitSuperclasses (R : Type*) [CommRing R] :
    Set.range (Units.val : Rˣ → R) ∈ unitSuperclasses R := by
  refine ⟨1, ?_⟩
  ext x
  change (∃ y : Rˣ, (y : R) = x) ↔ x ∈ MulAction.orbit Rˣ (1 : R)
  simp [MulAction.mem_orbit_iff, Units.smul_def]

/-- The singleton `{0}` belongs to `unitSuperclasses R`. -/
theorem singleton_zero_mem_unitSuperclasses (R : Type*) [CommRing R] :
    ({0} : Set R) ∈ unitSuperclasses R := by
  refine ⟨0, ?_⟩
  ext x
  change x = 0 ↔ x ∈ MulAction.orbit Rˣ (0 : R)
  simp [MulAction.mem_orbit_iff, eq_comm]

/-- Cardinality of the unit orbit `K_g = Rˣ • g` equals `φ(R ⧸ Ann_R(g))`. -/
theorem card_unitOrbit_eq {R : Type*} [CommRing R] [Finite R] (g : R) :
    let I : Ideal R := (Ideal.span ({g} : Set R)).annihilator
    have : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    Nat.card (MulAction.orbit Rˣ g) = ringTotient (R ⧸ I) := by
  dsimp only
  let I : Ideal R := (Ideal.span ({g} : Set R)).annihilator
  have : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  let f : Rˣ →* (R ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I).toMonoidHom
  have hsurj : Function.Surjective f := unitsMap_quotientMk_surjective I
  have hstab : MulAction.stabilizer Rˣ g = f.ker := by
    ext u
    simp only [MulAction.mem_stabilizer_iff, Units.smul_def, MonoidHom.mem_ker, Units.ext_iff,
      Units.val_one, I, smul_eq_mul]
    change (u : R) * g = g ↔ Ideal.Quotient.mk I (u : R) = Ideal.Quotient.mk I 1
    rw [Ideal.Quotient.eq, Submodule.mem_annihilator_span_singleton, smul_eq_mul, sub_mul, one_mul,
      sub_eq_zero, mul_comm]
  have horb : Nat.card (MulAction.orbit Rˣ g) = Nat.card (Rˣ ⧸ f.ker) := by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer Rˣ g), hstab]
  rw [horb, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv,
    ringTotient_def]

/-- The dual character blocks `mathcal{X} = {X_1, ..., X_m}` where `X_i = {χ_g | g ∈ K_i}`. -/
noncomputable def unitSupercharBlocks {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [Algebra (ZMod n) R] (ψ : R →ₗ[ZMod n] ZMod n) : Set (Set (AddChar R ℂ)) :=
  (Set.image (frobTwistChar ψ)) '' unitSuperclasses R

/-- Every block `X_g = {χ_x | x ∈ Rˣ • g}` belongs to `unitSupercharBlocks ψ`. -/
theorem image_orbit_mem_unitSupercharBlocks {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [Algebra (ZMod n) R] (ψ : R →ₗ[ZMod n] ZMod n) (g : R) :
    (frobTwistChar ψ) '' MulAction.orbit Rˣ g ∈ unitSupercharBlocks ψ :=
  ⟨MulAction.orbit Rˣ g, orbit_mem_unitSuperclasses R g, rfl⟩

/-- Cardinality of `X_g = {χ_x | x ∈ Rˣ • g}` equals `φ(R ⧸ Ann_R(g))` when `ψ` is
non-degenerate. -/
theorem card_unitSupercharBlock_eq {n : ℕ} [NeZero n] {R : Type*} [CommRing R] [Finite R]
    [Algebra (ZMod n) R] {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNondegFunctional ψ) (g : R) :
    let I : Ideal R := (Ideal.span ({g} : Set R)).annihilator
    have : Finite (R ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    Nat.card ((frobTwistChar ψ) '' MulAction.orbit Rˣ g) = ringTotient (R ⧸ I) := by
  dsimp only
  have : Finite (R ⧸ (Ideal.span ({g} : Set R)).annihilator) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  rw [Nat.card_congr (Equiv.Set.image (frobTwistChar ψ) (MulAction.orbit Rˣ g)
    (frobTwistChar_injective hψ)).symm, card_unitOrbit_eq]

private theorem isPartition_unitSupercharBlocks {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [Finite R] [Algebra (ZMod n) R] {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNondegFunctional ψ) :
    Setoid.IsPartition (unitSupercharBlocks ψ) := by
  have hpart := Setoid.isPartition_classes (unitOrbitSetoid R)
  have hinj := frobTwistChar_injective hψ
  have hsurj := (frobTwistAddEquiv hψ).surjective
  refine ⟨?_, fun χ ↦ ?_⟩
  · rintro ⟨K, hK, hem⟩
    apply hpart.1
    have hKemp : K = ∅ := Set.image_eq_empty.mp hem
    rwa [← hKemp]
  · obtain ⟨g, rfl⟩ := hsurj χ
    obtain ⟨K, ⟨hK, hgK⟩, huniq⟩ := hpart.2 g
    refine ⟨(frobTwistChar ψ) '' K, ⟨⟨K, hK, rfl⟩, ⟨g, hgK, (frobTwistAddEquiv_apply hψ g).symm⟩⟩,
      ?_⟩
    rintro X ⟨⟨L, hL, rfl⟩, ⟨y, hyL, hy⟩⟩
    rw [frobTwistAddEquiv_apply] at hy
    have hy_eq : y = g := hinj hy
    subst hy_eq
    exact congrArg (Set.image (frobTwistChar ψ)) (huniq L ⟨hL, hyL⟩)

private theorem frobTwistChar_smul_apply {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [Algebra (ZMod n) R] (ψ : R →ₗ[ZMod n] ZMod n) (u : Rˣ) (r g : R) :
    frobTwistChar ψ (u • r) g = frobTwistChar ψ r (u • g) := by
  simp only [frobTwistChar_apply, Units.smul_def, smul_eq_mul]
  rw [mul_comm (u : R) r, mul_assoc]

/-- The **unit-orbit supercharacter theory** `(mathcal{K}, mathcal{X})` on `(R, +)` associated
to `Rˣ` for a finite commutative Frobenius ring `R` with non-degenerate functional `ψ`. -/
noncomputable def unitSupercharacterTheory {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [Finite R] [Algebra (ZMod n) R] {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNondegFunctional ψ) :
    AddSupercharacterTheory R where
  superclasses := unitSuperclasses R
  supercharBlocks := unitSupercharBlocks ψ
  isPartition_superclasses := Setoid.isPartition_classes (unitOrbitSetoid R)
  isPartition_supercharBlocks := isPartition_unitSupercharBlocks hψ
  singleton_zero_mem_superclasses := singleton_zero_mem_unitSuperclasses R
  card_supercharBlocks_eq_card_superclasses := by
    have hinj_img : Function.Injective (Set.image (frobTwistChar ψ)) :=
      Set.image_injective.mpr (frobTwistChar_injective hψ)
    exact Nat.card_congr (Equiv.Set.image (Set.image (frobTwistChar ψ)) (unitSuperclasses R)
      hinj_img).symm
  constant_on_superclasses := by
    classical
    rintro _ ⟨K₀, ⟨r₀, rfl⟩, rfl⟩ _ ⟨g₀, rfl⟩ g hg h hh
    obtain ⟨u₁, rfl⟩ := hg
    obtain ⟨u₂, rfl⟩ := hh
    suffices h1 : ∀ u : Rˣ,
        addSupercharacter ((frobTwistChar ψ) '' MulAction.orbit Rˣ r₀) (u • g₀) =
          addSupercharacter ((frobTwistChar ψ) '' MulAction.orbit Rˣ r₀) g₀ from
      (h1 u₁).trans (h1 u₂).symm
    intro u
    let _ : Fintype ((frobTwistChar ψ) '' MulAction.orbit Rˣ r₀) := Fintype.ofFinite _
    let _ : Fintype (MulAction.orbit Rˣ r₀) := Fintype.ofFinite _
    rw [addSupercharacter_def, addSupercharacter_def]
    refine Finset.sum_bij
      (fun (χ : AddChar R ℂ) (hχ : χ ∈ ((frobTwistChar ψ) '' MulAction.orbit Rˣ r₀).toFinset) ↦
        frobTwistChar ψ (u • ((Set.mem_image _ _ _).mp (Set.mem_toFinset.mp hχ)).choose))
      ?_ ?_ ?_ ?_
    · intro χ hχ
      have hspec := ((Set.mem_image _ _ _).mp (Set.mem_toFinset.mp hχ)).choose_spec
      rw [Set.mem_toFinset]
      refine ⟨u • _, ?_, rfl⟩
      obtain ⟨v, hv⟩ := hspec.1
      exact ⟨u * v, by dsimp only at hv ⊢; rw [mul_smul, hv]⟩
    · intro χ₁ hχ₁ χ₂ hχ₂ heq
      have hs₁ := ((Set.mem_image _ _ _).mp (Set.mem_toFinset.mp hχ₁)).choose_spec
      have hs₂ := ((Set.mem_image _ _ _).mp (Set.mem_toFinset.mp hχ₂)).choose_spec
      have hr : u • _ = u • _ := frobTwistChar_injective hψ heq
      rw [← hs₁.2, ← hs₂.2, MulAction.injective u hr]
    · intro χ hχ
      rcases (Set.mem_toFinset.mp hχ) with ⟨r, hr, rfl⟩
      have huinv_mem : frobTwistChar ψ (u⁻¹ • r) ∈
          ((frobTwistChar ψ) '' MulAction.orbit Rˣ r₀).toFinset := by
        rw [Set.mem_toFinset]
        obtain ⟨v, rfl⟩ := hr
        exact ⟨(u⁻¹ * v) • r₀, ⟨u⁻¹ * v, rfl⟩, by rw [mul_smul]⟩
      refine ⟨frobTwistChar ψ (u⁻¹ • r), huinv_mem, ?_⟩
      have hch := ((Set.mem_image _ _ _).mp (Set.mem_toFinset.mp huinv_mem)).choose_spec.2
      have hch_eq := frobTwistChar_injective hψ hch
      rw [hch_eq, smul_smul, mul_inv_cancel, one_smul]
    · intro χ hχ
      have hs := ((Set.mem_image _ _ _).mp (Set.mem_toFinset.mp hχ)).choose_spec
      rw [frobTwistChar_smul_apply]
      exact (DFunLike.congr_fun hs.2 (u • g₀)).symm

/-- The superclasses of `unitSupercharacterTheory hψ` are `unitSuperclasses R`. -/
@[simp]
theorem unitSupercharacterTheory_superclasses {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [Finite R] [Algebra (ZMod n) R] {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNondegFunctional ψ) :
    (unitSupercharacterTheory hψ).superclasses = unitSuperclasses R :=
  (rfl)

/-- The supercharacter blocks of `unitSupercharacterTheory hψ` are `unitSupercharBlocks ψ`. -/
@[simp]
theorem unitSupercharacterTheory_supercharBlocks {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [Finite R] [Algebra (ZMod n) R] {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNondegFunctional ψ) :
    (unitSupercharacterTheory hψ).supercharBlocks = unitSupercharBlocks ψ :=
  (rfl)

/-- The unit-orbit supercharacter theory satisfies `IsDualConstant`. -/
theorem unitSupercharacterTheory_isDualConstant {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [Finite R] [Algebra (ZMod n) R] {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNondegFunctional ψ) :
    (unitSupercharacterTheory hψ).IsDualConstant := by
  classical
  rw [AddSupercharacterTheory.isDualConstant_iff]
  simp only [unitSupercharacterTheory_superclasses, unitSupercharacterTheory_supercharBlocks]
  rintro _ ⟨K₀, ⟨r₀, rfl⟩, rfl⟩ _ ⟨g₀, rfl⟩ χ₁ hχ₁ χ₂ hχ₂
  rcases hχ₁ with ⟨r₁, ⟨u₁, rfl⟩, rfl⟩
  rcases hχ₂ with ⟨r₂, ⟨u₂, rfl⟩, rfl⟩
  suffices h1 : ∀ u : Rˣ,
      ∑ k ∈ (Set.toFinite (MulAction.orbit Rˣ g₀)).toFinset, frobTwistChar ψ (u • r₀) k =
        ∑ k ∈ (Set.toFinite (MulAction.orbit Rˣ g₀)).toFinset, frobTwistChar ψ r₀ k from
    (h1 u₁).trans (h1 u₂).symm
  intro u
  refine Finset.sum_bij (fun k _ ↦ u • k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Set.Finite.mem_toFinset] at hk ⊢
    obtain ⟨v, rfl⟩ := hk
    exact ⟨u * v, mul_smul u v g₀⟩
  · intro k₁ _ k₂ _ heq
    exact MulAction.injective u heq
  · intro k hk
    rw [Set.Finite.mem_toFinset] at hk
    refine ⟨u⁻¹ • k, (Set.Finite.mem_toFinset _).mpr ?_, by simp⟩
    obtain ⟨v, rfl⟩ := hk
    exact ⟨u⁻¹ * v, mul_smul u⁻¹ v g₀⟩
  · intro k _
    exact frobTwistChar_smul_apply ψ u r₀ k

/-- The unit-orbit supercharacter theory satisfies `IsSymmetric` (`-K = K`). -/
theorem unitSupercharacterTheory_isSymmetric {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [Finite R] [Algebra (ZMod n) R] {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNondegFunctional ψ) :
    (unitSupercharacterTheory hψ).IsSymmetric := by
  rw [AddSupercharacterTheory.isSymmetric_iff]
  simp only [unitSupercharacterTheory_superclasses]
  rintro _ ⟨g₀, rfl⟩ k ⟨u, rfl⟩
  refine ⟨(-1 : Rˣ) * u, ?_⟩
  simp [Units.smul_def]

/-- Connection between generalized Ramanujan sums and dual superclass sums:
`Ω_{Rˣ}(X_g) = c_ψ(g, R)`. -/
theorem dualSuperclassSum_units_eq_ramanujanSum {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [Finite R] [Algebra (ZMod n) R] {ψ : R →ₗ[ZMod n] ZMod n} (hψ : IsNondegFunctional ψ)
    (g : R) :
    (unitSupercharacterTheory hψ).dualSuperclassSum
        ⟨Set.range (Units.val : Rˣ → R),
          unitSupercharacterTheory_superclasses hψ ▸ range_units_mem_unitSuperclasses R⟩
        ⟨(frobTwistChar ψ) '' MulAction.orbit Rˣ g,
          unitSupercharacterTheory_supercharBlocks hψ ▸
            image_orbit_mem_unitSupercharBlocks ψ g⟩ =
      ramanujanSum ψ g := by
  classical
  have hmem : frobTwistChar ψ g ∈ (frobTwistChar ψ) '' MulAction.orbit Rˣ g :=
    ⟨g, MulAction.mem_orbit_self g, rfl⟩
  rw [(unitSupercharacterTheory hψ).dualSuperclassSum_eq_of_mem
    (unitSupercharacterTheory_isDualConstant hψ) _ _ hmem]
  unfold ramanujanSum
  refine Finset.sum_bij
    (fun (r : R) (hr : r ∈ (Set.toFinite (Set.range (Units.val : Rˣ → R))).toFinset) ↦
      (Set.mem_range.mp ((Set.Finite.mem_toFinset _).mp hr)).choose) ?_ ?_ ?_ ?_
  · intro _ _; exact (Set.Finite.mem_toFinset _).mpr (Set.mem_univ _)
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 := (Set.mem_range.mp ((Set.Finite.mem_toFinset _).mp hr₁)).choose_spec
    have h2 := (Set.mem_range.mp ((Set.Finite.mem_toFinset _).mp hr₂)).choose_spec
    rw [← h1, ← h2, heq]
  · intro u _
    have hu : (u : R) ∈ (Set.toFinite (Set.range (Units.val : Rˣ → R))).toFinset :=
      (Set.Finite.mem_toFinset _).mpr ⟨u, rfl⟩
    refine ⟨(u : R), hu, Units.ext ?_⟩
    exact (Set.mem_range.mp ((Set.Finite.mem_toFinset _).mp hu)).choose_spec
  · intro r hr
    have h1 := (Set.mem_range.mp ((Set.Finite.mem_toFinset _).mp hr)).choose_spec
    rw [h1]

end UnitSupercharacter

/-! ### Classical Ramanujan Sums and Fekete Polynomials -/

section ClassicalRamanujan

/-- The **classical Ramanujan sum** `c_n(m) = ∑_{1 ≤ j ≤ n, gcd(j, n) = 1} ζ_n^{m j}`. -/
noncomputable def classicalRamanujanSum (n : ℕ) (m : ℤ) : ℂ :=
  ∑ j ∈ (Finset.Icc 1 n).filter (fun j ↦ Nat.Coprime j n),
    zmodRootOfUnity n ^ (m * (j : ℤ))

/-- Definitional formula for `classicalRamanujanSum`. -/
theorem classicalRamanujanSum_def (n : ℕ) (m : ℤ) :
    classicalRamanujanSum n m =
      ∑ j ∈ (Finset.Icc 1 n).filter (fun j ↦ Nat.Coprime j n),
        zmodRootOfUnity n ^ (m * (j : ℤ)) :=
  (rfl)

/-- The **`n`-th Fekete polynomial** `F_n(x) = ∑_{1 ≤ a ≤ n, gcd(a, n) = 1} x^a` over `ℂ`. -/
noncomputable def feketePolynomial (n : ℕ) : Polynomial ℂ :=
  ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ Nat.Coprime a n), Polynomial.monomial a (1 : ℂ)

/-- Evaluating the `n`-th Fekete polynomial at `ζ_n^m` yields `c_n(m)`: `F_n(ζ_n^m) = c_n(m)`. -/
theorem feketePolynomial_eval_zmodRootOfUnity_pow (n : ℕ) (m : ℤ) :
    Polynomial.eval (zmodRootOfUnity n ^ m) (feketePolynomial n) =
      classicalRamanujanSum n m := by
  unfold feketePolynomial classicalRamanujanSum
  induction (Finset.Icc 1 n).filter (fun a ↦ Nat.Coprime a n) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add,
      Polynomial.eval_monomial, one_mul, ← zpow_natCast, ← zpow_mul, ih]

/-- The classical Ramanujan sum `c_n(m)` coincides with the generalized Ramanujan sum
`c(m, ZMod n)` for the identity functional on `ZMod n`. -/
theorem classicalRamanujanSum_eq_ramanujanSum_zmod (n : ℕ) [NeZero n] (m : ℤ) :
    classicalRamanujanSum n m =
      ramanujanSum (LinearMap.id : ZMod n →ₗ[ZMod n] ZMod n) (m : ZMod n) := by
  rw [classicalRamanujanSum_def, ramanujanSum_def]
  have hζ : ∀ j : ℕ, zmodRootOfUnity n ^ (m * (j : ℤ)) =
      zmodPrimAddChar n ((m : ZMod n) * (j : ZMod n)) := fun j ↦ by
    rw [← zmodPrimAddChar_one, ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, mul_one,
      Int.cast_mul, Int.cast_natCast]
  simp_rw [hζ]
  refine Finset.sum_bij (fun (j : ℕ) (hj : j ∈ (Finset.Icc 1 n).filter (fun j ↦ Nat.Coprime j n)) ↦
      ZMod.unitOfCoprime j (Finset.mem_filter.mp hj).2) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j₁ hj₁ j₂ hj₂ heq
    have hval : (j₁ : ZMod n) = (j₂ : ZMod n) := congrArg Units.val heq
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₂).1
    have hmod := congrArg ZMod.val hval
    rw [ZMod.val_natCast, ZMod.val_natCast] at hmod
    have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    rcases lt_or_eq_of_le h1.2 with hlt1 | rfl
    · rcases lt_or_eq_of_le h2.2 with hlt2 | rfl
      · rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_self] at hmod
        omega
    · rcases lt_or_eq_of_le h2.2 with hlt2 | rfl
      · rw [Nat.mod_self, Nat.mod_eq_of_lt hlt2] at hmod
        omega
      · rfl
  · intro u _
    by_cases hu0 : u.1.val = 0
    · refine ⟨n, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (NeZero.ne n), le_rfl⟩, ?_⟩, Units.ext ?_⟩
      · have hcop := ZMod.val_coe_unit_coprime u
        rw [hu0, Nat.coprime_zero_left] at hcop
        rw [hcop]
        exact (Nat.coprime_self 1).mpr rfl
      · change (n : ZMod n) = u.1
        rw [ZMod.natCast_self]
        exact ZMod.val_injective n (by simpa using hu0.symm)
    · have hlt : u.1.val < n := ZMod.val_lt u.1
      refine ⟨u.1.val, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hu0, hlt.le⟩,
        ZMod.val_coe_unit_coprime u⟩, Units.ext ?_⟩
      change (u.1.val : ZMod n) = u.1
      exact ZMod.natCast_zmod_val u.1
  · intro j _
    simp [frobTwistChar_apply]

end ClassicalRamanujan

end Papers.arxiv_2609_30407
