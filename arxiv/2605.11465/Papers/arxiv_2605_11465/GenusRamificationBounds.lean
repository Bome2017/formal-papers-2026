module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengfeng Liu, Sihem Mesnager, Chunming
   Tang, Xuemin Zheng, "Beyond Polynomials: Optimal Locally Recoverable Codes from Good Rational
   Functions", arXiv:2605.11465 (v2), https://arxiv.org/abs/2605.11465. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11465.EvalP1
public import Papers.arxiv_2605_11465.FunctionFieldTheory
public import Papers.arxiv_2605_11465.GoodRationalLRC

import Mathlib.Data.Fintype.Perm
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Papers.arxiv_2605_11465.TameInertia
import TauCeti.FieldTheory.FunctionField.Different.Galois
import TauCeti.FieldTheory.Normal.Embeddings

/-!
# Genus and Ramification Bounds for Good Rational Functions

This module formalizes the ramification, genus, and parameter-bound results of
`arXiv:2605.11465v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2605_11465.deltaGT`, `monicIrreducibleFactors`, `branchPlacesFinset`,
  `tameDiffContrib`
- `Papers.arxiv_2605_11465.restrict_adicOfIrreducible_eq_placeAdjoin_none_iff`,
  `ramificationIdx_adicOfIrreducible_of_dvd`, `relativeDegree_adicOfIrreducible_of_dvd`,
  `restrict_infty_eq_placeAdjoin_none_iff`, `ramificationIdx_infty_of_lt`,
  `relativeDegree_infty_of_lt`, `restrict_eq_placeAdjoin_none_iff`,
  `sum_different_over_placeAdjoin_none`
- `Papers.arxiv_2605_11465.sum_tameDiffContrib_mul_degree_le`,
  `sum_tameDiffContrib_mul_degree_erase_infty_le`,
  `card_branchPlacesFinset_erase_infty_le`,
  `card_ramifiedDegOneFinset_le_and_card_branchPlacesFinset_le`,
  `genus_galoisClosure_le_int`, `genus_galoisClosure_le`,
  `genus_galoisClosure_le_with_infty`
- `Papers.arxiv_2605_11465.isSeparable_adjoin_of_coprime_card_factorial`,
  `card_aut_galoisClosure_dvd_factorial`,
  `le_ncard_tSplitOne_of_isIntegrallyClosedIn`,
  `le_ncard_tSplitOne_of_isGood`, `exists_isGoodRational_le_of_isGood`
- `Papers.arxiv_2605_11465.good_prod_sub_div_X_sub_C`,
  `not_adjoin_eq_polynomial_prod_sub_div_X_sub_C`

## Source correspondence

- `maina.tex`, `arXiv:2605.11465v2`, lines 883–1167:
  - Proposition `\ref{infi}` (`maina.tex:883-892`)
  - Theorem `\ref{21e}` (`maina.tex:899-930`) and Equation `(ii2)` (`maina.tex:997-1003`)
  - Proposition `\ref{pregene}` (`maina.tex:1059-1071`)
  - Proposition `\ref{linear-denominator-construction}` (`maina.tex:1111-1125`) and
    Remark (`maina.tex:1160-1167`)
-/

public section

namespace Papers.arxiv_2605_11465

open scoped Polynomial IntermediateField

section FactorsAndBranchLocus

/-- Indicator `δ_g^f = 1` if `deg g < deg f`, and `0` otherwise (`maina.tex:914-922`). -/
def deltaGT {K : Type*} [Semiring K] (f g : K[X]) : ℕ :=
  if g.natDegree < f.natDegree then 1 else 0

lemma deltaGT_def {K : Type*} [Semiring K] (f g : K[X]) :
    deltaGT f g = if g.natDegree < f.natDegree then 1 else 0 := by rfl

@[simp]
lemma deltaGT_of_lt {K : Type*} [Semiring K] {f g : K[X]} (h : g.natDegree < f.natDegree) :
    deltaGT f g = 1 := by
  rw [deltaGT_def]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

@[simp]
lemma deltaGT_of_le {K : Type*} [Semiring K] {f g : K[X]} (h : f.natDegree ≤ g.natDegree) :
    deltaGT f g = 0 := by
  rw [deltaGT_def]
  exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)

lemma deltaGT_le_one {K : Type*} [Semiring K] (f g : K[X]) : deltaGT f g ≤ 1 := by
  rw [deltaGT_def]
  split_ifs <;> omega

/-- The finite set of distinct monic irreducible factors of `g : K[X]` (empty when `g = 0`). -/
noncomputable def monicIrreducibleFactors {K : Type*} [Field K] (g : K[X]) : Finset K[X] := by
  classical
  exact (UniqueFactorizationMonoid.normalizedFactors g).toFinset

lemma monicIrreducibleFactors_def {K : Type*} [Field K] (g : K[X]) :
    monicIrreducibleFactors g =
      (by
        classical
        exact (UniqueFactorizationMonoid.normalizedFactors g).toFinset) := by
  rfl

@[simp]
theorem mem_monicIrreducibleFactors_iff {K : Type*} [Field K] {g q : K[X]} :
    q ∈ monicIrreducibleFactors g ↔ g ≠ 0 ∧ Irreducible q ∧ q.Monic ∧ q ∣ g := by
  classical
  rw [monicIrreducibleFactors_def, Multiset.mem_toFinset]
  by_cases hg : g = 0
  · subst hg
    simp
  · simp only [hg, ne_eq, not_false_eq_true, true_and]
    exact Polynomial.mem_normalizedFactors_iff hg

lemma monicIrreducibleFactors_X_sub_C {K : Type*} [Field K] (a : K) :
    monicIrreducibleFactors (Polynomial.X - Polynomial.C a) =
      {Polynomial.X - Polynomial.C a} := by
  ext q
  simp only [mem_monicIrreducibleFactors_iff, Finset.mem_singleton]
  have hne : (Polynomial.X - Polynomial.C a : K[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero a
  have hirr : Irreducible (Polynomial.X - Polynomial.C a : K[X]) :=
    Polynomial.irreducible_X_sub_C a
  have hmon : (Polynomial.X - Polynomial.C a : K[X]).Monic := Polynomial.monic_X_sub_C a
  constructor
  · rintro ⟨_, hq_irr, hq_mon, hq_dvd⟩
    have hassoc : Associated q (Polynomial.X - Polynomial.C a) :=
      hq_irr.associated_of_dvd hirr hq_dvd
    exact Polynomial.eq_of_monic_of_associated hq_mon hmon hassoc
  · rintro rfl
    exact ⟨hne, hirr, hmon, dvd_rfl⟩

lemma sum_natDegree_monicIrreducibleFactors_X_sub_C {K : Type*} [Field K] (a : K) :
    ∑ q ∈ monicIrreducibleFactors (Polynomial.X - Polynomial.C a), q.natDegree = 1 := by
  rw [monicIrreducibleFactors_X_sub_C, Finset.sum_singleton, Polynomial.natDegree_X_sub_C]

/-- The finite set of branch places of `F / K` in a finite separable extension `F' / F`. -/
noncomputable def branchPlacesFinset (K F F' : Type*) [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (hF : TauCeti.IsFunctionField K F) : Finset (TauCeti.Place K F) := by
  classical
  exact (TauCeti.Divisor.different K F' hF).support.image (fun P' ↦ P'.restrict K F)

lemma branchPlacesFinset_def (K F F' : Type*) [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (hF : TauCeti.IsFunctionField K F) :
    branchPlacesFinset K F F' hF =
      (by
        classical
        exact (TauCeti.Divisor.different K F' hF).support.image (fun P' ↦ P'.restrict K F)) := by
  rfl

@[simp]
theorem mem_branchPlacesFinset_iff {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (hF : TauCeti.IsFunctionField K F) (P : TauCeti.Place K F) :
    P ∈ branchPlacesFinset K F F' hF ↔ ¬ P.IsUnramified (k' := K) (F' := F') := by
  classical
  have hF' : TauCeti.IsFunctionField K F' := hF.finite_extension
  rw [branchPlacesFinset_def, Finset.mem_image, TauCeti.Place.isUnramified_iff]
  have hsurj : ∃ P' : TauCeti.Place K F', P'.restrict K F = P :=
    TauCeti.Place.restrict_surjective_of_finiteDimensional hF hF' P
  simp only [hsurj, true_and, not_forall, not_and]
  constructor
  · rintro ⟨P', hP'sup, rfl⟩
    refine ⟨P', rfl, fun hram hsep ↦ ?_⟩
    rw [TauCeti.Divisor.mem_support_different_iff_not_isUnramifiedAt] at hP'sup
    exact hP'sup
      ((TauCeti.Place.ramificationIdx_eq_one_and_isSeparable_iff_isUnramifiedAt K F P').mp
        ⟨hram, hsep⟩)
  · rintro ⟨P', rfl, hnot⟩
    refine ⟨P', ?_, rfl⟩
    rw [TauCeti.Divisor.mem_support_different_iff_not_isUnramifiedAt,
      ← TauCeti.Place.ramificationIdx_eq_one_and_isSeparable_iff_isUnramifiedAt K F P']
    intro ⟨hram, hsep⟩
    exact hnot hram hsep

lemma coe_branchPlacesFinset {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (hF : TauCeti.IsFunctionField K F) :
    (branchPlacesFinset K F F' hF : Set (TauCeti.Place K F)) =
      TauCeti.Place.branchPlaces (k := K) (F := F) K F' := by
  ext P
  simp

lemma branchPlacesFinset_galoisClosure_eq {K M : Type*} [Field K] [Field M]
    (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ (RatFunc K)] [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    [Algebra.IsSeparable K⟮h⟯ (RatFunc K)]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤)
    (hF : TauCeti.IsFunctionField K K⟮h⟯) :
    branchPlacesFinset K K⟮h⟯ M hF = branchPlacesFinset K K⟮h⟯ (RatFunc K) hF := by
  apply Finset.coe_injective
  rw [coe_branchPlacesFinset, coe_branchPlacesFinset]
  exact branchPlaces_adjoin_eq_branchPlaces_ratFunc h hh ι hnorm

lemma ramifiedDegOneFinset_subset_branchPlacesFinset {K : Type*} [Field K] [Finite K]
    (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [FiniteDimensional K⟮h⟯ (RatFunc K)] [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    [Algebra.IsSeparable K⟮h⟯ (RatFunc K)]
    (hF : TauCeti.IsFunctionField K K⟮h⟯) :
    ramifiedDegOneFinset h hh ⊆ branchPlacesFinset K K⟮h⟯ (RatFunc K) hF := by
  intro P hP
  rw [mem_branchPlacesFinset_iff]
  exact ((mem_ramifiedDegOneFinset_iff h hh P).mp hP).2

end FactorsAndBranchLocus

section PlacesOverInfinity

variable {K : Type*} [Field K]

private lemma ord_aeval_eq_natDegree_mul_ord {h : RatFunc K}
    {P' : TauCeti.Place K (RatFunc K)} (hord : P'.ord h < 0) {p : K[X]} (hp : p ≠ 0) :
    P'.ord (Polynomial.aeval h p) = (p.natDegree : ℤ) * P'.ord h := by
  have hh0 : h ≠ 0 := by
    intro h0
    rw [h0, TauCeti.Place.ord_zero] at hord
    exact lt_irrefl _ hord
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
  change P'.ord (∑ i ∈ p.support, algebraMap K (RatFunc K) (p.coeff i) * h ^ i) = _
  have hmem : p.natDegree ∈ p.support :=
    Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hterm_ord (i : ℕ) (hi : i ∈ p.support) :
      algebraMap K (RatFunc K) (p.coeff i) * h ^ i ≠ 0 ∧
        P'.ord (algebraMap K (RatFunc K) (p.coeff i) * h ^ i) = (i : ℤ) * P'.ord h := by
    have hci : p.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    have hci' : algebraMap K (RatFunc K) (p.coeff i) ≠ 0 :=
      (map_ne_zero (algebraMap K (RatFunc K))).mpr hci
    have hhi : h ^ i ≠ 0 := pow_ne_zero i hh0
    refine ⟨mul_ne_zero hci' hhi, ?_⟩
    rw [P'.ord_mul hci' hhi, P'.ord_algebraMap, P'.ord_pow, zero_add]
  have hsum := TauCeti.Place.ord_sum_eq_of_forall_lt (P := P') hmem (hterm_ord _ hmem).1
    fun i hi hne ↦ by
      rw [(hterm_ord i hi).2, (hterm_ord p.natDegree hmem).2]
      have hlt : i < p.natDegree :=
        lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp i hi) hne
      exact mul_lt_mul_of_neg_right (Int.ofNat_lt.mpr hlt) hord
  rw [hsum, (hterm_ord p.natDegree hmem).2]

private lemma ord_algebraMap_eq_of_ord_neg {h : RatFunc K} (hh : ¬ ∃ c : K, h = RatFunc.C c)
    {P' : TauCeti.Place K (RatFunc K)} (hord : P'.ord h < 0) (u : K⟮h⟯) :
    P'.ord (algebraMap K⟮h⟯ (RatFunc K) u) =
      ((-P'.ord h).toNat : ℤ) * (placeAdjoin h hh none).ord u := by
  let e := RatFunc.algEquivOfTranscendental h (RatFunc.transcendental_of_ne_C h hh)
  let φ : RatFunc K →ₐ[K] RatFunc K := K⟮h⟯.val.comp e.toAlgHom
  have hφX : φ RatFunc.X = h := RatFunc.algEquivOfTranscendental_X h _
  have hφ_poly (p : K[X]) : φ (algebraMap K[X] (RatFunc K) p) = Polynomial.aeval h p := by
    rw [← RatFunc.aeval_X_left_eq_algebraMap, ← Polynomial.aeval_algHom_apply, hφX]
  have hφ_inj : Function.Injective φ := φ.injective
  obtain ⟨z, rfl⟩ := e.surjective u
  by_cases hz : z = 0
  · subst hz
    simp
  · have hnum_ne : z.num ≠ 0 := RatFunc.num_ne_zero hz
    have hden_ne : z.denom ≠ 0 := z.denom_ne_zero
    have hnum_rf : algebraMap K[X] (RatFunc K) z.num ≠ 0 := RatFunc.algebraMap_ne_zero hnum_ne
    have hden_rf : algebraMap K[X] (RatFunc K) z.denom ≠ 0 := RatFunc.algebraMap_ne_zero hden_ne
    have hnum_ae : Polynomial.aeval h z.num ≠ 0 := by
      rw [← hφ_poly]
      exact (map_ne_zero_iff φ hφ_inj).mpr hnum_rf
    have hden_ae : Polynomial.aeval h z.denom ≠ 0 := by
      rw [← hφ_poly]
      exact (map_ne_zero_iff φ hφ_inj).mpr hden_rf
    have halg : algebraMap K⟮h⟯ (RatFunc K) (e z) =
        Polynomial.aeval h z.num / Polynomial.aeval h z.denom := by
      change φ z = _
      conv_lhs => rw [← z.num_div_denom, map_div₀, hφ_poly, hφ_poly]
    have hplace_ord : (placeAdjoin h hh none).ord (e z) = -z.intDegree := by
      rw [placeAdjoin_def, TauCeti.Place.ord_map_apply, placeP1_none, TauCeti.Place.ord_infty]
    have hm : ((-P'.ord h).toNat : ℤ) = -P'.ord h := Int.toNat_of_nonneg (by omega)
    rw [halg, P'.ord_div hnum_ae hden_ae, ord_aeval_eq_natDegree_mul_ord hord hnum_ne,
      ord_aeval_eq_natDegree_mul_ord hord hden_ne, hplace_ord, hm]
    change (z.num.natDegree : ℤ) * P'.ord h - (z.denom.natDegree : ℤ) * P'.ord h =
      -P'.ord h * -((z.num.natDegree : ℤ) - z.denom.natDegree)
    ring

private lemma restrict_eq_placeAdjoin_none_iff_ord_neg {h : RatFunc K}
    (hh : ¬ ∃ c : K, h = RatFunc.C c) [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    (P' : TauCeti.Place K (RatFunc K)) :
    P'.restrict K K⟮h⟯ = placeAdjoin h hh none ↔ P'.ord h < 0 := by
  let e := RatFunc.algEquivOfTranscendental h (RatFunc.transcendental_of_ne_C h hh)
  have heX : (e RatFunc.X : RatFunc K) = h := RatFunc.algEquivOfTranscendental_X h _
  constructor
  · intro hres
    have h1 : (placeAdjoin h hh none).ord (e RatFunc.X) = -1 := by
      rw [placeAdjoin_def, TauCeti.Place.ord_map_apply, placeP1_none, TauCeti.Place.ord_infty,
        RatFunc.intDegree_X]
    have he_pos : (0 : ℤ) < TauCeti.Place.ramificationIdx K⟮h⟯ P' :=
      Int.natCast_pos.mpr (TauCeti.Place.ramificationIdx_pos K⟮h⟯ P')
    have hord := TauCeti.Place.ord_algebraMap_restrict K K⟮h⟯ P' (e RatFunc.X)
    rw [hres, h1, show algebraMap K⟮h⟯ (RatFunc K) (e RatFunc.X) = h from heX] at hord
    omega
  · intro hord
    rw [TauCeti.Place.restrict_eq_iff_exists_ord_eq]
    refine ⟨(-P'.ord h).toNat, by omega, fun u ↦ ord_algebraMap_eq_of_ord_neg hh hord u⟩

private lemma ramificationIdx_eq_neg_ord_of_ord_neg {h : RatFunc K}
    (hh : ¬ ∃ c : K, h = RatFunc.C c) [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    {P' : TauCeti.Place K (RatFunc K)} (hord : P'.ord h < 0) :
    TauCeti.Place.ramificationIdx K⟮h⟯ P' = (-P'.ord h).toNat := by
  have hres : P'.restrict K K⟮h⟯ = placeAdjoin h hh none :=
    (restrict_eq_placeAdjoin_none_iff_ord_neg hh P').mpr hord
  refine TauCeti.Place.ramificationIdx_eq_of_forall_ord_eq K K⟮h⟯ P' fun u ↦ ?_
  rw [hres]
  exact ord_algebraMap_eq_of_ord_neg hh hord u

/-- **Proposition `\ref{infi}` (`maina.tex:883-892`), finite places**: for `h = f / g` with
`IsCoprime f g` and `g ≠ 0`, a finite place `P_q` of `K(X)` lies over `P_∞` of `K(h)` if and only
if `q ∣ g`. -/
theorem restrict_adicOfIrreducible_eq_placeAdjoin_none_iff {f g q : K[X]}
    (hcop : IsCoprime f g) (hg : g ≠ 0) {h : RatFunc K}
    (heq : h = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g)
    (hh : ¬ ∃ c : K, h = RatFunc.C c) [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    (hq : Irreducible q) :
    (TauCeti.Place.adicOfIrreducible hq).restrict K K⟮h⟯ = placeAdjoin h hh none ↔ q ∣ g := by
  rw [restrict_eq_placeAdjoin_none_iff_ord_neg hh, TauCeti.Place.ord_adicOfIrreducible_neg_iff]
  have hden := RatFunc.denom_div_eq_of_isCoprime hcop hg
  rw [← heq] at hden
  have hlc : g.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg)
  rw [hden, (hlc.isUnit.map Polynomial.C).dvd_mul_left]

/-- **Proposition `\ref{infi}` (`maina.tex:883-892`), ramification index at `P_q`**: when `q ∣ g`,
the ramification index of `P_q` over `P_∞` equals the multiplicity of `q` in `g`. -/
theorem ramificationIdx_adicOfIrreducible_of_dvd {f g q : K[X]} (hcop : IsCoprime f g)
    (hg : g ≠ 0) {h : RatFunc K}
    (heq : h = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g)
    (hh : ¬ ∃ c : K, h = RatFunc.C c) [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    (hq : Irreducible q) (hdvd : q ∣ g) :
    TauCeti.Place.ramificationIdx K⟮h⟯ (TauCeti.Place.adicOfIrreducible hq) =
      multiplicity q g := by
  have hnum := RatFunc.num_div_eq_of_isCoprime hcop hg
  have hden := RatFunc.denom_div_eq_of_isCoprime hcop hg
  rw [← heq] at hnum hden
  have hlc : g.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg)
  have hqf : ¬ q ∣ f := fun hqf ↦ hq.not_isUnit (hcop.isUnit_of_dvd' hqf hdvd)
  have hqnum : ¬ q ∣ h.num := by rwa [hnum, (hlc.isUnit.map Polynomial.C).dvd_mul_left]
  have hm_num : multiplicity q h.num = 0 := multiplicity_eq_zero_of_not_dvd hqnum
  have hassoc : Associated h.denom g := by
    rw [hden, mul_comm]
    exact associated_mul_unit_left g _ (hlc.isUnit.map Polynomial.C)
  have hm_den : multiplicity q h.denom = multiplicity q g :=
    multiplicity_eq_of_associated_right hassoc
  have hord : (TauCeti.Place.adicOfIrreducible hq).ord h = -(multiplicity q g : ℤ) := by
    rw [TauCeti.Place.ord_adicOfIrreducible hq, hm_num, hm_den, Nat.cast_zero, zero_sub]
  have hfin : FiniteMultiplicity q g := .of_not_isUnit hq.not_isUnit hg
  have hm_pos : 0 < multiplicity q g := multiplicity_pos_of_dvd hdvd hfin
  have hneg : (TauCeti.Place.adicOfIrreducible hq).ord h < 0 := by omega
  rw [ramificationIdx_eq_neg_ord_of_ord_neg hh hneg, hord, neg_neg, Int.toNat_natCast]

/-- **Proposition `\ref{infi}` (`maina.tex:883-892`), relative degree at `P_q`**: when `q ∣ g`,
the relative degree of `P_q` over `P_∞` equals `deg(q)`. -/
theorem relativeDegree_adicOfIrreducible_of_dvd {f g q : K[X]} (hcop : IsCoprime f g)
    (hg : g ≠ 0) {h : RatFunc K}
    (heq : h = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g)
    (hh : ¬ ∃ c : K, h = RatFunc.C c) [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    (hq : Irreducible q) (hdvd : q ∣ g) :
    TauCeti.Place.relativeDegree K K⟮h⟯ (TauCeti.Place.adicOfIrreducible hq) = q.natDegree := by
  have hres := (restrict_adicOfIrreducible_eq_placeAdjoin_none_iff hcop hg heq hh hq).mpr hdvd
  have hmul := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree
    K K⟮h⟯ (TauCeti.Place.adicOfIrreducible hq)
  rw [hres, placeAdjoin_degree, one_mul, TauCeti.Place.degree_adicOfIrreducible] at hmul
  exact hmul.symm

/-- **Proposition `\ref{infi}` (`maina.tex:883-892`), infinite place**: `P_∞^x` lies over `P_∞^t`
if and only if `deg(g) < deg(f)`. -/
theorem restrict_infty_eq_placeAdjoin_none_iff {f g : K[X]} (hcop : IsCoprime f g)
    (hg : g ≠ 0) {h : RatFunc K}
    (heq : h = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g)
    (hh : ¬ ∃ c : K, h = RatFunc.C c) [Algebra.IsIntegral K⟮h⟯ (RatFunc K)] :
    (TauCeti.Place.infty K).restrict K K⟮h⟯ = placeAdjoin h hh none ↔
      g.natDegree < f.natDegree := by
  rw [restrict_eq_placeAdjoin_none_iff_ord_neg hh, TauCeti.Place.ord_infty]
  have hndeg := RatFunc.natDegree_num_div_of_isCoprime hcop hg
  have hddeg := RatFunc.natDegree_denom_div_of_isCoprime hcop hg
  rw [← heq] at hndeg hddeg
  change -((h.num.natDegree : ℤ) - h.denom.natDegree) < 0 ↔ g.natDegree < f.natDegree
  rw [hndeg, hddeg]
  omega

/-- **Proposition `\ref{infi}` (`maina.tex:883-892`), ramification index at `P_∞^x`**: when
`deg(g) < deg(f)`, the ramification index of `P_∞^x` over `P_∞^t` equals `deg(f) - deg(g)`. -/
theorem ramificationIdx_infty_of_lt {f g : K[X]} (hcop : IsCoprime f g) (hg : g ≠ 0)
    {h : RatFunc K} (heq : h = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g)
    (hh : ¬ ∃ c : K, h = RatFunc.C c) [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    (hlt : g.natDegree < f.natDegree) :
    TauCeti.Place.ramificationIdx K⟮h⟯ (TauCeti.Place.infty K) = f.natDegree - g.natDegree := by
  have hndeg := RatFunc.natDegree_num_div_of_isCoprime hcop hg
  have hddeg := RatFunc.natDegree_denom_div_of_isCoprime hcop hg
  rw [← heq] at hndeg hddeg
  have hord : (TauCeti.Place.infty K).ord h = (g.natDegree : ℤ) - f.natDegree := by
    rw [TauCeti.Place.ord_infty]
    change -((h.num.natDegree : ℤ) - h.denom.natDegree) = _
    rw [hndeg, hddeg]
    ring
  have hneg : (TauCeti.Place.infty K).ord h < 0 := by omega
  rw [ramificationIdx_eq_neg_ord_of_ord_neg hh hneg, hord]
  omega

/-- **Proposition `\ref{infi}` (`maina.tex:883-892`), relative degree at `P_∞^x`**: when
`deg(g) < deg(f)`, the relative degree of `P_∞^x` over `P_∞^t` equals `1`. -/
theorem relativeDegree_infty_of_lt {f g : K[X]} (hcop : IsCoprime f g) (hg : g ≠ 0)
    {h : RatFunc K} (heq : h = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g)
    (hh : ¬ ∃ c : K, h = RatFunc.C c) [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    (hlt : g.natDegree < f.natDegree) :
    TauCeti.Place.relativeDegree K K⟮h⟯ (TauCeti.Place.infty K) = 1 := by
  have hres := (restrict_infty_eq_placeAdjoin_none_iff hcop hg heq hh).mpr hlt
  have hmul := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree
    K K⟮h⟯ (TauCeti.Place.infty K)
  rw [hres, placeAdjoin_degree, one_mul, TauCeti.Place.degree_infty] at hmul
  exact hmul.symm

/-- **Proposition `\ref{infi}` (`maina.tex:883-892`), full classification**: the places of `K(X)`
lying over `P_∞` of `K(h)` are precisely `P_q` for `q ∈ monicIrreducibleFactors g`, together
with `P_∞^x` when `deg(g) < deg(f)`. -/
theorem restrict_eq_placeAdjoin_none_iff {f g : K[X]} (hcop : IsCoprime f g) (hg : g ≠ 0)
    {h : RatFunc K} (heq : h = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g)
    (hh : ¬ ∃ c : K, h = RatFunc.C c) [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    (P' : TauCeti.Place K (RatFunc K)) :
    P'.restrict K K⟮h⟯ = placeAdjoin h hh none ↔
      (∃ q ∈ monicIrreducibleFactors g, ∃ hq : Irreducible q,
        P' = TauCeti.Place.adicOfIrreducible hq) ∨
        (g.natDegree < f.natDegree ∧ P' = TauCeti.Place.infty K) := by
  rcases TauCeti.Place.eq_infty_or_exists_eq_ofPrime P' with rfl | ⟨p, rfl⟩
  · constructor
    · intro hres
      exact Or.inr ⟨(restrict_infty_eq_placeAdjoin_none_iff hcop hg heq hh).mp hres, rfl⟩
    · rintro (⟨q, _, hq, hqeq⟩ | ⟨hlt, _⟩)
      · exact absurd hqeq.symm (TauCeti.Place.adicOfIrreducible_ne_infty hq)
      · exact (restrict_infty_eq_placeAdjoin_none_iff hcop hg heq hh).mpr hlt
  · obtain ⟨q, ⟨hq_mon, hq_irr, hp_eq⟩, -⟩ := p.existsUnique_monic_irreducible_span
    have hP'_eq :
        TauCeti.Place.ofPrime K (RatFunc K) p = TauCeti.Place.adicOfIrreducible hq_irr := by
      rw [TauCeti.Place.adicOfIrreducible_def]
      exact congrArg (TauCeti.Place.ofPrime K (RatFunc K))
        (IsDedekindDomain.HeightOneSpectrum.ext
          (hp_eq.trans (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hq_irr).symm))
    rw [hP'_eq]
    constructor
    · intro hres
      have hdvd :=
        (restrict_adicOfIrreducible_eq_placeAdjoin_none_iff hcop hg heq hh hq_irr).mp hres
      exact Or.inl
        ⟨q, mem_monicIrreducibleFactors_iff.mpr ⟨hg, hq_irr, hq_mon, hdvd⟩, hq_irr, rfl⟩
    · rintro (⟨q', hq'mem, hq'irr, hq'eq⟩ | ⟨_, hinf⟩)
      · rw [hq'eq]
        exact (restrict_adicOfIrreducible_eq_placeAdjoin_none_iff hcop hg heq hh hq'irr).mpr
          (mem_monicIrreducibleFactors_iff.mp hq'mem).2.2.2
      · exact absurd hinf (TauCeti.Place.adicOfIrreducible_ne_infty hq_irr)

private lemma sum_relativeDegree_over_placeAdjoin_none {f g : K[X]} (hcop : IsCoprime f g)
    (hg : g ≠ 0) {h : RatFunc K}
    (heq : h = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g)
    (hh : ¬ ∃ c : K, h = RatFunc.C c) [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    {s : Finset (TauCeti.Place K (RatFunc K))}
    (hs : ∀ P' : TauCeti.Place K (RatFunc K),
      P' ∈ s ↔ P'.restrict K K⟮h⟯ = placeAdjoin h hh none) :
    ∑ P' ∈ s, TauCeti.Place.relativeDegree K K⟮h⟯ P' =
      (∑ q ∈ monicIrreducibleFactors g, q.natDegree) + deltaGT f g := by
  classical
  let sFin : Finset (TauCeti.Place K (RatFunc K)) :=
    (monicIrreducibleFactors g).attach.image fun q ↦
      TauCeti.Place.adicOfIrreducible ((mem_monicIrreducibleFactors_iff.mp q.2).2.1)
  let sInf : Finset (TauCeti.Place K (RatFunc K)) :=
    if g.natDegree < f.natDegree then {TauCeti.Place.infty K} else ∅
  have hdisj : Disjoint sFin sInf := by
    rw [Finset.disjoint_left]
    intro P' h1 h2
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp h1
    dsimp only [sInf] at h2
    split_ifs at h2 with hlt
    · rw [Finset.mem_singleton] at h2
      exact TauCeti.Place.adicOfIrreducible_ne_infty _ h2
    · exact absurd h2 (Finset.notMem_empty _)
  have hs_eq : s = sFin ∪ sInf := by
    ext P'
    rw [hs P', restrict_eq_placeAdjoin_none_iff hcop hg heq hh P', Finset.mem_union]
    simp only [sFin, sInf, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro (⟨q, hqm, hqi, rfl⟩ | ⟨hlt, rfl⟩)
      · exact Or.inl ⟨q, hqm, rfl⟩
      · exact Or.inr (by simp [hlt])
    · rintro (⟨q, hqm, hqeq⟩ | h2)
      · exact Or.inl ⟨q, hqm, _, hqeq.symm⟩
      · split_ifs at h2 with hlt
        · exact Or.inr ⟨hlt, Finset.mem_singleton.mp h2⟩
        · exact absurd h2 (Finset.notMem_empty _)
  have hinj : Set.InjOn
      (fun q : {x // x ∈ monicIrreducibleFactors g} ↦
        TauCeti.Place.adicOfIrreducible ((mem_monicIrreducibleFactors_iff.mp q.2).2.1))
      (Finset.attach (monicIrreducibleFactors g) : Set _) := by
    intro q₁ _ q₂ _ h12
    have hass := (TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mp h12
    have hm1 := (mem_monicIrreducibleFactors_iff.mp q₁.2).2.2.1
    have hm2 := (mem_monicIrreducibleFactors_iff.mp q₂.2).2.2.1
    exact Subtype.ext (Polynomial.eq_of_monic_of_associated hm1 hm2 hass)
  have hsum_fin : ∑ P' ∈ sFin, TauCeti.Place.relativeDegree K K⟮h⟯ P' =
      ∑ q ∈ monicIrreducibleFactors g, q.natDegree := by
    rw [Finset.sum_image hinj]
    calc
      ∑ q ∈ (monicIrreducibleFactors g).attach,
          TauCeti.Place.relativeDegree K K⟮h⟯
            (TauCeti.Place.adicOfIrreducible ((mem_monicIrreducibleFactors_iff.mp q.2).2.1))
          = ∑ q ∈ (monicIrreducibleFactors g).attach, q.1.natDegree := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            exact relativeDegree_adicOfIrreducible_of_dvd hcop hg heq hh _
              (mem_monicIrreducibleFactors_iff.mp q.2).2.2.2
      _ = ∑ q ∈ monicIrreducibleFactors g, q.natDegree :=
            Finset.sum_attach (monicIrreducibleFactors g) (fun q : K[X] ↦ q.natDegree)
  have hsum_inf : ∑ P' ∈ sInf, TauCeti.Place.relativeDegree K K⟮h⟯ P' = deltaGT f g := by
    dsimp only [sInf]
    split_ifs with hlt
    · rw [Finset.sum_singleton, relativeDegree_infty_of_lt hcop hg heq hh hlt,
        deltaGT_of_lt hlt]
    · rw [Finset.sum_empty, deltaGT_of_le (not_lt.mp hlt)]
  rw [hs_eq, Finset.sum_union hdisj, hsum_fin, hsum_inf]

/-- Exact formula for the different contribution `δ_∞` over `placeAdjoin h hh none`
(`maina.tex:947-955`). -/
theorem sum_different_over_placeAdjoin_none {f g : K[X]} (hcop : IsCoprime f g) (hg : g ≠ 0)
    {h : RatFunc K} (heq : h = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g)
    (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [FiniteDimensional K⟮h⟯ (RatFunc K)] [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    {s : Finset (TauCeti.Place K (RatFunc K))}
    (hs : ∀ P' : TauCeti.Place K (RatFunc K),
      P' ∈ s ↔ P'.restrict K K⟮h⟯ = placeAdjoin h hh none) :
    (∑ q ∈ monicIrreducibleFactors g, q.natDegree) + deltaGT f g ≤ ratDeg h ∧
      ∑ P' ∈ s, (TauCeti.Place.ramificationIdx K⟮h⟯ P' - 1) *
          TauCeti.Place.relativeDegree K K⟮h⟯ P' =
        ratDeg h - (∑ q ∈ monicIrreducibleFactors g, q.natDegree) - deltaGT f g := by
  have hfund := sum_ramificationIdx_mul_relativeDegree_eq_ratDeg h hh (placeAdjoin h hh none) hs
  have hrel := sum_relativeDegree_over_placeAdjoin_none hcop hg heq hh hs
  have hle_sum : ∑ P' ∈ s, TauCeti.Place.relativeDegree K K⟮h⟯ P' ≤
      ∑ P' ∈ s, TauCeti.Place.ramificationIdx K⟮h⟯ P' *
        TauCeti.Place.relativeDegree K K⟮h⟯ P' :=
    Finset.sum_le_sum fun P' _ ↦
      Nat.le_mul_of_pos_left _ (TauCeti.Place.ramificationIdx_pos K⟮h⟯ P')
  have hbound : (∑ q ∈ monicIrreducibleFactors g, q.natDegree) + deltaGT f g ≤ ratDeg h := by
    rw [← hrel, ← hfund]
    exact hle_sum
  refine ⟨hbound, ?_⟩
  have hdiff : ∀ P' ∈ s,
      (TauCeti.Place.ramificationIdx K⟮h⟯ P' - 1) * TauCeti.Place.relativeDegree K K⟮h⟯ P' +
        TauCeti.Place.relativeDegree K K⟮h⟯ P' =
      TauCeti.Place.ramificationIdx K⟮h⟯ P' * TauCeti.Place.relativeDegree K K⟮h⟯ P' := by
    intro P' _
    have hpos : 1 ≤ TauCeti.Place.ramificationIdx K⟮h⟯ P' :=
      TauCeti.Place.ramificationIdx_pos K⟮h⟯ P'
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel
      (Nat.le_mul_of_pos_left _ hpos)]
  have hsum_add :
      ∑ P' ∈ s, (TauCeti.Place.ramificationIdx K⟮h⟯ P' - 1) *
          TauCeti.Place.relativeDegree K K⟮h⟯ P' +
        ∑ P' ∈ s, TauCeti.Place.relativeDegree K K⟮h⟯ P' = ratDeg h := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hdiff, hfund]
  rw [hrel] at hsum_add
  omega

end PlacesOverInfinity

section RamificationAndGenusBounds

private lemma isSeparable_residueField_of_finite_integral {K F F' : Type*} [Field K] [Finite K]
    [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [Algebra.IsIntegral F F'] (hF : TauCeti.IsFunctionField K F) (P' : TauCeti.Place K F') :
    Algebra.IsSeparable (P'.restrict K F).ResidueField P'.ResidueField := by
  have : FiniteDimensional K (P'.restrict K F).ResidueField :=
    TauCeti.Place.finiteDimensional_residueField (P'.restrict K F) hF
  have : Finite (P'.restrict K F).ResidueField := Module.finite_of_finite (R := K)
  have : Algebra.IsAlgebraic (P'.restrict K F).ResidueField P'.ResidueField := inferInstance
  exact inferInstance

/-- The tame different contribution `∑_{P' ∣ P} (e(P' ∣ P) - 1) f(P' ∣ P)` of a place `P` of
`K(h)` in `K(X) / K(h)` (`maina.tex:936-938`). -/
noncomputable def tameDiffContrib {K : Type*} [Field K] (h : RatFunc K)
    [FiniteDimensional K⟮h⟯ (RatFunc K)] [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    (P : TauCeti.Place K K⟮h⟯) : ℕ :=
  let fib : Finset (TauCeti.Place K (RatFunc K)) :=
    (TauCeti.Place.finite_setOf_restrict_eq
      (k' := K) (F' := RatFunc K) K K⟮h⟯ P).toFinset
  ∑ P' ∈ fib,
    (TauCeti.Place.ramificationIdx K⟮h⟯ P' - 1) * TauCeti.Place.relativeDegree K K⟮h⟯ P'

private lemma tameDiffContrib_pos_of_mem_branchPlacesFinset {K : Type*} [Field K] [Finite K]
    (h : RatFunc K)
    [FiniteDimensional K⟮h⟯ (RatFunc K)] [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    [Algebra.IsSeparable K⟮h⟯ (RatFunc K)]
    (hF : TauCeti.IsFunctionField K K⟮h⟯) {P : TauCeti.Place K K⟮h⟯}
    (hP : P ∈ branchPlacesFinset K K⟮h⟯ (RatFunc K) hF) :
    1 ≤ tameDiffContrib h P := by
  classical
  rw [mem_branchPlacesFinset_iff, TauCeti.Place.isUnramified_iff] at hP
  have hF' : TauCeti.IsFunctionField K (RatFunc K) := hF.finite_extension
  have hsurj : ∃ P' : TauCeti.Place K (RatFunc K), P'.restrict K K⟮h⟯ = P :=
    TauCeti.Place.restrict_surjective_of_finiteDimensional hF hF' P
  simp only [hsurj, true_and, not_forall, not_and] at hP
  obtain ⟨P', hres, hnot⟩ := hP
  have hsep : Algebra.IsSeparable (P'.restrict K K⟮h⟯).ResidueField P'.ResidueField :=
    isSeparable_residueField_of_finite_integral hF P'
  have hne1 : TauCeti.Place.ramificationIdx K⟮h⟯ P' ≠ 1 := fun h1 ↦ hnot h1 hsep
  have hpos := TauCeti.Place.ramificationIdx_pos K⟮h⟯ P'
  have h2 : 1 ≤ TauCeti.Place.ramificationIdx K⟮h⟯ P' - 1 := by omega
  have hf : 1 ≤ TauCeti.Place.relativeDegree K K⟮h⟯ P' :=
    TauCeti.Place.one_le_relativeDegree K K⟮h⟯ P'
  have hmem : P' ∈
      (TauCeti.Place.finite_setOf_restrict_eq
        (k' := K) (F' := RatFunc K) K K⟮h⟯ P).toFinset :=
    (TauCeti.Place.finite_setOf_restrict_eq
      (k' := K) (F' := RatFunc K) K K⟮h⟯ P).mem_toFinset.mpr hres
  have hmul_ge : 1 ≤ (TauCeti.Place.ramificationIdx K⟮h⟯ P' - 1) *
      TauCeti.Place.relativeDegree K K⟮h⟯ P' := Nat.mul_pos h2 hf
  have hsum_ge : (TauCeti.Place.ramificationIdx K⟮h⟯ P' - 1) *
      TauCeti.Place.relativeDegree K K⟮h⟯ P' ≤ tameDiffContrib h P := by
    dsimp only [tameDiffContrib]
    exact Finset.single_le_sum
      (f := fun Q ↦ (TauCeti.Place.ramificationIdx K⟮h⟯ Q - 1) *
        TauCeti.Place.relativeDegree K K⟮h⟯ Q)
      (fun _ _ ↦ Nat.zero_le _) hmem
  exact hmul_ge.trans hsum_ge

/-- Riemann--Hurwitz bound `∑_{P ∈ s} δ_P deg(P) ≤ 2 deg(h) - 2` (`maina.tex:941-943`). -/
theorem sum_tameDiffContrib_mul_degree_le {K : Type*} [Field K]
    (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [FiniteDimensional K⟮h⟯ (RatFunc K)] [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    [Algebra.IsSeparable K⟮h⟯ (RatFunc K)]
    (hF : TauCeti.IsFunctionField K K⟮h⟯)
    (s : Finset (TauCeti.Place K K⟮h⟯)) :
    (∑ P ∈ s, (tameDiffContrib h P : ℤ) * P.degree) ≤ 2 * (ratDeg h : ℤ) - 2 := by
  classical
  have hF' : TauCeti.IsFunctionField K (RatFunc K) := hF.finite_extension
  have hexF : IsIntegrallyClosedIn K K⟮h⟯ :=
    TauCeti.Place.isIntegrallyClosedIn_of_degree_eq_one (placeAdjoin h hh none)
      (placeAdjoin_degree h hh none)
  have hexF' : IsIntegrallyClosedIn K (RatFunc K) := inferInstance
  have hhur := hurwitz_tame_le_of_same_constants hF hF' hexF hexF'
  rw [finrank_adjoin_eq_ratDeg, genus_adjoin_eq_zero h hh, TauCeti.genus_ratFunc] at hhur
  let fib : TauCeti.Place K K⟮h⟯ → Finset (TauCeti.Place K (RatFunc K)) := fun P ↦
    (TauCeti.Place.finite_setOf_restrict_eq
      (k' := K) (F' := RatFunc K) K K⟮h⟯ P).toFinset
  have hmem (P : TauCeti.Place K K⟮h⟯) (P' : TauCeti.Place K (RatFunc K)) :
      P' ∈ fib P ↔ P'.restrict K K⟮h⟯ = P :=
    (TauCeti.Place.finite_setOf_restrict_eq
      (k' := K) (F' := RatFunc K) K K⟮h⟯ P).mem_toFinset
  let s' : Finset (TauCeti.Place K K⟮h⟯) :=
    s ∪ (TauCeti.Divisor.tameDifferent K (RatFunc K) hF).support.image
      (fun P' ↦ P'.restrict K K⟮h⟯)
  have hdisj : (s' : Set (TauCeti.Place K K⟮h⟯)).PairwiseDisjoint fib := by
    intro P _ Q _ hPQ
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P' hP' hQ'
    exact hPQ (((hmem P P').mp hP').symm.trans ((hmem Q P').mp hQ'))
  have hterm (P : TauCeti.Place K K⟮h⟯) :
      (tameDiffContrib h P : ℤ) * P.degree =
        ∑ P' ∈ fib P, ((TauCeti.Place.ramificationIdx K⟮h⟯ P' : ℤ) - 1) * P'.degree := by
    dsimp only [tameDiffContrib]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun P' hP' ↦ ?_
    have hpos : 1 ≤ TauCeti.Place.ramificationIdx K⟮h⟯ P' :=
      TauCeti.Place.ramificationIdx_pos K⟮h⟯ P'
    have hdeg : (P'.degree : ℤ) =
        (TauCeti.Place.relativeDegree K K⟮h⟯ P' : ℤ) * P.degree := by
      have hm := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K K⟮h⟯ P'
      rw [(hmem P P').mp hP', mul_comm] at hm
      exact_mod_cast hm
    rw [Int.ofNat_sub hpos, Nat.cast_one, hdeg]
    ring
  have hdeg_tame :
      TauCeti.Divisor.degree (TauCeti.Divisor.tameDifferent K (RatFunc K) hF) =
        ∑ P ∈ s', (tameDiffContrib h P : ℤ) * P.degree := by
    have hco : ∀ P' : TauCeti.Place K (RatFunc K),
        (TauCeti.Divisor.tameDifferent K (RatFunc K) hF) P' =
          (TauCeti.Place.ramificationIdx K⟮h⟯ P' : ℤ) - 1 :=
      fun P' ↦ TauCeti.Divisor.coeff_tameDifferent K (RatFunc K) hF P'
    rw [TauCeti.Divisor.degree_eq_sum_support,
      Finset.sum_congr rfl fun P' _ ↦ congrArg (· * (P'.degree : ℤ)) (hco P'),
      Finset.sum_congr rfl fun P _ ↦ hterm P, ← Finset.sum_biUnion hdisj]
    refine Finset.sum_subset (fun P' hP' ↦ ?_) (fun P' _ hP' ↦ ?_)
    · refine Finset.mem_biUnion.mpr ⟨P'.restrict K K⟮h⟯, ?_, (hmem _ _).mpr rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hP')
    · have h0 : (TauCeti.Divisor.tameDifferent K (RatFunc K) hF) P' = 0 :=
        Finsupp.notMem_support_iff.mp hP'
      rw [hco P'] at h0
      rw [h0, zero_mul]
  have hle_s' :
      ∑ P ∈ s, (tameDiffContrib h P : ℤ) * P.degree ≤
        ∑ P ∈ s', (tameDiffContrib h P : ℤ) * P.degree :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ by positivity
  have hring : (ratDeg h : ℤ) * (2 * ((0 : ℕ) : ℤ) - 2) + (2 * (ratDeg h : ℤ) - 2) =
      2 * ((0 : ℕ) : ℤ) - 2 := by
    simp only [Nat.cast_zero, mul_zero, zero_sub]
    ring
  linarith [hring]

/-- Bound on the tame different sum over places of `K(h)` other than `P_∞`
(`maina.tex:941-962`). -/
theorem sum_tameDiffContrib_mul_degree_erase_infty_le {K : Type*} [Field K]
    {f g : K[X]} (hcop : IsCoprime f g) (hg : g ≠ 0) {h : RatFunc K}
    (heq : h = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g)
    (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [FiniteDimensional K⟮h⟯ (RatFunc K)] [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    [Algebra.IsSeparable K⟮h⟯ (RatFunc K)]
    (hF : TauCeti.IsFunctionField K K⟮h⟯)
    (s : Finset (TauCeti.Place K K⟮h⟯)) (hnot : placeAdjoin h hh none ∉ s) :
    (∑ P ∈ s, (tameDiffContrib h P : ℤ) * P.degree) ≤
      (ratDeg h : ℤ) + (∑ q ∈ monicIrreducibleFactors g, q.natDegree : ℕ) +
        (deltaGT f g : ℤ) - 2 := by
  classical
  let pInf := placeAdjoin h hh none
  let fibInf : Finset (TauCeti.Place K (RatFunc K)) :=
    (TauCeti.Place.finite_setOf_restrict_eq
      (k' := K) (F' := RatFunc K) K K⟮h⟯ pInf).toFinset
  have hfibInf : ∀ P' : TauCeti.Place K (RatFunc K), P' ∈ fibInf ↔ P'.restrict K K⟮h⟯ = pInf :=
    fun P' ↦ (TauCeti.Place.finite_setOf_restrict_eq
      (k' := K) (F' := RatFunc K) K K⟮h⟯ pInf).mem_toFinset
  have hinf := sum_different_over_placeAdjoin_none hcop hg heq hh hfibInf
  have hdelta_inf : tameDiffContrib h pInf =
      ratDeg h - (∑ q ∈ monicIrreducibleFactors g, q.natDegree) - deltaGT f g := hinf.2
  have hsum_ins := sum_tameDiffContrib_mul_degree_le h hh hF (insert pInf s)
  rw [Finset.sum_insert hnot, placeAdjoin_degree, Nat.cast_one, mul_one] at hsum_ins
  have hbound := hinf.1
  have hdelta_inf_z : (tameDiffContrib h pInf : ℤ) =
      (ratDeg h : ℤ) - (∑ q ∈ monicIrreducibleFactors g, q.natDegree : ℕ) -
        (deltaGT f g : ℤ) := by omega
  linarith

private lemma card_le_sum_tameDiffContrib_mul_degree {K : Type*} [Field K] [Finite K]
    (h : RatFunc K) [FiniteDimensional K⟮h⟯ (RatFunc K)] [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    [Algebra.IsSeparable K⟮h⟯ (RatFunc K)] (hF : TauCeti.IsFunctionField K K⟮h⟯)
    {s : Finset (TauCeti.Place K K⟮h⟯)} (hs : s ⊆ branchPlacesFinset K K⟮h⟯ (RatFunc K) hF) :
    (s.card : ℤ) ≤ ∑ P ∈ s, (tameDiffContrib h P : ℤ) * P.degree := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun P hP ↦ one_le_mul_of_one_le_of_one_le
    (Int.ofNat_le.mpr (tameDiffContrib_pos_of_mem_branchPlacesFinset h hF (hs hP)))
    (Int.ofNat_le.mpr (TauCeti.Place.one_le_degree_of_isFunctionField P hF))

/-- Upper bound on any finite set of branch places of `K(X) / K(h)` avoiding `P_∞`
(`maina.tex:956-963`, `1140-1141`). -/
theorem card_branchPlacesFinset_erase_infty_le {K : Type*} [Field K] [Finite K]
    {f g : K[X]} (hcop : IsCoprime f g) (hg : g ≠ 0) {h : RatFunc K}
    (heq : h = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g)
    (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [FiniteDimensional K⟮h⟯ (RatFunc K)] [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    [Algebra.IsSeparable K⟮h⟯ (RatFunc K)]
    (hF : TauCeti.IsFunctionField K K⟮h⟯)
    {s : Finset (TauCeti.Place K K⟮h⟯)} (hs : s ⊆ branchPlacesFinset K K⟮h⟯ (RatFunc K) hF)
    (hnot : placeAdjoin h hh none ∉ s) :
    s.card ≤ ratDeg h + (∑ q ∈ monicIrreducibleFactors g, q.natDegree) + deltaGT f g - 2 := by
  have hz := (card_le_sum_tameDiffContrib_mul_degree h hF hs).trans
    (sum_tameDiffContrib_mul_degree_erase_infty_le hcop hg heq hh hF s hnot)
  omega

/-- **Theorem `\ref{21e}` (i) (`maina.tex:908-922`)**:
`#R_h^1 ≤ #R_h ≤ min(2 deg(h) - 2, deg(h) + ∑_i deg(g_i) + δ_g^f - 1)`. -/
theorem card_ramifiedDegOneFinset_le_and_card_branchPlacesFinset_le {K M : Type*}
    [Field K] [Finite K] [Field M]
    {f g : K[X]} (hcop : IsCoprime f g) (hg : g ≠ 0) {h : RatFunc K}
    (heq : h = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g)
    (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    [Algebra.IsSeparable K⟮h⟯ (RatFunc K)]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤) :
    let hF : TauCeti.IsFunctionField K K⟮h⟯ :=
      Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
    (ramifiedDegOneFinset h hh).card ≤ (branchPlacesFinset K K⟮h⟯ M hF).card ∧
      (branchPlacesFinset K K⟮h⟯ M hF).card ≤
        min (2 * ratDeg h - 2)
          (ratDeg h + (∑ q ∈ monicIrreducibleFactors g, q.natDegree) + deltaGT f g - 1) := by
  classical
  intro hF
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  rw [branchPlacesFinset_galoisClosure_eq h hh ι hnorm hF]
  refine ⟨Finset.card_le_card (ramifiedDegOneFinset_subset_branchPlacesFinset h hh hF), ?_⟩
  let R := branchPlacesFinset K K⟮h⟯ (RatFunc K) hF
  let pInf := placeAdjoin h hh none
  have hle_2d : R.card ≤ 2 * ratDeg h - 2 := by
    have hz := (card_le_sum_tameDiffContrib_mul_degree h hF (Finset.Subset.refl R)).trans
      (sum_tameDiffContrib_mul_degree_le h hh hF R)
    omega
  have hle_inf : R.card ≤
      ratDeg h + (∑ q ∈ monicIrreducibleFactors g, q.natDegree) + deltaGT f g - 1 := by
    have herase := card_branchPlacesFinset_erase_infty_le hcop hg heq hh hF
      (Finset.erase_subset pInf R) (Finset.notMem_erase pInf R)
    have hcard_R : R.card ≤ (R.erase pInf).card + 1 := by
      by_cases hp : pInf ∈ R
      · rw [Finset.card_erase_add_one hp]
      · rw [Finset.erase_eq_of_notMem hp]; omega
    have hsum := sum_tameDiffContrib_mul_degree_erase_infty_le hcop hg heq hh hF
      (R.erase pInf) (Finset.notMem_erase pInf R)
    have hnn : (0 : ℤ) ≤ ∑ P ∈ R.erase pInf, (tameDiffContrib h P : ℤ) * P.degree :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    omega
  exact le_min hle_2d hle_inf

private lemma hurwitz_galoisClosure_eq_sum {K M : Type*} [Field K] [Finite K] [Field M]
    (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    (hchar : ¬ ringChar K ∣ Nat.card (M ≃ₐ[K⟮h⟯] M))
    (hex : IsIntegrallyClosedIn K M)
    (s : Finset (TauCeti.Place K K⟮h⟯))
    (hs : branchPlacesFinset K K⟮h⟯ M
      (Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)) ⊆ s) :
    (2 * (TauCeti.genus K M : ℚ) - 2) =
      (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℚ) *
        (-2 + ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn M : ℚ)) * P.degree) := by
  classical
  let hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  let hM : TauCeti.IsFunctionField K M := hF.finite_extension
  have hexF : IsIntegrallyClosedIn K K⟮h⟯ :=
    TauCeti.Place.isIntegrallyClosedIn_of_degree_eq_one (placeAdjoin h hh none)
      (placeAdjoin_degree h hh none)
  have htame : ∀ P' : TauCeti.Place K M, TauCeti.Place.IsTame K K⟮h⟯ P' := by
    intro P'
    have hP : CharP K (ringChar K) := ringChar.charP K
    rw [TauCeti.Place.isTame_iff_not_dvd_ramificationIdx K K⟮h⟯ P' hF (ringChar K)]
    intro hdvd
    have hfund := TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank
      (k := K) (F := K⟮h⟯) P'
    rw [← IsGalois.card_aut_eq_finrank K⟮h⟯ M] at hfund
    exact hchar (hdvd.trans ⟨{Q : TauCeti.Place K M |
      Q.restrict K K⟮h⟯ = P'.restrict K K⟮h⟯}.ncard *
        TauCeti.Place.relativeDegree K K⟮h⟯ P', by rw [← hfund]; ring⟩)
  have hhur := (hurwitz_tame_eq_iff_of_same_constants hF hM hexF hex).mpr htame
  rw [genus_adjoin_eq_zero h hh, ← IsGalois.card_aut_eq_finrank K⟮h⟯ M] at hhur
  have hs_spec : ∀ P' : TauCeti.Place K M,
      1 < TauCeti.Place.ramificationIdx K⟮h⟯ P' → P'.restrict K K⟮h⟯ ∈ s := fun P' hP' ↦
    hs (by
      rw [mem_branchPlacesFinset_iff, TauCeti.Place.isUnramified_iff]
      intro ⟨_, hall⟩
      exact hP'.ne' (hall P' rfl).1)
  have htame_rat := TauCeti.Divisor.degree_tameDifferent_eq_finrank_mul_sum hF hM s hs_spec
  rw [← IsGalois.card_aut_eq_finrank K⟮h⟯ M] at htame_rat
  have hhur_q : (2 * (TauCeti.genus K M : ℚ) - 2) =
      (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℚ) * (-2) +
        (TauCeti.Divisor.degree (TauCeti.Divisor.tameDifferent K M hF) : ℚ) := by
    have hq : (2 * (TauCeti.genus K M : ℚ) - 2) =
        (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℚ) * (2 * ((0 : ℕ) : ℚ) - 2) +
          (TauCeti.Divisor.degree (TauCeti.Divisor.tameDifferent K M hF) : ℚ) := by
      exact_mod_cast hhur
    simpa using hq
  rw [hhur_q, htame_rat]
  ring

private lemma one_sub_inv_ramificationIdxIn_mul_degree_le {K M : Type*} [Field K] [Finite K]
    [Field M] (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ (RatFunc K)] [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤)
    (hchar : ¬ ringChar K ∣ Nat.card (M ≃ₐ[K⟮h⟯] M))
    (P : TauCeti.Place K K⟮h⟯) :
    (1 - 1 / (P.ramificationIdxIn M : ℚ)) * P.degree ≤
      (tameDiffContrib h P : ℚ) * P.degree / 2 := by
  have h1 := one_sub_inv_ramificationIdxIn_le_half_sum h hh ι hnorm hchar P
  dsimp only at h1
  have hcast :
      (∑ P' ∈ (TauCeti.Place.finite_setOf_restrict_eq
          (k' := K) (F' := RatFunc K) K K⟮h⟯ P).toFinset,
        (((TauCeti.Place.ramificationIdx K⟮h⟯ P' - 1) *
          TauCeti.Place.relativeDegree K K⟮h⟯ P' : ℕ) : ℚ)) =
      (tameDiffContrib h P : ℚ) := by
    dsimp only [tameDiffContrib]
    rw [Nat.cast_sum]
  rw [hcast] at h1
  simpa [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℚ) P.degree)

/-- **Theorem `\ref{21e}` (ii) (`maina.tex:924-929`)**, integer form: if `char(K) ∤ #G_h` and
the constant field of the Galois closure `M` is `K`, then `2 g_h - 2 ≤ (deg(h) - 3) · #G_h`. -/
theorem genus_galoisClosure_le_int {K M : Type*} [Field K] [Finite K] [Field M]
    (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    [Algebra.IsSeparable K⟮h⟯ (RatFunc K)]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤)
    (hchar : ¬ ringChar K ∣ Nat.card (M ≃ₐ[K⟮h⟯] M))
    (hex : IsIntegrallyClosedIn K M) :
    2 * (TauCeti.genus K M : ℤ) - 2 ≤
      ((ratDeg h : ℤ) - 3) * (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℤ) := by
  classical
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  let hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  let s : Finset (TauCeti.Place K K⟮h⟯) := branchPlacesFinset K K⟮h⟯ M hF
  have hhur := hurwitz_galoisClosure_eq_sum h hh hchar hex s (Finset.Subset.refl s)
  have hsum_q :
      ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn M : ℚ)) * P.degree ≤ (ratDeg h : ℚ) - 1 := by
    calc
      ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn M : ℚ)) * P.degree
          ≤ ∑ P ∈ s, (tameDiffContrib h P : ℚ) * P.degree / 2 :=
            Finset.sum_le_sum fun P _ ↦
              one_sub_inv_ramificationIdxIn_mul_degree_le h hh ι hnorm hchar P
      _ = (∑ P ∈ s, (tameDiffContrib h P : ℚ) * P.degree) / 2 := (Finset.sum_div ..).symm
      _ ≤ (2 * (ratDeg h : ℚ) - 2) / 2 :=
            div_le_div_of_nonneg_right
              (by exact_mod_cast sum_tameDiffContrib_mul_degree_le h hh hF s) (by norm_num)
      _ = (ratDeg h : ℚ) - 1 := by ring
  have hq : (2 * (TauCeti.genus K M : ℚ) - 2) ≤
      ((ratDeg h : ℚ) - 3) * (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℚ) := by
    rw [hhur]
    have hmul := mul_le_mul_of_nonneg_left (show -2 + ∑ P ∈ s,
        (1 - 1 / (P.ramificationIdxIn M : ℚ)) * P.degree ≤ (ratDeg h : ℚ) - 3 by linarith)
      (Nat.cast_nonneg (α := ℚ) (Nat.card (M ≃ₐ[K⟮h⟯] M)))
    linarith
  exact_mod_cast hq

/-- **Theorem `\ref{21e}` (ii) (`maina.tex:924-929`)**, real form:
`g_h ≤ ((deg(h) - 3) / 2) · #G_h + 1`. -/
theorem genus_galoisClosure_le {K M : Type*} [Field K] [Finite K] [Field M]
    (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    [Algebra.IsSeparable K⟮h⟯ (RatFunc K)]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤)
    (hchar : ¬ ringChar K ∣ Nat.card (M ≃ₐ[K⟮h⟯] M))
    (hex : IsIntegrallyClosedIn K M) :
    (TauCeti.genus K M : ℝ) ≤
      ((ratDeg h : ℝ) - 3) / 2 * (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℝ) + 1 := by
  have hz : (2 * (TauCeti.genus K M : ℝ) - 2) ≤
      ((ratDeg h : ℝ) - 3) * (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℝ) := by
    exact_mod_cast genus_galoisClosure_le_int h hh ι hnorm hchar hex
  linarith

/-- **Equation `(ii2)` (`maina.tex:997-1003`)**: refined genus bound retaining the exact
ramification contribution `1 - 1 / e(P_∞^t)` at `P_∞^t` in the Galois closure `M`. -/
theorem genus_galoisClosure_le_with_infty {K M : Type*} [Field K] [Finite K] [Field M]
    {f g : K[X]} (hcop : IsCoprime f g) (hg : g ≠ 0) {h : RatFunc K}
    (heq : h = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g)
    (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    [Algebra.IsSeparable K⟮h⟯ (RatFunc K)]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤)
    (hchar : ¬ ringChar K ∣ Nat.card (M ≃ₐ[K⟮h⟯] M))
    (hex : IsIntegrallyClosedIn K M) :
    (TauCeti.genus K M : ℝ) ≤
      (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℝ) / 4 *
        ((ratDeg h : ℝ) + (∑ q ∈ monicIrreducibleFactors g, q.natDegree : ℕ) +
          (deltaGT f g : ℝ) - 4 - 2 / ((placeAdjoin h hh none).ramificationIdxIn M : ℝ)) + 1 := by
  classical
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  let hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  let pInf := placeAdjoin h hh none
  let s : Finset (TauCeti.Place K K⟮h⟯) := insert pInf (branchPlacesFinset K K⟮h⟯ M hF)
  have hhur := hurwitz_galoisClosure_eq_sum h hh hchar hex s (Finset.subset_insert _ _)
  have hsum_split :
      ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn M : ℚ)) * P.degree =
        (1 - 1 / (pInf.ramificationIdxIn M : ℚ)) +
          ∑ P ∈ s.erase pInf, (1 - 1 / (P.ramificationIdxIn M : ℚ)) * P.degree := by
    rw [← Finset.add_sum_erase s _ (Finset.mem_insert_self _ _),
      placeAdjoin_degree, Nat.cast_one, mul_one]
  have hsum_erase :
      ∑ P ∈ s.erase pInf, (1 - 1 / (P.ramificationIdxIn M : ℚ)) * P.degree ≤
        ((ratDeg h : ℚ) + (∑ q ∈ monicIrreducibleFactors g, q.natDegree : ℕ) +
          (deltaGT f g : ℚ) - 2) / 2 := by
    calc
      ∑ P ∈ s.erase pInf, (1 - 1 / (P.ramificationIdxIn M : ℚ)) * P.degree
          ≤ ∑ P ∈ s.erase pInf, (tameDiffContrib h P : ℚ) * P.degree / 2 :=
            Finset.sum_le_sum fun P _ ↦
              one_sub_inv_ramificationIdxIn_mul_degree_le h hh ι hnorm hchar P
      _ = (∑ P ∈ s.erase pInf, (tameDiffContrib h P : ℚ) * P.degree) / 2 :=
            (Finset.sum_div ..).symm
      _ ≤ ((ratDeg h : ℚ) + (∑ q ∈ monicIrreducibleFactors g, q.natDegree : ℕ) +
            (deltaGT f g : ℚ) - 2) / 2 :=
            div_le_div_of_nonneg_right (by
              exact_mod_cast sum_tameDiffContrib_mul_degree_erase_infty_le hcop hg heq hh hF
                (s.erase pInf) (Finset.notMem_erase pInf s)) (by norm_num)
  have hq : (2 * (TauCeti.genus K M : ℚ) - 2) ≤
      (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℚ) / 2 *
        ((ratDeg h : ℚ) + (∑ q ∈ monicIrreducibleFactors g, q.natDegree : ℕ) +
          (deltaGT f g : ℚ) - 4 - 2 / (pInf.ramificationIdxIn M : ℚ)) := by
    rw [hhur, hsum_split]
    have hdiv2 : (2 / (pInf.ramificationIdxIn M : ℚ)) / 2 =
        1 / (pInf.ramificationIdxIn M : ℚ) := by ring
    have hinner :
        -2 + ((1 - 1 / (pInf.ramificationIdxIn M : ℚ)) +
            ∑ P ∈ s.erase pInf, (1 - 1 / (P.ramificationIdxIn M : ℚ)) * P.degree) ≤
          ((ratDeg h : ℚ) + (∑ q ∈ monicIrreducibleFactors g, q.natDegree : ℕ) +
            (deltaGT f g : ℚ) - 4 - 2 / (pInf.ramificationIdxIn M : ℚ)) / 2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner
      (Nat.cast_nonneg (α := ℚ) (Nat.card (M ≃ₐ[K⟮h⟯] M)))
    linarith [mul_div_assoc (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℚ)
      ((ratDeg h : ℚ) + (∑ q ∈ monicIrreducibleFactors g, q.natDegree : ℕ) +
        (deltaGT f g : ℚ) - 4 - 2 / (pInf.ramificationIdxIn M : ℚ)) 2]
  have hr := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hr ⊢
  linarith

end RamificationAndGenusBounds

section PropositionPregene

private lemma ringChar_prime_and_dvd_card {K : Type*} [Field K] [Fintype K] :
    Nat.Prime (ringChar K) ∧ ringChar K ∣ Fintype.card K := by
  obtain ⟨p, hp_char, n, hp_prime, hcard⟩ := FiniteField.card' (K := K)
  have hpeq : ringChar K = p := ringChar.eq_iff.mpr hp_char
  rw [hpeq, hcard]
  exact ⟨hp_prime, dvd_pow_self p n.pos.ne'⟩

/-- If `gcd(q, (r + 1)!) = 1` and `deg(h) = r + 1`, then `K(X) / K(h)` is separable. -/
theorem isSeparable_adjoin_of_coprime_card_factorial {K : Type*} [Field K] [Fintype K]
    {h : RatFunc K} {r : ℕ} (hdeg : ratDeg h = r + 1)
    (hcop : Nat.Coprime (Fintype.card K) (r + 1).factorial) :
    Algebra.IsSeparable K⟮h⟯ (RatFunc K) := by
  have hh : ¬ ∃ c : K, h = RatFunc.C c := by
    rw [← ratDeg_pos_iff_ne_C, hdeg]
    omega
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  obtain ⟨hp_prime, hp_dvd⟩ := ringChar_prime_and_dvd_card (K := K)
  have hp_not_dvd_fact : ¬ ringChar K ∣ (r + 1).factorial := fun hpf ↦
    hp_prime.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_dvd hpf)
  have hp_not_dvd_deg : ¬ ringChar K ∣ r + 1 := fun hpd ↦
    hp_not_dvd_fact (hpd.trans (Nat.dvd_factorial (Nat.succ_pos r) le_rfl))
  have hcharK : CharP K (ringChar K) := ringChar.charP K
  have hcharKh : CharP K⟮h⟯ (ringChar K) :=
    charP_of_injective_algebraMap (algebraMap K K⟮h⟯).injective (ringChar K)
  have : ExpChar K⟮h⟯ (ringChar K) := (expChar_prime_iff K⟮h⟯ hp_prime).mpr hcharKh
  obtain ⟨n, hn⟩ := finInsepDegree_eq_pow (F := K⟮h⟯) (E := RatFunc K) (ringChar K)
  have hmul := Field.finSepDegree_mul_finInsepDegree K⟮h⟯ (RatFunc K)
  rw [finrank_adjoin_eq_ratDeg, hdeg, hn] at hmul
  have hn0 : n = 0 := by
    by_contra hnpos
    have hdvd_pow : ringChar K ∣ ringChar K ^ n := dvd_pow_self _ hnpos
    have hdvd_r : ringChar K ∣ r + 1 := hdvd_pow.trans ⟨_, by rw [← hmul, mul_comm]⟩
    exact hp_not_dvd_deg hdvd_r
  rw [isSeparable_iff_finInsepDegree_eq_one, hn, hn0, pow_zero]

/-- The Galois group `G_h = Gal(M_h / K(h))` embeds into `Sym(deg(h))`, so `#G_h ∣ (r + 1)!`. -/
theorem card_aut_galoisClosure_dvd_factorial {K M : Type*} [Field K] [Field M]
    (h : RatFunc K) {r : ℕ} (hdeg : ratDeg h = r + 1)
    [Algebra K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    [Algebra.IsSeparable K⟮h⟯ (RatFunc K)]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤) :
    Nat.card (M ≃ₐ[K⟮h⟯] M) ∣ (r + 1).factorial := by
  classical
  have hh : ¬ ∃ c : K, h = RatFunc.C c := by
    rw [← ratDeg_pos_iff_ne_C, hdeg]
    omega
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Nonempty (RatFunc K →ₐ[K⟮h⟯] M) := ⟨ι⟩
  let φ : (M ≃ₐ[K⟮h⟯] M) →* Equiv.Perm (RatFunc K →ₐ[K⟮h⟯] M) :=
    MulAction.toPermHom (M ≃ₐ[K⟮h⟯] M) (RatFunc K →ₐ[K⟮h⟯] M)
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    have hfix : ∀ f : RatFunc K →ₐ[K⟮h⟯] M, σ • f = f := fun f ↦
      DFunLike.congr_fun hσ f
    have htop : (⊤ : IntermediateField K⟮h⟯ M) ≤
        IntermediateField.fixedField (Subgroup.zpowers σ) := by
      rw [← hnorm, IntermediateField.normalClosure_def'']
      refine iSup_le fun τ ↦ ?_
      rw [IntermediateField.le_fixedField_iff_le_fixingSubgroup, Subgroup.zpowers_le,
        IntermediateField.mem_fixingSubgroup_iff]
      rintro _ ⟨y, ⟨x, rfl⟩, rfl⟩
      have heq := AlgHom.ext_iff.mp (hfix (τ.toAlgHom.comp ι)) x
      simpa [AlgEquiv.smul_algHom_apply] using heq
    rw [IntermediateField.le_fixedField_iff_le_fixingSubgroup,
      IntermediateField.fixingSubgroup_top, Subgroup.zpowers_le] at htop
    exact htop
  have hdvd : Nat.card (M ≃ₐ[K⟮h⟯] M) ∣
      Nat.card (Equiv.Perm (RatFunc K →ₐ[K⟮h⟯] M)) := by
    have hequiv : (M ≃ₐ[K⟮h⟯] M) ≃ φ.range :=
      Equiv.ofBijective φ.rangeRestrict
        ⟨MonoidHom.rangeRestrict_injective_iff.mpr hφ_inj,
          MonoidHom.rangeRestrict_surjective φ⟩
    rw [Nat.card_congr hequiv]
    exact Subgroup.card_subgroup_dvd_card φ.range
  have hcard_perm : Nat.card (Equiv.Perm (RatFunc K →ₐ[K⟮h⟯] M)) = (r + 1).factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, AlgHom.card_of_normal,
      finrank_adjoin_eq_ratDeg, hdeg]
  rwa [hcard_perm] at hdvd

private lemma hasseWeil_div_bound {q : ℕ} {G F g c : ℝ} (hG_pos : 0 < G) (hG_le : G ≤ F)
    (hgen : g ≤ c / 2 * G + 1) :
    ((q : ℝ) - 2 * Real.sqrt q + 1) / F - c * Real.sqrt q ≤
      ((q : ℝ) + 1 - 2 * g * Real.sqrt q) / G := by
  have hsqrt_nn : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have hnum_nn : 0 ≤ (q : ℝ) - 2 * Real.sqrt q + 1 := by
    have hsq : (Real.sqrt q - 1) ^ 2 = (q : ℝ) - 2 * Real.sqrt q + 1 := by
      have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg _)
      linarith [show (Real.sqrt q - 1) ^ 2 = Real.sqrt q ^ 2 - 2 * Real.sqrt q + 1 by ring]
    rw [← hsq]
    exact sq_nonneg _
  have hdiv1 := div_le_div_of_nonneg_left hnum_nn hG_pos hG_le
  have hmul_g : 2 * g * Real.sqrt q ≤ 2 * (c / 2 * G + 1) * Real.sqrt q := by nlinarith
  have hG_ne : G ≠ 0 := hG_pos.ne'
  have hrewrite :
      ((q : ℝ) - 2 * Real.sqrt q + 1) / G - c * Real.sqrt q =
        ((q : ℝ) + 1 - 2 * (c / 2 * G + 1) * Real.sqrt q) / G := by
    field_simp [hG_ne]
    ring
  have hterm1 : ((q : ℝ) - 2 * Real.sqrt q + 1) / G - c * Real.sqrt q ≤
      ((q : ℝ) + 1 - 2 * g * Real.sqrt q) / G := by
    rw [hrewrite]
    exact div_le_div_of_nonneg_right (by linarith) hG_pos.le
  linarith

private lemma dvd_factorial_and_not_dvd_card_aut {K M : Type*} [Field K] [Fintype K] [Field M]
    (h : RatFunc K) {r : ℕ} (hdeg : ratDeg h = r + 1)
    (hcop_q : Nat.Coprime (Fintype.card K) (r + 1).factorial)
    [Algebra K⟮h⟯ M] [IsGalois K⟮h⟯ M] [Algebra.IsSeparable K⟮h⟯ (RatFunc K)]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤) :
    Nat.card (M ≃ₐ[K⟮h⟯] M) ∣ (r + 1).factorial ∧
      ¬ ringChar K ∣ Nat.card (M ≃ₐ[K⟮h⟯] M) := by
  have hG_dvd := card_aut_galoisClosure_dvd_factorial h hdeg ι hnorm
  obtain ⟨hp_prime, hp_dvd⟩ := ringChar_prime_and_dvd_card (K := K)
  refine ⟨hG_dvd, fun hpG ↦ hp_prime.not_dvd_one
    (hcop_q ▸ Nat.dvd_gcd hp_dvd (hpG.trans hG_dvd))⟩

/-- **Proposition `\ref{pregene}` (`maina.tex:1059-1071`)**: if `h = f / g` has coprime numerator
and denominator, `deg(h) = r + 1`, `gcd(q, (r + 1)!) = 1`, and the Galois closure `M` of
`K(X) / K(h)` has exact constant field `K`, then
`#T^1_split(h) ≥ (q - 2√q + 1)/(r + 1)! - (r - 2)√q - (r + 1 + ∑_i deg(g_i))/2`. -/
theorem le_ncard_tSplitOne_of_isIntegrallyClosedIn {K M : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Field M] {f g : K[X]} {r : ℕ}
    (hcop : IsCoprime f g) (hg : g ≠ 0) {h : RatFunc K}
    (heq : h = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g)
    (hdeg : ratDeg h = r + 1)
    (hcop_q : Nat.Coprime (Fintype.card K) (r + 1).factorial)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤)
    (hex : IsIntegrallyClosedIn K M) :
    ((Fintype.card K : ℝ) - 2 * Real.sqrt (Fintype.card K) + 1) / ((r + 1).factorial : ℝ) -
      ((r : ℝ) - 2) * Real.sqrt (Fintype.card K) -
      ((r : ℝ) + 1 + (∑ q ∈ monicIrreducibleFactors g, q.natDegree : ℕ)) / 2 ≤
        ((tSplitOne h).ncard : ℝ) := by
  have hh : ¬ ∃ c : K, h = RatFunc.C c := by rw [← ratDeg_pos_iff_ne_C, hdeg]; omega
  have : Algebra.IsSeparable K⟮h⟯ (RatFunc K) :=
    isSeparable_adjoin_of_coprime_card_factorial hdeg hcop_q
  obtain ⟨hG_dvd, hchar⟩ := dvd_factorial_and_not_dvd_card_aut h hdeg hcop_q ι hnorm
  have hest := le_ncard_tSplitOne_real h hh ι hnorm hex
  have hgen := genus_galoisClosure_le h hh ι hnorm hchar hex
  have hram := card_ramifiedDegOneFinset_le_and_card_branchPlacesFinset_le hcop hg heq hh ι hnorm
  have hG_pos : (0 : ℝ) < Nat.card (M ≃ₐ[K⟮h⟯] M) := by
    rw [IsGalois.card_aut_eq_finrank K⟮h⟯ M]
    exact_mod_cast Module.finrank_pos (R := K⟮h⟯) (M := M)
  have hG_le : (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℝ) ≤ ((r + 1).factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (r + 1)) hG_dvd
  have hgen_r : (TauCeti.genus K M : ℝ) ≤
      ((r : ℝ) - 2) / 2 * (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℝ) + 1 := by
    rw [hdeg] at hgen; push_cast at hgen; linarith
  have hmain := hasseWeil_div_bound (q := Fintype.card K) hG_pos hG_le hgen_r
  have hram_nat : (ramifiedDegOneFinset h hh).card ≤
      r + 1 + ∑ q ∈ monicIrreducibleFactors g, q.natDegree := by
    have h1 := hram.1.trans (hram.2.trans (min_le_right _ _))
    have hd := deltaGT_le_one f g
    rw [hdeg] at h1; omega
  have hram_r : ((ramifiedDegOneFinset h hh).card : ℝ) / 2 ≤
      ((r : ℝ) + 1 + (∑ q ∈ monicIrreducibleFactors g, q.natDegree : ℕ)) / 2 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hram_nat) (by norm_num)
  linarith

/-- **Corollary of Proposition `\ref{pregene}` (`maina.tex:1059-1071`)** for good rational
functions: if `h = f / g` is good of degree `r + 1` with `gcd(q, (r + 1)!) = 1`, then
`#T^1_split(h)` satisfies the lower bound of Proposition `\ref{pregene}`. -/
theorem le_ncard_tSplitOne_of_isGood {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {f g : K[X]} {r : ℕ} (hcop : IsCoprime f g) (hg : g ≠ 0)
    (hdeg : ratDeg (algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g) = r + 1)
    (hcop_q : Nat.Coprime (Fintype.card K) (r + 1).factorial)
    (hgood : IsGood (algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g)) :
    let h := algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g
    ((Fintype.card K : ℝ) - 2 * Real.sqrt (Fintype.card K) + 1) / ((r + 1).factorial : ℝ) -
      ((r : ℝ) - 2) * Real.sqrt (Fintype.card K) -
      ((r : ℝ) + 1 + (∑ q ∈ monicIrreducibleFactors g, q.natDegree : ℕ)) / 2 ≤
        ((tSplitOne h).ncard : ℝ) := by
  intro h
  have hh : ¬ ∃ c : K, h = RatFunc.C c := by rw [← ratDeg_pos_iff_ne_C, hdeg]; omega
  have : Algebra.IsSeparable K⟮h⟯ (RatFunc K) :=
    isSeparable_adjoin_of_coprime_card_factorial hdeg hcop_q
  obtain ⟨M, _, _, _, _, _, _, ι, hnorm⟩ := exists_galoisClosure h hh
  exact le_ncard_tSplitOne_of_isIntegrallyClosedIn hcop hg rfl hdeg hcop_q ι hnorm
    (isIntegrallyClosedIn_of_isGood h hh M ι hnorm hgood)

/-- Existence form of Proposition `\ref{pregene}` (`maina.tex:1059-1071`) for good rational
functions: `h` is `(r, l)`-good for `l = #T^1_split(h)`, satisfying the lower bound. -/
theorem exists_isGoodRational_le_of_isGood {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {f g : K[X]} {r : ℕ} (hcop : IsCoprime f g) (hg : g ≠ 0)
    (hdeg : ratDeg (algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g) = r + 1)
    (hcop_q : Nat.Coprime (Fintype.card K) (r + 1).factorial)
    (hgood : IsGood (algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g)) :
    let h := algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g
    ∃ l : ℕ, IsGoodRational h r l ∧
      ((Fintype.card K : ℝ) - 2 * Real.sqrt (Fintype.card K) + 1) / ((r + 1).factorial : ℝ) -
        ((r : ℝ) - 2) * Real.sqrt (Fintype.card K) -
        ((r : ℝ) + 1 + (∑ q ∈ monicIrreducibleFactors g, q.natDegree : ℕ)) / 2 ≤ (l : ℝ) := by
  intro h
  refine ⟨(tSplitOne h).ncard, ?_, le_ncard_tSplitOne_of_isGood hcop hg hdeg hcop_q hgood⟩
  rw [isGoodRational_iff_le_ncard_tSplitOne]
  exact ⟨hdeg, (Set.ncard_pos (Set.toFinite _)).mpr ((isGood_iff_tSplitOne_nonempty h).mp hgood),
    le_rfl⟩

end PropositionPregene

section ExplicitConstruction

private lemma isCoprime_prod_X_sub_C_of_notMem {K : Type*} [Field K]
    {S : Finset K} {a : K} (ha : a ∉ S) :
    IsCoprime (∏ s ∈ S, (Polynomial.X - Polynomial.C s)) (Polynomial.X - Polynomial.C a) := by
  classical
  refine IsCoprime.prod_left fun s hs ↦ ?_
  have hne : a - s ≠ 0 := sub_ne_zero.mpr fun h ↦ ha (h ▸ hs)
  refine ⟨Polynomial.C (a - s)⁻¹, -Polynomial.C (a - s)⁻¹, ?_⟩
  calc
    Polynomial.C (a - s)⁻¹ * (Polynomial.X - Polynomial.C s) +
        -Polynomial.C (a - s)⁻¹ * (Polynomial.X - Polynomial.C a)
        = Polynomial.C (a - s)⁻¹ * (Polynomial.C a - Polynomial.C s) := by ring
    _ = Polynomial.C (a - s)⁻¹ * Polynomial.C (a - s) := by rw [map_sub]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]

private lemma natDegree_prod_X_sub_C {K : Type*} [Field K] (S : Finset K) :
    (∏ s ∈ S, (Polynomial.X - Polynomial.C s)).natDegree = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert s S hs ih =>
      have hmon : (∏ t ∈ S, (Polynomial.X - Polynomial.C t)).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      rw [Finset.prod_insert hs, Polynomial.natDegree_mul' (by
        rw [Polynomial.leadingCoeff_X_sub_C, hmon.leadingCoeff]; simp),
        Polynomial.natDegree_X_sub_C, ih, Finset.card_insert_of_notMem hs]
      omega

private lemma ramificationIdxIn_placeAdjoin_none_linear_denom {K M : Type*} [Field K] [Finite K]
    [Field M] {f : K[X]} {a : K} {r : ℕ} (hr : 1 ≤ r)
    (hcop : IsCoprime f (Polynomial.X - Polynomial.C a)) (hfdeg : f.natDegree = r + 1)
    {h : RatFunc K}
    (heq : h = algebraMap K[X] (RatFunc K) f /
      algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C a))
    (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤)
    (hchar : ¬ ringChar K ∣ Nat.card (M ≃ₐ[K⟮h⟯] M)) :
    (placeAdjoin h hh none).ramificationIdxIn M = r := by
  classical
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  set g : K[X] := Polynomial.X - Polynomial.C a
  have hg_ne : g ≠ 0 := Polynomial.X_sub_C_ne_zero a
  have hg_irr : Irreducible g := Polynomial.irreducible_X_sub_C a
  have hgdeg : g.natDegree = 1 := Polynomial.natDegree_X_sub_C a
  have hlt_fg : g.natDegree < f.natDegree := by omega
  let fib : Finset (TauCeti.Place K (RatFunc K)) :=
    (TauCeti.Place.finite_setOf_restrict_eq
      (k' := K) (F' := RatFunc K) K K⟮h⟯ (placeAdjoin h hh none)).toFinset
  have hfib_eq : fib = {TauCeti.Place.adicOfIrreducible hg_irr, TauCeti.Place.infty K} := by
    ext P'
    rw [Set.Finite.mem_toFinset]
    change P'.restrict K K⟮h⟯ = placeAdjoin h hh none ↔ _
    rw [restrict_eq_placeAdjoin_none_iff hcop hg_ne heq hh P',
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨q, hqm, _, rfl⟩ | ⟨_, rfl⟩)
      · rw [monicIrreducibleFactors_X_sub_C, Finset.mem_singleton] at hqm
        subst hqm; exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl ⟨g, by rw [monicIrreducibleFactors_X_sub_C]; exact Finset.mem_singleton_self _,
          hg_irr, rfl⟩
      · exact Or.inr ⟨hlt_fg, rfl⟩
  have hram_g : TauCeti.Place.ramificationIdx K⟮h⟯ (TauCeti.Place.adicOfIrreducible hg_irr) =
    1 := by
    rw [ramificationIdx_adicOfIrreducible_of_dvd hcop hg_ne heq hh hg_irr dvd_rfl]
    refine multiplicity_eq_of_dvd_of_not_dvd (by simp) fun hdvd2 ↦ ?_
    have hle := Polynomial.natDegree_le_of_dvd hdvd2 hg_ne
    rw [Polynomial.natDegree_pow, hgdeg] at hle; omega
  have hram_inf : TauCeti.Place.ramificationIdx K⟮h⟯ (TauCeti.Place.infty K) = r := by
    rw [ramificationIdx_infty_of_lt hcop hg_ne heq hh hlt_fg, hfdeg, hgdeg]; omega
  rw [ramificationIdxIn_galoisClosure_eq_lcm h hh ι hnorm hchar (placeAdjoin h hh none)]
  change fib.lcm (fun P' ↦ TauCeti.Place.ramificationIdx K⟮h⟯ P') = r
  rw [hfib_eq, Finset.lcm_insert, Finset.lcm_singleton, hram_g, hram_inf]
  simp

/-- **Proposition `\ref{linear-denominator-construction}` (`maina.tex:1111-1125`)**: for `1 ≤ r`,
`gcd(q, (r + 1)!) = 1`, `S ⊆ K` of cardinality `r + 1`, and `a ∉ S`, the function
`h(x) = (∏ s ∈ S, (x - s)) / (x - a)` is good, `(r, #T^1_split(h))`-good, satisfies
`#T^1_split(h) ≥ (q - 2√q + 1)/(r + 1)! - ((r - 2)(r + 1)/(2r))√q - (r^2 + r + 2)/(2r)`,
and when `r = 1` satisfies `#T^1_split(h) ≥ (q - 1)/2`. -/
theorem good_prod_sub_div_X_sub_C {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {r : ℕ} (hr : 1 ≤ r) (hcop_q : Nat.Coprime (Fintype.card K) (r + 1).factorial)
    {S : Finset K} (hS : S.card = r + 1) {a : K} (ha : a ∉ S) :
    let h : RatFunc K :=
      algebraMap K[X] (RatFunc K) (∏ s ∈ S, (Polynomial.X - Polynomial.C s)) /
        algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C a)
    IsGood h ∧ IsGoodRational h r (tSplitOne h).ncard ∧
      ((Fintype.card K : ℝ) - 2 * Real.sqrt (Fintype.card K) + 1) / ((r + 1).factorial : ℝ) -
        (((r : ℝ) - 2) * ((r : ℝ) + 1) / (2 * (r : ℝ))) * Real.sqrt (Fintype.card K) -
        ((r : ℝ) ^ 2 + (r : ℝ) + 2) / (2 * (r : ℝ)) ≤
          ((tSplitOne h).ncard : ℝ) ∧
      (r = 1 → ((Fintype.card K : ℝ) - 1) / 2 ≤ ((tSplitOne h).ncard : ℝ)) := by
  classical
  intro h
  set f : K[X] := ∏ s ∈ S, (Polynomial.X - Polynomial.C s)
  set g : K[X] := Polynomial.X - Polynomial.C a
  have hcop : IsCoprime f g := isCoprime_prod_X_sub_C_of_notMem ha
  have hg : g ≠ 0 := Polynomial.X_sub_C_ne_zero a
  have hfdeg : f.natDegree = r + 1 := (natDegree_prod_X_sub_C S).trans hS
  have hgdeg : g.natDegree = 1 := Polynomial.natDegree_X_sub_C a
  have hdeg : ratDeg h = r + 1 := by
    rw [show h = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g from rfl,
      ratDeg_eq_max_natDegree_of_isCoprime hcop hg, hfdeg, hgdeg]; omega
  have hh : ¬ ∃ c : K, h = RatFunc.C c := by rw [← ratDeg_pos_iff_ne_C, hdeg]; omega
  have hgood : IsGood h := by
    rw [isGood_def]
    refine ⟨some 0, le_antisymm (ncard_ratFiber_le_ratDeg h hh (some 0)) ?_⟩
    have hsub : (S.image some : Set (Option K)) ⊆ ratFiber h (some 0) := by
      rintro u hu
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu
      obtain ⟨s, hs, rfl⟩ := hu
      rw [mem_ratFiber_iff, show h = algebraMap K[X] (RatFunc K) f /
        algebraMap K[X] (RatFunc K) g from rfl, ratEval_of_div_some hcop hg]
      have hgs : g.eval s ≠ 0 := by
        dsimp only [g]
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
        exact fun hEq ↦ ha (hEq ▸ hs)
      have hfs : f.eval s = 0 := by
        dsimp only [f]; rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hs (by simp)
      simp [hgs, hfs]
    calc
      ratDeg h = S.card := by rw [hdeg, hS]
      _ = (S.image some).card := (Finset.card_image_of_injective S (Option.some_injective K)).symm
      _ = (S.image some : Set (Option K)).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (ratFiber h (some 0)).ncard := Set.ncard_le_ncard hsub (finite_ratFiber h hh (some 0))
  have hgood_rat : IsGoodRational h r (tSplitOne h).ncard := by
    rw [isGoodRational_iff_le_ncard_tSplitOne]
    exact ⟨hdeg, (Set.ncard_pos (Set.toFinite _)).mpr ((isGood_iff_tSplitOne_nonempty h).mp hgood),
      le_rfl⟩
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  have : Algebra.IsSeparable K⟮h⟯ (RatFunc K) :=
    isSeparable_adjoin_of_coprime_card_factorial hdeg hcop_q
  obtain ⟨M, _, _, _, _, _, _, ι, hnorm⟩ := exists_galoisClosure h hh
  have hex : IsIntegrallyClosedIn K M := isIntegrallyClosedIn_of_isGood h hh M ι hnorm hgood
  obtain ⟨hG_dvd, hchar⟩ := dvd_factorial_and_not_dvd_card_aut h hdeg hcop_q ι hnorm
  let hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  let hM : TauCeti.IsFunctionField K M := hF.finite_extension
  let pInf := placeAdjoin h hh none
  have he_inf : pInf.ramificationIdxIn M = r :=
    ramificationIdxIn_placeAdjoin_none_linear_denom hr hcop hfdeg rfl hh ι hnorm hchar
  have hdelta : deltaGT f g = 1 := deltaGT_of_lt (by omega)
  have hsum_g : ∑ q ∈ monicIrreducibleFactors g, q.natDegree = 1 :=
    sum_natDegree_monicIrreducibleFactors_X_sub_C a
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < r).ne'
  have hgen_r : (TauCeti.genus K M : ℝ) ≤
      (((r : ℝ) - 2) * ((r : ℝ) + 1) / (2 * (r : ℝ))) / 2 *
        (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℝ) + 1 := by
    have hgen := genus_galoisClosure_le_with_infty hcop hg rfl hh ι hnorm hchar hex
    rw [hdeg, hsum_g, hdelta, show (placeAdjoin h hh none).ramificationIdxIn M = r from he_inf]
      at hgen
    have halg : (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℝ) / 4 *
          (((r + 1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) - 4 - 2 / (r : ℝ)) + 1 =
        (((r : ℝ) - 2) * ((r : ℝ) + 1) / (2 * (r : ℝ))) / 2 *
          (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℝ) + 1 := by push_cast; field_simp [hr_ne]; ring
    linarith
  have hG_pos : (0 : ℝ) < Nat.card (M ≃ₐ[K⟮h⟯] M) := by
    rw [IsGalois.card_aut_eq_finrank K⟮h⟯ M]
    exact_mod_cast Module.finrank_pos (R := K⟮h⟯) (M := M)
  have hG_le : (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℝ) ≤ ((r + 1).factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (r + 1)) hG_dvd
  have hbound_gen :
      ((Fintype.card K : ℝ) - 2 * Real.sqrt (Fintype.card K) + 1) / ((r + 1).factorial : ℝ) -
        (((r : ℝ) - 2) * ((r : ℝ) + 1) / (2 * (r : ℝ))) * Real.sqrt (Fintype.card K) -
        ((r : ℝ) ^ 2 + (r : ℝ) + 2) / (2 * (r : ℝ)) ≤ ((tSplitOne h).ncard : ℝ) := by
    have hhw := (abs_le.mp (hasse_weil_bound hM hex)).1
    have hmain := hasseWeil_div_bound (q := Fintype.card K) hG_pos hG_le hgen_r
    have hN1 : ((Fintype.card K : ℝ) + 1 - 2 * (TauCeti.genus K M : ℝ) *
        Real.sqrt (Fintype.card K)) / (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℝ) ≤
        (Nat.card {P' : TauCeti.Place K M // P'.degree = 1} : ℝ) /
          (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hG_pos.le
    let A := ramifiedDegOneRelativeOneFinset h hh M
    have hA_erase_card : (A.erase pInf).card ≤ r + 1 := by
      have h1 := card_branchPlacesFinset_erase_infty_le hcop hg rfl hh hF
        ((Finset.erase_subset pInf A).trans ((ramifiedDegOneRelativeOneFinset_subset h hh M).trans
          (ramifiedDegOneFinset_subset_branchPlacesFinset h hh hF)))
        (Finset.notMem_erase pInf A)
      rw [hdeg, hsum_g, hdelta] at h1; omega
    have hsum_erase :
        ∑ P ∈ A.erase pInf, (1 : ℝ) / P.ramificationIdxIn M ≤ ((r : ℝ) + 1) / 2 := by
      calc
        ∑ P ∈ A.erase pInf, (1 : ℝ) / P.ramificationIdxIn M
            ≤ ∑ _P ∈ A.erase pInf, (1 : ℝ) / 2 := by
              refine Finset.sum_le_sum fun P hP ↦ ?_
              have hnotU := ((mem_ramifiedDegOneFinset_iff_galois h hh ι hnorm P).mp
                (ramifiedDegOneRelativeOneFinset_subset h hh M (Finset.mem_of_mem_erase hP))).2
              have hne1 : P.ramificationIdxIn M ≠ 1 := by
                rwa [ne_eq, ← isUnramified_iff_ramificationIdxIn_eq_one hF]
              have hpos := TauCeti.Place.ramificationIdxIn_pos (P := P) hM
              exact one_div_le_one_div_of_le (by norm_num)
                (by exact_mod_cast (show 2 ≤ P.ramificationIdxIn M by omega))
        _ = ((A.erase pInf).card : ℝ) / 2 := by
              simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        _ ≤ ((r : ℝ) + 1) / 2 := div_le_div_of_nonneg_right (by exact_mod_cast hA_erase_card)
              (by norm_num)
    have hsum_A : ∑ P ∈ A, (1 : ℝ) / P.ramificationIdxIn M ≤
        ((r : ℝ) ^ 2 + (r : ℝ) + 2) / (2 * (r : ℝ)) := by
      have halg : ((r : ℝ) + 1) / 2 + 1 / (r : ℝ) =
          ((r : ℝ) ^ 2 + (r : ℝ) + 2) / (2 * (r : ℝ)) := by field_simp [hr_ne]
      by_cases hpInf : pInf ∈ A
      · rw [← Finset.add_sum_erase A _ hpInf, he_inf]; linarith
      · rw [Finset.erase_eq_of_notMem hpInf] at hsum_erase
        have : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
        linarith
    have hsplit := ncard_tSplitOne_eq_real h hh ι hnorm
    change ((tSplitOne h).ncard : ℝ) =
      (Nat.card {P' : TauCeti.Place K M // P'.degree = 1} : ℝ) / Nat.card (M ≃ₐ[K⟮h⟯] M) -
        ∑ P ∈ A, (1 : ℝ) / P.ramificationIdxIn M at hsplit
    linarith
  have hbound_one : r = 1 → ((Fintype.card K : ℝ) - 1) / 2 ≤ ((tSplitOne h).ncard : ℝ) := by
    intro hr1; subst hr1
    have hG_ge2 : 2 ≤ Nat.card (M ≃ₐ[K⟮h⟯] M) := by
      have hmul := Module.finrank_mul_finrank K⟮h⟯ ι.fieldRange M
      let e₀ : RatFunc K ≃ₐ[K⟮h⟯] ↥ι.fieldRange := AlgEquiv.ofInjectiveField ι
      have hfr_eq : Module.finrank K⟮h⟯ ι.fieldRange = 2 := by
        rw [← LinearEquiv.finrank_eq e₀.toLinearEquiv, finrank_adjoin_eq_ratDeg, hdeg]
      rw [IsGalois.card_aut_eq_finrank K⟮h⟯ M, ← hmul, hfr_eq]
      exact Nat.le_mul_of_pos_right 2 Module.finrank_pos
    have hG_eq2 : Nat.card (M ≃ₐ[K⟮h⟯] M) = 2 := le_antisymm
      (Nat.le_of_dvd (by decide) (by simpa [Nat.factorial_succ] using hG_dvd)) hG_ge2
    have hgen0 : (TauCeti.genus K M : ℝ) = 0 := by
      rw [hG_eq2] at hgen_r; norm_num at hgen_r; exact_mod_cast hgen_r
    have hram := card_ramifiedDegOneFinset_le_and_card_branchPlacesFinset_le hcop hg rfl hh ι hnorm
    have hram_le2 : ((ramifiedDegOneFinset h hh).card : ℝ) ≤ 2 := by
      have h1 := hram.1.trans (hram.2.trans (min_le_left _ _))
      rw [hdeg] at h1
      exact_mod_cast (show (ramifiedDegOneFinset h hh).card ≤ 2 by omega)
    have hest := le_ncard_tSplitOne_real h hh ι hnorm hex
    rw [hgen0, hG_eq2] at hest; norm_num at hest; linarith
  exact ⟨hgood, hgood_rat, hbound_gen, hbound_one⟩

/-- **Remark (`maina.tex:1160-1167`)**: for `1 ≤ r`, `S ⊆ K` of size `r + 1`, and `a ∉ S`,
`h(x) = (∏ s ∈ S, (x - s)) / (x - a)` has two distinct poles `∞` and `a`, so `K(h) ≠ K(p)` for
every polynomial `p ∈ K[X]`. -/
theorem not_adjoin_eq_polynomial_prod_sub_div_X_sub_C {K : Type*} [Field K]
    {r : ℕ} (hr : 1 ≤ r) {S : Finset K} (hS : S.card = r + 1) {a : K} (ha : a ∉ S)
    (p : K[X]) :
    let h : RatFunc K :=
      algebraMap K[X] (RatFunc K) (∏ s ∈ S, (Polynomial.X - Polynomial.C s)) /
        algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C a)
    K⟮h⟯ ≠ K⟮algebraMap K[X] (RatFunc K) p⟯ := by
  classical
  intro h
  set f : K[X] := ∏ s ∈ S, (Polynomial.X - Polynomial.C s)
  set g : K[X] := Polynomial.X - Polynomial.C a
  have hcop : IsCoprime f g := isCoprime_prod_X_sub_C_of_notMem ha
  have hg : g ≠ 0 := Polynomial.X_sub_C_ne_zero a
  have hfdeg : f.natDegree = r + 1 := (natDegree_prod_X_sub_C S).trans hS
  have hgdeg : g.natDegree = 1 := Polynomial.natDegree_X_sub_C a
  have hdeg : ratDeg h = r + 1 := by
    rw [show h = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g from rfl,
      ratDeg_eq_max_natDegree_of_isCoprime hcop hg, hfdeg, hgdeg]; omega
  have hh : ¬ ∃ c : K, h = RatFunc.C c := by rw [← ratDeg_pos_iff_ne_C, hdeg]; omega
  have hnone : ratEval h none = none := by
    rw [show h = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g from rfl,
      ratEval_of_div_none hcop hg]
    exact ite_eq_left_iff.mpr fun hle ↦ absurd (by omega : g.natDegree < f.natDegree) hle
  have hsome : ratEval h (some a) = none := by
    rw [show h = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g from rfl,
      ratEval_of_div_some hcop hg]
    exact ite_eq_left_iff.mpr fun hne ↦ absurd (by simp [g]) hne
  exact not_adjoin_eq_polynomial_of_pole_none_and_some hh a hnone hsome p

end ExplicitConstruction

end Papers.arxiv_2605_11465
