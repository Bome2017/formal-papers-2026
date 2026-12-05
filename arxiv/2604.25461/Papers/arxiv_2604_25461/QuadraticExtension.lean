module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayaki Kudo, Yuto Nogata, "Cyclotomic
   Numbers of Order $q-1$ over $\mathbb{F}_{q^r}$", arXiv:2604.25461,
   https://arxiv.org/abs/2604.25461. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2604_25461.Defs

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot
import Papers.arxiv_2604_25461.PolynomialPrelims

/-!
# Cyclotomic Numbers of Order $q - 1$ over Quadratic Extensions $\mathbb{F}_{q^2} / \mathbb{F}_q$

This module formalizes Section 3.1 of Kudo–Nogata (`arXiv:2604.25461`), determining the exact
cyclotomic numbers $(a, b)_{q - 1}$ in a quadratic finite-field extension $L / K$ ($[L : K] = 2$)
under standard Lean axioms.

## Main declarations

* `quadraticDiscriminant`, `quadraticDiscriminant_def`, `algebraMap_quadraticDiscriminant`:
  the quadratic discriminant $\Delta(a, b) = (1 + u - v)^2 - 4u \in K$ where
  $u = \mathrm{N}_{L/K}(\omega)^a$ and $v = \mathrm{N}_{L/K}(\omega)^b$.
* `cyclotomicNumber_of_finrank_two_of_odd_card` (with three-case corollaries): exact formula for
  $(a, b)_{|K|-1}$ when $|K|$ is odd in terms of vanishing and squareness of $\Delta(a, b)$.
* `cyclotomicNumber_of_finrank_two_of_charTwo` (with explicit three-branch forms): exact formula
  for $(a, b)_{|K|-1}$ in characteristic $2$ via $c = 1 + u + v$ and
  $\mathrm{Tr}_{K / \mathbb{F}_2}(u / c^2)$.
* `cyclotomicNumber_mem_zero_one_two_of_finrank_two`, `cyclotomicNumber_le_two_of_finrank_two`,
  `cyclotomicNumber_lt_ceil_half_of_four_le_card_of_finrank_two`: universal $\{0, 1, 2\}$ bound
  and strict inequality $(a, b)_{|K|-1} < \lceil k / 2 \rceil$ for $|K| \ge 4$.

## Source correspondence

* `arXiv:2604.25461` (`main.tex`, Section 3.1):
  * Line 626: `quadraticDiscriminant`, `quadraticDiscriminant_def`,
    `algebraMap_quadraticDiscriminant`.
  * `\label{prop:r2-discriminant-general}`: `cyclotomicNumber_of_finrank_two_of_odd_card`,
    `cyclotomicNumber_eq_one_of_finrank_two_of_odd_card`,
    `cyclotomicNumber_eq_zero_of_finrank_two_of_odd_card`,
    `cyclotomicNumber_eq_two_of_finrank_two_of_odd_card`.
  * `\label{prop:r2-char2-general}`: `cyclotomicNumber_of_finrank_two_of_charTwo`,
    `cyclotomicNumber_eq_one_of_finrank_two_of_charTwo`,
    `cyclotomicNumber_eq_zero_of_finrank_two_of_charTwo`,
    `cyclotomicNumber_eq_two_of_finrank_two_of_charTwo`,
    `cyclotomicNumber_of_finrank_two_of_charTwo_cases`.
  * `\label{cor:r2-general-bound}`: `cyclotomicNumber_mem_zero_one_two_of_finrank_two`,
    `cyclotomicNumber_le_two_of_finrank_two`,
    `cyclotomicNumber_lt_ceil_half_of_four_le_card_of_finrank_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_25461

open IntermediateField Polynomial
open scoped Finset

/-! ### 1. Quadratic Discriminant -/

section QuadraticDiscriminant

/-- The quadratic discriminant $\Delta(a, b) := (1 + u - v)^2 - 4u \in K$, where
$u = \mathrm{N}_{L/K}(\omega)^a$ and $v = \mathrm{N}_{L/K}(\omega)^b$. -/
noncomputable def quadraticDiscriminant (K : Type*) {L : Type*} [Field K] [Field L]
    [Algebra K L] (ω : Lˣ) (a b : ℕ) : K :=
  (1 + ((normGen K ω ^ a : Kˣ) : K) - ((normGen K ω ^ b : Kˣ) : K)) ^ 2 -
    4 * ((normGen K ω ^ a : Kˣ) : K)

/-- Definitional unfolding of `quadraticDiscriminant`. -/
theorem quadraticDiscriminant_def (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (ω : Lˣ) (a b : ℕ) :
    quadraticDiscriminant K ω a b =
      (1 + ((normGen K ω ^ a : Kˣ) : K) - ((normGen K ω ^ b : Kˣ) : K)) ^ 2 -
        4 * ((normGen K ω ^ a : Kˣ) : K) := by rfl

/-- Embedding `quadraticDiscriminant K ω a b` into $L$ gives
$(1 + \omega^{ak} - \omega^{bk})^2 - 4\omega^{ak}$. -/
theorem algebraMap_quadraticDiscriminant {K L : Type*} [Field K] [Fintype K] [Field L]
    [Fintype L] [Algebra K L] (ω : Lˣ) (a b : ℕ) :
    algebraMap K L (quadraticDiscriminant K ω a b) =
      (1 + (ω : L) ^ (a * relNormIndex K L) - (ω : L) ^ (b * relNormIndex K L)) ^ 2 -
        4 * (ω : L) ^ (a * relNormIndex K L) := by
  simp only [quadraticDiscriminant_def, map_sub, map_pow, map_add, map_one, map_mul, map_ofNat,
    algebraMap_normGen_pow]

end QuadraticDiscriminant

/-! ### 2. Decomposition of the Norm-Fiber Set in a Quadratic Extension -/

section QuadraticPolyHelpers

variable {K : Type*} [Field K]

private lemma quadPoly_monic (b c : K) : (X ^ 2 + C b * X + C c : K[X]).Monic := by monicity!

private lemma quadPoly_natDegree (b c : K) : (X ^ 2 + C b * X + C c : K[X]).natDegree = 2 := by
  compute_degree!

private lemma eq_quadPoly_of_monic_natDegree_two {f : K[X]} (hm : f.Monic)
    (hd : f.natDegree = 2) :
    f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  ext n
  match n with
  | 0 => simp
  | 1 => simp
  | 2 =>
    have h12 : (1 : ℕ) ≠ 2 := by decide
    simp only [coeff_add, coeff_X_pow, ↓reduceIte, coeff_C_mul, coeff_X, coeff_C,
      OfNat.ofNat_ne_zero, h12, mul_zero, add_zero]
    simpa only [leadingCoeff, hd] using hm.leadingCoeff
  | n + 3 =>
    rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n + 3)]
    simp [coeff_X_pow]

private lemma eq_linear_of_monic_natDegree_one {f : K[X]} (hm : f.Monic) (hd : f.natDegree = 1) :
    f = X + C (f.coeff 0) := by
  ext n
  match n with
  | 0 => simp
  | 1 =>
    simp only [coeff_add, coeff_X_one, coeff_C, one_ne_zero, ↓reduceIte, add_zero]
    simpa only [leadingCoeff, hd] using hm.leadingCoeff
  | n + 2 =>
    rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n + 2)]
    simp [coeff_X]

private lemma irreducible_quadPoly_iff_no_root (b c : K) :
    Irreducible (X ^ 2 + C b * X + C c : K[X]) ↔ ∀ r : K, r ^ 2 + b * r + c ≠ 0 := by
  have hm := quadPoly_monic b c
  have hd := quadPoly_natDegree b c
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    roots_eq_zero_iff_not_isRoot hm.ne_zero]
  simp [IsRoot.def]

end QuadraticPolyHelpers

section QuadraticDecomposition

private lemma minpoly_natDegree_eq_two_of_not_mem_range {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (hr : Module.finrank K L = 2) {x : L}
    (hx : x ∉ Set.range (algebraMap K L)) : (minpoly K x).natDegree = 2 := by
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hdvd : Module.finrank K K⟮x⟯ ∣ 2 :=
    hr ▸ ⟨Module.finrank K⟮x⟯ L, (Module.finrank_mul_finrank K K⟮x⟯ L).symm⟩
  have hdeg_eq : (minpoly K x).natDegree = Module.finrank K K⟮x⟯ :=
    (IntermediateField.adjoin.finrank hint).symm
  have hne1 : Module.finrank K K⟮x⟯ ≠ 1 := by
    intro h1
    have hlin := eq_linear_of_monic_natDegree_one (minpoly.monic hint) (hdeg_eq.trans h1)
    have ha : aeval x (minpoly K x) = 0 := minpoly.aeval K x
    rw [hlin, map_add, aeval_X, aeval_C] at ha
    exact hx ⟨-((minpoly K x).coeff 0), by
      rw [map_neg]; exact (eq_neg_of_add_eq_zero_left ha).symm⟩
  rw [hdeg_eq]
  exact ((Nat.Prime.dvd_iff_eq Nat.prime_two hne1).mp hdvd).symm

private lemma minpoly_eq_quadPoly_of_norm_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (hr : Module.finrank K L = 2) {u v : K} {x : L}
    (hu : Algebra.norm K x = u) (hv : Algebra.norm K (x + 1) = v)
    (hx : x ∉ Set.range (algebraMap K L)) :
    minpoly K x = X ^ 2 + C (1 + u - v) * X + C u := by
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hdeg : (minpoly K x).natDegree = 2 := minpoly_natDegree_eq_two_of_not_mem_range hr hx
  have hfin : (minpoly K x).natDegree = Module.finrank K L := hdeg.trans hr.symm
  have hc0 : (minpoly K x).coeff 0 = u := by
    rw [minpoly_coeff_zero_eq_sign_mul_norm_of_natDegree_eq_finrank hfin, hr, neg_one_sq, one_mul,
      hu]
  have hev : (minpoly K x).eval (-1) = v := by
    rw [minpoly_eval_neg_one_eq_sign_mul_norm_add_one_of_natDegree_eq_finrank hfin, hr,
      neg_one_sq, one_mul, hv]
  have hform := eq_quadPoly_of_monic_natDegree_two (minpoly.monic hint) hdeg
  have hev' : (minpoly K x).eval (-1) = 1 - (minpoly K x).coeff 1 + u := by
    conv_lhs => rw [hform]
    simp [hc0]; ring
  have hc1 : (minpoly K x).coeff 1 = 1 + u - v := by
    have hEq : 1 - (minpoly K x).coeff 1 + u = v := hev'.symm.trans hev
    linear_combination -hEq
  rw [hform, hc0, hc1]

private lemma card_roots_of_irreducible_natDegree_two {K L : Type*} [Field K] [Finite K]
    [Field L] [Fintype L] [Algebra K L] (hr : Module.finrank K L = 2) {p : K[X]}
    (hp_monic : p.Monic) (hp_deg : p.natDegree = 2) (hp_irred : Irreducible p)
    [DecidablePred fun x : L ↦ aeval x p = 0] :
    #(Finset.univ.filter fun x : L ↦ aeval x p = 0) = 2 := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  have _ : Fact (Irreducible p) := ⟨hp_irred⟩
  let pb := AdjoinRoot.powerBasis hp_monic.ne_zero
  have _ : Module.Finite K (AdjoinRoot p) := Module.Finite.of_basis pb.basis
  have _ : Finite (AdjoinRoot p) := Module.finite_of_finite K
  let _ : Fintype (AdjoinRoot p) := Fintype.ofFinite (AdjoinRoot p)
  have hdim : Module.finrank K (AdjoinRoot p) = 2 := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hp_deg]
  have hcard : Fintype.card (AdjoinRoot p) = Fintype.card L := by
    rw [Module.card_eq_pow_finrank (K := K) (V := AdjoinRoot p),
      Module.card_eq_pow_finrank (K := K) (V := L), hdim, hr]
  have hroot_pow : (AdjoinRoot.root p) ^ Fintype.card L = AdjoinRoot.root p := by
    rw [← hcard]; exact FiniteField.pow_card _
  have hdvdK : p ∣ (X ^ Fintype.card L - X : K[X]) := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
    simp [hroot_pow]
  have hdvdL : p.map (algebraMap K L) ∣ (X ^ Fintype.card L - X : L[X]) := by
    simpa using Polynomial.map_dvd (algebraMap K L) hdvdK
  set fL : L[X] := X ^ Fintype.card L - X
  have hfL_roots : fL.roots = Finset.univ.val := FiniteField.roots_X_pow_card_sub_X L
  have hfL_ne : fL ≠ 0 := by
    intro h0
    have hcard0 := congrArg Multiset.card hfL_roots
    simp [h0] at hcard0
    exact Fintype.card_ne_zero hcard0.symm
  have hlt : 1 < Fintype.card L := Fintype.one_lt_card
  have hfL_deg : fL.natDegree = Fintype.card L := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; exact hlt),
      natDegree_X_pow]
  have hfL_splits : fL.Splits := splits_iff_card_roots.mpr (by
    rw [hfL_roots, hfL_deg]; exact Finset.card_univ)
  have hpL_splits : (p.map (algebraMap K L)).Splits := hfL_splits.of_dvd hfL_ne hdvdL
  have hpL_le : (p.map (algebraMap K L)).roots ≤ Finset.univ.val :=
    hfL_roots ▸ Polynomial.roots.le_of_dvd hfL_ne hdvdL
  have hpL_nodup : (p.map (algebraMap K L)).roots.Nodup :=
    Multiset.nodup_of_le hpL_le Finset.univ.nodup
  have hpL_ne : p.map (algebraMap K L) ≠ 0 := (hp_monic.map (algebraMap K L)).ne_zero
  have hpL_card : (p.map (algebraMap K L)).roots.card = 2 := by
    rw [splits_iff_card_roots.mp hpL_splits,
      natDegree_map_eq_of_injective (algebraMap K L).injective, hp_deg]
  have hfilt : (Finset.univ.filter fun x : L ↦ aeval x p = 0) =
      (p.map (algebraMap K L)).roots.toFinset := by
    ext x
    simp [mem_roots hpL_ne, IsRoot.def, eval_map_algebraMap]
  rw [hfilt, Multiset.toFinset_card_of_nodup hpL_nodup, hpL_card]

private lemma card_norm_fibers_outside_range {K L : Type*} [Field K] [Finite K] [Field L]
    [Fintype L] [Algebra K L] (hr : Module.finrank K L = 2) (u v : K)
    [DecidablePred fun x : L ↦
      Algebra.norm K x = u ∧ Algebra.norm K (x + 1) = v ∧ x ∉ Set.range (algebraMap K L)]
    [Decidable (Irreducible (X ^ 2 + C (1 + u - v) * X + C u : K[X]))] :
    #(Finset.univ.filter fun x : L ↦
        Algebra.norm K x = u ∧ Algebra.norm K (x + 1) = v ∧ x ∉ Set.range (algebraMap K L)) =
      if Irreducible (X ^ 2 + C (1 + u - v) * X + C u : K[X]) then 2 else 0 := by
  classical
  set p : K[X] := X ^ 2 + C (1 + u - v) * X + C u
  split_ifs with hp
  · have hfilt : (Finset.univ.filter fun x : L ↦
        Algebra.norm K x = u ∧ Algebra.norm K (x + 1) = v ∧ x ∉ Set.range (algebraMap K L)) =
        Finset.univ.filter fun x : L ↦ aeval x p = 0 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hu, hv, hx⟩
        dsimp only [p]
        rw [← minpoly_eq_quadPoly_of_norm_eq hr hu hv hx]
        exact minpoly.aeval K x
      · intro ha
        have hx : x ∉ Set.range (algebraMap K L) := by
          rintro ⟨r, rfl⟩
          have hr0 : r ^ 2 + (1 + u - v) * r + u = 0 := (algebraMap K L).injective <| by
            simpa [p] using ha
          exact (irreducible_quadPoly_iff_no_root (1 + u - v) u).mp hp r hr0
        have hmp : minpoly K x = p :=
          (minpoly.eq_of_irreducible_of_monic hp ha (quadPoly_monic (1 + u - v) u)).symm
        have hfin : (minpoly K x).natDegree = Module.finrank K L := by
          rw [hmp, quadPoly_natDegree, hr]
        have hu : Algebra.norm K x = u := by
          have hc0 := minpoly_coeff_zero_eq_sign_mul_norm_of_natDegree_eq_finrank hfin
          rw [hr, neg_one_sq, one_mul, hmp] at hc0
          simpa [p] using hc0.symm
        have hv : Algebra.norm K (x + 1) = v := by
          have hev := minpoly_eval_neg_one_eq_sign_mul_norm_add_one_of_natDegree_eq_finrank hfin
          rw [hr, neg_one_sq, one_mul, hmp] at hev
          have hpval : p.eval (-1) = v := by simp [p]; ring
          exact hev.symm.trans hpval
        exact ⟨hu, hv, hx⟩
    rw [hfilt]
    exact card_roots_of_irreducible_natDegree_two hr (quadPoly_monic (1 + u - v) u)
      (quadPoly_natDegree (1 + u - v) u) hp
  · have hempty : (Finset.univ.filter fun x : L ↦
        Algebra.norm K x = u ∧ Algebra.norm K (x + 1) = v ∧
          x ∉ Set.range (algebraMap K L)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro x _ ⟨hu, hv, hx⟩
      have hmp := minpoly_eq_quadPoly_of_norm_eq hr hu hv hx
      exact hp (hmp ▸ minpoly.irreducible (Algebra.IsIntegral.isIntegral x))
    rw [hempty, Finset.card_empty]

private lemma card_norm_fibers_in_range {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] (hr : Module.finrank K L = 2) (u v : K)
    [DecidablePred fun x : L ↦
      Algebra.norm K x = u ∧ Algebra.norm K (x + 1) = v ∧ x ∈ Set.range (algebraMap K L)]
    [DecidablePred fun r : K ↦ r ^ 2 = u ∧ (r + 1) ^ 2 = v] :
    #(Finset.univ.filter fun x : L ↦
        Algebra.norm K x = u ∧ Algebra.norm K (x + 1) = v ∧ x ∈ Set.range (algebraMap K L)) =
      #(Finset.univ.filter fun r : K ↦ r ^ 2 = u ∧ (r + 1) ^ 2 = v) := by
  symm
  refine Finset.card_bij (fun (r : K) _ ↦ algebraMap K L r) (fun r hr_mem ↦ ?_)
    (fun _ _ _ _ h ↦ (algebraMap K L).injective h) (fun x hx_mem ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr_mem ⊢
    refine ⟨?_, ?_, ⟨r, rfl⟩⟩
    · rw [Algebra.norm_algebraMap, hr]; exact hr_mem.1
    · rw [← map_one (algebraMap K L), ← map_add, Algebra.norm_algebraMap, hr]; exact hr_mem.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx_mem
    obtain ⟨hu, hv, r, rfl⟩ := hx_mem
    refine ⟨r, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Algebra.norm_algebraMap, hr] at hu
    rw [← map_one (algebraMap K L), ← map_add, Algebra.norm_algebraMap, hr] at hv
    exact ⟨hu, hv⟩

private lemma cyclotomicNumber_eq_card_in_add_card_out {K L : Type*} [Field K] [Fintype K]
    [Field L] [Fintype L] [Algebra K L] (hr : Module.finrank K L = 2) {ω : Lˣ}
    (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ)
    [DecidablePred fun r : K ↦
      r ^ 2 = ((normGen K ω ^ a : Kˣ) : K) ∧ (r + 1) ^ 2 = ((normGen K ω ^ b : Kˣ) : K)]
    [Decidable (Irreducible (X ^ 2 +
      C (1 + ((normGen K ω ^ a : Kˣ) : K) - ((normGen K ω ^ b : Kˣ) : K)) * X +
      C ((normGen K ω ^ a : Kˣ) : K) : K[X]))] :
    cyclotomicNumber ω (Fintype.card K - 1) a b =
      #(Finset.univ.filter fun r : K ↦
        r ^ 2 = ((normGen K ω ^ a : Kˣ) : K) ∧ (r + 1) ^ 2 = ((normGen K ω ^ b : Kˣ) : K)) +
        if Irreducible (X ^ 2 +
          C (1 + ((normGen K ω ^ a : Kˣ) : K) - ((normGen K ω ^ b : Kˣ) : K)) * X +
          C ((normGen K ω ^ a : Kˣ) : K) : K[X]) then 2 else 0 := by
  classical
  rw [cyclotomicNumber_order_card_sub_one_eq_card_norm_fibers hω a b]
  set u : K := ((normGen K ω ^ a : Kˣ) : K)
  set v : K := ((normGen K ω ^ b : Kˣ) : K)
  set S : Finset L := Finset.univ.filter fun x : L ↦
    Algebra.norm K x = u ∧ Algebra.norm K (x + 1) = v
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (fun x : L ↦ x ∈ Set.range (algebraMap K L))
  have hSin : #(S.filter fun x : L ↦ x ∈ Set.range (algebraMap K L)) =
      #(Finset.univ.filter fun r : K ↦ r ^ 2 = u ∧ (r + 1) ^ 2 = v) := by
    have hfilt : S.filter (fun x : L ↦ x ∈ Set.range (algebraMap K L)) =
        Finset.univ.filter fun x : L ↦
          Algebra.norm K x = u ∧ Algebra.norm K (x + 1) = v ∧ x ∈ Set.range (algebraMap K L) := by
      ext x; simp [S, and_assoc]
    rw [hfilt]
    exact card_norm_fibers_in_range hr u v
  have hSout : #(S.filter fun x : L ↦ x ∉ Set.range (algebraMap K L)) =
      if Irreducible (X ^ 2 + C (1 + u - v) * X + C u : K[X]) then 2 else 0 := by
    have hfilt : S.filter (fun x : L ↦ x ∉ Set.range (algebraMap K L)) =
        Finset.univ.filter fun x : L ↦
          Algebra.norm K x = u ∧ Algebra.norm K (x + 1) = v ∧ x ∉ Set.range (algebraMap K L) := by
      ext x; simp [S, and_assoc]
    rw [hfilt]
    exact card_norm_fibers_outside_range hr u v
  rw [← hsplit, hSin, hSout]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact congrArg Finset.card (Finset.ext fun r ↦ by simp [u, v])
  · split_ifs <;> rfl

end QuadraticDecomposition

/-! ### 3. Odd Characteristic: Discriminant Formula -/

section OddCharacteristic

private lemma two_ne_zero_of_odd_card {K : Type*} [Field K] [Fintype K]
    (hq : Odd (Fintype.card K)) : (2 : K) ≠ 0 := by
  obtain ⟨p, hchar, n, hp_prime, hcard⟩ := FiniteField.card' (K := K)
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    have heven : Even (Fintype.card K) := by
      rw [hcard]; exact even_two.pow_of_ne_zero n.pos.ne'
    exact (Nat.not_even_iff_odd.mpr hq) heven
  intro h2
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h2)
  exact hp_ne2 ((Nat.Prime.dvd_iff_eq Nat.prime_two hp_prime.ne_one).mp hdvd).symm

private lemma card_sq_pair_eq_ite_of_two_ne_zero {K : Type*} [Field K] [Fintype K]
    (h2 : (2 : K) ≠ 0) (u v : K)
    [DecidablePred fun r : K ↦ r ^ 2 = u ∧ (r + 1) ^ 2 = v]
    [Decidable ((1 + u - v) ^ 2 - 4 * u = 0)] :
    #(Finset.univ.filter fun r : K ↦ r ^ 2 = u ∧ (r + 1) ^ 2 = v) =
      if (1 + u - v) ^ 2 - 4 * u = 0 then 1 else 0 := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  set Δ : K := (1 + u - v) ^ 2 - 4 * u
  set r₀ : K := (v - u - 1) / 2
  have hr₀_iff : ∀ r : K, r ^ 2 = u ∧ (r + 1) ^ 2 = v ↔ r = r₀ ∧ Δ = 0 := by
    intro r
    constructor
    · rintro ⟨hu, hv⟩
      have hlin : 2 * r = v - u - 1 := by linear_combination hv - hu
      have hr_eq : r = r₀ := eq_div_of_mul_eq h2 (by rw [mul_comm]; exact hlin)
      have hΔ : Δ = 0 := by
        dsimp only [Δ]; linear_combination (1 + u - v - 2 * r) * hlin + 4 * hu
      exact ⟨hr_eq, hΔ⟩
    · rintro ⟨rfl, hΔ⟩
      have h2r : 2 * r₀ = v - u - 1 := mul_div_cancel₀ _ h2
      have h4u : 4 * (r₀ ^ 2 - u) = 0 := by
        linear_combination hΔ + (2 * r₀ + (v - u - 1)) * h2r
      have hu : r₀ ^ 2 = u := sub_eq_zero.mp ((mul_eq_zero.mp h4u).resolve_left h4)
      have hv : (r₀ + 1) ^ 2 = v := by linear_combination hu + h2r
      exact ⟨hu, hv⟩
  split_ifs with hΔ
  · change Δ = 0 at hΔ
    have hfilt : (Finset.univ.filter fun r : K ↦ r ^ 2 = u ∧ (r + 1) ^ 2 = v) = {r₀} := by
      ext r; simp [hr₀_iff r, hΔ]
    rw [hfilt, Finset.card_singleton]
  · change Δ ≠ 0 at hΔ
    have hfilt : (Finset.univ.filter fun r : K ↦ r ^ 2 = u ∧ (r + 1) ^ 2 = v) = ∅ := by
      ext r; simp [hr₀_iff r, hΔ]
    rw [hfilt, Finset.card_empty]

private lemma irreducible_quadPoly_iff_not_isSquare {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (u v : K) :
    Irreducible (X ^ 2 + C (1 + u - v) * X + C u : K[X]) ↔
      ¬ IsSquare ((1 + u - v) ^ 2 - 4 * u) := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  rw [irreducible_quadPoly_iff_no_root, IsSquare]
  push Not
  constructor
  · intro hno s hs
    let r : K := (s - (1 + u - v)) / 2
    have h2r : 2 * r = s - (1 + u - v) := mul_div_cancel₀ _ h2
    have h4eval : 4 * (r ^ 2 + (1 + u - v) * r + u) = 0 := by
      linear_combination (2 * r + (1 + u - v) + s) * h2r - hs
    exact hno r ((mul_eq_zero.mp h4eval).resolve_left h4)
  · intro hnsq r hr
    exact hnsq (2 * r + (1 + u - v)) (by linear_combination -4 * hr)

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

/-- In a quadratic finite-field extension $L / K$ of odd cardinality $|K|$, $(a, b)_{|K|-1}$
equals $1$ if $\Delta(a, b) = 0$, $0$ if $\Delta(a, b)$ is a nonzero square in $K$, and $2$ if
$\Delta(a, b)$ is a nonsquare in $K$. -/
theorem cyclotomicNumber_of_finrank_two_of_odd_card (hr : Module.finrank K L = 2)
    (hq : Odd (Fintype.card K)) {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ)
    [Decidable (quadraticDiscriminant K ω a b = 0)]
    [Decidable (IsSquare (quadraticDiscriminant K ω a b))] :
    cyclotomicNumber ω (Fintype.card K - 1) a b =
      if quadraticDiscriminant K ω a b = 0 then 1
      else if IsSquare (quadraticDiscriminant K ω a b) then 0
      else 2 := by
  classical
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd_card hq
  rw [cyclotomicNumber_eq_card_in_add_card_out hr hω a b]
  set u : K := ((normGen K ω ^ a : Kˣ) : K)
  set v : K := ((normGen K ω ^ b : Kˣ) : K)
  have hΔ_def : quadraticDiscriminant K ω a b = (1 + u - v) ^ 2 - 4 * u :=
    quadraticDiscriminant_def K ω a b
  rw [card_sq_pair_eq_ite_of_two_ne_zero h2 u v]
  have hirr := irreducible_quadPoly_iff_not_isSquare h2 u v
  by_cases h0 : (1 + u - v) ^ 2 - 4 * u = 0
  · have hsq : IsSquare ((1 + u - v) ^ 2 - 4 * u) := h0 ▸ IsSquare.zero
    have hnirr : ¬ Irreducible (X ^ 2 + C (1 + u - v) * X + C u : K[X]) := by
      rw [hirr]; exact not_not.mpr hsq
    simp only [hΔ_def, h0, hnirr, ↓reduceIte, add_zero]
  · by_cases hsq : IsSquare ((1 + u - v) ^ 2 - 4 * u)
    · have hnirr : ¬ Irreducible (X ^ 2 + C (1 + u - v) * X + C u : K[X]) := by
        rw [hirr]; exact not_not.mpr hsq
      simp only [hΔ_def, h0, hsq, hnirr, ↓reduceIte, add_zero]
    · have hirr' : Irreducible (X ^ 2 + C (1 + u - v) * X + C u : K[X]) := hirr.mpr hsq
      simp only [hΔ_def, h0, hsq, hirr', ↓reduceIte, zero_add]

/-- When $\Delta(a, b) = 0$ in a quadratic extension $L / K$ of odd cardinality,
$(a, b)_{|K|-1} = 1$. -/
theorem cyclotomicNumber_eq_one_of_finrank_two_of_odd_card (hr : Module.finrank K L = 2)
    (hq : Odd (Fintype.card K)) {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) {a b : ℕ}
    (hΔ : quadraticDiscriminant K ω a b = 0) :
    cyclotomicNumber ω (Fintype.card K - 1) a b = 1 := by
  classical
  rw [cyclotomicNumber_of_finrank_two_of_odd_card hr hq hω a b,
    ite_eq_left_iff.mpr fun h ↦ (h hΔ).elim]

/-- When $\Delta(a, b) \neq 0$ is a square in $K$ of odd cardinality, $(a, b)_{|K|-1} = 0$ in a
quadratic extension $L / K$. -/
theorem cyclotomicNumber_eq_zero_of_finrank_two_of_odd_card (hr : Module.finrank K L = 2)
    (hq : Odd (Fintype.card K)) {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) {a b : ℕ}
    (hΔ0 : quadraticDiscriminant K ω a b ≠ 0) (hΔsq : IsSquare (quadraticDiscriminant K ω a b)) :
    cyclotomicNumber ω (Fintype.card K - 1) a b = 0 := by
  classical
  rw [cyclotomicNumber_of_finrank_two_of_odd_card hr hq hω a b,
    ite_eq_right_iff.mpr fun h ↦ (hΔ0 h).elim, ite_eq_left_iff.mpr fun h ↦ (h hΔsq).elim]

/-- When $\Delta(a, b)$ is a nonsquare in $K$ of odd cardinality, $(a, b)_{|K|-1} = 2$ in a
quadratic extension $L / K$. -/
theorem cyclotomicNumber_eq_two_of_finrank_two_of_odd_card (hr : Module.finrank K L = 2)
    (hq : Odd (Fintype.card K)) {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) {a b : ℕ}
    (hΔnsq : ¬ IsSquare (quadraticDiscriminant K ω a b)) :
    cyclotomicNumber ω (Fintype.card K - 1) a b = 2 := by
  classical
  have hΔ0 : quadraticDiscriminant K ω a b ≠ 0 := fun h0 ↦ hΔnsq (h0 ▸ IsSquare.zero)
  rw [cyclotomicNumber_of_finrank_two_of_odd_card hr hq hω a b,
    ite_eq_right_iff.mpr fun h ↦ (hΔ0 h).elim, ite_eq_right_iff.mpr fun h ↦ (hΔnsq h).elim]

end OddCharacteristic

/-! ### 4. Characteristic 2: Artin–Schreier Trace Formula -/

section CharacteristicTwo

private lemma frobenius_two_bijective {K : Type*} [Field K] [Finite K] [CharP K 2] :
    Function.Bijective (fun r : K ↦ r ^ 2) :=
  Finite.injective_iff_bijective.mp (frobenius K 2).injective

private lemma card_sq_pair_eq_ite_of_charTwo {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (u v : K) [DecidablePred fun r : K ↦ r ^ 2 = u ∧ (r + 1) ^ 2 = v]
    [Decidable (1 + u + v = 0)] :
    #(Finset.univ.filter fun r : K ↦ r ^ 2 = u ∧ (r + 1) ^ 2 = v) =
      if 1 + u + v = 0 then 1 else 0 := by
  obtain ⟨r₀, hr₀⟩ := frobenius_two_bijective.2 u
  dsimp only at hr₀
  have huniq : ∀ r : K, r ^ 2 = u ↔ r = r₀ := fun r ↦
    ⟨fun h ↦ frobenius_two_bijective.1 (h.trans hr₀.symm), fun h ↦ h ▸ hr₀⟩
  have hadd_sq : ∀ r : K, (r + 1) ^ 2 = r ^ 2 + 1 := fun r ↦ by
    have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
    linear_combination r * h2
  have hpair : ∀ r : K, r ^ 2 = u ∧ (r + 1) ^ 2 = v ↔ r = r₀ ∧ 1 + u + v = 0 := by
    intro r
    rw [hadd_sq, huniq]
    constructor
    · rintro ⟨rfl, hv⟩
      rw [hr₀] at hv
      refine ⟨rfl, ?_⟩
      rw [← hv]; have h2 : (2 : K) = 0 := CharTwo.two_eq_zero; linear_combination (1 + u) * h2
    · rintro ⟨rfl, hc⟩
      rw [hr₀]
      refine ⟨rfl, ?_⟩
      have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
      linear_combination hc - v * h2
  split_ifs with hc
  · have hfilt : (Finset.univ.filter fun r : K ↦ r ^ 2 = u ∧ (r + 1) ^ 2 = v) = {r₀} := by
      ext r; simp [hpair r, hc]
    rw [hfilt, Finset.card_singleton]
  · have hfilt : (Finset.univ.filter fun r : K ↦ r ^ 2 = u ∧ (r + 1) ^ 2 = v) = ∅ := by
      ext r; simp [hpair r, hc]
    rw [hfilt, Finset.card_empty]

private lemma not_irreducible_quadPoly_of_charTwo_zero {K : Type*} [Field K] [Finite K]
    [CharP K 2] (u : K) :
    ¬ Irreducible (X ^ 2 + C (0 : K) * X + C u : K[X]) := by
  rw [irreducible_quadPoly_iff_no_root]
  push Not
  obtain ⟨r₀, hr₀⟩ := frobenius_two_bijective.2 u
  dsimp only at hr₀
  exact ⟨r₀, by rw [hr₀, zero_mul, add_zero, CharTwo.add_self_eq_zero]⟩

private lemma trace_zmod_two_eq {K : Type*} [Field K] [CharP K 2] (alg : Algebra (ZMod 2) K)
    (x : K) :
    @Algebra.trace (ZMod 2) K _ _ alg x = @Algebra.trace (ZMod 2) K _ _ (ZMod.algebra K 2) x := by
  obtain rfl : alg = ZMod.algebra K 2 := Subsingleton.elim _ _; rfl

private lemma irreducible_quadPoly_iff_trace_eq_one {K : Type*} [Field K] [Finite K] [CharP K 2]
    [Algebra (ZMod 2) K] {c : K} (hc : c ≠ 0) (u : K) :
    Irreducible (X ^ 2 + C c * X + C u : K[X]) ↔ Algebra.trace (ZMod 2) K (u / c ^ 2) = 1 := by
  have h1 : Irreducible (X ^ 2 + C c * X + C u : K[X]) ↔
      Irreducible (X ^ 2 + X + C (u / c ^ 2) : K[X]) := by
    have hm : (X ^ 2 + X + C (u / c ^ 2) : K[X]).Monic := by monicity!
    have hd : (X ^ 2 + X + C (u / c ^ 2) : K[X]).natDegree = 2 := by compute_degree!
    rw [irreducible_quadPoly_iff_no_root,
      hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      roots_eq_zero_iff_not_isRoot hm.ne_zero]
    simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_C]
    constructor
    · intro hno y hy
      apply hno (c * y)
      have hscale : (c * y) ^ 2 + c * (c * y) + u = c ^ 2 * (y ^ 2 + y + u / c ^ 2) := by
        field_simp [hc]
      rw [hscale, hy, mul_zero]
    · intro hno r hr
      apply hno (r / c)
      have hscale : (r / c) ^ 2 + (r / c) + u / c ^ 2 = (r ^ 2 + c * r + u) / c ^ 2 := by
        field_simp [hc]
      rw [hscale, hr, zero_div]
  rw [h1, irreducible_X_sq_add_X_add_C_iff (u / c ^ 2),
    trace_zmod_two_eq (inferInstance : Algebra (ZMod 2) K)]

private lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

/-- In a quadratic finite-field extension $L / K$ of characteristic $2$, setting
$c := 1 + u + v$ with $u = \mathrm{N}_{L/K}(\omega)^a$ and $v = \mathrm{N}_{L/K}(\omega)^b$,
$(a, b)_{|K|-1}$ equals $1$ if $c = 0$, $0$ if $c \neq 0$ and
$\mathrm{Tr}_{K / \mathbb{F}_2}(u / c^2) = 0$, and $2$ otherwise (when the trace is $1$). -/
theorem cyclotomicNumber_of_finrank_two_of_charTwo (hr : Module.finrank K L = 2) [CharP K 2]
    [Algebra (ZMod 2) K] {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ)
    [Decidable (1 + ((normGen K ω ^ a : Kˣ) : K) + ((normGen K ω ^ b : Kˣ) : K) = 0)] :
    let c : K := 1 + ((normGen K ω ^ a : Kˣ) : K) + ((normGen K ω ^ b : Kˣ) : K)
    cyclotomicNumber ω (Fintype.card K - 1) a b =
      if c = 0 then 1
      else if Algebra.trace (ZMod 2) K (((normGen K ω ^ a : Kˣ) : K) / c ^ 2) = 0 then 0
      else 2 := by
  classical
  dsimp only
  rw [cyclotomicNumber_eq_card_in_add_card_out hr hω a b]
  set u : K := ((normGen K ω ^ a : Kˣ) : K)
  set v : K := ((normGen K ω ^ b : Kˣ) : K)
  set c : K := 1 + u + v
  have hsub : 1 + u - v = c := by rw [CharTwo.sub_eq_add]
  rw [card_sq_pair_eq_ite_of_charTwo u v, hsub]
  split_ifs with h1 h2 h3 h4 h5
  · have hc0 : c = 0 := h1
    exact absurd h2 (hc0 ▸ not_irreducible_quadPoly_of_charTwo_zero u)
  · rfl
  · have hirr := (irreducible_quadPoly_iff_trace_eq_one h1 u).mp h3
    exact absurd (hirr.symm.trans h4) (by decide)
  · rfl
  · rfl
  · have htr : Algebra.trace (ZMod 2) K (u / c ^ 2) = 1 :=
      (zmod_two_eq_zero_or_one _).resolve_left h5
    exact absurd ((irreducible_quadPoly_iff_trace_eq_one h1 u).mpr htr) h3

/-- In characteristic $2$, when $c = 1 + u + v = 0$ in a quadratic extension $L / K$,
$(a, b)_{|K|-1} = 1$. -/
theorem cyclotomicNumber_eq_one_of_finrank_two_of_charTwo (hr : Module.finrank K L = 2)
    [CharP K 2] [Algebra (ZMod 2) K] {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) {a b : ℕ}
    (hc : 1 + ((normGen K ω ^ a : Kˣ) : K) + ((normGen K ω ^ b : Kˣ) : K) = 0) :
    cyclotomicNumber ω (Fintype.card K - 1) a b = 1 := by
  classical
  have h := cyclotomicNumber_of_finrank_two_of_charTwo hr hω a b
  dsimp only at h
  rw [h, ite_eq_left_iff.mpr fun h0 ↦ (h0 hc).elim]

/-- In characteristic $2$, when $c = 1 + u + v \neq 0$ and
$\mathrm{Tr}_{K / \mathbb{F}_2}(u / c^2) = 0$, $(a, b)_{|K|-1} = 0$ in a quadratic extension
$L / K$. -/
theorem cyclotomicNumber_eq_zero_of_finrank_two_of_charTwo (hr : Module.finrank K L = 2)
    [CharP K 2] [Algebra (ZMod 2) K] {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) {a b : ℕ}
    (hc : 1 + ((normGen K ω ^ a : Kˣ) : K) + ((normGen K ω ^ b : Kˣ) : K) ≠ 0)
    (htr : Algebra.trace (ZMod 2) K (((normGen K ω ^ a : Kˣ) : K) /
      (1 + ((normGen K ω ^ a : Kˣ) : K) + ((normGen K ω ^ b : Kˣ) : K)) ^ 2) = 0) :
    cyclotomicNumber ω (Fintype.card K - 1) a b = 0 := by
  classical
  have h := cyclotomicNumber_of_finrank_two_of_charTwo hr hω a b
  dsimp only at h
  rw [h, ite_eq_right_iff.mpr fun h0 ↦ (hc h0).elim, ite_eq_left_iff.mpr fun h0 ↦ (h0 htr).elim]

/-- In characteristic $2$, when $c = 1 + u + v \neq 0$ and
$\mathrm{Tr}_{K / \mathbb{F}_2}(u / c^2) = 1$, $(a, b)_{|K|-1} = 2$ in a quadratic extension
$L / K$. -/
theorem cyclotomicNumber_eq_two_of_finrank_two_of_charTwo (hr : Module.finrank K L = 2)
    [CharP K 2] [Algebra (ZMod 2) K] {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) {a b : ℕ}
    (hc : 1 + ((normGen K ω ^ a : Kˣ) : K) + ((normGen K ω ^ b : Kˣ) : K) ≠ 0)
    (htr : Algebra.trace (ZMod 2) K (((normGen K ω ^ a : Kˣ) : K) /
      (1 + ((normGen K ω ^ a : Kˣ) : K) + ((normGen K ω ^ b : Kˣ) : K)) ^ 2) = 1) :
    cyclotomicNumber ω (Fintype.card K - 1) a b = 2 := by
  classical
  have h := cyclotomicNumber_of_finrank_two_of_charTwo hr hω a b
  dsimp only at h
  have hne0 : Algebra.trace (ZMod 2) K (((normGen K ω ^ a : Kˣ) : K) /
      (1 + ((normGen K ω ^ a : Kˣ) : K) + ((normGen K ω ^ b : Kˣ) : K)) ^ 2) ≠ 0 := by
    rw [htr]; decide
  rw [h, ite_eq_right_iff.mpr fun h0 ↦ (hc h0).elim, ite_eq_right_iff.mpr fun h0 ↦ (hne0 h0).elim]

/-- Explicit three-branch characteristic-$2$ formula for $(a, b)_{|K|-1}$ in a quadratic extension
$L / K$, covering $c = 0$, $(c \neq 0, \mathrm{Tr} = 0)$, and $(c \neq 0, \mathrm{Tr} = 1)$. -/
theorem cyclotomicNumber_of_finrank_two_of_charTwo_cases (hr : Module.finrank K L = 2)
    [CharP K 2] [Algebra (ZMod 2) K] {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    let c : K := 1 + ((normGen K ω ^ a : Kˣ) : K) + ((normGen K ω ^ b : Kˣ) : K)
    (c = 0 → cyclotomicNumber ω (Fintype.card K - 1) a b = 1) ∧
    (c ≠ 0 → Algebra.trace (ZMod 2) K (((normGen K ω ^ a : Kˣ) : K) / c ^ 2) = 0 →
      cyclotomicNumber ω (Fintype.card K - 1) a b = 0) ∧
    (c ≠ 0 → Algebra.trace (ZMod 2) K (((normGen K ω ^ a : Kˣ) : K) / c ^ 2) = 1 →
      cyclotomicNumber ω (Fintype.card K - 1) a b = 2) :=
  ⟨cyclotomicNumber_eq_one_of_finrank_two_of_charTwo hr hω,
   cyclotomicNumber_eq_zero_of_finrank_two_of_charTwo hr hω,
   cyclotomicNumber_eq_two_of_finrank_two_of_charTwo hr hω⟩

end CharacteristicTwo

/-! ### 5. Universal Bound for Quadratic Extensions -/

section GeneralBound

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

/-- For every quadratic finite-field extension $L / K$, $(a, b)_{|K|-1} \in \{0, 1, 2\}$. -/
theorem cyclotomicNumber_mem_zero_one_two_of_finrank_two (hr : Module.finrank K L = 2) {ω : Lˣ}
    (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    cyclotomicNumber ω (Fintype.card K - 1) a b ∈ ({0, 1, 2} : Set ℕ) := by
  classical
  obtain ⟨p, hchar, n, hp_prime, hcard⟩ := FiniteField.card' (K := K)
  by_cases hp2 : p = 2
  · subst hp2
    let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
    have h := cyclotomicNumber_of_finrank_two_of_charTwo hr hω a b
    dsimp only at h
    rw [h]; split_ifs <;> simp
  · have hq : Odd (Fintype.card K) := by
      rw [hcard]; exact (hp_prime.odd_of_ne_two hp2).pow
    rw [cyclotomicNumber_of_finrank_two_of_odd_card hr hq hω a b]
    split_ifs <;> simp

/-- For every quadratic finite-field extension $L / K$, $(a, b)_{|K|-1} \le 2$. -/
theorem cyclotomicNumber_le_two_of_finrank_two (hr : Module.finrank K L = 2) {ω : Lˣ}
    (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    cyclotomicNumber ω (Fintype.card K - 1) a b ≤ 2 := by
  have hmem := cyclotomicNumber_mem_zero_one_two_of_finrank_two hr hω a b
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h <;> omega

/-- When $|K| \ge 4$ and $[L : K] = 2$, $(a, b)_{|K|-1} < \lceil k / 2 \rceil$. -/
theorem cyclotomicNumber_lt_ceil_half_of_four_le_card_of_finrank_two (hq : 4 ≤ Fintype.card K)
    (hr : Module.finrank K L = 2) {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    cyclotomicNumber ω (Fintype.card K - 1) a b < ⌈(relNormIndex K L : ℚ) / 2⌉₊ := by
  rw [ceil_half_nat_eq, relNormIndex_of_finrank_eq_two hr]
  have hle := cyclotomicNumber_le_two_of_finrank_two hr hω a b
  omega

end GeneralBound

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section Examples

private lemma exists_gen_units (F : Type*) [Field F] [Finite F] :
    ∃ ω : Fˣ, Subgroup.zpowers ω = ⊤ := by
  obtain ⟨ω, hω⟩ := IsCyclic.exists_zpow_surjective (G := Fˣ)
  exact ⟨ω, top_unique fun u _ ↦ Subgroup.mem_zpowers_iff.mpr (hω u)⟩

/-- Concrete non-vacuity witness on `GaloisField 5 2 / ZMod 5` instantiating the
odd-characteristic discriminant formula (realizing `1`, `2`, and `0`) and `< ⌈k / 2⌉₊`. -/
example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fintype (GaloisField 5 2) := Fintype.ofFinite _
    ∃ ω : (GaloisField 5 2)ˣ, Subgroup.zpowers ω = ⊤ ∧
      cyclotomicNumber ω (Fintype.card (ZMod 5) - 1) 0 2 = 1 ∧
      cyclotomicNumber ω (Fintype.card (ZMod 5) - 1) 0 0 = 2 ∧
      (∃ b : ℕ, cyclotomicNumber ω (Fintype.card (ZMod 5) - 1) 0 b = 0) ∧
      cyclotomicNumber ω (Fintype.card (ZMod 5) - 1) 0 0 <
        ⌈(relNormIndex (ZMod 5) (GaloisField 5 2) : ℚ) / 2⌉₊ := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fintype (GaloisField 5 2) := Fintype.ofFinite _
  obtain ⟨ω, hω⟩ := exists_gen_units (GaloisField 5 2)
  have hr : Module.finrank (ZMod 5) (GaloisField 5 2) = 2 := GaloisField.finrank 5 two_ne_zero
  have hq : Odd (Fintype.card (ZMod 5)) := by rw [ZMod.card]; exact ⟨2, rfl⟩
  have hneg : ((normGen (ZMod 5) ω ^ 2 : (ZMod 5)ˣ) : ZMod 5) = -1 := by
    have h := normGen_pow_eq_neg_one (K := ZMod 5) hω hq
    simpa [ZMod.card] using h
  have hΔ02 : quadraticDiscriminant (ZMod 5) ω 0 2 = 0 := by
    rw [quadraticDiscriminant_def, pow_zero, Units.val_one, hneg]; decide
  have hΔ00 : quadraticDiscriminant (ZMod 5) ω 0 0 = 2 := by
    rw [quadraticDiscriminant_def, pow_zero, Units.val_one]; decide
  have hnsq2 : ¬ IsSquare (2 : ZMod 5) := by
    rintro ⟨r, hr2⟩; revert r hr2; decide
  have htop := zpowers_normGen_eq_top (K := ZMod 5) hω
  have h2u : (2 : ZMod 5) ≠ 0 := by decide
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
    (htop ▸ Subgroup.mem_top (Units.mk0 (2 : ZMod 5) h2u))
  set b : ℕ := (m % (orderOf (normGen (ZMod 5) ω) : ℤ)).toNat
  have hb_pow : normGen (ZMod 5) ω ^ b = Units.mk0 (2 : ZMod 5) h2u := by
    have hpos : 0 < orderOf (normGen (ZMod 5) ω) := orderOf_pos _
    have hcast : (b : ℤ) = m % (orderOf (normGen (ZMod 5) ω) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg m (by positivity))
    rw [← hm, ← Int.mul_ediv_add_emod m (orderOf (normGen (ZMod 5) ω) : ℤ), zpow_add, zpow_mul,
      zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul, ← hcast, zpow_natCast]
  have hΔ0b : quadraticDiscriminant (ZMod 5) ω 0 b = 1 := by
    rw [quadraticDiscriminant_def, pow_zero, Units.val_one, hb_pow, Units.val_mk0]; decide
  refine ⟨ω, hω, ?_, ?_, ⟨b, ?_⟩, ?_⟩
  · rw [cyclotomicNumber_of_finrank_two_of_odd_card hr hq hω 0 2, hΔ02]; simp
  · exact cyclotomicNumber_eq_two_of_finrank_two_of_odd_card hr hq hω (hΔ00 ▸ hnsq2)
  · exact cyclotomicNumber_eq_zero_of_finrank_two_of_odd_card hr hq hω
      (by rw [hΔ0b]; decide) (hΔ0b ▸ IsSquare.one)
  · exact cyclotomicNumber_lt_ceil_half_of_four_le_card_of_finrank_two
      (by rw [ZMod.card]; decide) hr hω 0 0

/-- Concrete non-vacuity witness on `GaloisField 2 2 / ZMod 2` instantiating the
characteristic-$2$ Artin–Schreier trace formula. -/
example :
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
    ∃ ω : (GaloisField 2 2)ˣ, Subgroup.zpowers ω = ⊤ ∧
      cyclotomicNumber ω (Fintype.card (ZMod 2) - 1) 0 0 = 2 := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  obtain ⟨ω, hω⟩ := exists_gen_units (GaloisField 2 2)
  have hr : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 two_ne_zero
  refine ⟨ω, hω, ?_⟩
  have h := cyclotomicNumber_of_finrank_two_of_charTwo hr hω 0 0
  dsimp only at h
  rw [h, pow_zero, Units.val_one]
  have h111 : (1 : ZMod 2) + 1 + 1 = 1 := by decide
  have hval : (1 : ZMod 2) / (1 + 1 + 1) ^ 2 = 1 := by rw [h111, one_pow, div_one]
  have htr : Algebra.trace (ZMod 2) (ZMod 2) ((1 : ZMod 2) / (1 + 1 + 1) ^ 2) = 1 := by
    rw [hval, ← map_one (algebraMap (ZMod 2) (ZMod 2)), Algebra.trace_algebraMap,
      Module.finrank_self]; decide
  rw [ite_eq_right_iff.mpr (by rw [h111]; decide), ite_eq_right_iff.mpr (by rw [htr]; decide)]

end Examples

end Papers.arxiv_2604_25461
