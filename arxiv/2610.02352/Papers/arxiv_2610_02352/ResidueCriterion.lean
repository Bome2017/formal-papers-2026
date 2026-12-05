module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Niedbala Giraudin, "The proportion of
   polynomials over F_2 with positive orthogonal multiplicity", arXiv:2610.02352,
   https://arxiv.org/abs/2610.02352. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Squarefree.Basic
public import Papers.arxiv_2610_02352.BlackburnDichotomy
public import Papers.arxiv_2610_02352.Reciprocity

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Residue-Vanishing Criterion, Prime-Power Multiplicities, and Boundary Counterexamples

This module formalizes the residue-vanishing criterion `ResidueCriterion f` ($\psi_P(f) = 0$ for
every nonlinear monic irreducible divisor $P \mid f$), proves unconditionally that
$m(f) > 0 \iff \text{ResidueCriterion } f$ for every monic $f \in \mathbb{F}_2[T]$ of degree
$d \ge 1$ with $T(T+1) \nmid f$, deduces the theorems of Mesirov–Sweet ($m(P) = 2$) and Lauder
($m(P^e) = 2$) for nonlinear monic irreducibles, and provides explicit squarefree counterexamples
when $T(T+1) \mid f$.

## Main declarations

- `Papers.«arxiv-2610.02352».ResidueCriterion`: predicate asserting `psiPrime P f = 0` for every
  nonlinear (`2 ≤ natDegree`) monic irreducible divisor `P ∣ f`.
- `Papers.«arxiv-2610.02352».orthoMultiplicity_pos_iff_residueCriterion_of_not_dvd`: unconditional
  equivalence `0 < orthoMultiplicity f ↔ ResidueCriterion f` for all monic `f` of degree `d ≥ 1`
  with `¬ (X * (X + 1) ∣ f)`, plus corollaries under `IsCoprime f (X * (X + 1))`,
  `¬ (X + 1 ∣ f)`, and `¬ (X ∣ f)`.
- `Papers.«arxiv-2610.02352».orthoMultiplicity_prime_pow`,
  `Papers.«arxiv-2610.02352».orthoMultiplicity_irreducible`: unconditional proof that
  `orthoMultiplicity (P ^ e) = 2` and `orthoMultiplicity P = 2` for every nonlinear monic
  irreducible `P` and `e ≥ 1`.
- `Papers.«arxiv-2610.02352».counterexample_residueCriterion_deg_two`,
  `Papers.«arxiv-2610.02352».counterexample_residueCriterion_deg_seven`: explicit squarefree monic
  polynomials divisible by `X * (X + 1)` (at degrees `2` and `7`) satisfying
  `ResidueCriterion f` with `orthoMultiplicity f = 0`.

## Source correspondence

`main.tex` Section 2 Remark 3 (lines 217–223) and Section 4
Equation (4) (`eq:crit`, lines 318–327). All declarations in this module are proved unconditionally
under standard Lean axioms. See `README.md#formalization-notes` for the boundary clarification
on $T(T+1) \mid f$.
-/

public section

namespace Papers.arxiv_2610_02352

open Polynomial

/-! ### 1. Residue-Vanishing Criterion Predicate -/

/-- Residue-vanishing criterion on `f : F2Poly`: for every nonlinear (`2 ≤ natDegree`) monic
irreducible divisor `P` of `f`, the local differential trace invariant `psiPrime P f` vanishes. -/
def ResidueCriterion (f : F2Poly) : Prop :=
  ∀ P : F2Poly, P.Monic → Irreducible P → 2 ≤ P.natDegree → P ∣ f → psiPrime P f = 0

/-- Definitional unfolding of `ResidueCriterion`. -/
theorem residueCriterion_def (f : F2Poly) :
    ResidueCriterion f =
      (∀ P : F2Poly, P.Monic → Irreducible P → 2 ≤ P.natDegree → P ∣ f → psiPrime P f = 0) := by
  rfl

/-- Equivalence characterization of `ResidueCriterion`. -/
@[simp, grind =]
theorem residueCriterion_iff (f : F2Poly) :
    ResidueCriterion f ↔
      ∀ P : F2Poly, P.Monic → Irreducible P → 2 ≤ P.natDegree → P ∣ f → psiPrime P f = 0 := by
  rfl

/-! ### 2. Hyperplane Linear Functional and Particular Preimage of $1$ -/

private lemma quotF2_add_self (f : F2Poly) (v : QuotF2 f) : v + v = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [← map_add, CharTwo.add_self_eq_zero, map_zero]

private lemma modByMonic_out_mk_eq {f : F2Poly} (hf : f.Monic) (p : F2Poly) :
    (Quotient.out (Ideal.Quotient.mk (Ideal.span {f}) p)) %ₘ f = p %ₘ f := by
  have hmem : Quotient.out (Ideal.Quotient.mk (Ideal.span {f}) p) - p ∈ Ideal.span {f} :=
    Ideal.Quotient.eq.mp (Quotient.out_eq _)
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  have hzero : (Quotient.out (Ideal.Quotient.mk (Ideal.span {f}) p) - p) %ₘ f = 0 :=
    (modByMonic_eq_zero_iff_dvd hf).mpr ⟨q, hq⟩
  rw [sub_modByMonic] at hzero
  exact sub_eq_zero.mp hzero

private noncomputable def topCoeffLin {f : F2Poly} (hf : f.Monic) :
    QuotF2 f →ₗ[ZMod 2] ZMod 2 where
  toFun v := ((Quotient.out v) %ₘ f).coeff (f.natDegree - 1)
  map_add' v w := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [← map_add, modByMonic_out_mk_eq hf, modByMonic_out_mk_eq hf, modByMonic_out_mk_eq hf,
      add_modByMonic, coeff_add]
  map_smul' c v := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp only [zero_smul, RingHom.id_apply]
      change ((Quotient.out (Ideal.Quotient.mk (Ideal.span {f}) 0)) %ₘ f).coeff
        (f.natDegree - 1) = 0
      rw [modByMonic_out_mk_eq hf, zero_modByMonic, coeff_zero]
    · simp

private lemma topCoeffLin_mk {f : F2Poly} (hf : f.Monic) (p : F2Poly) :
    topCoeffLin hf (Ideal.Quotient.mk (Ideal.span {f}) p) =
      (p %ₘ f).coeff (f.natDegree - 1) :=
  congrArg (fun r : F2Poly ↦ r.coeff (f.natDegree - 1)) (modByMonic_out_mk_eq hf p)

private lemma mem_lowDegSubmodule_iff_topCoeffLin_eq_zero {f : F2Poly} (hf : f.Monic)
    (hd : 1 ≤ f.natDegree) (v : QuotF2 f) :
    v ∈ lowDegSubmodule f ↔ topCoeffLin hf v = 0 := by
  constructor
  · intro hv
    obtain ⟨u, hu_deg, rfl⟩ := mem_lowDegSubmodule_iff.mp hv
    rw [topCoeffLin_mk hf]
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hlt : u.natDegree < f.natDegree - 1 := by
        have h := Polynomial.mem_degreeLT.mp hu_deg
        rwa [Polynomial.degree_eq_natDegree hu0, Nat.cast_lt] at h
      rw [(modByMonic_eq_self_iff hf).mpr (degree_lt_of_natDegree_lt_monic hf hd (by omega))]
      exact coeff_eq_zero_of_natDegree_lt hlt
  · intro htop
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [topCoeffLin_mk hf] at htop
    set r : F2Poly := p %ₘ f
    have hmk_eq : Ideal.Quotient.mk (Ideal.span {f}) r =
        Ideal.Quotient.mk (Ideal.span {f}) p := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨-(p /ₘ f), ?_⟩
      dsimp [r]; rw [modByMonic_eq_sub_mul_div p f]; ring
    refine mem_lowDegSubmodule_iff.mpr ⟨r, ?_, hmk_eq⟩
    rw [Polynomial.mem_degreeLT]
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hr_lt_d : r.natDegree < f.natDegree :=
        natDegree_lt_of_degree_lt_pos hd (degree_modByMonic_lt p hf)
      have hr_ne : r.natDegree ≠ f.natDegree - 1 := fun heq ↦ by
        have hlc := coeff_natDegree_eq_one_of_ne_zero hr0
        rw [heq, htop] at hlc; exact zero_ne_one hlc
      rw [Polynomial.degree_eq_natDegree hr0, Nat.cast_lt]; omega

private lemma isCoprime_X_X_add_one : IsCoprime (X : F2Poly) (X + 1) :=
  ⟨1, 1, by
    calc (1 : F2Poly) * X + 1 * (X + 1) = (X + X) + 1 := by ring
      _ = 1 := by rw [CharTwo.add_self_eq_zero, zero_add]⟩

private lemma exists_preimage_one_frobLinMap {f : F2Poly} (hf : f.Monic)
    (hd : 1 ≤ f.natDegree) (hndvd : ¬ (X * (X + 1) ∣ f)) :
    ∃ u₀ : QuotF2 f, frobLinMap f u₀ = 1 ∧ topCoeffLin hf u₀ = 1 := by
  have hex_c : ∃ c : ZMod 2, ¬ (X + C c ∣ f) := by
    by_cases hX : X ∣ f
    · exact ⟨1, by rw [map_one]; exact fun hX1 ↦ hndvd (isCoprime_X_X_add_one.mul_dvd hX hX1)⟩
    · exact ⟨0, by simpa using hX⟩
  obtain ⟨c, hnc⟩ := hex_c
  have hsub_eq : (X + C c : F2Poly) = X - C c := by
    rw [sub_eq_add_neg, ← map_neg, CharTwo.neg_eq c]
  have hev1 : f.eval c = 1 :=
    (zmod2_eq_zero_or_one (f.eval c)).resolve_left fun hev0 ↦
      hnc (hsub_eq ▸ dvd_iff_isRoot.mpr hev0)
  have hdvd_f1 : X + C c ∣ f + 1 := by
    rw [hsub_eq, dvd_iff_isRoot, IsRoot.def, eval_add, eval_one, hev1]; decide
  have hXc := monic_and_natDegree_X_add_C c
  have hf1 : (f + 1).Monic ∧ (f + 1).natDegree = f.natDegree :=
    monic_add_of_natDegree_lt hf hd (by rw [natDegree_one]; exact hd)
  set U₀ : F2Poly := (f + 1) /ₘ (X + C c)
  have hmul_U₀ : (X + C c) * U₀ = f + 1 := by
    have h := modByMonic_add_div (f + 1) (X + C c)
    rwa [(modByMonic_eq_zero_iff_dvd hXc.1).mpr hdvd_f1, zero_add] at h
  have hU₀_monic : U₀.Monic :=
    monic_of_mul_monic_right hXc.1 (by rw [mul_comm, hmul_U₀]; exact hf1.1)
  have hU₀_deg : U₀.natDegree = f.natDegree - 1 := by
    have hdeg_mul := congrArg natDegree hmul_U₀
    rw [natDegree_mul hXc.1.ne_zero hU₀_monic.ne_zero, hXc.2, hf1.2] at hdeg_mul; omega
  let π : F2Poly →+* QuotF2 f := Ideal.Quotient.mk (Ideal.span {f})
  refine ⟨π U₀, ?_, ?_⟩
  · have hπf : π f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hπ_prod : π (X + C c) * π U₀ = 1 := by
      rw [← map_mul, hmul_U₀, map_add, hπf, zero_add, map_one]
    have hchar : (X + C c : F2Poly) ^ 2 + (X + C c) = X ^ 2 + X := by
      rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [map_one, X_add_one_sq_add]
    rw [frobLinMap_apply, ← hchar, map_add, map_pow]
    calc (π (X + C c) ^ 2 + π (X + C c)) * π U₀ ^ 2 + π U₀
        = (π (X + C c) * π U₀) ^ 2 + (π (X + C c) * π U₀) * π U₀ + π U₀ := by ring
      _ = 1 + (π U₀ + π U₀) := by rw [hπ_prod, one_pow, one_mul, add_assoc]
      _ = 1 := by rw [quotF2_add_self f (π U₀), add_zero]
  · rw [topCoeffLin_mk hf,
      (modByMonic_eq_self_iff hf).mpr (degree_lt_of_natDegree_lt_monic hf hd (by omega)),
      ← hU₀_deg]
    exact hU₀_monic.leadingCoeff

private lemma orthoMultiplicity_pos_iff_ker_frobLinMap_le {f : F2Poly} (hf : f.Monic)
    (hd : 1 ≤ f.natDegree) (hndvd : ¬ (X * (X + 1) ∣ f)) :
    0 < orthoMultiplicity f ↔
      ∀ z ∈ LinearMap.ker (frobLinMap f), topCoeffLin hf z = 0 := by
  obtain ⟨u₀, hu₀_frob, hu₀_top⟩ := exists_preimage_one_frobLinMap hf hd hndvd
  rw [orthoMultiplicity_pos_iff_one_notMem_map_frobLinMap hf hd]
  have hmem_iff : (1 : QuotF2 f) ∈ (lowDegSubmodule f).map (frobLinMap f) ↔
      ∃ z ∈ LinearMap.ker (frobLinMap f), topCoeffLin hf z = 1 := by
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨v, hvH, hv1⟩
      have hv_top := (mem_lowDegSubmodule_iff_topCoeffLin_eq_zero hf hd v).mp hvH
      refine ⟨v + u₀, ?_, by rw [map_add, hv_top, hu₀_top, zero_add]⟩
      rw [LinearMap.mem_ker, map_add, hv1, hu₀_frob]; exact quotF2_add_self f 1
    · rintro ⟨z, hz_ker, hz_top⟩
      refine ⟨u₀ + z, ?_, by rw [map_add, hu₀_frob, LinearMap.mem_ker.mp hz_ker, add_zero]⟩
      rw [mem_lowDegSubmodule_iff_topCoeffLin_eq_zero hf hd, map_add, hu₀_top, hz_top]; decide
  rw [hmem_iff, not_exists]
  exact ⟨fun h z hz ↦ (zmod2_eq_zero_or_one (topCoeffLin hf z)).resolve_right fun h1 ↦ h z ⟨hz, h1⟩,
    fun hall z ⟨hz, hz1⟩ ↦ zero_ne_one ((hall z hz).symm.trans hz1)⟩

/-! ### 3. Prime-Divisor Kernel Basis and Main Equivalence Theorem -/

private noncomputable def nonLinearPrimeDivisors (f : F2Poly) : Finset F2Poly := by
  classical
  exact (Polynomial.monicDivisors f).filter (fun P : F2Poly ↦ Irreducible P ∧ 2 ≤ P.natDegree)

private lemma mem_nonLinearPrimeDivisors_iff {f P : F2Poly} (hf : f ≠ 0) :
    P ∈ nonLinearPrimeDivisors f ↔
      P.Monic ∧ P ∣ f ∧ Irreducible P ∧ 2 ≤ P.natDegree := by
  classical
  unfold nonLinearPrimeDivisors
  rw [Finset.mem_filter, Polynomial.mem_monicDivisors_of_ne_zero hf]
  tauto

private lemma card_nonLinearPrimeDivisors (f : F2Poly) :
    (nonLinearPrimeDivisors f).card = omega0 f := by
  classical
  unfold nonLinearPrimeDivisors; rw [omega0_def]

private noncomputable def localRemPoly {f P : F2Poly} (hf : f.Monic) (hPm : P.Monic)
    (hPi : Irreducible P) (hPdeg : 2 ≤ P.natDegree) (hPdvd : P ∣ f) : F2Poly :=
  let e : ℕ := factorization f P
  let M : F2Poly := f /ₘ P ^ e
  have he : 1 ≤ e :=
    (pow_dvd_iff_le_factorization hPi hf.ne_zero 1).mp (by simpa only [pow_one] using hPdvd)
  have hndvd_M : ¬ (P ∣ M) := fun hdvdM ↦ by
    have hmul : P ^ e * M = f := by
      have h := modByMonic_add_div f (P ^ e)
      rwa [(modByMonic_eq_zero_iff_dvd (hPm.pow e)).mpr (pow_factorization_dvd hf.ne_zero P),
        zero_add] at h
    have hsucc : P ^ (e + 1) ∣ f := by rw [pow_succ, ← hmul]; exact mul_dvd_mul_left _ hdvdM
    have hle := (pow_dvd_iff_le_factorization hPi hf.ne_zero (e + 1)).mp hsucc
    omega
  have hndvd_H : ¬ (P ∣ X * (X + 1) * M) := fun hdvd ↦
    (hPi.prime.dvd_or_dvd hdvd).elim (not_dvd_X_mul_X_add_one hPi hPdeg) hndvd_M
  let hunit := (not_dvd_iff_isUnit_quot_mk_pow hPi he).mp hndvd_H
  (Quotient.out (hunit.unit⁻¹).val) %ₘ (P ^ e)

private lemma localRemPoly_spec {f P : F2Poly} (hf : f.Monic) (hPm : P.Monic)
    (hPi : Irreducible P) (hPdeg : 2 ≤ P.natDegree) (hPdvd : P ∣ f) :
    let e : ℕ := factorization f P
    let R : F2Poly := localRemPoly hf hPm hPi hPdeg hPdvd
    1 ≤ e ∧ P ^ e * (f /ₘ P ^ e) = f ∧ (f /ₘ P ^ e).Monic ∧
      R.natDegree < (P ^ e).natDegree ∧
      Ideal.Quotient.mk (Ideal.span {P ^ e}) (R * (X * (X + 1) * (f /ₘ P ^ e))) = 1 := by
  set e : ℕ := factorization f P
  set M : F2Poly := f /ₘ P ^ e
  set R : F2Poly := localRemPoly hf hPm hPi hPdeg hPdvd
  have he : 1 ≤ e :=
    (pow_dvd_iff_le_factorization hPi hf.ne_zero 1).mp (by simpa only [pow_one] using hPdvd)
  have hmul : P ^ e * M = f := by
    have h := modByMonic_add_div f (P ^ e)
    rwa [(modByMonic_eq_zero_iff_dvd (hPm.pow e)).mpr (pow_factorization_dvd hf.ne_zero P),
      zero_add] at h
  have hM_monic : M.Monic :=
    monic_of_mul_monic_right (hPm.pow e) (by rw [mul_comm, hmul]; exact hf)
  have hPe_pos : 0 < (P ^ e).natDegree := by
    rw [hPm.natDegree_pow]; exact Nat.mul_pos he hPi.natDegree_pos
  have hR_deg : R.natDegree < (P ^ e).natDegree := by
    dsimp [R, localRemPoly]
    exact natDegree_lt_of_degree_lt_pos hPe_pos (degree_modByMonic_lt _ (hPm.pow e))
  have hR_cong : Ideal.Quotient.mk (Ideal.span {P ^ e}) (R * (X * (X + 1) * M)) = 1 := by
    dsimp [R, localRemPoly]
    have hndvd_M : ¬ (P ∣ M) := fun hdvdM ↦ by
      have hsucc : P ^ (e + 1) ∣ f := by rw [pow_succ, ← hmul]; exact mul_dvd_mul_left _ hdvdM
      have hle := (pow_dvd_iff_le_factorization hPi hf.ne_zero (e + 1)).mp hsucc; omega
    have hndvd_H : ¬ (P ∣ X * (X + 1) * M) := fun hdvd ↦
      (hPi.prime.dvd_or_dvd hdvd).elim (not_dvd_X_mul_X_add_one hPi hPdeg) hndvd_M
    set hunit := (not_dvd_iff_isUnit_quot_mk_pow hPi he).mp hndvd_H
    set u_out : F2Poly := Quotient.out (hunit.unit⁻¹).val
    have hmk_eq : Ideal.Quotient.mk (Ideal.span {P ^ e}) (u_out %ₘ P ^ e) =
        Ideal.Quotient.mk (Ideal.span {P ^ e}) u_out := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton,
        modByMonic_eq_sub_mul_div u_out (P ^ e), sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    have hout : Ideal.Quotient.mk (Ideal.span {P ^ e}) u_out = (hunit.unit⁻¹).val :=
      Quotient.out_eq _
    rw [map_mul, hmk_eq, hout]
    exact hunit.val_inv_mul
  exact ⟨he, hmul, hM_monic, hR_deg, hR_cong⟩

/-- Sharp unconditional residue criterion for positive orthogonal multiplicity: for every monic
polynomial `f ∈ F2Poly` of degree `d ≥ 1` with `¬ (X * (X + 1) ∣ f)`, `0 < orthoMultiplicity f`
holds if and only if `ResidueCriterion f` holds. -/
theorem orthoMultiplicity_pos_iff_residueCriterion_of_not_dvd {f : F2Poly}
    (hf : f.Monic) (hd : 1 ≤ f.natDegree) (hndvd : ¬ (X * (X + 1) ∣ f)) :
    0 < orthoMultiplicity f ↔ ResidueCriterion f := by
  classical
  rw [orthoMultiplicity_pos_iff_ker_frobLinMap_le hf hd hndvd]
  let S₀ : Finset F2Poly := nonLinearPrimeDivisors f
  have hS₀_prop : ∀ P : S₀, P.1.Monic ∧ P.1 ∣ f ∧ Irreducible P.1 ∧ 2 ≤ P.1.natDegree :=
    fun P ↦ (mem_nonLinearPrimeDivisors_iff hf.ne_zero).mp P.2
  let zPoly : S₀ → F2Poly := fun P ↦
    let hp := hS₀_prop P
    localRemPoly hf hp.1 hp.2.2.1 hp.2.2.2 hp.2.1 * (f /ₘ P.1 ^ factorization f P.1)
  let π : F2Poly →+* QuotF2 f := Ideal.Quotient.mk (Ideal.span {f})
  have hz_ker : ∀ P : S₀, π (zPoly P) ∈ LinearMap.ker (frobLinMap f) := by
    intro P
    obtain ⟨hPm, hPdvd, hPi, hPdeg⟩ := hS₀_prop P
    obtain ⟨_, hmul, _, _, hR_cong⟩ := localRemPoly_spec hf hPm hPi hPdeg hPdvd
    set e : ℕ := factorization f P.1
    set M : F2Poly := f /ₘ P.1 ^ e
    set R : F2Poly := localRemPoly hf hPm hPi hPdeg hPdvd
    have hPe_dvd : P.1 ^ e ∣ R * (X * (X + 1) * M) + 1 := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_add, hR_cong, map_one]
      exact quotF2_add_self (P.1 ^ e) 1
    have hf_dvd : f ∣ (X ^ 2 + X) * (R * M) ^ 2 + R * M := by
      have hid : (X ^ 2 + X) * (R * M) ^ 2 + R * M =
          R * ((R * (X * (X + 1) * M) + 1) * M) := by ring
      rw [hid, ← hmul]; exact dvd_mul_of_dvd_right (mul_dvd_mul_right hPe_dvd M) R
    rw [LinearMap.mem_ker, frobLinMap_apply]
    change π (X ^ 2 + X) * (π (R * M)) ^ 2 + π (R * M) = 0
    rwa [← map_pow, ← map_mul, ← map_add, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
  let zKer : S₀ → LinearMap.ker (frobLinMap f) := fun P ↦ ⟨π (zPoly P), hz_ker P⟩
  have hz_top : ∀ P : S₀, topCoeffLin hf (zKer P).1 = psiPrime P.1 f := by
    intro P
    obtain ⟨hPm, hPdvd, hPi, hPdeg⟩ := hS₀_prop P
    obtain ⟨he, hmul, hM_monic, hR_deg, hR_cong⟩ := localRemPoly_spec hf hPm hPi hPdeg hPdvd
    set e : ℕ := factorization f P.1
    set M : F2Poly := f /ₘ P.1 ^ e
    set R : F2Poly := localRemPoly hf hPm hPi hPdeg hPdvd
    change topCoeffLin hf (π (R * M)) = psiPrime P.1 f
    rw [topCoeffLin_mk hf]
    have hdeg_sum : e * P.1.natDegree + M.natDegree = f.natDegree := by
      have h := congrArg natDegree hmul
      rwa [natDegree_mul (hPm.pow e).ne_zero hM_monic.ne_zero, hPm.natDegree_pow] at h
    have hRM_lt : (R * M).degree < f.degree := by
      by_cases hR0 : R = 0
      · rw [hR0, zero_mul]; exact degree_lt_of_natDegree_lt_monic hf hd (by simp; omega)
      · refine degree_lt_of_natDegree_lt_monic hf hd ?_
        rw [natDegree_mul hR0 hM_monic.ne_zero]; rw [hPm.natDegree_pow] at hR_deg; omega
    rw [(modByMonic_eq_self_iff hf).mpr hRM_lt]
    have heP_pos : 1 ≤ e * P.1.natDegree := Nat.mul_pos he hPi.natDegree_pos
    have hidx : f.natDegree - 1 = (e * P.1.natDegree - 1) + M.natDegree := by omega
    have hR_le : R.natDegree ≤ e * P.1.natDegree - 1 := by
      rw [hPm.natDegree_pow] at hR_deg; omega
    rw [hidx, coeff_mul_monic_add_natDegree hM_monic hR_le,
      psiPrime_eq_coeff_of_rem_mod_pow hPm hPi hf.ne_zero he
        (not_dvd_X_mul_X_add_one hPi hPdeg) hR_deg hR_cong]
  have hz_linIndep : LinearIndependent (ZMod 2) zKer := by
    rw [Fintype.linearIndependent_iff]
    intro c hc Q
    have hval : ∑ P : S₀, c P • π (zPoly P) = 0 := by
      have h := congrArg (LinearMap.ker (frobLinMap f)).subtype hc
      rw [map_sum, map_zero] at h
      simpa using h
    have hsmul_eq : ∀ P : S₀, c P • π (zPoly P) = π (C (c P) * zPoly P) := fun P ↦ by
      rcases zmod2_eq_zero_or_one (c P) with h0 | h1
      · simp [h0]
      · simp [h1]
    simp_rw [hsmul_eq, ← map_sum] at hval
    have hf_dvd_sum : f ∣ ∑ P : S₀, C (c P) * zPoly P := by
      rwa [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨hQm, hQdvd, hQi, hQdeg⟩ := hS₀_prop Q
    obtain ⟨heQ, _, _, _, hRQ_cong⟩ := localRemPoly_spec hf hQm hQi hQdeg hQdvd
    set eQ : ℕ := factorization f Q.1
    let πQ : F2Poly →+* QuotF2 (Q.1 ^ eQ) := Ideal.Quotient.mk (Ideal.span {Q.1 ^ eQ})
    have hπQ_sum : πQ (∑ P : S₀, C (c P) * zPoly P) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact dvd_trans (pow_factorization_dvd hf.ne_zero Q.1) hf_dvd_sum
    rw [map_sum, Finset.sum_eq_single Q] at hπQ_sum
    · rcases zmod2_eq_zero_or_one (c Q) with h0 | h1
      · exact h0
      · exfalso
        rw [h1, map_one, one_mul] at hπQ_sum
        have hmul0 := congrArg (fun x ↦ πQ (X * (X + 1)) * x) hπQ_sum
        simp only [mul_zero, ← map_mul] at hmul0
        have hcomm : X * (X + 1) * zPoly Q =
            localRemPoly hf hQm hQi hQdeg hQdvd * (X * (X + 1) * (f /ₘ Q.1 ^ eQ)) := by
          dsimp [zPoly, eQ]; ring
        rw [hcomm, hRQ_cong] at hmul0
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmul0)
        exact hQi.not_isUnit (isUnit_of_dvd_one (dvd_trans (dvd_pow_self Q.1 (by omega)) ⟨w, hw⟩))
    · intro P _ hne
      obtain ⟨hPm, hPdvd, hPi, hPdeg⟩ := hS₀_prop P
      obtain ⟨_, hmulP, _, _, _⟩ := localRemPoly_spec hf hPm hPi hPdeg hPdvd
      set eP : ℕ := factorization f P.1
      have hPQ_ne : P.1 ≠ Q.1 := fun h ↦ hne (Subtype.ext h)
      have hcop_PQ : IsCoprime (Q.1 ^ eQ) (P.1 ^ eP) := by
        refine (hQi.prime.coprime_iff_not_dvd.mpr fun hdvd ↦ hPQ_ne ?_).pow
        exact (Polynomial.eq_of_monic_of_associated hQm hPm
          ((hPi.dvd_iff.mp hdvd).resolve_left hQi.not_isUnit).symm).symm
      have hQe_dvd_f : Q.1 ^ eQ ∣ P.1 ^ eP * (f /ₘ P.1 ^ eP) :=
        hmulP.symm ▸ pow_factorization_dvd hf.ne_zero Q.1
      have hQe_dvd_MP : Q.1 ^ eQ ∣ f /ₘ P.1 ^ eP := hcop_PQ.dvd_of_dvd_mul_left hQe_dvd_f
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hQe_dvd_MP _) _
    · intro hnot; exact absurd (Finset.mem_univ Q) hnot
  have hV_fin : Finite (QuotF2 f) := by
    have hcard := Polynomial.natCard_quotient_span_eq_polyNorm hf.ne_zero
    rw [hf.polyNorm, Nat.card_zmod] at hcard
    exact Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have : FiniteDimensional (ZMod 2) (QuotF2 f) := Module.Finite.of_finite
  have hspan_top : Submodule.span (ZMod 2) (Set.range zKer) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hz_linIndep, Fintype.card_coe, card_nonLinearPrimeDivisors,
        finrank_ker_frobLinMap hf])
  constructor
  · intro hall
    rw [residueCriterion_iff]
    intro P hPm hPi hPdeg hPdvd
    let P_s : S₀ := ⟨P, (mem_nonLinearPrimeDivisors_iff hf.ne_zero).mpr ⟨hPm, hPdvd, hPi, hPdeg⟩⟩
    rw [← hz_top P_s]; exact hall (zKer P_s).1 (zKer P_s).2
  · intro hcrit z hz
    have hvanish : ∀ w ∈ Submodule.span (ZMod 2) (Set.range zKer), topCoeffLin hf w.1 = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨P, rfl⟩ := hx
        obtain ⟨hPm, hPdvd, hPi, hPdeg⟩ := hS₀_prop P
        rw [hz_top P]
        exact (residueCriterion_iff f).mp hcrit P.1 hPm hPi hPdeg hPdvd
      | zero => simp
      | add x y _ _ hx hy => change topCoeffLin hf (x.1 + y.1) = 0; rw [map_add, hx, hy, add_zero]
      | smul c x _ hx => change topCoeffLin hf (c • x.1) = 0; rw [map_smul, hx, smul_zero]
    exact hvanish ⟨z, hz⟩ (hspan_top ▸ Submodule.mem_top)

/-- Unconditional residue criterion for monic `f ∈ F2Poly` of degree `d ≥ 1` coprime to
`X * (X + 1)`. -/
theorem orthoMultiplicity_pos_iff_residueCriterion_of_isCoprime {f : F2Poly}
    (hf : f.Monic) (hd : 1 ≤ f.natDegree) (hcop : IsCoprime f (X * (X + 1))) :
    0 < orthoMultiplicity f ↔ ResidueCriterion f := by
  refine orthoMultiplicity_pos_iff_residueCriterion_of_not_dvd hf hd fun hdvd ↦ ?_
  have hu : IsUnit (X * (X + 1) : F2Poly) := hcop.isUnit_of_dvd' hdvd dvd_rfl
  exact irreducible_X.not_isUnit (isUnit_of_dvd_unit (dvd_mul_right X (X + 1)) hu)

/-- Unconditional residue criterion for monic `f ∈ F2Poly` of degree `d ≥ 1` not divisible by
`X + 1` (in particular covering every monic polynomial divisible by `X` with `X + 1 ∤ f`). -/
theorem orthoMultiplicity_pos_iff_residueCriterion_of_not_dvd_X_add_one {f : F2Poly}
    (hf : f.Monic) (hd : 1 ≤ f.natDegree) (hndvd : ¬ (X + 1 ∣ f)) :
    0 < orthoMultiplicity f ↔ ResidueCriterion f :=
  orthoMultiplicity_pos_iff_residueCriterion_of_not_dvd hf hd fun hdvd ↦
    hndvd (dvd_trans (dvd_mul_left (X + 1) X) hdvd)

/-- Unconditional residue criterion for monic `f ∈ F2Poly` of degree `d ≥ 1` not divisible by
`X` (in particular covering every monic polynomial divisible by `X + 1` with `X ∤ f`). -/
theorem orthoMultiplicity_pos_iff_residueCriterion_of_not_dvd_X {f : F2Poly}
    (hf : f.Monic) (hd : 1 ≤ f.natDegree) (hndvd : ¬ (X ∣ f)) :
    0 < orthoMultiplicity f ↔ ResidueCriterion f :=
  orthoMultiplicity_pos_iff_residueCriterion_of_not_dvd hf hd fun hdvd ↦
    hndvd (dvd_trans (dvd_mul_right X (X + 1)) hdvd)

/-! ### 4. Orthogonal Multiplicity of Nonlinear Irreducibles and Prime Powers -/

/-- For every nonlinear (`2 ≤ natDegree`) monic irreducible polynomial `P ∈ F2Poly` and every
exponent `e ≥ 1`, the orthogonal multiplicity of `P ^ e` equals `2`. -/
theorem orthoMultiplicity_prime_pow {P : F2Poly} (hP : P.Monic) (hPirr : Irreducible P)
    (hdeg : 2 ≤ P.natDegree) {e : ℕ} (he : 1 ≤ e) :
    orthoMultiplicity (P ^ e) = 2 := by
  have hPe_monic : (P ^ e).Monic := hP.pow e
  have hPe_deg : 1 ≤ (P ^ e).natDegree := by rw [hP.natDegree_pow]; nlinarith
  have hndvd : ¬ (X * (X + 1) ∣ P ^ e) := fun hdvd ↦ by
    have hX_dvd_P : X ∣ P :=
      irreducible_X.prime.dvd_of_dvd_pow (dvd_trans (dvd_mul_right X (X + 1)) hdvd)
    have hXP : X = P := Polynomial.eq_of_monic_of_associated monic_X hP
      ((hPirr.dvd_iff.mp hX_dvd_P).resolve_left irreducible_X.not_isUnit).symm
    rw [← hXP, natDegree_X] at hdeg; omega
  have hcrit : ResidueCriterion (P ^ e) := by
    rw [residueCriterion_iff]
    intro Q hQm hQi _ hQdvd
    have hQP : Q = P := Polynomial.eq_of_monic_of_associated hQm hP
      ((hPirr.dvd_iff.mp (hQi.prime.dvd_of_dvd_pow hQdvd)).resolve_left hQi.not_isUnit).symm
    subst hQP; exact psiPrime_prime_pow_eq_zero hQm hQi hdeg he
  have hpos : 0 < orthoMultiplicity (P ^ e) :=
    (orthoMultiplicity_pos_iff_residueCriterion_of_not_dvd hPe_monic hPe_deg hndvd).mpr
      hcrit
  rcases orthoMultiplicity_mem_zero_or_two_pow_omega0 hPe_monic hPe_deg with hm0 | hmpow
  · omega
  · rw [hmpow, omega0_prime_pow hP hPirr he, ite_eq_left_iff.mpr (fun h ↦ absurd hdeg h), pow_one]

/-- For every nonlinear (`2 ≤ natDegree`) monic irreducible polynomial `P ∈ F2Poly`, the
orthogonal multiplicity of `P` equals `2`. -/
theorem orthoMultiplicity_irreducible {P : F2Poly} (hP : P.Monic) (hPirr : Irreducible P)
    (hdeg : 2 ≤ P.natDegree) :
    orthoMultiplicity P = 2 := by
  simpa only [pow_one] using orthoMultiplicity_prime_pow hP hPirr hdeg le_rfl

/-! ### 5. Explicit Squarefree Counterexamples When $T(T+1) \mid f$ -/

private lemma f2Poly_two_eq_zero : (2 : F2Poly) = 0 := CharTwo.two_eq_zero

/-- Squarefree degree-`2` counterexample `f = X * (X + 1)` when `X * (X + 1) ∣ f`:
`f` is monic, squarefree, and divisible by `X`, satisfies `ResidueCriterion f`, yet has
`orthoMultiplicity f = 0`. -/
theorem counterexample_residueCriterion_deg_two :
    let f : F2Poly := X * (X + 1)
    f.Monic ∧ f.natDegree = 2 ∧ Squarefree f ∧ X ∣ f ∧
      ResidueCriterion f ∧ orthoMultiplicity f = 0 := by
  dsimp only
  set f : F2Poly := X * (X + 1)
  have hX1 : (X + 1 : F2Poly).Monic ∧ (X + 1 : F2Poly).natDegree = 1 := by
    simpa [map_one] using monic_and_natDegree_X_add_C 1
  have hf_monic : f.Monic := monic_X.mul hX1.1
  have hf_deg : f.natDegree = 2 := by
    dsimp [f]; rw [natDegree_mul X_ne_zero X_add_one_ne_zero, natDegree_X, hX1.2]
  have hX1_irr : Irreducible (X + 1 : F2Poly) :=
    Polynomial.irreducible_of_degree_eq_one (by rw [← C_1, degree_X_add_C])
  have hf_sqfree : Squarefree f :=
    squarefree_mul_iff.mpr ⟨isRelPrime_iff_isCoprime.mpr isCoprime_X_X_add_one,
      irreducible_X.squarefree, hX1_irr.squarefree⟩
  have hf_crit : ResidueCriterion f :=
    (residueCriterion_iff f).mpr fun _ _ hPi hPdeg hPdvd ↦
      False.elim (not_dvd_X_mul_X_add_one hPi hPdeg hPdvd)
  have hf_m0 : orthoMultiplicity f = 0 := by
    by_contra hne0
    apply (orthoMultiplicity_pos_iff_one_notMem_map_frobLinMap hf_monic (by omega)).mp
      (Nat.pos_of_ne_zero hne0)
    refine Submodule.mem_map.mpr ⟨1, mem_lowDegSubmodule_iff.mpr ⟨1, ?_, map_one _⟩, ?_⟩
    · rw [hf_deg, Polynomial.mem_degreeLT]; simp
    · rw [frobLinMap_apply, one_pow, mul_one]
      have h0 : Ideal.Quotient.mk (Ideal.span {f}) (X ^ 2 + X) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨1, by dsimp [f]; ring⟩)
      rw [h0, zero_add]
  exact ⟨hf_monic, hf_deg, hf_sqfree, dvd_mul_right X (X + 1), hf_crit, hf_m0⟩

private lemma irreducible_quintic_witness :
    let P₅ : F2Poly := X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1
    P₅.Monic ∧ P₅.natDegree = 5 ∧ Irreducible P₅ := by
  dsimp only
  set P₅ : F2Poly := X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1
  set tail : F2Poly := X ^ 4 + X ^ 3 + X ^ 2 + 1
  have htail_deg : tail.natDegree ≤ 4 := by
    dsimp [tail]
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
  have hP5_md : P₅.Monic ∧ P₅.natDegree = 5 := by
    have h := monic_add_of_natDegree_lt (monic_X.pow 5 : (X ^ 5 : F2Poly).Monic) (by simp)
      (by simp; omega : tail.natDegree < (X ^ 5 : F2Poly).natDegree)
    have heq : X ^ 5 + tail = P₅ := by dsimp [P₅, tail]; ring
    simpa [heq] using h
  have hev0 : P₅.eval 0 = 1 := by simp [P₅]
  have hev1 : P₅.eval 1 = 1 := by
    simp only [P₅, eval_add, eval_pow, eval_X, eval_one]; decide
  have hno_lin : ∀ c : ZMod 2, ¬ (X + C c ∣ P₅) := fun c hdvd ↦ by
    have hsub : (X + C c : F2Poly) = X - C c := by
      rw [sub_eq_add_neg, ← map_neg, CharTwo.neg_eq c]
    rw [hsub, dvd_iff_isRoot, IsRoot.def] at hdvd
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · exact one_ne_zero (hev0.symm.trans hdvd)
    · exact one_ne_zero (hev1.symm.trans hdvd)
  have hno_deg2 : ∀ g : F2Poly, g.Monic → g.natDegree = 2 → ¬ (g ∣ P₅) := by
    intro g hgm hgd hdvd
    have hg0 : g.eval 0 = 1 :=
      (zmod2_eq_zero_or_one (g.eval 0)).resolve_left fun h0 ↦ by
        have hX_dvd : (X : F2Poly) ∣ g := by simpa using dvd_iff_isRoot.mpr h0
        exact hno_lin 0 (by simpa using dvd_trans hX_dvd hdvd)
    have hg1 : g.eval 1 = 1 :=
      (zmod2_eq_zero_or_one (g.eval 1)).resolve_left fun h0 ↦ by
        have hsub : (X + C (1 : ZMod 2) : F2Poly) = X - C 1 := by
          rw [sub_eq_add_neg, ← map_neg, CharTwo.neg_eq (1 : ZMod 2)]
        exact hno_lin 1 (dvd_trans (hsub ▸ dvd_iff_isRoot.mpr h0) hdvd)
    have hg_eq : g = X ^ 2 + X + 1 := by
      have hlc : g.coeff 2 = 1 := by
        have h := hgm.leadingCoeff; rwa [Polynomial.leadingCoeff, hgd] at h
      have hc0 : g.coeff 0 = 1 := by rwa [← coeff_zero_eq_eval_zero] at hg0
      have hc1 : g.coeff 1 = 1 := by
        have he1 : g.eval 1 = g.coeff 0 + g.coeff 1 + g.coeff 2 := by
          rw [eval_eq_sum_range, hgd]; simp [Finset.sum_range_succ, add_assoc]
        rw [hg1, hc0, hlc] at he1
        rcases zmod2_eq_zero_or_one (g.coeff 1) with hz | ho
        · exfalso; revert he1; rw [hz]; decide
        · exact ho
      ext n
      rcases n with _ | _ | _ | n
      · simp [hc0]
      · simp [hc1, coeff_one]
      · simp [hlc, coeff_X, coeff_one]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        have hlt2 : (X ^ 2 + X + 1 : F2Poly).natDegree ≤ 2 := by
          refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
          exact (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
        exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    have hdiv_rem : g * (X ^ 3 + 1) + X = P₅ := by
      rw [hg_eq]; dsimp [P₅]; linear_combination X * f2Poly_two_eq_zero
    have h_dvd_X : g ∣ X := by
      have hsub : P₅ - g * (X ^ 3 + 1) = X := by rw [← hdiv_rem]; ring
      conv_rhs => rw [← hsub]
      exact dvd_sub hdvd (dvd_mul_right g (X ^ 3 + 1))
    have hle := Polynomial.natDegree_le_of_dvd h_dvd_X X_ne_zero
    rw [hgd, natDegree_X] at hle; omega
  refine ⟨hP5_md.1, hP5_md.2,
    ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩⟩
  intro a b hab
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨hna, hnb⟩ := hnot
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hP5_md.1.ne_zero)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hP5_md.1.ne_zero)
  have ham : a.Monic := f2Poly_monic_of_ne_zero ha0
  have hbm : b.Monic := f2Poly_monic_of_ne_zero hb0
  have had_pos : 1 ≤ a.natDegree := by
    by_contra h0
    exact hna (by rw [Polynomial.eq_one_of_monic_natDegree_zero ham (by omega)]; exact isUnit_one)
  have hbd_pos : 1 ≤ b.natDegree := by
    by_contra h0
    exact hnb (by rw [Polynomial.eq_one_of_monic_natDegree_zero hbm (by omega)]; exact isUnit_one)
  have hsum : a.natDegree + b.natDegree = 5 := by
    rw [← natDegree_mul ha0 hb0, ← hab, hP5_md.2]
  have hex_small : ∃ g : F2Poly, g.Monic ∧ (g.natDegree = 1 ∨ g.natDegree = 2) ∧ g ∣ P₅ := by
    rcases (by omega : (a.natDegree = 1 ∨ a.natDegree = 2) ∨
        (b.natDegree = 1 ∨ b.natDegree = 2)) with ha12 | hb12
    · exact ⟨a, ham, ha12, ⟨b, hab⟩⟩
    · exact ⟨b, hbm, hb12, ⟨a, by rw [hab, mul_comm]⟩⟩
  obtain ⟨g, hgm, hg1 | hg2, hgdvd⟩ := hex_small
  · rcases (monic_and_natDegree_one_iff g).mp ⟨hgm, hg1⟩ with rfl | rfl
    · exact hno_lin 0 (by simpa using hgdvd)
    · exact hno_lin 1 (by simpa [map_one] using hgdvd)
  · exact hno_deg2 g hgm hg2 hgdvd

/-- Squarefree degree-`7` counterexample `f = X * (X + 1) * (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1)`
(`4 ≤ d ≤ 14`) with a nonlinear irreducible divisor `P₅`: `f` is monic, squarefree, and divisible
by both `X` and `P₅`, satisfies `ResidueCriterion f` (`psiPrime P₅ f = 0`), yet has
`orthoMultiplicity f = 0`. -/
theorem counterexample_residueCriterion_deg_seven :
    let P₅ : F2Poly := X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1
    let f : F2Poly := X * (X + 1) * P₅
    P₅.Monic ∧ Irreducible P₅ ∧ P₅.natDegree = 5 ∧
      f.Monic ∧ f.natDegree = 7 ∧ Squarefree f ∧ X ∣ f ∧ P₅ ∣ f ∧
      ResidueCriterion f ∧ orthoMultiplicity f = 0 := by
  dsimp only
  set P₅ : F2Poly := X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1
  set f : F2Poly := X * (X + 1) * P₅
  obtain ⟨hP5m_raw, hP5d_raw, hP5i_raw⟩ := irreducible_quintic_witness
  have hP5m : P₅.Monic := hP5m_raw
  have hP5d : P₅.natDegree = 5 := hP5d_raw
  have hP5i : Irreducible P₅ := hP5i_raw
  obtain ⟨h01_monic, h01_deg, h01_sqfree, _, _, _⟩ := counterexample_residueCriterion_deg_two
  have hf_monic : f.Monic := h01_monic.mul hP5m
  have hf_deg : f.natDegree = 7 := by
    dsimp [f]; rw [natDegree_mul h01_monic.ne_zero hP5m.ne_zero, h01_deg, hP5d]
  have hcop_01_P5 : IsCoprime (X * (X + 1)) P₅ :=
    (hP5i.prime.coprime_iff_not_dvd.mpr (not_dvd_X_mul_X_add_one hP5i (by omega))).symm
  have hf_sqfree : Squarefree f :=
    squarefree_mul_iff.mpr ⟨isRelPrime_iff_isCoprime.mpr hcop_01_P5, h01_sqfree, hP5i.squarefree⟩
  have hf_crit : ResidueCriterion f := by
    rw [residueCriterion_iff]
    intro P hPm hPi hPdeg hPdvd
    have hP_dvd_P5 : P ∣ P₅ :=
      (hPi.prime.dvd_or_dvd hPdvd).resolve_left (not_dvd_X_mul_X_add_one hPi hPdeg)
    have hPP5 : P = P₅ := Polynomial.eq_of_monic_of_associated hPm hP5m
      ((hP5i.dvd_iff.mp hP_dvd_P5).resolve_left hPi.not_isUnit).symm
    rw [hPP5]
    have he1 : factorization f P₅ = 1 := by
      dsimp [f]
      rw [factorization_mul h01_monic.ne_zero hP5m.ne_zero, Finsupp.add_apply,
        factorization_irreducible_f2Poly hP5i, Finsupp.single_eq_same]
      have h0 : factorization (X * (X + 1)) P₅ = 0 := by
        by_contra hne
        have hdvd :=
          (pow_dvd_iff_le_factorization hP5i h01_monic.ne_zero 1).mpr (Nat.pos_of_ne_zero hne)
        rw [pow_one] at hdvd; exact not_dvd_X_mul_X_add_one hP5i (by omega) hdvd
      rw [h0, zero_add]
    have hdiv_eq : f /ₘ P₅ ^ 1 = X * (X + 1) := by
      rw [pow_one]
      have hdecomp : 0 + P₅ * (X * (X + 1)) = f := by dsimp [f]; ring
      have hbot : (0 : F2Poly).degree < P₅.degree := by
        rw [degree_zero, degree_eq_natDegree hP5m.ne_zero]; exact WithBot.bot_lt_coe _
      exact (div_modByMonic_unique (X * (X + 1)) 0 hP5m ⟨hdecomp, hbot⟩).1
    have hX1_deg : (X + 1 : F2Poly).natDegree = 1 := by
      have h := (monic_and_natDegree_X_add_C 1).2; rwa [map_one] at h
    have hR_deg : (X + 1 : F2Poly).natDegree < (P₅ ^ factorization f P₅).natDegree := by
      rw [hP5m.natDegree_pow, he1, one_mul, hX1_deg, hP5d]; omega
    have hR_cong : Ideal.Quotient.mk (Ideal.span {P₅ ^ factorization f P₅})
        ((X + 1) * (X * (X + 1) * (f /ₘ P₅ ^ factorization f P₅))) = 1 := by
      rw [he1, hdiv_eq, pow_one]
      have hid : (X + 1) * (X * (X + 1) * (X * (X + 1))) = P₅ + 1 := by
        dsimp [P₅]; linear_combination (X ^ 4 + X ^ 3 - 1) * f2Poly_two_eq_zero
      rw [hid, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
        zero_add, map_one]
    rw [psiPrime_eq_coeff_of_rem_mod_pow hP5m hP5i hf_monic.ne_zero (by omega)
      (not_dvd_X_mul_X_add_one hP5i (by omega)) hR_deg hR_cong, he1, one_mul, hP5d]
    exact coeff_eq_zero_of_natDegree_lt (by rw [hX1_deg]; omega)
  have hf_m0 : orthoMultiplicity f = 0 := by
    by_contra hne0
    apply (orthoMultiplicity_pos_iff_one_notMem_map_frobLinMap hf_monic (by omega)).mp
      (Nat.pos_of_ne_zero hne0)
    set u : F2Poly := X ^ 5 + X + 1
    set Q : F2Poly := X ^ 5 + X ^ 4 + X
    have hu_deg : u ∈ Polynomial.degreeLT (ZMod 2) (f.natDegree - 1) := by
      rw [hf_deg, Polynomial.mem_degreeLT]
      have hu_le : u.natDegree ≤ 5 := by
        dsimp [u]
        refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
        exact (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
      by_cases hu0 : u = 0
      · rw [hu0, degree_zero]; exact WithBot.bot_lt_coe 6
      · rw [Polynomial.degree_eq_natDegree hu0, Nat.cast_lt]; omega
    refine Submodule.mem_map.mpr ⟨Ideal.Quotient.mk (Ideal.span {f}) u,
      mem_lowDegSubmodule_iff.mpr ⟨u, hu_deg, rfl⟩, ?_⟩
    rw [frobLinMap_apply, ← map_pow, ← map_mul, ← map_add]
    have hid : (X ^ 2 + X) * u ^ 2 + u = f * Q + 1 := by
      dsimp [u, Q, f, P₅]
      linear_combination
        (-X ^ 11 - 2 * X ^ 10 - 2 * X ^ 9 - X ^ 8 - X ^ 6 - X ^ 5 + X ^ 3 + X ^ 2 + X) *
          f2Poly_two_eq_zero
    rw [hid, map_add, map_one]
    have h0 : Ideal.Quotient.mk (Ideal.span {f}) (f * Q) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨Q, rfl⟩)
    rw [h0, zero_add]
  exact ⟨hP5m, hP5i, hP5d, hf_monic, hf_deg, hf_sqfree,
    ⟨(X + 1) * P₅, by dsimp [f]; ring⟩, dvd_mul_left P₅ (X * (X + 1)), hf_crit, hf_m0⟩

end Papers.arxiv_2610_02352
