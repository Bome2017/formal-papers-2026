module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "Universality results for
   random matrices over finite local rings", arXiv:2601.10821 (v2),
   https://arxiv.org/abs/2601.10821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10821.EntryNonDegeneracy
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

import Mathlib.Algebra.CharP.LocalRing
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite Abelian Equidistribution and $\mathcal{C}_1 / \mathcal{C}_2$ Bounds

This module formalizes finite abelian Fourier coefficients and $\varepsilon$-equidistribution,
the partition of spanning tuples into $\mathcal{C}_1 \cup \mathcal{C}_2 \cup \mathcal{C}_3$,
the $\mathcal{C}_1$ bound, the stabilizer lemma, and the $\mathcal{C}_2$ bound
(`Main_File.tex` §3.2–§3.4, lines 1521–1968).

## Main declarations

- `pmfFourierCoeff`, `exists_addChar_extension`, `IsEpsEquidistributed`,
  `IsEpsEquidistributedOnSubgroup`
- `tupleClassC1`, `tupleClassC2`, `tupleClassC3`, `pmfLinfNorm_pow_lt_of_mem_tupleClassC1`,
  `stabilizer_eq_addSubgroup_iff`, `card_stabilizer_mul_char_le`,
  `sum_tupleClassC2_pmfLinfNorm_pow_le`

## Source correspondence

- `\label{lem:equidist}`, `\label{thm:equidist}`
  (lines 1591–1653): `pmfLinfNorm_le_of_isEpsEquidistributed`,
  `isEpsEquidistributedOnSubgroup_pmfAddConv_left`,
  `isEpsEquidistributedOnSubgroup_pmfAddConv_right`,
  `pmfAddConv_apply_le_of_isEpsEquidistributedOnSubgroup`.
- `\label{lem:cone}` and Corollary (lines 1660–1700): `pmfLinfNorm_pow_lt_of_mem_tupleClassC1`,
  `max_pmfLinfNorm_pow_sub_eq_zero_of_mem_tupleClassC1`.
- `\label{lem:notamodule}`, Corollary, and `\label{thm:ctwo}` (lines 1730–1968):
  `stabilizer_eq_addSubgroup_iff`, `card_stabilizer_mul_char_le`,
  `sum_tupleClassC2_pmfLinfNorm_pow_le`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2601_10821

section FourierAndEquidist

/-- The Fourier coefficient $\sum_{g \in G} \zeta(g) \psi(g)$ of a PMF `ζ : PMF G` at an
additive character `ψ : AddChar G ℂ`. -/
noncomputable def pmfFourierCoeff {G : Type*} [AddCommGroup G] (ζ : PMF G)
    (ψ : AddChar G ℂ) : ℂ := ∑' g : G, (ζ.toProbDist g : ℂ) * ψ g

lemma pmfFourierCoeff_def {G : Type*} [AddCommGroup G] (ζ : PMF G) (ψ : AddChar G ℂ) :
    pmfFourierCoeff ζ ψ = ∑' g : G, (ζ.toProbDist g : ℂ) * ψ g := rfl

lemma pmfFourierCoeff_eq_sum {G : Type*} [AddCommGroup G] [Fintype G] (ζ : PMF G)
    (ψ : AddChar G ℂ) : pmfFourierCoeff ζ ψ = ∑ g : G, (ζ.toProbDist g : ℂ) * ψ g :=
  tsum_fintype _

@[simp]
lemma pmfFourierCoeff_one {G : Type*} [AddCommGroup G] [Finite G] (ζ : PMF G) :
    pmfFourierCoeff ζ 1 = 1 := by
  cases nonempty_fintype G; rw [pmfFourierCoeff_eq_sum]
  simp only [one_apply, mul_one, ← Complex.ofReal_sum]; exact_mod_cast ζ.sum_toReal_eq_one

/-- Every Fourier coefficient of a PMF on a finite abelian group has norm at most `1`. -/
lemma norm_pmfFourierCoeff_le_one {G : Type*} [AddCommGroup G] [Finite G] (ζ : PMF G)
    (ψ : AddChar G ℂ) : ‖pmfFourierCoeff ζ ψ‖ ≤ 1 := by
  cases nonempty_fintype G; rw [pmfFourierCoeff_eq_sum]
  calc ‖∑ g : G, (ζ.toProbDist g : ℂ) * ψ g‖
      ≤ ∑ g : G, ‖(ζ.toProbDist g : ℂ) * ψ g‖ := norm_sum_le _ _
    _ = ∑ g : G, ζ.toProbDist g := Finset.sum_congr rfl fun g _ ↦ by
        rw [norm_mul, Complex.norm_of_nonneg (ζ.toProbDist_nonneg g), ψ.norm_apply, mul_one]
    _ = 1 := ζ.sum_toReal_eq_one

/-- Fourier coefficients turn additive convolution into multiplication. -/
lemma pmfFourierCoeff_pmfAddConv {G : Type*} [AddCommGroup G] [Finite G] (ζ₁ ζ₂ : PMF G)
    (ψ : AddChar G ℂ) :
    pmfFourierCoeff (ζ₁.addConv ζ₂) ψ = pmfFourierCoeff ζ₁ ψ * pmfFourierCoeff ζ₂ ψ := by
  cases nonempty_fintype G
  rw [pmfFourierCoeff_eq_sum, pmfFourierCoeff_eq_sum, pmfFourierCoeff_eq_sum]
  have hconv : ∀ g : G, (ζ₁.addConv ζ₂).toProbDist g =
      ∑ x : G, ζ₁.toProbDist x * ζ₂.toProbDist (g - x) := fun g ↦ by
    rw [PMF.toProbDist_apply, PMF.addConv_apply, tsum_fintype]
    rw [ENNReal.toReal_sum fun x _ ↦
      ENNReal.mul_ne_top (ζ₁.apply_ne_top x) (ζ₂.apply_ne_top (g - x))]
    simp [PMF.toProbDist_apply, ENNReal.toReal_mul]
  simp_rw [hconv, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ x : G, ∑ g : G, (ζ₁.toProbDist x : ℂ) * (ζ₂.toProbDist (g - x) : ℂ) * ψ g
      = ∑ x : G, (ζ₁.toProbDist x : ℂ) * ψ x *
          ∑ g : G, (ζ₂.toProbDist (g - x) : ℂ) * ψ (g - x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hadd : ψ g = ψ x * ψ (g - x) := by rw [← ψ.map_add_eq_mul, add_sub_cancel]
        rw [hadd]; ring
    _ = ∑ x : G, (ζ₁.toProbDist x : ℂ) * ψ x * ∑ y : G, (ζ₂.toProbDist y : ℂ) * ψ y :=
        Finset.sum_congr rfl fun x _ ↦
          congr_arg _ (Fintype.sum_equiv (Equiv.subRight x) _ _ fun _ ↦ rfl)

/-- Fourier coefficients of `pmfLinComb m μ` factor as a product over coordinates. -/
lemma pmfFourierCoeff_pmfLinComb {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [Finite M] {n : ℕ} (m : Fin n → M) (μ : PMF R) (ψ : AddChar M ℂ) :
    pmfFourierCoeff (pmfLinComb m μ) ψ = ∏ i : Fin n, pmfFourierCoeff (μ.map (· • m i)) ψ := by
  induction n with
  | zero =>
      cases nonempty_fintype M; classical
      rw [pmfLinComb_zero, pmfFourierCoeff_eq_sum, Fin.prod_univ_zero, Finset.sum_eq_single (0 : M)]
      · simp [PMF.toProbDist_apply]
      · intro b _ hb; simp [PMF.toProbDist_apply, hb]
      · simp
  | succ n ih => rw [pmfLinComb_succ, pmfFourierCoeff_pmfAddConv, ih, Fin.prod_univ_succ]; rfl

/-- Discrete Fourier inversion on a finite abelian group `G`. -/
theorem toProbDist_eq_inv_card_mul_sum_pmfFourierCoeff {G : Type*} [AddCommGroup G] [Finite G]
    (ζ : PMF G) (g : G) :
    ζ.toProbDist g =
      (Nat.card G : ℝ)⁻¹ * ∑' ψ : AddChar G ℂ, (pmfFourierCoeff ζ ψ * ψ (-g)).re := by
  cases nonempty_fintype G; classical
  have hsum_c : ∑ ψ : AddChar G ℂ, pmfFourierCoeff ζ ψ * ψ (-g) =
      (ζ.toProbDist g : ℂ) * (Fintype.card G : ℂ) := by
    simp_rw [pmfFourierCoeff_eq_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    have hinner : ∀ h : G, (∑ ψ : AddChar G ℂ, (ζ.toProbDist h : ℂ) * (ψ h * ψ (-g))) =
        if h = g then (ζ.toProbDist g : ℂ) * (Fintype.card G : ℂ) else 0 := fun h ↦ by
      rw [← Finset.mul_sum]
      have hchar : ∑ ψ : AddChar G ℂ, ψ h * ψ (-g) =
          if h - g = 0 then (Fintype.card G : ℂ) else 0 := by
        simp_rw [← AddChar.map_add_eq_mul, ← sub_eq_add_neg]; exact AddChar.sum_apply_eq_ite (h - g)
      rw [hchar]; split_ifs with h1 h2 h2
      · rw [sub_eq_zero.mp h1]
      · exact (h2 (sub_eq_zero.mp h1)).elim
      · exact (h1 (sub_eq_zero.mpr h2)).elim
      · simp
    simp_rw [hinner]; simp
  have hre : (∑ ψ : AddChar G ℂ, (pmfFourierCoeff ζ ψ * ψ (-g)).re) =
      ζ.toProbDist g * (Nat.card G : ℝ) := by
    simpa [Nat.card_eq_fintype_card] using congr_arg Complex.re hsum_c
  rw [tsum_fintype, hre, mul_comm (ζ.toProbDist g), ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]

private lemma sum_toProbDist_mul_one_sub_re_eq_zero {G : Type*} [AddCommGroup G] [Fintype G]
    (ζ : PMF G) (w : ℂ) (ψ : AddChar G ℂ)
    (hmul : ∑ g : G, (ζ.toProbDist g : ℂ) * (w * ψ g) = 1) :
    ∑ x : G, ζ.toProbDist x * (1 - (w * ψ x).re) = 0 := by
  have hre1 := congr_arg Complex.re hmul
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.one_re] at hre1
  have hsum1 : ∑ x : G, ζ.toProbDist x = 1 := ζ.sum_toReal_eq_one
  have hmul_sub : ∑ x : G, ζ.toProbDist x * (1 - (w * ψ x).re) =
      ∑ x : G, (ζ.toProbDist x - ζ.toProbDist x * (w * ψ x).re) :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hmul_sub, Finset.sum_sub_distrib, hsum1]
  simp only [Complex.mul_re]
  rw [hre1, sub_self]

/-- A Fourier coefficient `pmfFourierCoeff ζ ψ` equals `1` if and only if `ψ` equals `1` on the
entire support of `ζ`. -/
lemma pmfFourierCoeff_eq_one_iff {G : Type*} [AddCommGroup G] [Finite G] (ζ : PMF G)
    (ψ : AddChar G ℂ) : pmfFourierCoeff ζ ψ = 1 ↔ ∀ g ∈ ζ.support, ψ g = 1 := by
  cases nonempty_fintype G
  constructor
  · intro h g hg
    have hre := sum_toProbDist_mul_one_sub_re_eq_zero ζ 1 ψ
      (by simpa [pmfFourierCoeff_eq_sum] using h)
    have hterm : ∀ x ∈ (Finset.univ : Finset G), 0 ≤ ζ.toProbDist x * (1 - (1 * ψ x).re) :=
      fun x _ ↦ mul_nonneg (ζ.toProbDist_nonneg x)
        (sub_nonneg.mpr (by simpa using (Complex.re_le_norm (ψ x)).trans_eq (ψ.norm_apply x)))
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hre g (Finset.mem_univ g)
    have hpos : ζ.toProbDist g ≠ 0 :=
      (ENNReal.toReal_pos ((ζ.mem_support_iff g).mp hg) (ζ.apply_ne_top g)).ne'
    have hre_g : (ψ g).re = 1 := by
      rcases mul_eq_zero.mp hzero with h0 | h0
      · exact (hpos h0).elim
      · simp only [one_mul] at h0; linarith
    have him_g : (ψ g).im = 0 := by rw [← Complex.abs_re_eq_norm, hre_g, abs_one, ψ.norm_apply]
    exact Complex.ext hre_g him_g
  · intro h; rw [pmfFourierCoeff_eq_sum]
    calc ∑ g : G, (ζ.toProbDist g : ℂ) * ψ g
        = ∑ g : G, (ζ.toProbDist g : ℂ) := Finset.sum_congr rfl fun g _ ↦ by
          by_cases hg : g ∈ ζ.support
          · rw [h g hg, mul_one]
          · simp [PMF.toProbDist_apply, (ζ.apply_eq_zero_iff g).mpr hg]
      _ = 1 := by rw [← Complex.ofReal_sum]; simp [PMF.toProbDist_apply]

/-- When `0 ∈ ζ.support`, `‖pmfFourierCoeff ζ ψ‖ = 1` iff `pmfFourierCoeff ζ ψ = 1`. -/
lemma norm_pmfFourierCoeff_eq_one_iff {G : Type*} [AddCommGroup G] [Finite G] {ζ : PMF G}
    (h0 : (0 : G) ∈ ζ.support) (ψ : AddChar G ℂ) :
    ‖pmfFourierCoeff ζ ψ‖ = 1 ↔ pmfFourierCoeff ζ ψ = 1 := by
  refine ⟨fun hnorm ↦ ?_, fun h ↦ by rw [h, norm_one]⟩
  cases nonempty_fintype G; let w : ℂ := pmfFourierCoeff ζ ψ
  have hw_sq : star w * w = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]
  have hmul : ∑ g : G, (ζ.toProbDist g : ℂ) * (star w * ψ g) = 1 := by
    calc ∑ g : G, (ζ.toProbDist g : ℂ) * (star w * ψ g)
        = star w * ∑ g : G, (ζ.toProbDist g : ℂ) * ψ g := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ by ring
      _ = star w * w := by rw [← pmfFourierCoeff_eq_sum]
      _ = 1 := hw_sq
  have hre := sum_toProbDist_mul_one_sub_re_eq_zero ζ (star w) ψ hmul
  have hterm : ∀ g ∈ (Finset.univ : Finset G), 0 ≤ ζ.toProbDist g * (1 - (star w * ψ g).re) :=
    fun g _ ↦ mul_nonneg (ζ.toProbDist_nonneg g) (sub_nonneg.mpr <| by
      calc (star w * ψ g).re ≤ ‖star w * ψ g‖ := Complex.re_le_norm _
        _ = ‖w‖ * ‖ψ g‖ := by rw [norm_mul, norm_star]
        _ = 1 := by rw [hnorm, ψ.norm_apply, mul_one])
  have hzero0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hre 0 (Finset.mem_univ 0)
  have hpos0 : ζ.toProbDist 0 ≠ 0 :=
    (ENNReal.toReal_pos ((ζ.mem_support_iff 0).mp h0) (ζ.apply_ne_top 0)).ne'
  have hre0 : w.re = 1 := by
    rcases mul_eq_zero.mp hzero0 with h1 | h1
    · exact (hpos0 h1).elim
    · rw [ψ.map_zero_eq_one, mul_one, Complex.star_def, Complex.conj_re] at h1; linarith
  have him0 : w.im = 0 := by rw [← Complex.abs_re_eq_norm, hre0, abs_one, hnorm]
  exact Complex.ext hre0 him0

/-- Every complex-valued additive character on a subgroup `H` of a finite abelian group `G` extends
to a character on `G`. -/
theorem exists_addChar_extension {G : Type*} [AddCommGroup G] [Finite G] (H : AddSubgroup G)
    (ψ₀ : AddChar H ℂ) : ∃ ψ : AddChar G ℂ, ∀ h : H, ψ h.1 = ψ₀ h := by
  let n : ℕ := Monoid.exponent (Multiplicative G)
  have : HasEnoughRootsOfUnity ℂ n :=
    { prim := ⟨Complex.exp (2 * Real.pi * Complex.I / n),
        Complex.isPrimitiveRoot_exp n Monoid.exponent_ne_zero_of_finite⟩
      cyc := rootsOfUnity.isCyclic ℂ n }
  let H' : Subgroup (Multiplicative G) := AddSubgroup.toSubgroup H
  let eH : H' ≃* Multiplicative H :=
    { toFun := fun x ↦ Multiplicative.ofAdd ⟨x.1.toAdd, x.2⟩
      invFun := fun x ↦ ⟨Multiplicative.ofAdd x.toAdd.1, x.toAdd.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  let uψ₀ : Multiplicative H →* ℂˣ :=
    { toFun := fun x ↦ Units.mk0 (ψ₀ x.toAdd) (fun hzero ↦ by
        have h1 := ψ₀.norm_apply x.toAdd; rw [hzero, norm_zero] at h1; exact one_ne_zero h1.symm)
      map_one' := Units.ext ψ₀.map_zero_eq_one
      map_mul' := fun a b ↦ Units.ext (ψ₀.map_add_eq_mul a.toAdd b.toAdd) }
  obtain ⟨φ, hφ⟩ := MonoidHom.domRestrict_surjective (M := ℂ) H' (uψ₀.comp eH.toMonoidHom)
  let ψ : AddChar G ℂ := AddChar.toMonoidHomEquiv.symm ((Units.coeHom ℂ).comp φ)
  refine ⟨ψ, fun h ↦ ?_⟩
  have h1 := congr_arg Units.val (DFunLike.congr_fun hφ ⟨Multiplicative.ofAdd h.1, h.2⟩)
  change (φ (Multiplicative.ofAdd h.1) : ℂ) = ψ₀ ⟨h.1, h.2⟩ at h1
  simpa [ψ] using h1

/-- A PMF `ζ : PMF G` is `ε`-equidistributed on `G` if every nontrivial Fourier coefficient
has norm at most `ε / Nat.card G`. -/
def IsEpsEquidistributed {G : Type*} [AddCommGroup G] (ε : ℝ) (ζ : PMF G) : Prop :=
  ∀ ψ : AddChar G ℂ, ψ ≠ 1 → ‖pmfFourierCoeff ζ ψ‖ ≤ ε / (Nat.card G : ℝ)

lemma isEpsEquidistributed_def {G : Type*} [AddCommGroup G] (ε : ℝ) (ζ : PMF G) :
    IsEpsEquidistributed ε ζ =
      ∀ ψ : AddChar G ℂ, ψ ≠ 1 → ‖pmfFourierCoeff ζ ψ‖ ≤ ε / (Nat.card G : ℝ) := rfl

@[simp, grind =]
lemma isEpsEquidistributed_iff {G : Type*} [AddCommGroup G] {ε : ℝ} {ζ : PMF G} :
    IsEpsEquidistributed ε ζ ↔
      ∀ ψ : AddChar G ℂ, ψ ≠ 1 → ‖pmfFourierCoeff ζ ψ‖ ≤ ε / (Nat.card G : ℝ) := Iff.rfl

/-- If `ζ` is `ε`-equidistributed on `G` (`0 ≤ ε`), then `pmfLinfNorm ζ ≤ (1 + ε) / |G|`. -/
theorem pmfLinfNorm_le_of_isEpsEquidistributed {G : Type*} [AddCommGroup G] [Finite G] {ε : ℝ}
    (hε : 0 ≤ ε) {ζ : PMF G} (h : IsEpsEquidistributed ε ζ) :
    pmfLinfNorm ζ ≤ (1 + ε) / (Nat.card G : ℝ) := by
  cases nonempty_fintype G; classical
  obtain ⟨g₀, _⟩ := ζ.support_nonempty
  refine csSup_le ⟨ζ.toProbDist g₀, g₀, rfl⟩ ?_
  rintro _ ⟨g, rfl⟩
  rw [toProbDist_eq_inv_card_mul_sum_pmfFourierCoeff, tsum_fintype,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : AddChar G ℂ))]
  have h1 : (pmfFourierCoeff ζ 1 * (1 : AddChar G ℂ) (-g)).re = 1 := by simp
  have hrest :
      (∑ ψ ∈ Finset.univ.erase (1 : AddChar G ℂ), (pmfFourierCoeff ζ ψ * ψ (-g)).re) ≤ ε := by
    calc ∑ ψ ∈ Finset.univ.erase (1 : AddChar G ℂ), (pmfFourierCoeff ζ ψ * ψ (-g)).re
        ≤ ∑ ψ ∈ Finset.univ.erase (1 : AddChar G ℂ), ‖pmfFourierCoeff ζ ψ * ψ (-g)‖ :=
          Finset.sum_le_sum fun ψ _ ↦ Complex.re_le_norm _
      _ = ∑ ψ ∈ Finset.univ.erase (1 : AddChar G ℂ), ‖pmfFourierCoeff ζ ψ‖ :=
          Finset.sum_congr rfl fun ψ _ ↦ by rw [norm_mul, ψ.norm_apply, mul_one]
      _ ≤ ∑ _ ∈ Finset.univ.erase (1 : AddChar G ℂ), (ε / (Nat.card G : ℝ)) :=
          Finset.sum_le_sum fun ψ hψ ↦ h ψ (Finset.ne_of_mem_erase hψ)
      _ ≤ (Nat.card G : ℝ) * (ε / (Nat.card G : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hε (Nat.cast_nonneg _))
          exact_mod_cast (Finset.card_le_univ _).trans_eq
            (by rw [AddChar.card_eq, Nat.card_eq_fintype_card])
      _ = ε := mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [h1, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (add_le_add_right hrest 1) (Nat.cast_nonneg _)

/-- A PMF `ζ : PMF G` is `ε`-equidistributed on `H ≤ G` if `ζ.support ⊆ H` and every nontrivial
character of `H` has Fourier coefficient of norm at most `ε / Nat.card H`. -/
def IsEpsEquidistributedOnSubgroup {G : Type*} [AddCommGroup G] (ε : ℝ) (H : AddSubgroup G)
    (ζ : PMF G) : Prop :=
  ζ.support ⊆ (H : Set G) ∧
    ∀ ψ₀ : AddChar H ℂ, ψ₀ ≠ 1 →
      ‖∑' h : H, (ζ.toProbDist h.1 : ℂ) * ψ₀ h‖ ≤ ε / (Nat.card H : ℝ)

lemma isEpsEquidistributedOnSubgroup_def {G : Type*} [AddCommGroup G] (ε : ℝ) (H : AddSubgroup G)
    (ζ : PMF G) :
    IsEpsEquidistributedOnSubgroup ε H ζ =
      (ζ.support ⊆ (H : Set G) ∧
        ∀ ψ₀ : AddChar H ℂ, ψ₀ ≠ 1 →
          ‖∑' h : H, (ζ.toProbDist h.1 : ℂ) * ψ₀ h‖ ≤ ε / (Nat.card H : ℝ)) := rfl

@[simp, grind =]
lemma isEpsEquidistributedOnSubgroup_iff {G : Type*} [AddCommGroup G] {ε : ℝ} {H : AddSubgroup G}
    {ζ : PMF G} :
    IsEpsEquidistributedOnSubgroup ε H ζ ↔
      ζ.support ⊆ (H : Set G) ∧
        ∀ ψ₀ : AddChar H ℂ, ψ₀ ≠ 1 →
          ‖∑' h : H, (ζ.toProbDist h.1 : ℂ) * ψ₀ h‖ ≤ ε / (Nat.card H : ℝ) := Iff.rfl

private noncomputable def restrictSubgroupPMF {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    {ζ : PMF G} (hsupp : ζ.support ⊆ (H : Set G)) : PMF H :=
  ⟨fun h ↦ ζ h.1, (Subtype.val_injective.hasSum_iff (f := (ζ : G → ℝ≥0∞)) fun x hx ↦
    (ζ.apply_eq_zero_iff x).mpr fun hx' ↦ hx ⟨⟨x, hsupp hx'⟩, rfl⟩).mpr ζ.hasSum_coe_one⟩

private lemma restrictSubgroupPMF_apply {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    {ζ : PMF G} (hsupp : ζ.support ⊆ (H : Set G)) (h : H) :
    restrictSubgroupPMF hsupp h = ζ h.1 := rfl

private lemma toProbDist_restrictSubgroupPMF {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    {ζ : PMF G} (hsupp : ζ.support ⊆ (H : Set G)) (h : H) :
    (restrictSubgroupPMF hsupp).toProbDist h = ζ.toProbDist h.1 := rfl

private lemma isEpsEquidistributed_restrictSubgroupPMF_iff {G : Type*} [AddCommGroup G]
    {ε : ℝ} {H : AddSubgroup G} {ζ : PMF G} (hsupp : ζ.support ⊆ (H : Set G)) :
    IsEpsEquidistributed ε (restrictSubgroupPMF hsupp) ↔ IsEpsEquidistributedOnSubgroup ε H ζ := by
  simp only [isEpsEquidistributed_iff, isEpsEquidistributedOnSubgroup_iff,
    and_iff_right hsupp, pmfFourierCoeff_def, toProbDist_restrictSubgroupPMF]

private lemma restrictSubgroupPMF_pmfAddConv {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    {ζ₁ ζ₂ : PMF G} (h1 : ζ₁.support ⊆ (H : Set G)) (h2 : ζ₂.support ⊆ (H : Set G))
    (h12 : (ζ₁.addConv ζ₂).support ⊆ (H : Set G)) :
    restrictSubgroupPMF h12 = (restrictSubgroupPMF h1).addConv (restrictSubgroupPMF h2) := by
  ext h
  rw [restrictSubgroupPMF_apply, PMF.addConv_apply, PMF.addConv_apply,
    ← (Subtype.val_injective (p := (· ∈ H))).tsum_eq
      (f := fun x : G ↦ ζ₁ x * ζ₂ (h.1 - x))]
  · refine tsum_congr fun x ↦ ?_
    rw [restrictSubgroupPMF_apply, restrictSubgroupPMF_apply]; rfl
  · intro x hx
    by_cases hxH : x ∈ H
    · exact ⟨⟨x, hxH⟩, rfl⟩
    · exfalso
      have hx0 : ζ₁ x = 0 := (ζ₁.apply_eq_zero_iff x).mpr fun hx' ↦ hxH (h1 hx')
      have hval : ζ₁ x * ζ₂ (h.1 - x) = 0 := by simp [hx0]
      exact hx hval

/-- Convolution with a PMF supported on `H` preserves `ε`-equidistribution on `H` (left). -/
lemma isEpsEquidistributedOnSubgroup_pmfAddConv_left {G : Type*} [AddCommGroup G] [Finite G]
    {ε : ℝ} {H : AddSubgroup G} {ζ₁ ζ₂ : PMF G}
    (h1 : IsEpsEquidistributedOnSubgroup ε H ζ₁) (h2 : ζ₂.support ⊆ (H : Set G)) :
    IsEpsEquidistributedOnSubgroup ε H (ζ₁.addConv ζ₂) := by
  have h12 : (ζ₁.addConv ζ₂).support ⊆ (H : Set G) := fun g hg ↦ by
    rw [PMF.support_addConv] at hg
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp hg
    exact H.add_mem (h1.1 hx) (h2 hy)
  rw [← isEpsEquidistributed_restrictSubgroupPMF_iff h12,
    restrictSubgroupPMF_pmfAddConv h1.1 h2 h12]
  intro ψ₀ hψ₀; rw [pmfFourierCoeff_pmfAddConv, norm_mul]
  calc ‖pmfFourierCoeff (restrictSubgroupPMF h1.1) ψ₀‖ *
        ‖pmfFourierCoeff (restrictSubgroupPMF h2) ψ₀‖
      ≤ ‖pmfFourierCoeff (restrictSubgroupPMF h1.1) ψ₀‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_pmfFourierCoeff_le_one _ _) (norm_nonneg _)
    _ = ‖pmfFourierCoeff (restrictSubgroupPMF h1.1) ψ₀‖ := mul_one _
    _ ≤ ε / (Nat.card H : ℝ) :=
        (isEpsEquidistributed_restrictSubgroupPMF_iff h1.1).mpr h1 ψ₀ hψ₀

/-- Convolution with a PMF supported on `H` preserves `ε`-equidistribution on `H` (right). -/
lemma isEpsEquidistributedOnSubgroup_pmfAddConv_right {G : Type*} [AddCommGroup G] [Finite G]
    {ε : ℝ} {H : AddSubgroup G} {ζ₁ ζ₂ : PMF G}
    (h1 : ζ₁.support ⊆ (H : Set G)) (h2 : IsEpsEquidistributedOnSubgroup ε H ζ₂) :
    IsEpsEquidistributedOnSubgroup ε H (ζ₁.addConv ζ₂) := by
  rw [PMF.addConv_comm]; exact isEpsEquidistributedOnSubgroup_pmfAddConv_left h2 h1

/-- If `ζ₂` is `ε`-equidistributed on `H ≤ G`, then for any `ζ₁ : PMF G` and `g : G`,
`(ζ₁.addConv ζ₂).toProbDist g ≤ (1 + ε) * (ζ₁.map mk' g / |H|)`. -/
theorem pmfAddConv_apply_le_of_isEpsEquidistributedOnSubgroup {G : Type*} [AddCommGroup G]
    [Finite G] {ε : ℝ} (hε : 0 ≤ ε) {H : AddSubgroup G} {ζ₁ ζ₂ : PMF G}
    (h2 : IsEpsEquidistributedOnSubgroup ε H ζ₂) (g : G) :
    (ζ₁.addConv ζ₂).toProbDist g ≤
      (1 + ε) *
        ((ζ₁.map (QuotientAddGroup.mk' H)).toProbDist (QuotientAddGroup.mk' H g) /
          (Nat.card H : ℝ)) := by
  cases nonempty_fintype G; classical
  let q := QuotientAddGroup.mk' H; let ζ₁' : PMF G := ζ₁.map (· - g); let s : Set G := (H : Set G)
  by_cases hcoset : (ζ₁.map q) (q g) = 0
  · have hzero : (ζ₁.addConv ζ₂) g = 0 := by
      rw [PMF.addConv_apply, tsum_fintype, Finset.sum_eq_zero]; intro x _
      by_cases hx : x ∈ ζ₁.support
      · have hne : g - x ∉ H := fun hmem ↦
          ((PMF.mem_support_iff _ _).mp (PMF.support_map _ _ ▸
            ⟨x, hx, (QuotientAddGroup.eq_iff_sub_mem).mpr (by simpa using H.neg_mem hmem)⟩))
            hcoset
        rw [(ζ₂.apply_eq_zero_iff _).mpr fun hmem ↦ hne (h2.1 hmem), mul_zero]
      · simp [(ζ₁.apply_eq_zero_iff x).mpr hx]
    rw [PMF.toProbDist_apply, hzero, ENNReal.toReal_zero]
    exact mul_nonneg (by linarith) (div_nonneg (PMF.toProbDist_nonneg _ _) (Nat.cast_nonneg _))
  · have hcoset_supp : ∃ a ∈ s, a ∈ ζ₁'.support := by
      have hmem_supp : q g ∈ (ζ₁.map q).support := (PMF.mem_support_iff _ _).mpr hcoset
      rw [PMF.support_map] at hmem_supp; obtain ⟨x, hx, hqx⟩ := hmem_supp
      refine ⟨x - g, ?_, by rw [PMF.support_map]; exact ⟨x, hx, rfl⟩⟩
      change x - g ∈ H
      exact (QuotientAddGroup.eq_iff_sub_mem).mp hqx
    let ν₁ : PMF G := ζ₁'.filter s hcoset_supp
    have hν₁_supp : ν₁.support ⊆ s := fun x hx ↦ by
      rw [PMF.support_filter] at hx; exact hx.1
    have hconv_eq : IsEpsEquidistributedOnSubgroup ε H (ν₁.addConv ζ₂) :=
      isEpsEquidistributedOnSubgroup_pmfAddConv_right hν₁_supp h2
    have h0_le : (ν₁.addConv ζ₂).toProbDist 0 ≤ (1 + ε) / (Nat.card H : ℝ) :=
      (le_pmfLinfNorm (restrictSubgroupPMF hconv_eq.1) (0 : H)).trans
        (pmfLinfNorm_le_of_isEpsEquidistributed hε
          ((isEpsEquidistributed_restrictSubgroupPMF_iff hconv_eq.1).mpr hconv_eq))
    have hmap_val : ∀ x : G, ζ₁' (x - g) = ζ₁ x := fun x ↦
      pmf_map_of_injective_apply ζ₁ sub_left_injective x
    have hcoset_sum : (∑' a : G, s.indicator ζ₁' a) = (ζ₁.map q) (q g) := by
      rw [PMF.map_apply, tsum_fintype, tsum_fintype,
        ← Equiv.sum_comp (Equiv.subRight g) fun a ↦ s.indicator ζ₁' a]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Equiv.subRight_apply]
      by_cases hmem : x - g ∈ H
      · have hqx : q g = q x := (QuotientAddGroup.eq_iff_sub_mem).mpr (by
          simpa [sub_eq_add_neg] using H.neg_mem hmem)
        simp [s, hmem, hqx, hmap_val x]
      · have hqx : q g ≠ q x := fun heq ↦ hmem (by
          simpa [sub_eq_add_neg] using H.neg_mem ((QuotientAddGroup.eq_iff_sub_mem).mp heq))
        simp [s, hmem, hqx]
    have hν₁_mul : ∀ x : G, s.indicator ζ₁' x = ν₁ x * (ζ₁.map q) (q g) := fun x ↦ by
      rw [PMF.filter_apply, hcoset_sum, mul_assoc,
        ENNReal.inv_mul_cancel hcoset ((ζ₁.map q).apply_ne_top (q g)), mul_one]
    have hmul_eq : ζ₁.addConv ζ₂ g = ν₁.addConv ζ₂ 0 * (ζ₁.map q) (q g) := by
      rw [PMF.addConv_apply, PMF.addConv_apply, tsum_fintype, tsum_fintype, Finset.sum_mul,
        ← Equiv.sum_comp (Equiv.subRight g) fun x ↦
          ν₁ x * ζ₂ (0 - x) * (ζ₁.map q) (q g)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change ζ₁ x * ζ₂ (g - x) =
        ν₁ (x - g) * ζ₂ (0 - (x - g)) * (ζ₁.map q) (q g)
      rw [zero_sub, neg_sub]
      by_cases hxH : g - x ∈ H
      · have hx_s : x - g ∈ s := by simpa [s] using H.neg_mem hxH
        have hind := hν₁_mul (x - g)
        rw [Set.indicator_of_mem hx_s, hmap_val x] at hind
        calc ζ₁ x * ζ₂ (g - x) = (ν₁ (x - g) * (ζ₁.map q) (q g)) * ζ₂ (g - x) := by rw [hind]
          _ = ν₁ (x - g) * ζ₂ (g - x) * (ζ₁.map q) (q g) := by ring
      · simp [(ζ₂.apply_eq_zero_iff _).mpr fun hy ↦ hxH (h2.1 hy)]
    rw [PMF.toProbDist_apply, hmul_eq, ENNReal.toReal_mul, ← PMF.toProbDist_apply,
      ← PMF.toProbDist_apply]
    calc (ν₁.addConv ζ₂).toProbDist 0 * (ζ₁.map q).toProbDist (q g)
        ≤ ((1 + ε) / (Nat.card H : ℝ)) * (ζ₁.map q).toProbDist (q g) :=
          mul_le_mul_of_nonneg_right h0_le (PMF.toProbDist_nonneg _ _)
      _ = (1 + ε) * ((ζ₁.map q).toProbDist (q g) / (Nat.card H : ℝ)) := by ring

end FourierAndEquidist

section TupleClassesAndBounds

/-- Tuple class $\mathcal{C}_1$: spanning $n$-tuples $m$ such that all nontrivial Fourier
coefficients of `pmfLinComb m μ` have norm at most `ε / Nat.card M`. -/
def tupleClassC1 (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M] (μ : PMF R) (ε : ℝ)
    (n : ℕ) : Set (Fin n → M) :=
  {m : Fin n → M | Submodule.span R (Set.range m) = ⊤ ∧
    ∀ ψ : AddChar M ℂ, ψ ≠ 1 → ‖pmfFourierCoeff (pmfLinComb m μ) ψ‖ ≤ ε / (Nat.card M : ℝ)}
lemma tupleClassC1_def (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M] (μ : PMF R)
    (ε : ℝ) (n : ℕ) : tupleClassC1 R M μ ε n = {m : Fin n → M | Submodule.span R (Set.range m) = ⊤ ∧
      ∀ ψ : AddChar M ℂ, ψ ≠ 1 → ‖pmfFourierCoeff (pmfLinComb m μ) ψ‖ ≤ ε / (Nat.card M : ℝ)} := rfl
@[simp, grind =] lemma mem_tupleClassC1_iff {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    {μ : PMF R} {ε : ℝ} {n : ℕ} {m : Fin n → M} : m ∈ tupleClassC1 R M μ ε n ↔
      Submodule.span R (Set.range m) = ⊤ ∧
        ∀ ψ : AddChar M ℂ, ψ ≠ 1 → ‖pmfFourierCoeff (pmfLinComb m μ) ψ‖ ≤
          ε / (Nat.card M : ℝ) := Iff.rfl
/-- Tuple class $\mathcal{C}_2$: spanning $n$-tuples $m$ where every Fourier coefficient of
`pmfLinComb m μ` is either `1` or bounded in norm by `ε / Nat.card M`, with at least one
nontrivial coefficient equal to `1`. -/
def tupleClassC2 (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M] (μ : PMF R) (ε : ℝ)
    (n : ℕ) : Set (Fin n → M) :=
  {m : Fin n → M | Submodule.span R (Set.range m) = ⊤ ∧
    (∀ ψ : AddChar M ℂ, pmfFourierCoeff (pmfLinComb m μ) ψ = 1 ∨
      ‖pmfFourierCoeff (pmfLinComb m μ) ψ‖ ≤ ε / (Nat.card M : ℝ)) ∧
    (∃ ψ : AddChar M ℂ, ψ ≠ 1 ∧ pmfFourierCoeff (pmfLinComb m μ) ψ = 1)}
lemma tupleClassC2_def (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M] (μ : PMF R)
    (ε : ℝ) (n : ℕ) : tupleClassC2 R M μ ε n = {m : Fin n → M | Submodule.span R (Set.range m) = ⊤ ∧
      (∀ ψ : AddChar M ℂ, pmfFourierCoeff (pmfLinComb m μ) ψ = 1 ∨
        ‖pmfFourierCoeff (pmfLinComb m μ) ψ‖ ≤ ε / (Nat.card M : ℝ)) ∧
      (∃ ψ : AddChar M ℂ, ψ ≠ 1 ∧ pmfFourierCoeff (pmfLinComb m μ) ψ = 1)} := rfl
@[simp, grind =] lemma mem_tupleClassC2_iff {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    {μ : PMF R} {ε : ℝ} {n : ℕ} {m : Fin n → M} : m ∈ tupleClassC2 R M μ ε n ↔
      Submodule.span R (Set.range m) = ⊤ ∧
        (∀ ψ : AddChar M ℂ, pmfFourierCoeff (pmfLinComb m μ) ψ = 1 ∨
          ‖pmfFourierCoeff (pmfLinComb m μ) ψ‖ ≤ ε / (Nat.card M : ℝ)) ∧
        (∃ ψ : AddChar M ℂ, ψ ≠ 1 ∧ pmfFourierCoeff (pmfLinComb m μ) ψ = 1) := Iff.rfl
/-- Tuple class $\mathcal{C}_3$: spanning $n$-tuples $m$ for which at least one Fourier
coefficient of `pmfLinComb m μ` has norm strictly between `ε / Nat.card M` and `1`. -/
def tupleClassC3 (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M] (μ : PMF R) (ε : ℝ)
    (n : ℕ) : Set (Fin n → M) :=
  {m : Fin n → M | Submodule.span R (Set.range m) = ⊤ ∧ ∃ ψ : AddChar M ℂ,
    ε / (Nat.card M : ℝ) < ‖pmfFourierCoeff (pmfLinComb m μ) ψ‖ ∧
      ‖pmfFourierCoeff (pmfLinComb m μ) ψ‖ < 1}
lemma tupleClassC3_def (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M] (μ : PMF R)
    (ε : ℝ) (n : ℕ) : tupleClassC3 R M μ ε n = {m : Fin n → M | Submodule.span R (Set.range m) = ⊤ ∧
      ∃ ψ : AddChar M ℂ, ε / (Nat.card M : ℝ) < ‖pmfFourierCoeff (pmfLinComb m μ) ψ‖ ∧
        ‖pmfFourierCoeff (pmfLinComb m μ) ψ‖ < 1} := rfl
@[simp, grind =] lemma mem_tupleClassC3_iff {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    {μ : PMF R} {ε : ℝ} {n : ℕ} {m : Fin n → M} : m ∈ tupleClassC3 R M μ ε n ↔
      Submodule.span R (Set.range m) = ⊤ ∧ ∃ ψ : AddChar M ℂ,
        ε / (Nat.card M : ℝ) < ‖pmfFourierCoeff (pmfLinComb m μ) ψ‖ ∧
          ‖pmfFourierCoeff (pmfLinComb m μ) ψ‖ < 1 := Iff.rfl

/-- When `0 ∈ μ.support` and `M` is finite, every spanning `n`-tuple belongs to
`tupleClassC1 ∪ tupleClassC2 ∪ tupleClassC3`. -/
theorem span_eq_top_subset_tupleClasses {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [Finite M] {μ : PMF R} (h0 : (0 : R) ∈ μ.support) (ε : ℝ) (n : ℕ) :
    {m : Fin n → M | Submodule.span R (Set.range m) = ⊤} ⊆
      tupleClassC1 R M μ ε n ∪ tupleClassC2 R M μ ε n ∪ tupleClassC3 R M μ ε n := by
  intro m hm
  by_cases h3 : ∃ ψ : AddChar M ℂ,
      ε / (Nat.card M : ℝ) < ‖pmfFourierCoeff (pmfLinComb m μ) ψ‖ ∧
        ‖pmfFourierCoeff (pmfLinComb m μ) ψ‖ < 1
  · exact Or.inr ⟨hm, h3⟩
  · push Not at h3
    have hall : ∀ ψ : AddChar M ℂ,
        pmfFourierCoeff (pmfLinComb m μ) ψ = 1 ∨
          ‖pmfFourierCoeff (pmfLinComb m μ) ψ‖ ≤ ε / (Nat.card M : ℝ) := fun ψ ↦ by
      by_cases hle : ‖pmfFourierCoeff (pmfLinComb m μ) ψ‖ ≤ ε / (Nat.card M : ℝ)
      · exact Or.inr hle
      · rw [not_le] at hle
        exact Or.inl ((norm_pmfFourierCoeff_eq_one_iff (zero_mem_support_pmfLinComb m h0) ψ).mp
          (le_antisymm (norm_pmfFourierCoeff_le_one _ _) (h3 ψ hle)))
    by_cases hex : ∃ ψ : AddChar M ℂ, ψ ≠ 1 ∧ pmfFourierCoeff (pmfLinComb m μ) ψ = 1
    · exact Or.inl (Or.inr ⟨hm, hall, hex⟩)
    · push Not at hex
      exact Or.inl (Or.inl ⟨hm, fun ψ hψ ↦ (hall ψ).resolve_left (hex ψ hψ)⟩)

lemma pmfLinfNorm_pow_lt_of_mem_tupleClassC1 {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] [Finite M] {μ : PMF R} {ε ε₀ : ℝ} (hε : 0 ≤ ε) (hε₀ : ε < ε₀) {n k : ℕ}
    (hk : 0 < k) {m : Fin n → M} (hm : m ∈ tupleClassC1 R M μ ε n) :
    pmfLinfNorm (pmfLinComb m μ) ^ k < ((1 + ε₀) / (Nat.card M : ℝ)) ^ k := by
  have hle := pmfLinfNorm_le_of_isEpsEquidistributed hε hm.2
  have hlt : pmfLinfNorm (pmfLinComb m μ) < (1 + ε₀) / (Nat.card M : ℝ) := lt_of_le_of_lt hle
    (div_lt_div_of_pos_right (add_lt_add_right hε₀ 1) (Nat.cast_pos.mpr Nat.card_pos))
  exact pow_lt_pow_left₀ hlt (pmfLinfNorm_nonneg _) hk.ne'

lemma max_pmfLinfNorm_pow_sub_eq_zero_of_mem_tupleClassC1 {R M : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [Finite M] {μ : PMF R} {ε ε₀ : ℝ} (hε : 0 ≤ ε) (hε₀ : ε < ε₀)
    {n : ℕ} (k : ℕ) {m : Fin n → M} (hm : m ∈ tupleClassC1 R M μ ε n) :
    max (pmfLinfNorm (pmfLinComb m μ) ^ k - ((1 + ε₀) / (Nat.card M : ℝ)) ^ k) 0 = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact max_eq_right (sub_nonpos.mpr
      (pmfLinfNorm_pow_lt_of_mem_tupleClassC1 hε hε₀ (Nat.pos_of_ne_zero hk) hm).le)

lemma stabilizer_subset_addSubgroup {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    {S : Set R} (h1 : (1 : R) ∈ S) (π : AddSubgroup M) :
    {m : M | ∀ s ∈ S, s • m ∈ π} ⊆ (π : Set M) := fun _ hm ↦ by simpa using hm 1 h1

/-- If `1 ∈ S` and `Subring.closure S = ⊤`, then `{m : M | ∀ s ∈ S, s • m ∈ π} = π` iff `π` is
closed under `R`-scalar multiplication. -/
theorem stabilizer_eq_addSubgroup_iff {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {S : Set R} (h1 : (1 : R) ∈ S) (hgen : Subring.closure S = ⊤) (π : AddSubgroup M) :
    {m : M | ∀ s ∈ S, s • m ∈ π} = (π : Set M) ↔ ∀ (r : R) (x : M), x ∈ π → r • x ∈ π := by
  constructor
  · intro heq r x hx
    let B : Subring R :=
      { carrier := {r : R | ∀ x ∈ π, r • x ∈ π}
        zero_mem' := fun x _ ↦ by simp [π.zero_mem]
        one_mem' := fun x hx ↦ by simpa using hx
        add_mem' := fun ha hb x hx ↦ by rw [add_smul]; exact π.add_mem (ha x hx) (hb x hx)
        mul_mem' := fun ha hb x hx ↦ by rw [mul_smul]; exact ha _ (hb x hx)
        neg_mem' := fun ha x hx ↦ by rw [neg_smul]; exact π.neg_mem (ha x hx) }
    have hS : S ⊆ (B : Set R) := fun s hs x hx ↦ by
      have hx' : x ∈ {m : M | ∀ t ∈ S, t • m ∈ π} := by rw [heq]; exact hx
      exact hx' s hs
    exact (eq_top_iff.mpr (hgen ▸ Subring.closure_le.mpr hS) ▸ Subring.mem_top r) x hx
  · exact fun hmod ↦ Set.Subset.antisymm (stabilizer_subset_addSubgroup h1 π)
      fun x hx s _ ↦ hmod s x hx

private lemma exists_residueChar_pow_smul_eq_zero {R M : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] [AddCommGroup M] [Module R M] :
    ∃ e : ℕ, ∀ x : M, ringChar (IsLocalRing.ResidueField R) ^ e • x = 0 := by
  let p : ℕ := ringChar (IsLocalRing.ResidueField R)
  have hres_fin : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  have hp : p.Prime := CharP.prime_ringChar (IsLocalRing.ResidueField R)
  have hq_pp : IsPrimePow (ringChar R) :=
    (charP_zero_or_prime_power R (ringChar R)).resolve_left (CharP.ringChar_ne_zero_of_finite R)
  obtain ⟨r, e, hr, _, hqr⟩ := (isPrimePow_nat_iff (ringChar R)).mp hq_pp
  have hcast_zero : ((ringChar R : ℕ) : R) = 0 := CharP.cast_eq_zero R (ringChar R)
  have hres_zero : (r : IsLocalRing.ResidueField R) ^ e = 0 := by
    have h := congr_arg (IsLocalRing.residue R) hcast_zero; rw [← hqr] at h; simpa using h
  have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp
    ((ringChar.spec (IsLocalRing.ResidueField R) r).mp (eq_zero_of_pow_eq_zero hres_zero))
  have hnsmul : ∀ (k : ℕ) (y : M), ((k : ℕ) : R) • y = k • y := fun k y ↦ by
    induction k with | zero => simp | succ k ih => simp [add_smul, ih]
  refine ⟨e, fun x ↦ ?_⟩; change p ^ e • x = 0; rw [← hnsmul, hpr, hqr, hcast_zero, zero_smul]

/-- Corollary of `stabilizer_eq_addSubgroup_iff`: if `π ≤ M` is not an `R`-submodule, then the
`S`-stabilizer of `π` satisfies `Nat.card {m : M // ∀ s ∈ S, s • m ∈ π} * char(R/m) ≤ Nat.card π`.
-/
theorem card_stabilizer_mul_char_le {R M : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    [AddCommGroup M] [Module R M] [Finite M] {S : Set R} (h1 : (1 : R) ∈ S)
    (hgen : Subring.closure S = ⊤) {π : AddSubgroup M}
    (hnot : ¬ ∀ (r : R) (x : M), x ∈ π → r • x ∈ π) :
    Nat.card {m : M // ∀ s ∈ S, s • m ∈ π} * ringChar (IsLocalRing.ResidueField R) ≤
      Nat.card π := by
  let π₀ : AddSubgroup M :=
    { carrier := {m : M | ∀ s ∈ S, s • m ∈ π}
      zero_mem' := fun s _ ↦ by simp [π.zero_mem]
      add_mem' := fun ha hb s hs ↦ by rw [smul_add]; exact π.add_mem (ha s hs) (hb s hs)
      neg_mem' := fun ha s hs ↦ by rw [smul_neg]; exact π.neg_mem (ha s hs) }
  have hle : π₀ ≤ π := stabilizer_subset_addSubgroup h1 π
  have hne : π₀ ≠ π := fun heq ↦ hnot (by
    rw [← stabilizer_eq_addSubgroup_iff h1 hgen π]; exact congr_arg SetLike.coe heq)
  let H := π₀.addSubgroupOf π
  have hsub_ne : H ≠ ⊤ := fun htop ↦ hne (le_antisymm hle fun x hx ↦
    (AddSubgroup.mem_addSubgroupOf).mp (htop ▸ AddSubgroup.mem_top (⟨x, hx⟩ : π)))
  have hcard_H : Nat.card H = Nat.card {m : M // ∀ s ∈ S, s • m ∈ π} :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, hle x.2⟩, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hquot_ne_one : Nat.card (↥π ⧸ H) ≠ 1 := fun h1q ↦ by
    have hsub : Subsingleton (↥π ⧸ H) := (Nat.card_eq_one_iff_unique.mp h1q).1
    apply hsub_ne; rw [eq_top_iff]; intro x _
    exact (QuotientAddGroup.eq_zero_iff x).mp (Subsingleton.elim (QuotientAddGroup.mk x) 0)
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp hquot_ne_one
  have hres_fin : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  let p : ℕ := ringChar (IsLocalRing.ResidueField R)
  have hp_prime : p.Prime := CharP.prime_ringChar (IsLocalRing.ResidueField R)
  obtain ⟨e, he⟩ := exists_residueChar_pow_smul_eq_zero (R := R) (M := M)
  have hq_eq_p : q = p := by
    cases nonempty_fintype (↥π ⧸ H); have hq_fact : Fact q.Prime := ⟨hq_prime⟩
    obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card q
      (by rwa [← Nat.card_eq_fintype_card] : q ∣ Fintype.card (↥π ⧸ H))
    have hy_pow : p ^ e • y = 0 := by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      have hx0 : p ^ e • x.1 = 0 := he x.1
      have hx_eq : p ^ e • x = 0 := Subtype.ext hx0
      rw [hx_eq]; exact H.zero_mem
    have hord_dvd : addOrderOf y ∣ p ^ e := addOrderOf_dvd_of_nsmul_eq_zero hy_pow
    rw [hy] at hord_dvd
    exact (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp (hq_prime.dvd_of_dvd_pow hord_dvd)
  calc Nat.card {m : M // ∀ s ∈ S, s • m ∈ π} * p
      = Nat.card H * p := by rw [hcard_H]
    _ ≤ Nat.card H * Nat.card (↥π ⧸ H) :=
        Nat.mul_le_mul_left _ (hq_eq_p ▸ Nat.le_of_dvd Nat.card_pos hq_dvd)
    _ = Nat.card π := by
        rw [mul_comm]; exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H).symm

private lemma exists_proper_addSubgroup_closure_tupleClassC2 {R M : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [Finite M] {μ : PMF R} {ε : ℝ} {n : ℕ} {m : Fin n → M}
    (hm : m ∈ tupleClassC2 R M μ ε n) (hε : 0 ≤ ε) :
    let π := AddSubgroup.closure (pmfLinComb m μ).support
    π ≠ ⊤ ∧ pmfLinfNorm (pmfLinComb m μ) ≤ (1 + ε) / (Nat.card π : ℝ) := by
  intro π; obtain ⟨_, hcoeff, ⟨ψ₁, hψ₁_ne, hψ₁_one⟩⟩ := hm
  have hker : π ≤ AddMonoidHom.ker ψ₁.toAddMonoidHom :=
    (AddSubgroup.closure_le _).mpr fun x hx ↦
      (pmfFourierCoeff_eq_one_iff (pmfLinComb m μ) ψ₁).mp hψ₁_one x hx
  have hπ_ne_top : π ≠ ⊤ := fun htop ↦
    hψ₁_ne (AddChar.eq_one_iff.mpr fun x ↦ hker (htop ▸ AddSubgroup.mem_top x))
  refine ⟨hπ_ne_top, ?_⟩
  have hsupp : (pmfLinComb m μ).support ⊆ (π : Set M) := AddSubgroup.subset_closure
  have hequi : IsEpsEquidistributedOnSubgroup ε π (pmfLinComb m μ) := by
    refine ⟨hsupp, fun ψ₀ hψ₀ ↦ ?_⟩; obtain ⟨ψ, hψ_ext⟩ := exists_addChar_extension π ψ₀
    have hcoeff_eq : (∑' h : π, ((pmfLinComb m μ).toProbDist h.1 : ℂ) * ψ₀ h) =
        pmfFourierCoeff (pmfLinComb m μ) ψ := by
      rw [pmfFourierCoeff_def, ← (Subtype.val_injective (p := (· ∈ π))).tsum_eq
        (f := fun x : M ↦ ((pmfLinComb m μ).toProbDist x : ℂ) * ψ x)]
      · exact tsum_congr fun h ↦ by rw [hψ_ext h]
      · intro x hx
        by_contra hne
        have hnz : (pmfLinComb m μ).toProbDist x ≠ 0 := by
          intro h
          have h0 : ((pmfLinComb m μ).toProbDist x : ℂ) * ψ x = 0 := by
            rw [h]; simp
          exact hx h0
        have hsup : x ∈ (pmfLinComb m μ).support :=
          (PMF.mem_support_iff _ _).mpr fun hz ↦ hnz (by simp [PMF.toProbDist_apply, hz])
        exact hne ⟨⟨x, hsupp hsup⟩, rfl⟩
    rw [hcoeff_eq]
    have hnot1 : pmfFourierCoeff (pmfLinComb m μ) ψ ≠ 1 := fun hone ↦ hψ₀ (AddChar.eq_one_iff.mpr
      fun h ↦ by
        have hker_ψ : π ≤ AddMonoidHom.ker ψ.toAddMonoidHom :=
          (AddSubgroup.closure_le _).mpr fun x hx ↦
            (pmfFourierCoeff_eq_one_iff (pmfLinComb m μ) ψ).mp hone x hx
        simpa [hψ_ext h] using hker_ψ h.2)
    have hcard_le : (Nat.card π : ℝ) ≤ (Nat.card M : ℝ) := by
      exact_mod_cast AddSubgroup.card_le_card_addGroup (H := π)
    exact ((hcoeff ψ).resolve_left hnot1).trans
      (div_le_div_of_nonneg_left hε (Nat.cast_pos.mpr Nat.card_pos) hcard_le)
  have hnorm_eq : pmfLinfNorm (pmfLinComb m μ) = pmfLinfNorm (restrictSubgroupPMF hsupp) := by
    have hr : Set.range (pmfLinComb m μ).toProbDist =
        insert 0 (Set.range (restrictSubgroupPMF hsupp).toProbDist) := by
      ext r; constructor
      · rintro ⟨x, rfl⟩; by_cases hx : x ∈ π
        · exact Or.inr ⟨⟨x, hx⟩, rfl⟩
        · exact Or.inl (by simp [PMF.toProbDist_apply,
            ((pmfLinComb m μ).apply_eq_zero_iff x).mpr fun hx' ↦ hx (hsupp hx')])
      · rintro (rfl | ⟨⟨x, hx⟩, rfl⟩)
        · have hne_univ : (π : Set M) ≠ Set.univ := fun h ↦ hπ_ne_top (SetLike.coe_injective h)
          obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne_univ
          exact ⟨x, by simp [PMF.toProbDist_apply,
            ((pmfLinComb m μ).apply_eq_zero_iff x).mpr fun hx' ↦ hx (hsupp hx')]⟩
        · exact ⟨x, rfl⟩
    rw [pmfLinfNorm_def, pmfLinfNorm_def, hr]
    obtain ⟨h0, _⟩ := (restrictSubgroupPMF hsupp).support_nonempty
    rw [csSup_insert (bddAbove_range_toProbDist _) ⟨_, h0, rfl⟩, ← pmfLinfNorm_def,
      sup_eq_right.mpr (pmfLinfNorm_nonneg _)]
  rw [hnorm_eq]; exact pmfLinfNorm_le_of_isEpsEquidistributed hε
    ((isEpsEquidistributed_restrictSubgroupPMF_iff hsupp).mpr hequi)

/-- **Bound on $\mathcal{C}_2$**: over a finite local ring `R`, for any finite `R`-module `M` and
`u : ℤ`, there exists `C > 0` depending only on `M` and `u` such that for every `μ : PMF R` with
`0 ∈ μ.support`, `1 ∈ μ.support`, and `Subring.closure μ.support = ⊤`, every `ε > 0`, and all
`n k : ℕ` with `(k : ℤ) = (n : ℤ) + u`,
`∑' m : tupleClassC2 R M μ ε n, pmfLinfNorm (pmfLinComb m.1 μ) ^ k ≤ C * ((1 + ε) / p) ^ n`,
where `p = ringChar (IsLocalRing.ResidueField R)`. -/
theorem sum_tupleClassC2_pmfLinfNorm_pow_le {R M : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] [AddCommGroup M] [Module R M] [Finite M] (u : ℤ) :
    ∃ C > 0, ∀ (μ : PMF R), (0 : R) ∈ μ.support → (1 : R) ∈ μ.support →
      Subring.closure μ.support = ⊤ → ∀ ε : ℝ, 0 < ε → ∀ (n k : ℕ), (k : ℤ) = (n : ℤ) + u →
      (∑' m : tupleClassC2 R M μ ε n, pmfLinfNorm (pmfLinComb m.1 μ) ^ k) ≤
        C * ((1 + ε) / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ n := by
  classical
  have hres_fin : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  let p : ℕ := ringChar (IsLocalRing.ResidueField R)
  have hp : p.Prime := CharP.prime_ringChar (IsLocalRing.ResidueField R)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  by_cases hM_sub : Subsingleton M
  · refine ⟨1, one_pos, fun μ _ _ _ ε hε n k _ ↦ ?_⟩
    have hempty : IsEmpty (tupleClassC2 R M μ ε n) := ⟨fun ⟨m, hm⟩ ↦ by
      obtain ⟨_, _, ⟨ψ, hψ_ne, _⟩⟩ := hm
      exact hψ_ne (AddChar.eq_one_iff.mpr fun x ↦ by
        have hx : x = (0 : M) := Subsingleton.elim x 0
        rw [hx, ψ.map_zero_eq_one])⟩
    rw [tsum_empty]
    exact mul_nonneg zero_le_one (pow_nonneg (div_nonneg (by linarith) hp_pos.le) n)
  · rw [not_subsingleton_iff_nontrivial] at hM_sub
    have hp_dvd_M : p ∣ Nat.card M := by
      cases nonempty_fintype M; obtain ⟨x, hx⟩ := exists_ne (0 : M)
      obtain ⟨e, he⟩ := exists_residueChar_pow_smul_eq_zero (R := R) (M := M)
      obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp
        (fun h1 ↦ hx (AddMonoid.addOrderOf_eq_one_iff.mp h1))
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp
        (hq_prime.dvd_of_dvd_pow (hq_dvd.trans (addOrderOf_dvd_of_nsmul_eq_zero (he x))))
      exact hqp ▸ hq_dvd.trans (addOrderOf_dvd_natCard x)
    have hp_le_M : (p : ℝ) ≤ (Nat.card M : ℝ) := by
      exact_mod_cast Nat.le_of_dvd Nat.card_pos hp_dvd_M
    let N_sub := {π : AddSubgroup M // ¬ ∀ (r : R) (x : M), x ∈ π → r • x ∈ π}
    let C : ℝ := max 1 ((Nat.card N_sub : ℝ) * (Nat.card M : ℝ) ^ u.natAbs *
      (1 + (Nat.card M : ℝ) ^ 2) ^ u.natAbs)
    refine ⟨C, lt_of_lt_of_le one_pos (le_max_left _ _), fun μ h0 h1 hgen ε hε n k hkn ↦ ?_⟩
    cases nonempty_fintype M
    have _ : Fintype (AddSubgroup M) := Fintype.ofFinite _
    have _ : Fintype N_sub := Fintype.ofFinite _
    have _ : Fintype (Fin n → M) := inferInstance
    have _ : Fintype (tupleClassC2 R M μ ε n) := Subtype.fintype _
    rw [tsum_fintype]
    by_cases hε_big : (Nat.card M : ℝ) ^ 2 < ε
    · have hM_le : (Nat.card M : ℝ) ≤ (1 + ε) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]
        have h1M := mul_le_mul_of_nonneg_left hp_le_M (Nat.cast_nonneg (Nat.card M))
        nlinarith [sq (Nat.card M : ℝ)]
      calc ∑ m : tupleClassC2 R M μ ε n, pmfLinfNorm (pmfLinComb m.1 μ) ^ k
          ≤ ∑ _ : tupleClassC2 R M μ ε n, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦
            pow_le_one₀ (pmfLinfNorm_nonneg _) (pmfLinfNorm_le_one _)
        _ = (Fintype.card (tupleClassC2 R M μ ε n) : ℝ) := by simp
        _ ≤ (Fintype.card (Fin n → M) : ℝ) := by
            exact_mod_cast Fintype.card_subtype_le
              (fun m : Fin n → M ↦ m ∈ tupleClassC2 R M μ ε n)
        _ = (Nat.card M : ℝ) ^ n := by
            rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin n),
              Fintype.card_fin, Nat.cast_pow]
        _ ≤ ((1 + ε) / (p : ℝ)) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le n
        _ ≤ C * ((1 + ε) / (p : ℝ)) ^ n :=
            le_mul_of_one_le_left (pow_nonneg (div_nonneg (by linarith) hp_pos.le) n)
              (le_max_left _ _)
    · push Not at hε_big
      have hterm_bound : ∀ m : tupleClassC2 R M μ ε n, ∃ π : N_sub,
          (∀ i : Fin n, m.1 i ∈ {x : M | ∀ s ∈ μ.support, s • x ∈ π.1}) ∧
            pmfLinfNorm (pmfLinComb m.1 μ) ^ k ≤ ((1 + ε) / (Nat.card π.1 : ℝ)) ^ k := by
        intro m
        obtain ⟨hπ_ne_top, hlinf⟩ := exists_proper_addSubgroup_closure_tupleClassC2 m.2 hε.le
        let π := AddSubgroup.closure (pmfLinComb m.1 μ).support
        have hm_stab : ∀ i : Fin n, m.1 i ∈ {x : M | ∀ s ∈ μ.support, s • x ∈ π} := fun i s hs ↦
          AddSubgroup.subset_closure (mem_support_pmfLinComb_of_mem_support m.1 h0 i hs)
        have hnot_mod : ¬ ∀ (r : R) (x : M), x ∈ π → r • x ∈ π := fun hmod ↦ hπ_ne_top (by
          rw [eq_top_iff]; intro x _
          refine Submodule.span_induction (R := R) (p := fun y _ ↦ y ∈ π) ?_ π.zero_mem
            (fun _ _ _ _ ha hb ↦ π.add_mem ha hb) (fun r _ _ ha ↦ hmod r _ ha)
            (m.2.1 ▸ Submodule.mem_top)
          rintro _ ⟨i, rfl⟩; simpa using hm_stab i 1 h1)
        exact ⟨⟨π, hnot_mod⟩, hm_stab, pow_le_pow_left₀ (pmfLinfNorm_nonneg _) hlinf k⟩
      have hsum_le_sub :
          ∑ m : tupleClassC2 R M μ ε n, pmfLinfNorm (pmfLinComb m.1 μ) ^ k ≤
            ∑ π : N_sub, (Nat.card {x : M // ∀ s ∈ μ.support, s • x ∈ π.1} : ℝ) ^ n *
              ((1 + ε) / (Nat.card π.1 : ℝ)) ^ k := by
        calc ∑ m : tupleClassC2 R M μ ε n, pmfLinfNorm (pmfLinComb m.1 μ) ^ k
            ≤ ∑ m : tupleClassC2 R M μ ε n, ∑ π : N_sub,
                if ∀ i : Fin n, m.1 i ∈ {x : M | ∀ s ∈ μ.support, s • x ∈ π.1}
                then ((1 + ε) / (Nat.card π.1 : ℝ)) ^ k else 0 := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              obtain ⟨π₀, hπ₀_mem, hπ₀_le⟩ := hterm_bound m; refine hπ₀_le.trans ?_
              have hsingle : (if ∀ i : Fin n, m.1 i ∈ {x : M | ∀ s ∈ μ.support, s • x ∈ π₀.1}
                  then ((1 + ε) / (Nat.card π₀.1 : ℝ)) ^ k else 0) =
                  ((1 + ε) / (Nat.card π₀.1 : ℝ)) ^ k :=
                ite_eq_left_iff.mpr fun h ↦ (h hπ₀_mem).elim
              rw [← hsingle]
              exact Finset.single_le_sum (f := fun π : N_sub ↦
                  if ∀ i : Fin n, m.1 i ∈ {x : M | ∀ s ∈ μ.support, s • x ∈ π.1}
                  then ((1 + ε) / (Nat.card π.1 : ℝ)) ^ k else 0)
                (fun π _ ↦ by split_ifs <;> positivity) (Finset.mem_univ π₀)
          _ = ∑ π : N_sub, ∑ m : tupleClassC2 R M μ ε n,
                if ∀ i : Fin n, m.1 i ∈ {x : M | ∀ s ∈ μ.support, s • x ∈ π.1}
                then ((1 + ε) / (Nat.card π.1 : ℝ)) ^ k else 0 := Finset.sum_comm
          _ ≤ ∑ π : N_sub, ∑ m : Fin n → M,
                if ∀ i : Fin n, m i ∈ {x : M | ∀ s ∈ μ.support, s • x ∈ π.1}
                then ((1 + ε) / (Nat.card π.1 : ℝ)) ^ k else 0 := by
              refine Finset.sum_le_sum fun π _ ↦ ?_
              rw [← Finset.sum_subtype (Finset.univ.filter fun m : Fin n → M ↦
                  m ∈ tupleClassC2 R M μ ε n) (by simp)
                (fun m : Fin n → M ↦
                  if ∀ i : Fin n, m i ∈ {x : M | ∀ s ∈ μ.support, s • x ∈ π.1}
                  then ((1 + ε) / (Nat.card π.1 : ℝ)) ^ k else 0)]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ by split_ifs <;> positivity
          _ = ∑ π : N_sub, (Nat.card {x : M // ∀ s ∈ μ.support, s • x ∈ π.1} : ℝ) ^ n *
                ((1 + ε) / (Nat.card π.1 : ℝ)) ^ k := by
              refine Finset.sum_congr rfl fun π _ ↦ ?_
              rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
              congr 1
              have heq_card :
                  (Finset.univ.filter fun m : Fin n → M ↦
                      ∀ i : Fin n, m i ∈ {x : M | ∀ s ∈ μ.support, s • x ∈ π.1}).card =
                    Nat.card (Fin n → {x : M // ∀ s ∈ μ.support, s • x ∈ π.1}) := by
                rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
                exact Fintype.card_congr
                  { toFun := fun m i ↦ ⟨m.1 i, (Finset.mem_filter.mp m.2).2 i⟩
                    invFun := fun f ↦ ⟨fun i ↦ (f i).1,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ (f i).2⟩⟩
                    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
              rw [heq_card, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin n),
                Fintype.card_fin, Nat.cast_pow]
      have hpi_bound : ∀ π : N_sub, (Nat.card {x : M // ∀ s ∈ μ.support, s • x ∈ π.1} : ℝ) ^ n *
            ((1 + ε) / (Nat.card π.1 : ℝ)) ^ k ≤
            (Nat.card M : ℝ) ^ u.natAbs * (1 + (Nat.card M : ℝ) ^ 2) ^ u.natAbs *
              ((1 + ε) / (p : ℝ)) ^ n := fun π ↦ by
        have hstab : (Nat.card {x : M // ∀ s ∈ μ.support, s • x ∈ π.1} : ℝ) ≤
            (Nat.card π.1 : ℝ) / (p : ℝ) := by
          rw [le_div_iff₀ hp_pos]; exact_mod_cast card_stabilizer_mul_char_le h1 hgen π.2
        have hpi_pos : (0 : ℝ) < (Nat.card π.1 : ℝ) := Nat.cast_pos.mpr Nat.card_pos
        have hpi_ge1 : (1 : ℝ) ≤ (Nat.card π.1 : ℝ) := by exact_mod_cast Nat.card_pos
        have hpi_leM : (Nat.card π.1 : ℝ) ≤ (Nat.card M : ℝ) := by
          exact_mod_cast AddSubgroup.card_le_card_addGroup (H := π.1)
        have h1e_pos : (0 : ℝ) < 1 + ε := by linarith
        have h1e_ge1 : (1 : ℝ) ≤ 1 + ε := by linarith
        have hpi_pow : (Nat.card π.1 : ℝ) ^ n / (Nat.card π.1 : ℝ) ^ k ≤
            (Nat.card M : ℝ) ^ u.natAbs := by
          rw [← zpow_natCast (Nat.card π.1 : ℝ) n, ← zpow_natCast (Nat.card π.1 : ℝ) k,
            ← zpow_sub₀ hpi_pos.ne', hkn, sub_add_cancel_left]
          calc (Nat.card π.1 : ℝ) ^ (-u) ≤ (Nat.card π.1 : ℝ) ^ (u.natAbs : ℤ) :=
                zpow_le_zpow_right₀ hpi_ge1 (Int.le_natAbs.trans_eq (by rw [Int.natAbs_neg]))
            _ = (Nat.card π.1 : ℝ) ^ u.natAbs := zpow_natCast _ _
            _ ≤ (Nat.card M : ℝ) ^ u.natAbs := pow_le_pow_left₀ hpi_pos.le hpi_leM _
        have h1e_pow : (1 + ε) ^ k ≤ (1 + (Nat.card M : ℝ) ^ 2) ^ u.natAbs * (1 + ε) ^ n := by
          rw [← zpow_natCast (1 + ε) k, ← zpow_natCast (1 + ε) n, hkn,
            zpow_add₀ h1e_pos.ne', mul_comm ((1 + ε) ^ (n : ℤ))]
          refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg h1e_pos.le _)
          calc (1 + ε) ^ u ≤ (1 + ε) ^ (u.natAbs : ℤ) := zpow_le_zpow_right₀ h1e_ge1 Int.le_natAbs
            _ = (1 + ε) ^ u.natAbs := zpow_natCast _ _
            _ ≤ (1 + (Nat.card M : ℝ) ^ 2) ^ u.natAbs := pow_le_pow_left₀ h1e_pos.le (by linarith) _
        calc (Nat.card {x : M // ∀ s ∈ μ.support, s • x ∈ π.1} : ℝ) ^ n *
              ((1 + ε) / (Nat.card π.1 : ℝ)) ^ k
            ≤ ((Nat.card π.1 : ℝ) / (p : ℝ)) ^ n * ((1 + ε) / (Nat.card π.1 : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hstab n)
                (pow_nonneg (div_nonneg h1e_pos.le hpi_pos.le) k)
          _ = ((Nat.card π.1 : ℝ) ^ n / (Nat.card π.1 : ℝ) ^ k) * ((1 + ε) ^ k / (p : ℝ) ^ n) := by
              rw [div_pow, div_pow]; ring
          _ ≤ (Nat.card M : ℝ) ^ u.natAbs *
                (((1 + (Nat.card M : ℝ) ^ 2) ^ u.natAbs * (1 + ε) ^ n) / (p : ℝ) ^ n) :=
              mul_le_mul hpi_pow (div_le_div_of_nonneg_right h1e_pow (pow_nonneg hp_pos.le n))
                (div_nonneg (pow_nonneg h1e_pos.le k) (pow_nonneg hp_pos.le n))
                (pow_nonneg (Nat.cast_nonneg _) _)
          _ = (Nat.card M : ℝ) ^ u.natAbs * (1 + (Nat.card M : ℝ) ^ 2) ^ u.natAbs *
                ((1 + ε) / (p : ℝ)) ^ n := by rw [div_pow]; ring
      calc ∑ m : tupleClassC2 R M μ ε n, pmfLinfNorm (pmfLinComb m.1 μ) ^ k
          ≤ ∑ π : N_sub, (Nat.card {x : M // ∀ s ∈ μ.support, s • x ∈ π.1} : ℝ) ^ n *
              ((1 + ε) / (Nat.card π.1 : ℝ)) ^ k := hsum_le_sub
        _ ≤ ∑ _ : N_sub, (Nat.card M : ℝ) ^ u.natAbs * (1 + (Nat.card M : ℝ) ^ 2) ^ u.natAbs *
              ((1 + ε) / (p : ℝ)) ^ n := Finset.sum_le_sum fun π _ ↦ hpi_bound π
        _ = (Nat.card N_sub : ℝ) * (Nat.card M : ℝ) ^ u.natAbs *
              (1 + (Nat.card M : ℝ) ^ 2) ^ u.natAbs * ((1 + ε) / (p : ℝ)) ^ n := by
            rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]; ring
        _ ≤ C * ((1 + ε) / (p : ℝ)) ^ n := mul_le_mul_of_nonneg_right (le_max_right _ _)
            (pow_nonneg (div_nonneg (by linarith) hp_pos.le) n)
end TupleClassesAndBounds

end Papers.arxiv_2601_10821
