module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua-Lin Huang, Yiming Liu, Yilun Tang, "On
   the Real Waring Rank of a Biharmonic Form", arXiv:2610.17565,
   https://arxiv.org/abs/2610.17565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.BinaryBorderRank
public import TauCeti.RingTheory.MvPolynomial.Harmonic
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases

/-!
# Biharmonic Binary Forms, Complex Coordinates, and Possible Ranks

Formalizes Section 2 of *On the Real Waring Rank of a Biharmonic Form* (`arXiv:2610.17565`,
`documents/section-02.tex`) under standard Lean axioms:
biharmonic and harmonic apolarity bridges, exact real ranks of harmonic binary forms, complex
`(z, z̄)` coordinates and the four-term biharmonic normal form, and the restriction of real Waring
rank and border rank to `{d - 2, d - 1, d}` in degrees `d ≥ 4` (the low-degree cases `d = 1, 2, 3`
are formalized in `Papers/arxiv-2610.17565/LowDegreeRanks.lean`).

## Main declarations

- `Papers.«arxiv-2610.17565».IsBiharmonic`, `Papers.«arxiv-2610.17565».prime_normSq_fin_two`,
  `Papers.«arxiv-2610.17565».normSq_fin_two_not_dvd_of_isRealRooted`,
  `Papers.«arxiv-2610.17565».one_le_borderRank_of_ne_zero`,
  `Papers.«arxiv-2610.17565».harmonic_waringRank_eq_deg`,
  `Papers.«arxiv-2610.17565».harmonic_borderRank_eq_deg`,
  `Papers.«arxiv-2610.17565».not_isBiharmonic_linearForm_pow`.
- `Papers.«arxiv-2610.17565».zVar`, `Papers.«arxiv-2610.17565».zBarVar`,
  `Papers.«arxiv-2610.17565».toComplexCoordMat`, `Papers.«arxiv-2610.17565».fromComplexCoordMat`,
  `Papers.«arxiv-2610.17565».biharmonicComplexForm`,
  `Papers.«arxiv-2610.17565».biharmonicCoeffA`, `Papers.«arxiv-2610.17565».biharmonicCoeffB`,
  `Papers.«arxiv-2610.17565».exists_eq_biharmonicComplexForm`,
  `Papers.«arxiv-2610.17565».eq_biharmonicComplexForm`,
  `Papers.«arxiv-2610.17565».biharmonicComplexForm_eq_iff`,
  `Papers.«arxiv-2610.17565».biharmonicComplexForm_laplacian_eq_zero_iff`.
- `Papers.«arxiv-2610.17565».biharmonic_no_realRooted_lt`,
  `Papers.«arxiv-2610.17565».biharmonic_borderRank_mem`,
  `Papers.«arxiv-2610.17565».biharmonic_waringRank_mem`.

## Source correspondence

`documents/section-02.tex`:
- Section 2.1 (`\label{theorem:struct-apid}`, `\label{lemma:gen-aplem}`,
  `\label{corollary:homcpn-apid}`): bridged via `BinaryApolarity` and `BinaryBorderRank`.
- Section 2.2 (`\label{observation:biharmform}`): `zVar`, `zBarVar`, `toComplexCoordMat`,
  `fromComplexCoordMat`, `biharmonicComplexForm`, `biharmonicCoeffA`, `biharmonicCoeffB`,
  `exists_eq_biharmonicComplexForm`, `eq_biharmonicComplexForm`, `biharmonicComplexForm_eq_iff`,
  `biharmonicComplexForm_laplacian_eq_zero_iff`.
- Section 2.2 (`\label{proposition:possible-rk-brk}`): `biharmonic_no_realRooted_lt`,
  `biharmonic_borderRank_mem`, `biharmonic_waringRank_mem`.
  Explicit nonzeroness (`f ≠ 0`, `section-02.tex:134`) and non-overlap degree bounds (`3 ≤ d`)
  reflect the standing conventions of Section 2.2.
-/

public section

namespace Papers.arxiv_2610_17565

open MvPolynomial
open scoped Function Matrix

/-! ### 1. Biharmonic & Harmonic Bridges -/

section BiharmonicBridges

/-- A binary polynomial `f : MvPolynomial (Fin 2) R` is **biharmonic** if
`laplacian (laplacian f) = 0`. -/
def IsBiharmonic {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) : Prop :=
  laplacian (laplacian f) = 0

/-- Definitional expansion of `IsBiharmonic`. -/
theorem isBiharmonic_def {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    IsBiharmonic f = (laplacian (laplacian f) = 0) := by rw [IsBiharmonic]

/-- Characterization of `IsBiharmonic` via vanishing of the iterated Laplacian. -/
@[simp, grind =]
theorem isBiharmonic_iff {R : Type*} [CommRing R] {f : MvPolynomial (Fin 2) R} :
    IsBiharmonic f ↔ laplacian (laplacian f) = 0 := by rw [isBiharmonic_def]

/-- The zero binary polynomial is biharmonic. -/
theorem isBiharmonic_zero {R : Type*} [CommRing R] :
    IsBiharmonic (0 : MvPolynomial (Fin 2) R) := by simp

/-- Scalar multiples of biharmonic binary polynomials are biharmonic. -/
theorem IsBiharmonic.smul {R : Type*} [CommRing R] {f : MvPolynomial (Fin 2) R} (c : R)
    (hf : IsBiharmonic f) : IsBiharmonic (c • f) := by
  rw [isBiharmonic_iff] at hf ⊢; rw [map_smul, map_smul, hf, smul_zero]

/-- Sums of biharmonic binary polynomials are biharmonic. -/
theorem IsBiharmonic.add {R : Type*} [CommRing R] {f g : MvPolynomial (Fin 2) R}
    (hf : IsBiharmonic f) (hg : IsBiharmonic g) : IsBiharmonic (f + g) := by
  rw [isBiharmonic_iff] at hf hg ⊢; rw [map_add, map_add, hf, hg, add_zero]

/-- Negations of biharmonic binary polynomials are biharmonic. -/
theorem IsBiharmonic.neg {R : Type*} [CommRing R] {f : MvPolynomial (Fin 2) R}
    (hf : IsBiharmonic f) : IsBiharmonic (-f) := by
  rw [isBiharmonic_iff] at hf ⊢; rw [map_neg, map_neg, hf, neg_zero]

/-- Differences of biharmonic binary polynomials are biharmonic. -/
theorem IsBiharmonic.sub {R : Type*} [CommRing R] {f g : MvPolynomial (Fin 2) R}
    (hf : IsBiharmonic f) (hg : IsBiharmonic g) : IsBiharmonic (f - g) := by
  rw [isBiharmonic_iff] at hf hg ⊢; rw [map_sub, map_sub, hf, hg, sub_zero]

/-- Every harmonic binary polynomial is biharmonic. -/
theorem IsBiharmonic.of_laplacian_eq_zero {R : Type*} [CommRing R] {f : MvPolynomial (Fin 2) R}
    (h : laplacian f = 0) : IsBiharmonic f := by rw [isBiharmonic_iff, h, map_zero]

/-- Every homogeneous binary form of degree at most `3` is automatically biharmonic. -/
theorem isBiharmonic_of_isHomogeneous_le_three {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin 2) R} {d : ℕ} (hf : f.IsHomogeneous d) (hd : d ≤ 3) :
    IsBiharmonic f := by
  rw [isBiharmonic_iff]; exact hf.laplacian.laplacian_eq_zero_of_le_one (by omega)

/-- Expansion of `normSq (Fin 2) R` as `X 0 ^ 2 + X 1 ^ 2`. -/
theorem normSq_fin_two_eq {R : Type*} [CommSemiring R] :
    normSq (Fin 2) R = X 0 ^ 2 + X 1 ^ 2 := by rw [normSq_def, Fin.sum_univ_two]

/-- Applying `diffOp (normSq (Fin 2) R)` equals applying `laplacian`. -/
theorem diffOp_normSq_eq_laplacian {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    diffOp (normSq (Fin 2) R) f = laplacian f := by
  rw [normSq_fin_two_eq, laplacian_apply, Fin.sum_univ_two, map_add, LinearMap.add_apply,
    sq, sq, diffOp_mul, diffOp_mul, mul_apply_eq_comp, mul_apply_eq_comp, diffOp_X, diffOp_X]
  rfl

/-- Applying `diffOp (normSq (Fin 2) R ^ 2)` equals applying `laplacian` twice. -/
theorem diffOp_normSq_sq_eq_laplacian_laplacian {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 2) R) :
    diffOp (normSq (Fin 2) R ^ 2) f = laplacian (laplacian f) := by
  rw [sq, diffOp_mul, mul_apply_eq_comp, diffOp_normSq_eq_laplacian, diffOp_normSq_eq_laplacian]

/-- `f` is harmonic iff `normSq (Fin 2) R ∈ apolarAnnihilator f`. -/
theorem laplacian_eq_zero_iff_normSq_mem_apolarAnnihilator {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin 2) R} :
    laplacian f = 0 ↔ normSq (Fin 2) R ∈ apolarAnnihilator f := by
  rw [mem_apolarAnnihilator_iff, diffOp_normSq_eq_laplacian]

/-- `f` is biharmonic iff `normSq (Fin 2) R ^ 2 ∈ apolarAnnihilator f`. -/
theorem isBiharmonic_iff_normSq_sq_mem_apolarAnnihilator {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin 2) R} :
    IsBiharmonic f ↔ normSq (Fin 2) R ^ 2 ∈ apolarAnnihilator f := by
  rw [isBiharmonic_iff, mem_apolarAnnihilator_iff, diffOp_normSq_sq_eq_laplacian_laplacian]

private lemma eq_zero_of_isHomogeneous_one_of_aeval_I_one {p : MvPolynomial (Fin 2) ℝ}
    (hp : p.IsHomogeneous 1) (hev : MvPolynomial.aeval ![Complex.I, (1 : ℂ)] p = 0) :
    p = 0 := by
  rw [eq_sum_binaryMonomialEquiv hp, Fin.sum_univ_two] at hev ⊢
  simp only [Fin.val_zero, Nat.sub_zero, pow_one, Fin.val_one, Nat.sub_self, pow_zero, mul_one,
    map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hev
  have him : (binaryMonomialEquiv ℝ 1 ⟨p, hp⟩ 0 : ℝ) = 0 := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hev
  have hre : (binaryMonomialEquiv ℝ 1 ⟨p, hp⟩ 1 : ℝ) = 0 := by
    simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re hev
  simp [him, hre]

private lemma aeval_I_one_normSq :
    MvPolynomial.aeval ![Complex.I, (1 : ℂ)] (normSq (Fin 2) ℝ) = 0 := by
  rw [normSq_fin_two_eq]; simp [Complex.I_sq]

/-- `X 0 ^ 2 + X 1 ^ 2` is prime in `MvPolynomial (Fin 2) ℝ`. -/
theorem prime_normSq_fin_two : Prime (normSq (Fin 2) ℝ) := by
  refine UniqueFactorizationMonoid.irreducible_iff_prime.mp ⟨?_, ?_⟩
  · intro ⟨u, hu⟩
    have hmul : normSq (Fin 2) ℝ * (↑u⁻¹ : MvPolynomial (Fin 2) ℝ) = 1 := by
      rw [← hu]; exact Units.mul_inv u
    have hdeg := congrArg MvPolynomial.totalDegree hmul
    rw [totalDegree_mul_of_isDomain (normSq_ne_zero (Fin 2) ℝ) (Units.ne_zero u⁻¹),
      totalDegree_one, (isHomogeneous_normSq (Fin 2) ℝ).totalDegree
        (normSq_ne_zero (Fin 2) ℝ)] at hdeg
    omega
  · intro p q hpq
    have hp0 : p ≠ 0 := fun h0 ↦ normSq_ne_zero (Fin 2) ℝ (by rw [hpq, h0, zero_mul])
    have hq0 : q ≠ 0 := fun h0 ↦ normSq_ne_zero (Fin 2) ℝ (by rw [hpq, h0, mul_zero])
    have hhom : (p * q).IsHomogeneous 2 := hpq ▸ isHomogeneous_normSq (Fin 2) ℝ
    have hdeg : p.totalDegree + q.totalDegree = 2 := by
      rw [← totalDegree_mul_of_isDomain hp0 hq0, ← hpq,
        (isHomogeneous_normSq (Fin 2) ℝ).totalDegree (normSq_ne_zero (Fin 2) ℝ)]
    rcases eq_or_ne p.totalDegree 0 with hp_deg | hp_deg
    · left
      have hpC := totalDegree_eq_zero_iff_eq_C.mp hp_deg
      exact hpC ▸ IsUnit.map C (Ne.isUnit fun hc0 ↦ hp0 (by rw [hpC, hc0, map_zero]))
    · rcases eq_or_ne q.totalDegree 0 with hq_deg | hq_deg
      · right
        have hqC := totalDegree_eq_zero_iff_eq_C.mp hq_deg
        exact hqC ▸ IsUnit.map C (Ne.isUnit fun hc0 ↦ hq0 (by rw [hqC, hc0, map_zero]))
      · have hp1 : p.IsHomogeneous 1 :=
          (by omega : p.totalDegree = 1) ▸ hhom.of_mul_left hq0
        have hq1 : q.IsHomogeneous 1 :=
          (by omega : q.totalDegree = 1) ▸ hhom.of_mul_right hp0
        have hev : MvPolynomial.aeval ![Complex.I, (1 : ℂ)] p *
            MvPolynomial.aeval ![Complex.I, (1 : ℂ)] q = 0 := by
          rw [← map_mul, ← hpq, aeval_I_one_normSq]
        rcases mul_eq_zero.mp hev with hpz | hqz
        · exact False.elim (hp0 (eq_zero_of_isHomogeneous_one_of_aeval_I_one hp1 hpz))
        · exact False.elim (hq0 (eq_zero_of_isHomogeneous_one_of_aeval_I_one hq1 hqz))

/-- No real-rooted binary form is divisible by `X 0 ^ 2 + X 1 ^ 2`. -/
theorem normSq_fin_two_not_dvd_of_isRealRooted {φ : MvPolynomial (Fin 2) ℝ} {k : ℕ}
    (hφ : IsRealRooted φ k) : ¬ normSq (Fin 2) ℝ ∣ φ := by
  rintro ⟨q, rfl⟩
  obtain ⟨_, _, c, v, hc, hv0, hφ_eq⟩ := hφ
  have hev : MvPolynomial.aeval ![Complex.I, (1 : ℂ)]
      (C c * ∏ i : Fin k, linearForm (v i)) = 0 := by
    rw [← hφ_eq, map_mul, aeval_I_one_normSq, zero_mul]
  rw [map_mul, aeval_C, Complex.coe_algebraMap, map_prod, mul_eq_zero, Complex.ofReal_eq_zero]
    at hev
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp (hev.resolve_left hc)
  exact hv0 i (linearForm_eq_zero_iff.mp
    (eq_zero_of_isHomogeneous_one_of_aeval_I_one (isHomogeneous_linearForm (v i)) hi))

private lemma not_isRealRooted_zero_of_mem_apolar {f φ : MvPolynomial (Fin 2) ℝ} (hf0 : f ≠ 0)
    (hφ_mem : φ ∈ apolarAnnihilator f) (hφ_real : IsRealRooted φ 0) : False := by
  have hC := totalDegree_eq_zero_iff_eq_C.mp
    ((totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr hφ_real.isHomogeneous)
  have hc0 : φ.coeff 0 ≠ 0 := fun hc ↦ hφ_real.ne_zero (by rw [hC, hc, map_zero])
  rw [mem_apolarAnnihilator_iff, hC, diffOp_C, LinearMap.smul_apply, one_apply_eq_self,
    smul_eq_zero] at hφ_mem
  exact hf0 (hφ_mem.resolve_left hc0)

/-- Every nonzero homogeneous real binary form of degree `d` has real border rank at least `1`. -/
theorem one_le_borderRank_of_ne_zero {f : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) : 1 ≤ borderRank f d := by
  by_contra hlt
  obtain ⟨φ, hφ_mem, hφ_real⟩ := (borderRank_le_iff_exists_isRealRooted hf).mp (by omega)
  exact not_isRealRooted_zero_of_mem_apolar hf0 hφ_mem hφ_real

private lemma totalDegree_le_of_dvd {R : Type*} [CommRing R] [IsDomain R] {σ : Type*}
    {p q : MvPolynomial σ R} (hq : q ≠ 0) (hpq : p ∣ q) : p.totalDegree ≤ q.totalDegree := by
  obtain ⟨r, rfl⟩ := hpq
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]
  exact Nat.le_add_right _ _

private lemma generator_ne_zero_and_not_isUnit {f ψ₁ ψ₂ : MvPolynomial (Fin 2) ℝ}
    (hf0 : f ≠ 0) (hrel : IsRelPrime ψ₁ ψ₂)
    (hspan : apolarAnnihilator f = Ideal.span {ψ₁, ψ₂}) : ψ₁ ≠ 0 ∧ ¬ IsUnit ψ₁ := by
  have hnot_mem : (1 : MvPolynomial (Fin 2) ℝ) ∉ apolarAnnihilator f := by
    rw [mem_apolarAnnihilator_iff, map_one]; simpa using hf0
  refine ⟨fun h0 ↦ hnot_mem ?_, fun hu ↦ hnot_mem ?_⟩
  · rw [hspan, Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _
      (Set.mem_singleton _))) (isRelPrime_zero_left.mp (h0 ▸ hrel))]; exact Submodule.mem_top
  · rw [hspan, Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) hu]
    exact Submodule.mem_top

private lemma prime_dvd_of_dvd_sq {R : Type*} [CommRing R] [IsDomain R] {p ψ : R}
    (hp : Prime p) (hψ : ¬ IsUnit ψ) (hdvd : ψ ∣ p ^ 2) : p ∣ ψ := by
  obtain ⟨u, hu⟩ := hdvd
  have hp_mul : p ∣ ψ * u := ⟨p, by rw [← hu, sq]⟩
  rcases hp.dvd_mul.mp hp_mul with hpψ | ⟨v, hv⟩
  · exact hpψ
  · have hmul : ψ * v = p := mul_left_cancel₀ hp.ne_zero
      (by calc p * (ψ * v) = ψ * (p * v) := by ring
        _ = p * p := by rw [← hv, ← hu, sq])
    rcases hp.irreducible.isUnit_or_isUnit hmul.symm with hunit | hunit
    · exact False.elim (hψ hunit)
    · obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hunit
      exact ⟨w, by rw [← hmul, mul_assoc, hw, mul_one]⟩

private lemma prime_associated_of_dvd {R : Type*} [CommRing R] [IsDomain R] {p ψ : R}
    (hp : Prime p) (hψ : ¬ IsUnit ψ) (hdvd : ψ ∣ p) : p ∣ ψ := by
  obtain ⟨u, hu⟩ := hdvd
  rcases hp.irreducible.isUnit_or_isUnit hu with hunit | hunit
  · exact False.elim (hψ hunit)
  · obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hunit
    exact ⟨w, by rw [hu, mul_assoc, hw, mul_one]⟩

private lemma harmonic_no_realRooted_lt {f : MvPolynomial (Fin 2) ℝ} {d k : ℕ}
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hΔ : laplacian f = 0) (hk : k < d) :
    ∀ φ ∈ apolarAnnihilator f, ¬ IsRealRooted φ k := by
  intro φ hφ_mem hφ_real
  have hk0 : k ≠ 0 := fun h0 ↦ not_isRealRooted_zero_of_mem_apolar hf0 hφ_mem (h0 ▸ hφ_real)
  have hd2 : 2 ≤ d := by omega
  obtain ⟨d₁, d₂, ψ₁, ψ₂, hψ₁, hψ₂, hrel, hd₁₂, hsum, hspan, _⟩ :=
    apolarAnnihilator_eq_span_two_le hf
  obtain ⟨hψ₁0, hψ₁_nunit⟩ := generator_ne_zero_and_not_isUnit hf0 hrel hspan
  have h2_lt_d₂ : 2 < d₂ := by
    by_contra hle2
    have hdvd_φ := dvd_of_mem_apolarAnnihilator_of_lt hspan hψ₁ hψ₂ hφ_mem
      hφ_real.isHomogeneous (by omega)
    have hle := totalDegree_le_of_dvd hφ_real.ne_zero hdvd_φ
    rw [hψ₁.totalDegree hψ₁0, hφ_real.isHomogeneous.totalDegree hφ_real.ne_zero] at hle
    omega
  have hdvd_norm := dvd_of_mem_apolarAnnihilator_of_lt hspan hψ₁ hψ₂
    (laplacian_eq_zero_iff_normSq_mem_apolarAnnihilator.mp hΔ)
    (isHomogeneous_normSq (Fin 2) ℝ) h2_lt_d₂
  have hnorm_dvd_ψ₁ := prime_associated_of_dvd prime_normSq_fin_two hψ₁_nunit hdvd_norm
  have hd₁_le_2 : d₁ ≤ 2 := by
    have hle := totalDegree_le_of_dvd (normSq_ne_zero (Fin 2) ℝ) hdvd_norm
    rwa [hψ₁.totalDegree hψ₁0,
      (isHomogeneous_normSq (Fin 2) ℝ).totalDegree (normSq_ne_zero (Fin 2) ℝ)] at hle
  have hdvd_φ := dvd_of_mem_apolarAnnihilator_of_lt hspan hψ₁ hψ₂ hφ_mem
    hφ_real.isHomogeneous (by omega)
  exact normSq_fin_two_not_dvd_of_isRealRooted hφ_real (hnorm_dvd_ψ₁.trans hdvd_φ)

/-- Every nonzero harmonic binary form of degree `d ≥ 1` has real border rank equal to `d`. -/
theorem harmonic_borderRank_eq_deg {f : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hΔ : laplacian f = 0) :
    borderRank f d = d := by
  refine le_antisymm (borderRank_le_deg_of_isHomogeneous hd hf) ?_
  by_contra hlt
  obtain ⟨φ, hφ_mem, hφ_real⟩ :=
    (borderRank_le_iff_exists_isRealRooted hf).mp (by omega : borderRank f d ≤ d - 1)
  exact harmonic_no_realRooted_lt hf hf0 hΔ (by omega) φ hφ_mem hφ_real

/-- Every nonzero harmonic binary form of degree `d ≥ 1` has real Waring rank equal to `d`. -/
theorem harmonic_waringRank_eq_deg {f : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hΔ : laplacian f = 0) :
    waringRank f d = d :=
  le_antisymm (waringRank_le_deg_of_isHomogeneous hd hf) <|
    calc d = borderRank f d := (harmonic_borderRank_eq_deg hd hf hf0 hΔ).symm
      _ ≤ waringRank f d := borderRank_le_waringRank hf

/-- For `d ≥ 4`, no nonzero scalar multiple of the `d`-th power of a nonzero real linear form
is biharmonic. -/
theorem not_isBiharmonic_linearForm_pow {d : ℕ} (hd : 4 ≤ d) {c : ℝ} (hc : c ≠ 0)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) : ¬ IsBiharmonic (C c * linearForm v ^ d) := by
  intro hb
  rw [isBiharmonic_iff_normSq_sq_mem_apolarAnnihilator, ← smul_eq_C_mul,
    apolarAnnihilator_smul hc, mem_apolarAnnihilator_iff,
    diffOp_linearForm_pow_eq_zero_iff ((isHomogeneous_normSq (Fin 2) ℝ).pow 2) hd hv,
    map_pow, eval_normSq, Fin.sum_univ_two, pow_eq_zero_iff (by norm_num)] at hb
  have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  exact hv (funext fun i ↦ by fin_cases i <;> simp [hv0, hv1])

end BiharmonicBridges

/-! ### 2. Complex Coordinates & Biharmonic Normal Form -/

section ComplexCoordinates

/-- Complex coordinate `z = X 0 + i X 1` in `MvPolynomial (Fin 2) ℂ`. -/
noncomputable def zVar : MvPolynomial (Fin 2) ℂ := X 0 + C Complex.I * X 1

/-- Conjugate complex coordinate `zBar = X 0 - i X 1` in `MvPolynomial (Fin 2) ℂ`. -/
noncomputable def zBarVar : MvPolynomial (Fin 2) ℂ := X 0 - C Complex.I * X 1

/-- Definitional expansion of `zVar`. -/
theorem zVar_def : zVar = X 0 + C Complex.I * X 1 := by rw [zVar]

/-- Definitional expansion of `zBarVar`. -/
theorem zBarVar_def : zBarVar = X 0 - C Complex.I * X 1 := by rw [zBarVar]

/-- Evaluation of `zVar` at `x : Fin 2 → ℂ`. -/
@[simp, grind =]
theorem eval_zVar (x : Fin 2 → ℂ) : eval x zVar = x 0 + Complex.I * x 1 := by simp [zVar_def]

/-- Evaluation of `zBarVar` at `x : Fin 2 → ℂ`. -/
@[simp, grind =]
theorem eval_zBarVar (x : Fin 2 → ℂ) : eval x zBarVar = x 0 - Complex.I * x 1 := by
  simp [zBarVar_def]

/-- Partial derivative of `zVar` with respect to `X 0`. -/
@[simp, grind =]
theorem pderiv_zVar_zero : pderiv (0 : Fin 2) zVar = 1 := by
  simp [zVar_def, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]

/-- Partial derivative of `zVar` with respect to `X 1`. -/
@[simp, grind =]
theorem pderiv_zVar_one : pderiv (1 : Fin 2) zVar = C Complex.I := by
  simp [zVar_def, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]

/-- Partial derivative of `zBarVar` with respect to `X 0`. -/
@[simp, grind =]
theorem pderiv_zBarVar_zero : pderiv (0 : Fin 2) zBarVar = 1 := by
  simp [zBarVar_def, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]

/-- Partial derivative of `zBarVar` with respect to `X 1`. -/
@[simp, grind =]
theorem pderiv_zBarVar_one : pderiv (1 : Fin 2) zBarVar = -C Complex.I := by
  simp [zBarVar_def, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]

/-- `zVar` is homogeneous of degree `1`. -/
theorem isHomogeneous_zVar : zVar.IsHomogeneous 1 := by
  rw [zVar_def]; exact (isHomogeneous_X ℂ 0).add (isHomogeneous_C_mul_X Complex.I 1)

/-- `zBarVar` is homogeneous of degree `1`. -/
theorem isHomogeneous_zBarVar : zBarVar.IsHomogeneous 1 := by
  rw [zBarVar_def]; exact (isHomogeneous_X ℂ 0).sub (isHomogeneous_C_mul_X Complex.I 1)

private lemma map_conj_zVar : MvPolynomial.map (starRingEnd ℂ) zVar = zBarVar := by
  rw [zVar_def, zBarVar_def, map_add, map_mul, map_X, map_X, map_C]
  simp [sub_eq_add_neg]

private lemma map_conj_zBarVar : MvPolynomial.map (starRingEnd ℂ) zBarVar = zVar := by
  rw [zVar_def, zBarVar_def, map_sub, map_mul, map_X, map_X, map_C]
  simp [sub_eq_add_neg]

/-- Matrix transforming real binary coordinates `(X 0, X 1)` into complex coordinates `(z, z̄)`
via `X 0 ↦ (X 0 + X 1) / 2` and `X 1 ↦ (-i X 0 + i X 1) / 2`. -/
noncomputable def toComplexCoordMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 / 2 : ℂ), 1 / 2], ![-Complex.I / 2, Complex.I / 2]]

/-- Matrix expressing complex coordinates `(z, z̄) = (X 0 + i X 1, X 0 - i X 1)` in `(X 0, X 1)`. -/
noncomputable def fromComplexCoordMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 : ℂ), Complex.I], ![1, -Complex.I]]

/-- Definitional expansion of `toComplexCoordMat`. -/
theorem toComplexCoordMat_def :
    toComplexCoordMat =
      Matrix.of ![![(1 / 2 : ℂ), 1 / 2], ![-Complex.I / 2, Complex.I / 2]] := by
  rw [toComplexCoordMat]

/-- Definitional expansion of `fromComplexCoordMat`. -/
theorem fromComplexCoordMat_def :
    fromComplexCoordMat = Matrix.of ![![(1 : ℂ), Complex.I], ![1, -Complex.I]] := by
  rw [fromComplexCoordMat]

/-- `toComplexCoordMat` is a left inverse to `fromComplexCoordMat`. -/
@[simp]
theorem toComplexCoordMat_mul_fromComplexCoordMat :
    toComplexCoordMat * fromComplexCoordMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, toComplexCoordMat, fromComplexCoordMat,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.one_apply_ne] <;>
    ring_nf
  rw [Complex.I_sq]; norm_num

/-- `fromComplexCoordMat` is a left inverse to `toComplexCoordMat`. -/
@[simp]
theorem fromComplexCoordMat_mul_toComplexCoordMat :
    fromComplexCoordMat * toComplexCoordMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, toComplexCoordMat, fromComplexCoordMat,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.one_apply_ne] <;>
    (ring_nf; rw [Complex.I_sq]; norm_num)

private lemma linearSubst_C_self {R : Type*} [CommSemiring R]
    (M : Matrix (Fin 2) (Fin 2) R) (c : R) : linearSubst M (C c) = C c := by
  rw [algHom_C]; rfl

/-- Action of `linearSubst fromComplexCoordMat` on `X 0`, producing `zVar`. -/
theorem linearSubst_fromComplexCoordMat_X_zero :
    linearSubst fromComplexCoordMat (X 0) = zVar := by
  rw [linearSubst_X, Fin.sum_univ_two, zVar_def]; simp [fromComplexCoordMat]

/-- Action of `linearSubst fromComplexCoordMat` on `X 1`, producing `zBarVar`. -/
theorem linearSubst_fromComplexCoordMat_X_one :
    linearSubst fromComplexCoordMat (X 1) = zBarVar := by
  rw [linearSubst_X, Fin.sum_univ_two, zBarVar_def]; simp [fromComplexCoordMat, sub_eq_add_neg]

/-- Action of `linearSubst toComplexCoordMat` on `X 0`. -/
theorem linearSubst_toComplexCoordMat_X_zero :
    linearSubst toComplexCoordMat (X 0) = C (1 / 2 : ℂ) * X 0 + C (1 / 2 : ℂ) * X 1 := by
  rw [linearSubst_X, Fin.sum_univ_two]; simp [toComplexCoordMat]

/-- Action of `linearSubst toComplexCoordMat` on `X 1`. -/
theorem linearSubst_toComplexCoordMat_X_one :
    linearSubst toComplexCoordMat (X 1) =
      C (-Complex.I / 2) * X 0 + C (Complex.I / 2) * X 1 := by
  rw [linearSubst_X, Fin.sum_univ_two]; simp [toComplexCoordMat]

/-- `linearSubst toComplexCoordMat` sends `zVar` to `X 0`. -/
@[simp]
theorem linearSubst_toComplexCoordMat_zVar :
    linearSubst toComplexCoordMat zVar = X 0 := by
  rw [← linearSubst_fromComplexCoordMat_X_zero, ← linearSubst_mul_apply,
    fromComplexCoordMat_mul_toComplexCoordMat, linearSubst_one, AlgHom.id_apply]

/-- `linearSubst toComplexCoordMat` sends `zBarVar` to `X 1`. -/
@[simp]
theorem linearSubst_toComplexCoordMat_zBarVar :
    linearSubst toComplexCoordMat zBarVar = X 1 := by
  rw [← linearSubst_fromComplexCoordMat_X_one, ← linearSubst_mul_apply,
    fromComplexCoordMat_mul_toComplexCoordMat, linearSubst_one, AlgHom.id_apply]

/-- The four-term complex biharmonic normal form
`a z^d + conj a z̄^d + d b z^(d-1) z̄ + d conj b z z̄^(d-1)`. -/
noncomputable def biharmonicComplexForm (d : ℕ) (a b : ℂ) : MvPolynomial (Fin 2) ℂ :=
  C a * zVar ^ d + C (star a) * zBarVar ^ d +
    C ((d : ℂ) * b) * zVar ^ (d - 1) * zBarVar +
    C ((d : ℂ) * star b) * zVar * zBarVar ^ (d - 1)

/-- Definitional expansion of `biharmonicComplexForm`. -/
theorem biharmonicComplexForm_def (d : ℕ) (a b : ℂ) :
    biharmonicComplexForm d a b =
      C a * zVar ^ d + C (star a) * zBarVar ^ d +
        C ((d : ℂ) * b) * zVar ^ (d - 1) * zBarVar +
        C ((d : ℂ) * star b) * zVar * zBarVar ^ (d - 1) := by
  rw [biharmonicComplexForm]

/-- `biharmonicComplexForm` with vanishing coefficients is `0`. -/
@[simp, grind =]
theorem biharmonicComplexForm_zero_coeff (d : ℕ) :
    biharmonicComplexForm d 0 0 = 0 := by simp [biharmonicComplexForm_def]

/-- Evaluation of `biharmonicComplexForm` at `x : Fin 2 → ℂ`. -/
@[simp, grind =]
theorem eval_biharmonicComplexForm (d : ℕ) (a b : ℂ) (x : Fin 2 → ℂ) :
    eval x (biharmonicComplexForm d a b) =
      a * (x 0 + Complex.I * x 1) ^ d + star a * (x 0 - Complex.I * x 1) ^ d +
        (d : ℂ) * b * (x 0 + Complex.I * x 1) ^ (d - 1) * (x 0 - Complex.I * x 1) +
        (d : ℂ) * star b * (x 0 + Complex.I * x 1) * (x 0 - Complex.I * x 1) ^ (d - 1) := by
  simp [biharmonicComplexForm_def]

/-- `biharmonicComplexForm d a b` is homogeneous of degree `d`. -/
theorem isHomogeneous_biharmonicComplexForm (d : ℕ) (a b : ℂ) :
    (biharmonicComplexForm d a b).IsHomogeneous d := by
  rw [biharmonicComplexForm_def]
  have h1 : (C a * zVar ^ d).IsHomogeneous d := by
    simpa only [zero_add, one_mul] using (isHomogeneous_C (Fin 2) a).mul (isHomogeneous_zVar.pow d)
  have h2 : (C (star a) * zBarVar ^ d).IsHomogeneous d := by
    simpa only [zero_add, one_mul] using
      (isHomogeneous_C (Fin 2) (star a)).mul (isHomogeneous_zBarVar.pow d)
  rcases eq_or_ne d 0 with rfl | hd0
  · simpa only [pow_zero, mul_one, Nat.cast_zero, zero_mul, map_zero, add_zero] using
      (isHomogeneous_C (Fin 2) a).add (isHomogeneous_C (Fin 2) (star a))
  · have h3 : (C ((d : ℂ) * b) * zVar ^ (d - 1) * zBarVar).IsHomogeneous d := by
      have hm := ((isHomogeneous_C (Fin 2) ((d : ℂ) * b)).mul
        (isHomogeneous_zVar.pow (d - 1))).mul isHomogeneous_zBarVar
      simpa only [zero_add, one_mul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)] using hm
    have h4 : (C ((d : ℂ) * star b) * zVar * zBarVar ^ (d - 1)).IsHomogeneous d := by
      have hm := ((isHomogeneous_C (Fin 2) ((d : ℂ) * star b)).mul isHomogeneous_zVar).mul
        (isHomogeneous_zBarVar.pow (d - 1))
      simpa only [zero_add, one_mul, show 1 + (d - 1) = d by omega] using hm
    exact ((h1.add h2).add h3).add h4

/-- Leading complex coordinate coefficient `a` in the `(z, z̄)` expansion of `f`. -/
noncomputable def biharmonicCoeffA (d : ℕ) (f : MvPolynomial (Fin 2) ℝ) : ℂ :=
  (linearSubst toComplexCoordMat (f.map (algebraMap ℝ ℂ))).coeff (Finsupp.single 0 d)

/-- Subleading complex coordinate coefficient `b` (normalized by `1 / d`) in the `(z, z̄)`
expansion of `f`. -/
noncomputable def biharmonicCoeffB (d : ℕ) (f : MvPolynomial (Fin 2) ℝ) : ℂ :=
  (linearSubst toComplexCoordMat (f.map (algebraMap ℝ ℂ))).coeff
    (Finsupp.single 0 (d - 1) + Finsupp.single 1 1) / (d : ℂ)

/-- Definitional expansion of `biharmonicCoeffA`. -/
theorem biharmonicCoeffA_def (d : ℕ) (f : MvPolynomial (Fin 2) ℝ) :
    biharmonicCoeffA d f =
      (linearSubst toComplexCoordMat (f.map (algebraMap ℝ ℂ))).coeff
        (Finsupp.single 0 d) := by
  rw [biharmonicCoeffA]

/-- Definitional expansion of `biharmonicCoeffB`. -/
theorem biharmonicCoeffB_def (d : ℕ) (f : MvPolynomial (Fin 2) ℝ) :
    biharmonicCoeffB d f =
      (linearSubst toComplexCoordMat (f.map (algebraMap ℝ ℂ))).coeff
        (Finsupp.single 0 (d - 1) + Finsupp.single 1 1) / (d : ℂ) := by
  rw [biharmonicCoeffB]

/-- `biharmonicCoeffA` of `0` is `0`. -/
@[simp, grind =]
theorem biharmonicCoeffA_zero (d : ℕ) : biharmonicCoeffA d 0 = 0 := by simp [biharmonicCoeffA]

/-- `biharmonicCoeffB` of `0` is `0`. -/
@[simp, grind =]
theorem biharmonicCoeffB_zero (d : ℕ) : biharmonicCoeffB d 0 = 0 := by simp [biharmonicCoeffB]

/-- Additivity of `biharmonicCoeffA`. -/
theorem biharmonicCoeffA_add (d : ℕ) (f g : MvPolynomial (Fin 2) ℝ) :
    biharmonicCoeffA d (f + g) = biharmonicCoeffA d f + biharmonicCoeffA d g := by
  simp [biharmonicCoeffA]

/-- Additivity of `biharmonicCoeffB`. -/
theorem biharmonicCoeffB_add (d : ℕ) (f g : MvPolynomial (Fin 2) ℝ) :
    biharmonicCoeffB d (f + g) = biharmonicCoeffB d f + biharmonicCoeffB d g := by
  simp [biharmonicCoeffB, add_div]

/-- Real scalar linearity of `biharmonicCoeffA`. -/
theorem biharmonicCoeffA_smul (d : ℕ) (r : ℝ) (f : MvPolynomial (Fin 2) ℝ) :
    biharmonicCoeffA d (r • f) = (r : ℂ) * biharmonicCoeffA d f := by
  simp [biharmonicCoeffA, smul_eq_C_mul, ← Complex.coe_algebraMap]

/-- Real scalar linearity of `biharmonicCoeffB`. -/
theorem biharmonicCoeffB_smul (d : ℕ) (r : ℝ) (f : MvPolynomial (Fin 2) ℝ) :
    biharmonicCoeffB d (r • f) = (r : ℂ) * biharmonicCoeffB d f := by
  simp [biharmonicCoeffB, smul_eq_C_mul, ← Complex.coe_algebraMap, mul_div_assoc]

private lemma pderiv_zero_zLin_pow (a : ℂ) (j : ℕ) :
    pderiv (0 : Fin 2) (((X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) + C a * X 1) ^ j) =
      C (j : ℂ) * ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) + C a * X 1) ^ (j - 1) := by
  rw [pderiv_pow, map_add, pderiv_X_self, pderiv_C_mul,
    pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero, mul_one, ← C_eq_natCast]

private lemma pderiv_one_zLin_pow (a : ℂ) (j : ℕ) :
    pderiv (1 : Fin 2) (((X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) + C a * X 1) ^ j) =
      C (a * j) * ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) + C a * X 1) ^ (j - 1) := by
  rw [pderiv_pow, map_add, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_add,
    pderiv_C_mul, pderiv_X_self, mul_one, ← C_eq_natCast, map_mul]
  ring

private lemma laplacian_zLin_pow {a : ℂ} (ha : a ^ 2 = -1) (j : ℕ) :
    laplacian (((X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) + C a * X 1) ^ j) = 0 := by
  rw [laplacian_apply, Fin.sum_univ_two, pderiv_zero_zLin_pow, pderiv_one_zLin_pow,
    pderiv_C_mul, pderiv_C_mul, pderiv_zero_zLin_pow, pderiv_one_zLin_pow,
    ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← add_mul, ← map_add]
  have h : (j : ℂ) * ((j - 1 : ℕ) : ℂ) + a * j * (a * (j - 1 : ℕ)) = 0 := by
    linear_combination (j : ℂ) * ((j - 1 : ℕ) : ℂ) * ha
  rw [h, map_zero, zero_mul]

private lemma pderiv_zero_zVar_pow (j : ℕ) :
    pderiv (0 : Fin 2) (zVar ^ j) = C (j : ℂ) * zVar ^ (j - 1) := by
  rw [zVar_def, pderiv_zero_zLin_pow]

private lemma pderiv_one_zVar_pow (j : ℕ) :
    pderiv (1 : Fin 2) (zVar ^ j) = C (Complex.I * j) * zVar ^ (j - 1) := by
  rw [zVar_def, pderiv_one_zLin_pow]

private lemma pderiv_zero_zBarVar_pow (k : ℕ) :
    pderiv (0 : Fin 2) (zBarVar ^ k) = C (k : ℂ) * zBarVar ^ (k - 1) := by
  rw [zBarVar_def, sub_eq_add_neg, ← neg_mul, ← map_neg, pderiv_zero_zLin_pow]

private lemma pderiv_one_zBarVar_pow (k : ℕ) :
    pderiv (1 : Fin 2) (zBarVar ^ k) = C (-Complex.I * k) * zBarVar ^ (k - 1) := by
  rw [zBarVar_def, sub_eq_add_neg, ← neg_mul, ← map_neg, pderiv_one_zLin_pow]

private lemma laplacian_zVar_pow (j : ℕ) : laplacian (zVar ^ j) = 0 := by
  rw [zVar_def]; exact laplacian_zLin_pow Complex.I_sq j

private lemma laplacian_zBarVar_pow (k : ℕ) : laplacian (zBarVar ^ k) = 0 := by
  rw [zBarVar_def, sub_eq_add_neg, ← neg_mul, ← map_neg]
  exact laplacian_zLin_pow (by rw [neg_sq, Complex.I_sq]) k

/-- Action of the Laplacian in complex coordinates: `Δ (z^j z̄^k) = 4 j k z^(j-1) z̄^(k-1)`. -/
theorem laplacian_zVar_pow_mul_zBarVar_pow (j k : ℕ) :
    laplacian (zVar ^ j * zBarVar ^ k) =
      C (4 * (j : ℂ) * (k : ℂ)) * zVar ^ (j - 1) * zBarVar ^ (k - 1) := by
  rw [laplacian_mul, laplacian_zVar_pow, laplacian_zBarVar_pow, zero_mul, mul_zero, zero_add,
    add_zero, Fin.sum_univ_two, pderiv_zero_zVar_pow, pderiv_zero_zBarVar_pow,
    pderiv_one_zVar_pow, pderiv_one_zBarVar_pow]
  have hc : (4 * (j : ℂ) * (k : ℂ)) =
      2 * ((j : ℂ) * (k : ℂ) + Complex.I * (j : ℂ) * (-Complex.I * (k : ℂ))) := by
    linear_combination 2 * (j : ℂ) * (k : ℂ) * Complex.I_sq
  rw [hc]; simp only [map_mul, map_add, map_ofNat]; ring

private lemma laplacian_laplacian_zVar_pow_mul_zBarVar_pow (j k : ℕ) :
    laplacian (laplacian (zVar ^ j * zBarVar ^ k)) =
      C (16 * (j : ℂ) * ((j - 1 : ℕ) : ℂ) * (k : ℂ) * ((k - 1 : ℕ) : ℂ)) *
        zVar ^ (j - 2) * zBarVar ^ (k - 2) := by
  rw [laplacian_zVar_pow_mul_zBarVar_pow, mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_C_mul,
    laplacian_zVar_pow_mul_zBarVar_pow, ← mul_assoc, ← mul_assoc, ← map_mul,
    show j - 1 - 1 = j - 2 by omega, show k - 1 - 1 = k - 2 by omega]
  congr 2; congr 1; ring

/-- Every `biharmonicComplexForm d a b` is biharmonic over `ℂ`. -/
theorem isBiharmonic_biharmonicComplexForm (d : ℕ) (a b : ℂ) :
    IsBiharmonic (biharmonicComplexForm d a b) := by
  rw [isBiharmonic_iff, biharmonicComplexForm_def, map_add, map_add, map_add, map_add, map_add,
    map_add]
  have h1 : laplacian (laplacian (C a * zVar ^ d)) = 0 := by
    rw [← smul_eq_C_mul, map_smul, laplacian_zVar_pow, smul_zero, map_zero]
  have h2 : laplacian (laplacian (C (star a) * zBarVar ^ d)) = 0 := by
    rw [← smul_eq_C_mul, map_smul, laplacian_zBarVar_pow, smul_zero, map_zero]
  have h3 : laplacian (laplacian (C ((d : ℂ) * b) * zVar ^ (d - 1) * zBarVar)) = 0 := by
    rw [mul_assoc, ← smul_eq_C_mul, map_smul, map_smul, smul_eq_C_mul,
      show zBarVar = zBarVar ^ 1 by simp, laplacian_laplacian_zVar_pow_mul_zBarVar_pow]
    simp
  have h4 : laplacian (laplacian (C ((d : ℂ) * star b) * zVar * zBarVar ^ (d - 1))) = 0 := by
    rw [mul_assoc, ← smul_eq_C_mul, map_smul, map_smul, smul_eq_C_mul,
      show zVar = zVar ^ 1 by simp, laplacian_laplacian_zVar_pow_mul_zBarVar_pow]
    simp
  rw [h1, h2, h3, h4]; simp

private lemma map_laplacian {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (p : MvPolynomial (Fin 2) R) : (laplacian p).map φ = laplacian (p.map φ) := by
  simp only [laplacian_apply, map_sum, pderiv_map]

private lemma fin2_single_add_eq_iff (a b a' b' : ℕ) :
    Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
      Finsupp.single 0 a' + Finsupp.single 1 b' ↔ a = a' ∧ b = b' := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · simpa using DFunLike.congr_fun h 0
  · simpa using DFunLike.congr_fun h 1

private lemma C_mul_X0_pow_mul_X1_pow_eq_monomial {R : Type*} [CommSemiring R]
    (r : R) (a b : ℕ) :
    C r * (X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ a * X 1 ^ b =
      monomial (Finsupp.single 0 a + Finsupp.single 1 b) r := by
  rw [X, X, monomial_pow, monomial_pow, mul_assoc, monomial_mul_monomial, C_mul_monomial]
  simp only [one_pow, mul_one, Finsupp.smul_single, smul_eq_mul]

private lemma coeff_C_mul_X0_pow_mul_X1_pow {R : Type*} [CommSemiring R]
    (r : R) (a b a' b' : ℕ) :
    (C r * (X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ a * X 1 ^ b).coeff
        (Finsupp.single 0 a' + Finsupp.single 1 b') =
      if a = a' ∧ b = b' then r else 0 := by
  rw [C_mul_X0_pow_mul_X1_pow_eq_monomial, coeff_monomial]
  simp only [fin2_single_add_eq_iff]

private lemma complex_coord_expansion {f : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hf : f.IsHomogeneous d) (hb : IsBiharmonic f) :
    let P := linearSubst toComplexCoordMat (f.map (algebraMap ℝ ℂ))
    let c : ℕ → ℂ := fun j ↦ P.coeff (Finsupp.single 0 (d - j) + Finsupp.single 1 j)
    f.map (algebraMap ℝ ℂ) =
        ∑ j : Fin (d + 1), C (c j.1) * zVar ^ (d - j.1) * zBarVar ^ j.1 ∧
      (∀ j ≤ d, c (d - j) = star (c j)) ∧
      (∀ j, 2 ≤ j → j ≤ d - 2 → c j = 0) := by
  intro P c
  have hP_hom : P.IsHomogeneous d := (hf.map (algebraMap ℝ ℂ)).linearSubst toComplexCoordMat
  have hP_eq : P = ∑ j : Fin (d + 1), C (c j.1) * X 0 ^ (d - j.1) * X 1 ^ j.1 := by
    conv_lhs => rw [eq_sum_binaryMonomialEquiv hP_hom]
    simp only [binaryMonomialEquiv_apply]; rfl
  have hfc_eq : f.map (algebraMap ℝ ℂ) =
      ∑ j : Fin (d + 1), C (c j.1) * zVar ^ (d - j.1) * zBarVar ^ j.1 := by
    have hpull := congrArg (linearSubst fromComplexCoordMat) hP_eq
    rw [← linearSubst_mul_apply, toComplexCoordMat_mul_fromComplexCoordMat, linearSubst_one,
      AlgHom.id_apply] at hpull
    rw [hpull, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, linearSubst_C_self,
      linearSubst_fromComplexCoordMat_X_zero, linearSubst_fromComplexCoordMat_X_one]
  have hconj_symm : ∀ j ≤ d, c (d - j) = star (c j) := by
    have hconj_fc : (f.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = f.map (algebraMap ℝ ℂ) := by
      rw [map_map]
      exact congrArg (fun φ ↦ f.map φ) (RingHom.ext Complex.conj_ofReal)
    have hconj_sum : f.map (algebraMap ℝ ℂ) =
        ∑ j : Fin (d + 1), C (star (c j.1)) * zBarVar ^ (d - j.1) * zVar ^ j.1 := by
      conv_lhs => rw [← hconj_fc, hfc_eq, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_mul, map_pow, map_pow, map_C, map_conj_zVar, map_conj_zBarVar]; rfl
    have hP_alt : P = ∑ j : Fin (d + 1), C (star (c j.1)) * X 1 ^ (d - j.1) * X 0 ^ j.1 := by
      have h := congrArg (linearSubst toComplexCoordMat) hconj_sum
      rw [← show P = linearSubst toComplexCoordMat (f.map (algebraMap ℝ ℂ)) from rfl, map_sum]
        at h
      rw [h]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_mul, map_pow, map_pow, linearSubst_C_self,
        linearSubst_toComplexCoordMat_zVar, linearSubst_toComplexCoordMat_zBarVar]
    intro j hj
    have hcoeff := congrArg (fun q : MvPolynomial (Fin 2) ℂ ↦
      q.coeff (Finsupp.single 0 j + Finsupp.single 1 (d - j))) hP_alt
    have hLHS : P.coeff (Finsupp.single 0 j + Finsupp.single 1 (d - j)) = c (d - j) := by
      dsimp only [c]; rw [Nat.sub_sub_self hj]
    rw [hLHS, coeff_sum] at hcoeff
    rw [hcoeff]
    refine (Finset.sum_eq_single ⟨j, Nat.lt_succ_of_le hj⟩ ?_ (by simp)).trans ?_
    · intro k _ hkj
      have hne : k.1 ≠ j := fun e ↦ hkj (Fin.ext e)
      rw [mul_assoc, mul_comm (X 1 ^ _), ← mul_assoc, coeff_C_mul_X0_pow_mul_X1_pow]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne
    · rw [mul_assoc, mul_comm (X 1 ^ _), ← mul_assoc, coeff_C_mul_X0_pow_mul_X1_pow]
      simp only [and_self, ↓reduceIte]
  have hbih : ∀ j, 2 ≤ j → j ≤ d - 2 → c j = 0 := by
    have hΔ2 : laplacian (laplacian (f.map (algebraMap ℝ ℂ))) = 0 := by
      rw [← map_laplacian, ← map_laplacian, isBiharmonic_iff.mp hb, map_zero]
    rw [hfc_eq, map_sum, map_sum] at hΔ2
    have hpull := congrArg (linearSubst toComplexCoordMat) hΔ2
    rw [map_zero, map_sum] at hpull
    intro j hj2 hjd2
    have hcoeff := congrArg (fun q : MvPolynomial (Fin 2) ℂ ↦
      q.coeff (Finsupp.single 0 (d - j - 2) + Finsupp.single 1 (j - 2))) hpull
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_sum] at hcoeff
    have hterm : ∀ k : Fin (d + 1),
        (linearSubst toComplexCoordMat (laplacian (laplacian
          (C (c k.1) * zVar ^ (d - k.1) * zBarVar ^ k.1)))).coeff
            (Finsupp.single 0 (d - j - 2) + Finsupp.single 1 (j - 2)) =
          if k.1 = j then c j * 16 * ((d - j : ℕ) : ℂ) * ((d - j - 1 : ℕ) : ℂ) *
            (j : ℂ) * ((j - 1 : ℕ) : ℂ) else 0 := fun k ↦ by
      rw [mul_assoc, ← smul_eq_C_mul, map_smul, map_smul, smul_eq_C_mul,
        laplacian_laplacian_zVar_pow_mul_zBarVar_pow, ← mul_assoc, ← mul_assoc, ← map_mul,
        map_mul, map_mul, map_pow, map_pow, linearSubst_C_self,
        linearSubst_toComplexCoordMat_zVar, linearSubst_toComplexCoordMat_zBarVar,
        coeff_C_mul_X0_pow_mul_X1_pow]
      by_cases hkj : k.1 = j
      · subst hkj; simp only [and_self, ↓reduceIte]; ring
      · rw [ite_eq_right_iff.mpr fun _ ↦ by
          by_cases hk2 : 2 ≤ k.1 ∧ k.1 ≤ d - 2
          · exfalso; exact hkj (by omega)
          · rcases (by omega : k.1 = 0 ∨ k.1 = 1 ∨ d - k.1 = 0 ∨ d - k.1 = 1) with
              h | h | h | h <;> simp [h]]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h hkj).symm
    have hsum_single :
        (∑ k : Fin (d + 1),
          (linearSubst toComplexCoordMat (laplacian (laplacian
            (C (c k.1) * zVar ^ (d - k.1) * zBarVar ^ k.1)))).coeff
              (Finsupp.single 0 (d - j - 2) + Finsupp.single 1 (j - 2))) =
          c j * 16 * ((d - j : ℕ) : ℂ) * ((d - j - 1 : ℕ) : ℂ) *
            (j : ℂ) * ((j - 1 : ℕ) : ℂ) := by
      refine (Finset.sum_eq_single ⟨j, by omega⟩ ?_ (by simp)).trans ?_
      · intro k _ hkj; rw [hterm k]; exact ite_eq_right_iff.mpr fun e ↦ absurd (Fin.ext e) hkj
      · rw [hterm ⟨j, by omega⟩]; simp only [↓reduceIte]
    rw [hsum_single] at hcoeff
    have hprod : c j * (16 * ((d - j : ℕ) : ℂ) * ((d - j - 1 : ℕ) : ℂ) * (j : ℂ) *
        ((j - 1 : ℕ) : ℂ)) = 0 := by linear_combination hcoeff
    refine (mul_eq_zero.mp hprod).resolve_right ?_
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) ?_) ?_ <;>
      exact Nat.cast_ne_zero.mpr (by omega)
  exact ⟨hfc_eq, hconj_symm, hbih⟩

private lemma sum_fin_biharmonic {d : ℕ} (hd : 3 ≤ d) (g : ℕ → MvPolynomial (Fin 2) ℂ)
    (hg : ∀ j, 2 ≤ j → j ≤ d - 2 → g j = 0) :
    (∑ j : Fin (d + 1), g j.1) = g 0 + g 1 + g (d - 1) + g d := by
  rw [Fin.sum_univ_eq_sum_range g (d + 1)]
  let S : Finset ℕ := {0, 1, d - 1, d}
  have hsub : S ⊆ Finset.range (d + 1) := fun j hj ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_subset hsub fun j hj hjS ↦ by
    rw [Finset.mem_range] at hj
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hjS
    exact hg j (by omega) (by omega)]
  simp only [S, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton, show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ d - 1 by omega,
    show (0 : ℕ) ≠ d by omega, show (1 : ℕ) ≠ d - 1 by omega, show (1 : ℕ) ≠ d by omega,
    show d - 1 ≠ d by omega, or_self, not_false_eq_true]
  abel

/-- For `d ≥ 3`, any homogeneous biharmonic real binary form equals
`biharmonicComplexForm d (biharmonicCoeffA d f) (biharmonicCoeffB d f)`. -/
theorem eq_biharmonicComplexForm {f : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 3 ≤ d)
    (hf : f.IsHomogeneous d) (hb : IsBiharmonic f) :
    f.map (algebraMap ℝ ℂ) =
      biharmonicComplexForm d (biharmonicCoeffA d f) (biharmonicCoeffB d f) := by
  obtain ⟨hfc_eq, hconj, hbih⟩ := complex_coord_expansion hf hb
  set P := linearSubst toComplexCoordMat (f.map (algebraMap ℝ ℂ))
  let c : ℕ → ℂ := fun j ↦ P.coeff (Finsupp.single 0 (d - j) + Finsupp.single 1 j)
  change f.map (algebraMap ℝ ℂ) =
    ∑ j : Fin (d + 1), C (c j.1) * zVar ^ (d - j.1) * zBarVar ^ j.1 at hfc_eq
  have ha : c 0 = biharmonicCoeffA d f := by simp [c, biharmonicCoeffA, P]
  have hb' : c 1 / (d : ℂ) = biharmonicCoeffB d f := by simp [c, biharmonicCoeffB, P]
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcd : c d = star (biharmonicCoeffA d f) := by
    rw [← ha, show d = d - 0 by omega]; exact hconj 0 (Nat.zero_le d)
  have hb_mul : c 1 = (d : ℂ) * biharmonicCoeffB d f := by rw [← hb', mul_div_cancel₀ _ hdC]
  have hconj1 : c (d - 1) = star (c 1) := hconj 1 (by omega)
  have hcd1 : c (d - 1) = (d : ℂ) * star (biharmonicCoeffB d f) := by
    rw [hconj1, hb_mul, star_mul', star_natCast, mul_comm]
  rw [hfc_eq, sum_fin_biharmonic hd (fun j ↦ C (c j) * zVar ^ (d - j) * zBarVar ^ j)
    fun j hj2 hjd2 ↦ by rw [show c j = 0 from hbih j hj2 hjd2, map_zero, zero_mul, zero_mul]]
  rw [biharmonicComplexForm_def, Nat.sub_zero, pow_zero, pow_one,
    show d - (d - 1) = 1 by omega, pow_one, Nat.sub_self, pow_zero, ha, hb_mul, hcd1, hcd]
  ring

/-- Any homogeneous biharmonic real binary form admits a complex representation
`biharmonicComplexForm d a b`. -/
theorem exists_eq_biharmonicComplexForm {f : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hf : f.IsHomogeneous d) (hb : IsBiharmonic f) :
    ∃ a b : ℂ, f.map (algebraMap ℝ ℂ) = biharmonicComplexForm d a b := by
  match d, hf with
  | 0, hf =>
    obtain ⟨hfc_eq, hconj, _⟩ := complex_coord_expansion hf hb
    set P := linearSubst toComplexCoordMat (f.map (algebraMap ℝ ℂ))
    let c : ℕ → ℂ := fun j ↦ P.coeff (Finsupp.single 0 (0 - j) + Finsupp.single 1 j)
    refine ⟨c 0 / 2, 0, ?_⟩
    rw [hfc_eq, Fin.sum_univ_one, biharmonicComplexForm_def]
    have hc0 : star (c 0) = c 0 := (hconj 0 le_rfl).symm
    have hsum : c 0 / 2 + star (c 0 / 2) = c 0 := by rw [star_div₀, star_ofNat, hc0]; ring
    simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one, Nat.cast_zero, zero_mul, map_zero,
      add_zero, ← map_add]
    exact congrArg C hsum.symm
  | 1, hf =>
    obtain ⟨hfc_eq, hconj, _⟩ := complex_coord_expansion hf hb
    set P := linearSubst toComplexCoordMat (f.map (algebraMap ℝ ℂ))
    let c : ℕ → ℂ := fun j ↦ P.coeff (Finsupp.single 0 (1 - j) + Finsupp.single 1 j)
    refine ⟨c 0, 0, ?_⟩
    rw [hfc_eq, Fin.sum_univ_two, biharmonicComplexForm_def]
    have h1 : P.coeff (Finsupp.single 0 0 + Finsupp.single 1 1) = star (c 0) :=
      hconj 0 (Nat.zero_le 1)
    simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one, pow_one, Fin.val_one, Nat.sub_self,
      star_zero, mul_zero, map_zero, zero_mul, add_zero]
    rw [show P.coeff (Finsupp.single 0 1 + Finsupp.single 1 0) = c 0 from rfl, h1]
  | 2, hf =>
    obtain ⟨hfc_eq, hconj, _⟩ := complex_coord_expansion hf hb
    set P := linearSubst toComplexCoordMat (f.map (algebraMap ℝ ℂ))
    let c : ℕ → ℂ := fun j ↦ P.coeff (Finsupp.single 0 (2 - j) + Finsupp.single 1 j)
    refine ⟨c 0, c 1 / 4, ?_⟩
    rw [hfc_eq, Fin.sum_univ_three, biharmonicComplexForm_def]
    have hc2 : P.coeff (Finsupp.single 0 0 + Finsupp.single 1 2) = star (c 0) :=
      hconj 0 (Nat.zero_le 2)
    have h1 : star (c 1) = c 1 := (hconj 1 (by omega)).symm
    have hmidC : (C (c 1) : MvPolynomial (Fin 2) ℂ) =
        C ((2 : ℂ) * (c 1 / 4)) + C ((2 : ℂ) * star (c 1 / 4)) := by
      rw [← map_add, star_div₀, star_ofNat, h1]; congr 1; ring
    simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one, Fin.val_one, Nat.reduceSub, pow_one,
      Fin.val_two, Nat.sub_self, Nat.cast_ofNat]
    rw [show P.coeff (Finsupp.single 0 2 + Finsupp.single 1 0) = c 0 from rfl,
      show P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = c 1 from rfl, hc2, hmidC]
    ring
  | d + 3, hf =>
    exact ⟨biharmonicCoeffA (d + 3) f, biharmonicCoeffB (d + 3) f,
      eq_biharmonicComplexForm (by omega) hf hb⟩

private lemma linearSubst_biharmonicComplexForm (d : ℕ) (a b : ℂ) :
    linearSubst toComplexCoordMat (biharmonicComplexForm d a b) =
      C a * X 0 ^ d * X 1 ^ 0 + C (star a) * X 0 ^ 0 * X 1 ^ d +
        C ((d : ℂ) * b) * X 0 ^ (d - 1) * X 1 ^ 1 +
        C ((d : ℂ) * star b) * X 0 ^ 1 * X 1 ^ (d - 1) := by
  rw [biharmonicComplexForm_def]
  simp only [map_add, map_mul, map_pow, linearSubst_C_self,
    linearSubst_toComplexCoordMat_zVar, linearSubst_toComplexCoordMat_zBarVar, pow_zero, mul_one,
    pow_one]

/-- Uniqueness of `(a, b)` in `biharmonicComplexForm d a b` for `3 ≤ d`. -/
theorem biharmonicComplexForm_eq_iff {d : ℕ} (hd : 3 ≤ d) {a₁ b₁ a₂ b₂ : ℂ} :
    biharmonicComplexForm d a₁ b₁ = biharmonicComplexForm d a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hp := congrArg (linearSubst toComplexCoordMat) h
  rw [linearSubst_biharmonicComplexForm, linearSubst_biharmonicComplexForm] at hp
  have ha : a₁ = a₂ := by
    have hc := congrArg (fun q : MvPolynomial (Fin 2) ℂ ↦
      q.coeff (Finsupp.single 0 d + Finsupp.single 1 0)) hp
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_C_mul_X0_pow_mul_X1_pow] at hc
    simpa [show (0 : ℕ) ≠ d by omega, show (d - 1 : ℕ) ≠ d by omega,
      show (1 : ℕ) ≠ d by omega] using hc
  have hb : b₁ = b₂ := by
    have hc := congrArg (fun q : MvPolynomial (Fin 2) ℂ ↦
      q.coeff (Finsupp.single 0 (d - 1) + Finsupp.single 1 1)) hp
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_C_mul_X0_pow_mul_X1_pow] at hc
    have h' : (d : ℂ) * b₁ = (d : ℂ) * b₂ := by
      simpa [show d ≠ d - 1 by omega, show (0 : ℕ) ≠ d - 1 by omega,
        show (1 : ℕ) ≠ d - 1 by omega] using hc
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega)) h'
  exact ⟨ha, hb⟩

/-- For `3 ≤ d`, `biharmonicComplexForm d a b` is harmonic iff `b = 0`. -/
theorem biharmonicComplexForm_laplacian_eq_zero_iff {d : ℕ} (hd : 3 ≤ d) (a b : ℂ) :
    laplacian (biharmonicComplexForm d a b) = 0 ↔ b = 0 := by
  have hlap : laplacian (biharmonicComplexForm d a b) =
      C (4 * (d : ℂ) * ((d - 1 : ℕ) : ℂ) * b) * zVar ^ (d - 2) +
        C (4 * (d : ℂ) * ((d - 1 : ℕ) : ℂ) * star b) * zBarVar ^ (d - 2) := by
    rw [biharmonicComplexForm_def, map_add, map_add, map_add]
    have hl1 : laplacian (C a * zVar ^ d) = 0 := by
      rw [← smul_eq_C_mul, map_smul, laplacian_zVar_pow, smul_zero]
    have hl2 : laplacian (C (star a) * zBarVar ^ d) = 0 := by
      rw [← smul_eq_C_mul, map_smul, laplacian_zBarVar_pow, smul_zero]
    have hl3 : laplacian (C ((d : ℂ) * b) * zVar ^ (d - 1) * zBarVar) =
        C (4 * (d : ℂ) * ((d - 1 : ℕ) : ℂ) * b) * zVar ^ (d - 2) := by
      rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_C_mul,
        show zBarVar = zBarVar ^ 1 by simp, laplacian_zVar_pow_mul_zBarVar_pow,
        Nat.sub_self, pow_zero, mul_one, show d - 1 - 1 = d - 2 by omega, ← mul_assoc, ← map_mul]
      congr 2; push_cast; ring
    have hl4 : laplacian (C ((d : ℂ) * star b) * zVar * zBarVar ^ (d - 1)) =
        C (4 * (d : ℂ) * ((d - 1 : ℕ) : ℂ) * star b) * zBarVar ^ (d - 2) := by
      rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_C_mul,
        show zVar = zVar ^ 1 by simp, laplacian_zVar_pow_mul_zBarVar_pow,
        Nat.sub_self, pow_zero, mul_one, show d - 1 - 1 = d - 2 by omega, ← mul_assoc, ← map_mul]
      congr 2; push_cast; ring
    rw [hl1, hl2, hl3, hl4, zero_add, zero_add]
  refine ⟨fun h ↦ ?_, fun hb ↦ by rw [hlap, hb]; simp⟩
  rw [hlap] at h
  have hp0 := congrArg (linearSubst toComplexCoordMat) h
  rw [map_add (linearSubst toComplexCoordMat), map_mul (linearSubst toComplexCoordMat),
    map_mul (linearSubst toComplexCoordMat), map_pow (linearSubst toComplexCoordMat),
    map_pow (linearSubst toComplexCoordMat), linearSubst_C_self, linearSubst_C_self,
    linearSubst_toComplexCoordMat_zVar, linearSubst_toComplexCoordMat_zBarVar,
    map_zero (linearSubst toComplexCoordMat)] at hp0
  have hp := congrArg (fun q : MvPolynomial (Fin 2) ℂ ↦
    q.coeff (Finsupp.single 0 (d - 2) + Finsupp.single 1 0)) hp0
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hp
  have h1 : (C (4 * (d : ℂ) * ((d - 1 : ℕ) : ℂ) * b) *
      (X 0 : MvPolynomial (Fin 2) ℂ) ^ (d - 2)).coeff
      (Finsupp.single 0 (d - 2) + Finsupp.single 1 0) =
      4 * (d : ℂ) * ((d - 1 : ℕ) : ℂ) * b := by
    rw [← mul_one (C _ * (X 0 : MvPolynomial (Fin 2) ℂ) ^ (d - 2)),
      ← pow_zero (X 1 : MvPolynomial (Fin 2) ℂ), coeff_C_mul_X0_pow_mul_X1_pow]
    simp
  have h2 : (C (4 * (d : ℂ) * ((d - 1 : ℕ) : ℂ) * star b) *
      (X 1 : MvPolynomial (Fin 2) ℂ) ^ (d - 2)).coeff
      (Finsupp.single 0 (d - 2) + Finsupp.single 1 0) = 0 := by
    rw [← mul_one (C (4 * (d : ℂ) * ((d - 1 : ℕ) : ℂ) * star b)),
      ← pow_zero (X 0 : MvPolynomial (Fin 2) ℂ), coeff_C_mul_X0_pow_mul_X1_pow]
    simp [show (0 : ℕ) ≠ d - 2 by omega]
  rw [h1, h2, add_zero] at hp
  have hc0 : 4 * (d : ℂ) * ((d - 1 : ℕ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega)))
      (Nat.cast_ne_zero.mpr (by omega))
  exact (mul_eq_zero.mp hp).resolve_left hc0

end ComplexCoordinates

/-! ### 3. Possible Ranks in Degree `d ≥ 4` -/

section PossibleRanks

/-- No nonzero biharmonic real binary form of degree `d ≥ 4` admits a real-rooted apolar
annihilator of degree `k < d - 2`. -/
theorem biharmonic_no_realRooted_lt {f : MvPolynomial (Fin 2) ℝ} {d k : ℕ} (hd : 4 ≤ d)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hb : IsBiharmonic f) (hk : k < d - 2) :
    ∀ φ ∈ apolarAnnihilator f, ¬ IsRealRooted φ k := by
  intro φ hφ_mem hφ_real
  obtain ⟨d₁, d₂, ψ₁, ψ₂, hψ₁, hψ₂, hrel, hd₁₂, hsum, hspan, _⟩ :=
    apolarAnnihilator_eq_span_two_le hf
  obtain ⟨hψ₁0, hψ₁_nunit⟩ := generator_ne_zero_and_not_isUnit hf0 hrel hspan
  have h4_lt_d₂ : 4 < d₂ := by
    by_contra hle4
    have hdvd_φ := dvd_of_mem_apolarAnnihilator_of_lt hspan hψ₁ hψ₂ hφ_mem
      hφ_real.isHomogeneous (by omega)
    have hle := totalDegree_le_of_dvd hφ_real.ne_zero hdvd_φ
    rw [hψ₁.totalDegree hψ₁0, hφ_real.isHomogeneous.totalDegree hφ_real.ne_zero] at hle
    omega
  have hdvd_norm_sq := dvd_of_mem_apolarAnnihilator_of_lt hspan hψ₁ hψ₂
    (isBiharmonic_iff_normSq_sq_mem_apolarAnnihilator.mp hb)
    ((isHomogeneous_normSq (Fin 2) ℝ).pow 2) h4_lt_d₂
  have hnorm_dvd_ψ₁ := prime_dvd_of_dvd_sq prime_normSq_fin_two hψ₁_nunit hdvd_norm_sq
  have hd₁_le_4 : d₁ ≤ 4 := by
    have hne : normSq (Fin 2) ℝ ^ 2 ≠ 0 := pow_ne_zero 2 (normSq_ne_zero (Fin 2) ℝ)
    have hle := totalDegree_le_of_dvd hne hdvd_norm_sq
    rwa [hψ₁.totalDegree hψ₁0, ((isHomogeneous_normSq (Fin 2) ℝ).pow 2).totalDegree hne] at hle
  have hdvd_φ := dvd_of_mem_apolarAnnihilator_of_lt hspan hψ₁ hψ₂ hφ_mem
    hφ_real.isHomogeneous (by omega)
  exact normSq_fin_two_not_dvd_of_isRealRooted hφ_real (hnorm_dvd_ψ₁.trans hdvd_φ)

/-- For any nonzero biharmonic real binary form `f` of degree `d ≥ 4`,
`borderRank f d ∈ {d - 2, d - 1, d}`. -/
theorem biharmonic_borderRank_mem {f : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 4 ≤ d)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hb : IsBiharmonic f) :
    borderRank f d ∈ ({d - 2, d - 1, d} : Set ℕ) := by
  have hle : borderRank f d ≤ d := borderRank_le_deg_of_isHomogeneous (by omega) hf
  have hge : d - 2 ≤ borderRank f d := by
    by_contra hlt
    obtain ⟨φ, hφ_mem, hφ_real⟩ :=
      (borderRank_le_iff_exists_isRealRooted hf).mp (by omega : borderRank f d ≤ d - 3)
    exact biharmonic_no_realRooted_lt hd hf hf0 hb (by omega) φ hφ_mem hφ_real
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- For any nonzero biharmonic real binary form `f` of degree `d ≥ 4`,
`waringRank f d ∈ {d - 2, d - 1, d}`. -/
theorem biharmonic_waringRank_mem {f : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 4 ≤ d)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hb : IsBiharmonic f) :
    waringRank f d ∈ ({d - 2, d - 1, d} : Set ℕ) := by
  have hle : waringRank f d ≤ d := waringRank_le_deg_of_isHomogeneous (by omega) hf
  have hbr := biharmonic_borderRank_mem hd hf hf0 hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbr ⊢
  have hge : d - 2 ≤ waringRank f d :=
    (by rcases hbr with h | h | h <;> omega : d - 2 ≤ borderRank f d).trans
      (borderRank_le_waringRank hf)
  omega

end PossibleRanks

end Papers.arxiv_2610_17565
