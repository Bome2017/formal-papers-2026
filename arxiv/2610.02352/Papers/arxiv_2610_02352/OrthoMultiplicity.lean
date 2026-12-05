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

public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Papers.arxiv_2610_02352.UnitDegWords

import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Orthogonal Multiplicity, Degree-Slice Sum, and Non-Linear Prime Count $\omega_0$

This module defines the orthogonal multiplicity $m(f)$ (`orthoMultiplicity f`) of a polynomial
$f \in \mathbb{F}_2[T]$ and the count $\omega_0(f)$ (`omega0 f`) of its distinct non-linear
monic irreducible divisors, establishes the bijection between valid pairs $(g, f)$ and words in
$\{T, T+1\}^d$, proves Niederreiter's degree-slice sum identity $\sum_{\deg f = d} m(f) = 2^d$
(Equation (1), `eq:sum`), and builds the multiplicative API for `omega0`.

## Main declarations

- `Papers.«arxiv-2610.02352».degLTPolys`: finite set of polynomials in
  `Polynomial.degreeLT (ZMod 2) d`.
- `Papers.«arxiv-2610.02352».orthoMultiplicity`: orthogonal multiplicity $m(f)$.
- `Papers.«arxiv-2610.02352».orthoMultiplicity_eq_card_unitDegWords`: word parameterization
  $m(f) = \#\{w \in \{X, X+1\}^d : K(w) = f\}$.
- `Papers.«arxiv-2610.02352».sum_orthoMultiplicity_monicPolysOfNatDegree`: Equation (1)
  (`eq:sum`), $\sum_{f \text{ monic}, \deg f = d} m(f) = 2^d$ for $d \ge 1$.
- `Papers.«arxiv-2610.02352».omega0`: number $\omega_0(f)$ of distinct non-linear monic
  irreducible divisors of $f$.

## Source correspondence

`main.tex` Section 1, lines 61–84 (`eq:sum`).
-/

public section

namespace Papers.arxiv_2610_02352

open Polynomial

/-- The finite set of all polynomials in `Polynomial.degreeLT (ZMod 2) d`. -/
noncomputable def degLTPolys (d : ℕ) : Finset F2Poly :=
  (Finset.univ : Finset (Fin d → ZMod 2)).image
    (fun v ↦ ((Polynomial.degreeLTEquiv (ZMod 2) d).symm v).1)

/-- Membership in `degLTPolys d` characterizes elements of `Polynomial.degreeLT (ZMod 2) d`. -/
@[simp, grind =]
theorem mem_degLTPolys_iff {d : ℕ} {g : F2Poly} :
    g ∈ degLTPolys d ↔ g ∈ Polynomial.degreeLT (ZMod 2) d := by
  simp only [degLTPolys, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨by rintro ⟨v, rfl⟩; exact ((Polynomial.degreeLTEquiv (ZMod 2) d).symm v).2,
    fun hg ↦ ⟨Polynomial.degreeLTEquiv (ZMod 2) d ⟨g, hg⟩,
      congrArg Subtype.val ((Polynomial.degreeLTEquiv (ZMod 2) d).symm_apply_apply ⟨g, hg⟩)⟩⟩

/-- The **orthogonal multiplicity** $m(f)$ of a monic polynomial $f \in \mathbb{F}_2[T]$ of degree
$d \ge 1$: the number of $g \in \mathbb{F}_2[T]$ with $\deg g < d$, $\gcd(g, f) = 1$, and all
Euclidean continued-fraction partial quotients of $g / f$ of degree $1$ (and $0$ if $f$ is not
monic of positive degree). -/
noncomputable def orthoMultiplicity (f : F2Poly) : ℕ := by
  classical
  exact if f.Monic ∧ 1 ≤ f.natDegree then
    ((degLTPolys f.natDegree).filter
      (fun g ↦ IsCoprime g f ∧ AllEuclidPQsDegOne f g)).card
  else 0

/-- Definitional unfolding of `orthoMultiplicity`. -/
theorem orthoMultiplicity_def (f : F2Poly) [DecidablePred fun g ↦
      IsCoprime g f ∧ AllEuclidPQsDegOne f g] :
    orthoMultiplicity f =
      if f.Monic ∧ 1 ≤ f.natDegree then
        ((degLTPolys f.natDegree).filter
          (fun g ↦ IsCoprime g f ∧ AllEuclidPQsDegOne f g)).card
      else 0 := by
  classical
  unfold orthoMultiplicity
  congr!

/-- Characterization of `orthoMultiplicity` via continuant pairs `HasAllDegOnePartialQuotients`. -/
theorem orthoMultiplicity_eq_card_hasAllDegOnePartialQuotients (f : F2Poly)
    [DecidablePred fun g ↦ IsCoprime g f ∧ HasAllDegOnePartialQuotients f g] :
    orthoMultiplicity f =
      if f.Monic ∧ 1 ≤ f.natDegree then
        ((degLTPolys f.natDegree).filter
          (fun g ↦ IsCoprime g f ∧ HasAllDegOnePartialQuotients f g)).card
      else 0 := by
  classical
  rw [orthoMultiplicity_def]
  split_ifs with h
  · congr 1
    ext g
    simp only [Finset.mem_filter, mem_degLTPolys_iff, Polynomial.mem_degreeLT]
    refine and_congr_right fun hg_deg ↦ and_congr_right fun hcop ↦ ?_
    have hdeg_f : f.degree = (f.natDegree : WithBot ℕ) :=
      Polynomial.degree_eq_natDegree h.1.ne_zero
    exact (hasAllDegOnePartialQuotients_iff_euclid h.1 h.2 (hdeg_f ▸ hg_deg) hcop).symm
  · rfl

/-- When `f` is not monic or has degree `0`, `orthoMultiplicity f = 0`. -/
theorem orthoMultiplicity_of_not_monic_pos {f : F2Poly} (h : ¬(f.Monic ∧ 1 ≤ f.natDegree)) :
    orthoMultiplicity f = 0 := by
  classical
  simp [orthoMultiplicity, h]

/-- Word parameterization of orthogonal multiplicity: for monic `f` of degree `d ≥ 1`,
`orthoMultiplicity f` equals the number of words `w ∈ unitDegWords f.natDegree` with
`GenContFract.continuant w = f`. -/
theorem orthoMultiplicity_eq_card_unitDegWords {f : F2Poly} (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    orthoMultiplicity f =
      ((unitDegWords f.natDegree).filter (fun w ↦ GenContFract.continuant w = f)).card := by
  classical
  rw [orthoMultiplicity_eq_card_hasAllDegOnePartialQuotients]
  simp only [hf, hd, and_self, ↓reduceIte]
  symm
  refine Finset.card_bij (fun (w : List F2Poly) _ ↦ GenContFract.continuant w.tail) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, mem_unitDegWords_iff, mem_degLTPolys_iff] at hw ⊢
    obtain ⟨⟨hw_unit, hw_len⟩, hwf⟩ := hw
    have hw_ne : w ≠ [] := by rintro rfl; simp at hw_len; omega
    have hwt_unit : IsUnitDegWord w.tail := by
      cases w with
      | nil => exact absurd rfl hw_ne
      | cons a rest =>
        rw [isUnitDegWord_def] at hw_unit ⊢
        exact fun x hx ↦ hw_unit x (List.mem_cons_of_mem a hx)
    have hwt_mon := monic_continuant_of_isUnitDegWord hwt_unit
    have hwt_deg : (GenContFract.continuant w.tail).natDegree < f.natDegree := by
      rw [natDegree_continuant_of_isUnitDegWord hwt_unit, List.length_tail, hw_len]; omega
    refine ⟨Polynomial.mem_degreeLT.mpr ?_, ?_, (hasAllDegOnePartialQuotients_def _ _).mpr
      ⟨w, hw_unit, hwf, rfl⟩⟩
    · rw [Polynomial.degree_eq_natDegree hwt_mon.ne_zero, Nat.cast_lt]; exact hwt_deg
    · rw [← hwf]; exact isCoprime_continuant_tail_of_isUnitDegWord hw_ne
  · intro w₁ hw₁ w₂ hw₂ htail
    simp only [Finset.mem_filter, mem_unitDegWords_iff] at hw₁ hw₂
    exact eq_of_continuant_eq_of_isUnitDegWord hw₁.1.1 hw₂.1.1 (hw₁.2.trans hw₂.2.symm) htail
  · intro g hg
    simp only [Finset.mem_filter, mem_degLTPolys_iff] at hg
    obtain ⟨_, _, hg_pq⟩ := hg
    obtain ⟨w, hw_unit, hwf, hwg⟩ := (hasAllDegOnePartialQuotients_def _ _).mp hg_pq
    refine ⟨w, Finset.mem_filter.mpr ⟨mem_unitDegWords_iff.mpr ⟨hw_unit, ?_⟩, hwf⟩, hwg⟩
    rw [← natDegree_continuant_of_isUnitDegWord hw_unit, hwf]

/-- Degree-slice sum identity: for every `d ≥ 1`, the sum of `orthoMultiplicity f` over all monic
polynomials `f ∈ F2Poly` of degree `d` equals `2 ^ d`. -/
theorem sum_orthoMultiplicity_monicPolysOfNatDegree {d : ℕ} (hd : 1 ≤ d) :
    ∑ f ∈ Polynomial.monicPolysOfNatDegree (ZMod 2) d, orthoMultiplicity f = 2 ^ d := by
  classical
  have hmaps : ∀ w ∈ unitDegWords d,
      GenContFract.continuant w ∈ Polynomial.monicPolysOfNatDegree (ZMod 2) d := by
    intro w hw; obtain ⟨hw_unit, hw_len⟩ := mem_unitDegWords_iff.mp hw
    rw [Polynomial.mem_monicPolysOfNatDegree]
    exact ⟨monic_continuant_of_isUnitDegWord hw_unit,
      (natDegree_continuant_of_isUnitDegWord hw_unit).trans hw_len⟩
  calc ∑ f ∈ Polynomial.monicPolysOfNatDegree (ZMod 2) d, orthoMultiplicity f
      = ∑ f ∈ Polynomial.monicPolysOfNatDegree (ZMod 2) d,
          ((unitDegWords d).filter (fun w ↦ GenContFract.continuant w = f)).card := by
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        obtain ⟨hfm, hfd⟩ := (Polynomial.mem_monicPolysOfNatDegree d).mp hf
        rw [orthoMultiplicity_eq_card_unitDegWords hfm (hfd ▸ hd), hfd]
    _ = (unitDegWords d).card := (Finset.card_eq_sum_card_fiberwise hmaps).symm
    _ = 2 ^ d := card_unitDegWords d

/-- `omega0 f` (`ω₀(f)`) counts the distinct monic irreducible divisors `P ∣ f` in `F2Poly`
with `2 ≤ P.natDegree` (`0` at `f = 0`). -/
noncomputable def omega0 (f : F2Poly) : ℕ := by
  classical
  exact ((Polynomial.monicDivisors f).filter
    (fun P : F2Poly ↦ Irreducible P ∧ 2 ≤ P.natDegree)).card

/-- Definitional unfolding of `omega0`. -/
theorem omega0_def (f : F2Poly) [DecidablePred fun P : F2Poly ↦ Irreducible P ∧ 2 ≤ P.natDegree] :
    omega0 f =
      ((Polynomial.monicDivisors f).filter
        (fun P : F2Poly ↦ Irreducible P ∧ 2 ≤ P.natDegree)).card := by
  classical
  unfold omega0
  congr!

/-- `omega0 0 = 0`. -/
@[simp, grind =]
theorem omega0_zero : omega0 0 = 0 := by
  classical
  simp [omega0_def]

/-- `omega0 1 = 0`. -/
@[simp, grind =]
theorem omega0_one : omega0 1 = 0 := by
  classical
  rw [omega0_def, Polynomial.monicDivisors_one, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro P hP; rw [Finset.mem_singleton] at hP; subst hP
  exact fun h ↦ h.1.not_isUnit isUnit_one

/-- Associated polynomials have equal `omega0`. -/
theorem omega0_associated {f g : F2Poly} (h : Associated f g) : omega0 f = omega0 g := by
  classical
  rw [omega0_def, omega0_def, Polynomial.monicDivisors_associated h]

/-- Every unit polynomial has `omega0 u = 0`. -/
theorem omega0_of_isUnit {u : F2Poly} (hu : IsUnit u) : omega0 u = 0 :=
  (omega0_associated (associated_one_iff_isUnit.mpr hu)).trans omega0_one

/-- For a monic irreducible polynomial `P` and `1 ≤ k`, `omega0 (P ^ k)` equals `1` if
`2 ≤ P.natDegree` and `0` otherwise. -/
theorem omega0_prime_pow {P : F2Poly} (hPm : P.Monic) (hPi : Irreducible P) {k : ℕ} (hk : 1 ≤ k) :
    omega0 (P ^ k) = if 2 ≤ P.natDegree then 1 else 0 := by
  classical
  rw [omega0_def]
  have hfilt : (Polynomial.monicDivisors (P ^ k)).filter
      (fun Q : F2Poly ↦ Irreducible Q ∧ 2 ≤ Q.natDegree) =
      if 2 ≤ P.natDegree then {P} else ∅ := by
    ext Q
    rw [Finset.mem_filter, Polynomial.mem_monicDivisors_of_ne_zero (pow_ne_zero k hPm.ne_zero)]
    split_ifs with hdeg
    · simp only [Finset.mem_singleton]
      refine ⟨fun ⟨⟨hQm, hdvd⟩, hQi, _⟩ ↦ ?_, by
        rintro rfl; exact ⟨⟨hPm, dvd_pow_self _ (Nat.pos_iff_ne_zero.mp hk)⟩, hPi, hdeg⟩⟩
      exact Polynomial.eq_of_monic_of_associated hQm hPm
        ((hPi.dvd_iff.mp (hQi.prime.dvd_of_dvd_pow hdvd)).resolve_left hQi.not_isUnit).symm
    · simp only [Finset.notMem_empty, iff_false, not_and]
      intro ⟨hQm, hdvd⟩ hQi hQdeg
      have hQP := Polynomial.eq_of_monic_of_associated hQm hPm
        ((hPi.dvd_iff.mp (hQi.prime.dvd_of_dvd_pow hdvd)).resolve_left hQi.not_isUnit).symm
      exact hdeg (hQP ▸ hQdeg)
  rw [hfilt]; split_ifs <;> simp

/-- Additivity of `omega0` on coprime polynomials. -/
theorem omega0_mul_of_isCoprime {f g : F2Poly} (hfg : IsCoprime f g) :
    omega0 (f * g) = omega0 f + omega0 g := by
  classical
  by_cases hf : f = 0
  · subst hf; rw [zero_mul, omega0_zero, zero_add, omega0_of_isUnit (isCoprime_zero_left.mp hfg)]
  by_cases hg : g = 0
  · subst hg; rw [mul_zero, omega0_zero, add_zero, omega0_of_isUnit (isCoprime_zero_right.mp hfg)]
  rw [omega0_def, omega0_def, omega0_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext P
    simp only [Finset.mem_filter, Finset.mem_union,
      Polynomial.mem_monicDivisors_of_ne_zero (mul_ne_zero hf hg),
      Polynomial.mem_monicDivisors_of_ne_zero hf, Polynomial.mem_monicDivisors_of_ne_zero hg]
    constructor
    · rintro ⟨⟨hPm, hdvd⟩, hPi, hdeg⟩
      rcases hPi.prime.dvd_or_dvd hdvd with h1 | h2
      · exact Or.inl ⟨⟨hPm, h1⟩, hPi, hdeg⟩
      · exact Or.inr ⟨⟨hPm, h2⟩, hPi, hdeg⟩
    · rintro (⟨⟨hPm, h1⟩, hPi, hdeg⟩ | ⟨⟨hPm, h2⟩, hPi, hdeg⟩)
      · exact ⟨⟨hPm, dvd_mul_of_dvd_left h1 g⟩, hPi, hdeg⟩
      · exact ⟨⟨hPm, dvd_mul_of_dvd_right h2 f⟩, hPi, hdeg⟩
  · rw [Finset.disjoint_left]; intro P hP1 hP2
    simp only [Finset.mem_filter, Polynomial.mem_monicDivisors_of_ne_zero hf,
      Polynomial.mem_monicDivisors_of_ne_zero hg] at hP1 hP2
    exact hP1.2.1.not_isUnit (hfg.isUnit_of_dvd' hP1.1.2 hP2.1.2)

end Papers.arxiv_2610_02352
