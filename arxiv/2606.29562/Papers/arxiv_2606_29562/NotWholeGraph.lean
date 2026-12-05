module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "The QAOA on the ring of
   disagrees", arXiv:2606.29562, https://arxiv.org/abs/2606.29562. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29562.FreeFermion
public import Papers.arxiv_2606_29562.OptimalPolynomial

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# When the QAOA Cannot See the Whole Graph

This module proves the Parseval simplification and all §4 results of Kunal Marwaha,
*"The QAOA on the ring of disagrees"* (`main.tex`):

- `evenCycleLaurentObj_eq_one_sub_sum_sq`, `oddCycleLaurentObj_eq_one_sub_sum_sq`:
  unified Parseval identity for $n \ge 2p + 2$.
- **Claim (`main.tex` §4.1, L433 `\label{claim:qaoa_not_wholegraph_upper}`)**:
  `qaoa_not_wholegraph_upper`.
- **Claim (`main.tex` §4.2, L466 `\label{claim:qaoa_not_whole_graph_lower}`)**:
  `qaoa_not_whole_graph_lower`.
- **Fact (`main.tex` §4.3, L502 `\label{fact:scale_invariance}`)**:
  `qaoa_scale_invariance`.
-/

public section

namespace Papers.arxiv_2606_29562

open Complex Finset Polynomial
open scoped BigOperators ComplexConjugate LaurentPolynomial Polynomial

/-! ### 1. Amplitude Laurent polynomial structure and Parseval identity (`main.tex` §4) -/

/-- The odd-exponent support $\{2p+1, 2p-1, \dots, 1, -1, \dots, -(2p+1)\}$ of size $2p + 2$. -/
def oddSupport (p : ℕ) : Finset ℤ :=
  (Finset.range (2 * p + 2)).image (fun m : ℕ ↦ 2 * (p : ℤ) + 1 - 2 * (m : ℤ))

/-- Cardinality of `oddSupport p` is `2 * p + 2`. -/
theorem card_oddSupport (p : ℕ) : (oddSupport p).card = 2 * p + 2 := by
  rw [oddSupport, Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]

private lemma mem_oddSupport_iff {p : ℕ} {s : ℤ} :
    s ∈ oddSupport p ↔ -(2 * (p : ℤ) + 1) ≤ s ∧ s ≤ 2 * (p : ℤ) + 1 ∧ ¬ Even s := by
  rw [oddSupport, Finset.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [Finset.mem_range] at hm
    refine ⟨by omega, by omega, ?_⟩
    rintro ⟨k, hk⟩; omega
  · rintro ⟨hlo, hhi, hodd⟩
    have hrem : (2 * (p : ℤ) + 1 - s) % 2 = 0 := by
      rcases Int.even_or_odd s with hev | ⟨k, hk⟩
      · exact (hodd hev).elim
      · omega
    refine ⟨((2 * (p : ℤ) + 1 - s) / 2).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · omega

private lemma coeff_finset_sum {R ι : Type*} [CommRing R] (S : Finset ι)
    (g : ι → R[T;T⁻¹]) (j : ℤ) :
    (∑ s ∈ S, g s).coeff j = ∑ s ∈ S, (g s).coeff j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

private lemma lift_T (m : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℝ ℂ) (LaurentPolynomial.T m : ℝ[T;T⁻¹]) =
      (LaurentPolynomial.T m : ℂ[T;T⁻¹]) := by
  ext j
  change (algebraMap ℝ ℂ) ((LaurentPolynomial.T m : ℝ[T;T⁻¹]).coeff j) =
    (LaurentPolynomial.T m : ℂ[T;T⁻¹]).coeff j
  rw [LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
  split_ifs <;> simp

private lemma lift_C (r : ℝ) :
    AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℝ ℂ) (LaurentPolynomial.C r : ℝ[T;T⁻¹]) =
      (LaurentPolynomial.C (r : ℂ) : ℂ[T;T⁻¹]) := by
  ext j
  change (algebraMap ℝ ℂ) ((LaurentPolynomial.C r : ℝ[T;T⁻¹]).coeff j) =
    (LaurentPolynomial.C (r : ℂ) : ℂ[T;T⁻¹]).coeff j
  rw [← mul_one (LaurentPolynomial.C r), ← mul_one (LaurentPolynomial.C (r : ℂ)),
    ← LaurentPolynomial.T_zero, ← LaurentPolynomial.T_zero, coeff_C_mul, coeff_C_mul,
    LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
  split_ifs <;> simp

private lemma lift_invert (f : ℝ[T;T⁻¹]) :
    LaurentPolynomial.invert (AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℝ ℂ) f) =
      AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℝ ℂ) (LaurentPolynomial.invert f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, lift_C, lift_T, map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
      map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, map_mul, lift_C, lift_T]

private lemma invert_coeff_eq {R : Type*} [CommRing R] (f : R[T;T⁻¹]) (j : ℤ) :
    (LaurentPolynomial.invert f).coeff j = f.coeff (-j) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
      coeff_C_mul, coeff_C_mul, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
    by_cases h : -n = j
    · have h' : n = -j := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
    · have h' : n ≠ -j := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]

private lemma invert_invert_eq {R : Type*} [CommRing R] (f : R[T;T⁻¹]) :
    LaurentPolynomial.invert (LaurentPolynomial.invert f) = f := by
  ext j
  rw [invert_coeff_eq, invert_coeff_eq, neg_neg]

/-- The amplitude Laurent polynomial is self-inverse: $F^\# = F$ (`main.tex` L402). -/
theorem amplitudeLaurent_invert (A B : ℝ[T;T⁻¹]) :
    LaurentPolynomial.invert (amplitudeLaurent A B) = amplitudeLaurent A B := by
  rw [amplitudeLaurent_eq]
  simp only [map_mul, map_sub, map_add, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
    lift_invert, invert_invert_eq, neg_neg]
  ring

private lemma amplitudeLaurent_coeff_eq_zero_of_notMem {p : ℕ} (hp : 1 ≤ p)
    {AB : ℝ[T;T⁻¹] × ℝ[T;T⁻¹]} (hAB : AB ∈ laurentPairClass (2 * p - 1))
    {j : ℤ} (hj_not : j ∉ oddSupport p) :
    (amplitudeLaurent AB.1 AB.2).coeff j = 0 := by
  by_contra hj
  apply hj_not
  obtain ⟨hAd, hBd, hAp, hBp, _⟩ := mem_laurentPairClass_iff.mp hAB
  have hF := amplitudeLaurent_eq AB.1 AB.2
  have hcoeff_eq :
      (amplitudeLaurent AB.1 AB.2).coeff j =
        (2 : ℂ)⁻¹ *
          ((AB.1.coeff (j + 2) : ℂ) + (AB.1.coeff (2 - j) : ℂ) -
            Complex.I * (AB.2.coeff j : ℂ) - Complex.I * (AB.2.coeff (-j) : ℂ)) := by
    rw [hF, coeff_C_mul]
    congr 1
    simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.sub_apply,
      Finsupp.add_apply, coeff_T_mul, coeff_C_mul]
    have hlift : ∀ (f : ℝ[T;T⁻¹]) (m : ℤ),
        (AddMonoidAlgebra.mapRingHom ℤ (algebraMap ℝ ℂ) f).coeff m = (f.coeff m : ℂ) :=
      fun _ _ ↦ rfl
    rw [hlift, hlift, hlift, hlift, invert_coeff_eq, invert_coeff_eq]
    have h1 : j - (-2) = j + 2 := by omega
    have h2 : -(j - 2) = 2 - j := by omega
    rw [h1, h2]
  rw [hcoeff_eq] at hj
  have hne : AB.1.coeff (j + 2) ≠ 0 ∨ AB.1.coeff (2 - j) ≠ 0 ∨
      AB.2.coeff j ≠ 0 ∨ AB.2.coeff (-j) ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨h1, h2, h3, h4⟩
    apply hj
    rw [h1, h2, h3, h4]
    simp
  rw [mem_oddSupport_iff]
  have hpar_odd : ∀ {f : ℝ[T;T⁻¹]} {m : ℤ},
      HasLaurentParity (2 * p - 1) f → f.coeff m ≠ 0 → ¬ Even m := by
    intro f m hf hm hev
    obtain ⟨k, hk⟩ := (hasLaurentParity_iff.mp hf) m hm
    obtain ⟨l, hl⟩ := hev
    omega
  have hdeg_bound : ∀ {f : ℝ[T;T⁻¹]} {m : ℤ},
      laurentDegree f ≤ 2 * p - 1 → f.coeff m ≠ 0 → m.natAbs ≤ 2 * p - 1 := by
    intro f m hf hm
    by_contra hgt
    exact hm ((laurentDegree_le_iff.mp hf) m (by omega))
  rcases hne with h1 | h2 | h3 | h4
  · have hd := hdeg_bound hAd h1
    have ho := hpar_odd hAp h1
    refine ⟨by omega, by omega, fun ⟨l, hl⟩ ↦ ho ⟨l + 1, by omega⟩⟩
  · have hd := hdeg_bound hAd h2
    have ho := hpar_odd hAp h2
    refine ⟨by omega, by omega, fun ⟨l, hl⟩ ↦ ho ⟨1 - l, by omega⟩⟩
  · have hd := hdeg_bound hBd h3
    have ho := hpar_odd hBp h3
    exact ⟨by omega, by omega, ho⟩
  · have hd := hdeg_bound hBd h4
    have ho := hpar_odd hBp h4
    refine ⟨by omega, by omega, fun ⟨l, hl⟩ ↦ ho ⟨-l, by omega⟩⟩

private lemma eval₂_laurent_eq_sum (F : ℂ[T;T⁻¹]) (S : Finset ℤ)
    (hS : ∀ j, j ∉ S → F.coeff j = 0) (z : ℂˣ) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) z F =
      ∑ s ∈ S, F.coeff s * ((z ^ s : ℂˣ) : ℂ) := by
  have hF_eq : F = ∑ s ∈ S, LaurentPolynomial.C (F.coeff s) * LaurentPolynomial.T s := by
    ext j
    rw [coeff_finset_sum]
    simp_rw [coeff_C_mul, LaurentPolynomial.T_apply]
    by_cases hj : j ∈ S
    · rw [Finset.sum_eq_single j]
      · simp
      · intro s _ hsj; simp [hsj]
      · intro h; exact (h hj).elim
    · rw [hS j hj, Finset.sum_eq_zero]
      intro s hs
      have hsj : s ≠ j := fun h ↦ hj (h ▸ hs)
      simp [hsj]
  conv_lhs => rw [hF_eq]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, RingHom.id_apply]

/-- Expansion of `amplitudeVal` over `oddSupport p` (`main.tex` L404). -/
theorem amplitudeVal_eq_sum_oddSupport {p : ℕ} (hp : 1 ≤ p)
    {AB : ℝ[T;T⁻¹] × ℝ[T;T⁻¹]} (hAB : AB ∈ laurentPairClass (2 * p - 1)) (z : ℂˣ) :
    amplitudeVal AB.1 AB.2 z =
      ∑ s ∈ oddSupport p, (amplitudeLaurent AB.1 AB.2).coeff s * ((z ^ s : ℂˣ) : ℂ) := by
  rw [← eval₂_amplitudeLaurent,
    eval₂_laurent_eq_sum _ _ (fun _ hj ↦ amplitudeLaurent_coeff_eq_zero_of_notMem hp hAB hj)]

/-- At $z = 1$ ($\theta = 0$), every $(A, B) \in \mathcal{S}_r$ satisfies $|F(1)|^2 = 1$
(`main.tex` L450). -/
theorem norm_sq_amplitudeVal_one {r : ℕ} {AB : ℝ[T;T⁻¹] × ℝ[T;T⁻¹]}
    (hAB : AB ∈ laurentPairClass r) :
    ‖amplitudeVal AB.1 AB.2 1‖ ^ 2 = 1 := by
  obtain ⟨_, _, _, _, hnorm⟩ := mem_laurentPairClass_iff.mp hAB
  have h1 : halfAngleUnit 0 = 1 := by
    ext; rw [halfAngleUnit_val]; simp
  have hinv_one : ∀ f : ℝ[T;T⁻¹],
      evalLaurentC (LaurentPolynomial.invert f) 1 = evalLaurentC f 1 := by
    intro f
    rw [evalLaurentC_eq, evalLaurentC_eq]
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T n a =>
      simp only [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
        LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, one_zpow]
  have hreal : ∀ f : ℝ[T;T⁻¹],
      evalLaurentC f 1 = (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ) f : ℂ) := by
    intro f
    rw [evalLaurentC_eq]
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, Complex.ofReal_add]
    | C_mul_T n a =>
      simp only [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, one_zpow,
        Units.val_one, mul_one, RingHom.id_apply]
      rfl
  have hev_inv : ∀ f : ℝ[T;T⁻¹],
      LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ) (LaurentPolynomial.invert f) =
        LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ) f := by
    intro f
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T n a =>
      simp only [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
        LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, one_zpow]
  have hsum_sq : (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ) AB.1) ^ 2 +
      (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ) AB.2) ^ 2 = 1 := by
    have h := congr_arg (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ)) hnorm
    simp only [map_add, map_mul, map_one, hev_inv] at h
    linarith [sq (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ) AB.1),
      sq (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ) AB.2)]
  have hF1 : amplitudeVal AB.1 AB.2 1 =
      (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ) AB.1 : ℂ) -
        Complex.I * (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ) AB.2 : ℂ) := by
    rw [amplitudeVal_eq, one_zpow, one_zpow, Units.val_one, one_mul, one_mul,
      hinv_one, hinv_one, hreal, hreal]
    ring
  rw [hF1]
  have hnorm_sq : ‖(LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ) AB.1 : ℂ) -
      Complex.I * (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ) AB.2 : ℂ)‖ ^ 2 =
      (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ) AB.1) ^ 2 +
        (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ) AB.2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    ring
  rw [hnorm_sq, hsum_sq]

/-- Symmetry $|F(e^{i(2\pi - \theta)/2})|^2 = |F(e^{i\theta/2})|^2$ for any
$(A, B) \in \mathcal{S}_{2p-1}$. -/
theorem norm_sq_amplitudeVal_two_pi_sub {p : ℕ} (hp : 1 ≤ p)
    {AB : ℝ[T;T⁻¹] × ℝ[T;T⁻¹]} (hAB : AB ∈ laurentPairClass (2 * p - 1)) (θ : ℝ) :
    ‖amplitudeVal AB.1 AB.2 (halfAngleUnit (2 * Real.pi - θ))‖ ^ 2 =
      ‖amplitudeVal AB.1 AB.2 (halfAngleUnit θ)‖ ^ 2 := by
  have hz : (halfAngleUnit (2 * Real.pi - θ) : ℂ) = -(((halfAngleUnit θ)⁻¹ : ℂˣ) : ℂ) := by
    rw [halfAngleUnit_val, Units.val_inv_eq_inv_val, halfAngleUnit_inv_val]
    have harg : Complex.I * (((2 * Real.pi - θ) / 2 : ℝ) : ℂ) =
        Complex.I * Real.pi + (-Complex.I * ((θ / 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [harg, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    ring
  have hval : amplitudeVal AB.1 AB.2 (halfAngleUnit (2 * Real.pi - θ)) =
      -amplitudeVal AB.1 AB.2 (halfAngleUnit θ) := by
    rw [amplitudeVal_eq_sum_oddSupport hp hAB, amplitudeVal_eq_sum_oddSupport hp hAB,
      ← Finset.sum_neg_distrib]
    have hbij : ∑ s ∈ oddSupport p,
          (amplitudeLaurent AB.1 AB.2).coeff s *
            (((halfAngleUnit (2 * Real.pi - θ)) ^ s : ℂˣ) : ℂ) =
        ∑ s ∈ oddSupport p,
          -((amplitudeLaurent AB.1 AB.2).coeff (-s) * (((halfAngleUnit θ) ^ (-s) : ℂˣ) : ℂ)) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hodd := (mem_oddSupport_iff.mp hs).2.2
      have hcoeff_sym : (amplitudeLaurent AB.1 AB.2).coeff (-s) =
          (amplitudeLaurent AB.1 AB.2).coeff s := by
        rw [← invert_coeff_eq, amplitudeLaurent_invert]
      have hzpow : (((halfAngleUnit (2 * Real.pi - θ)) ^ s : ℂˣ) : ℂ) =
          -(((halfAngleUnit θ) ^ (-s) : ℂˣ) : ℂ) := by
        rw [Units.val_zpow_eq_zpow_val, hz, Units.val_zpow_eq_zpow_val,
          Units.val_inv_eq_inv_val]
        rcases Int.even_or_odd s with hev | ⟨k, rfl⟩
        · exact (hodd hev).elim
        · have hneg : (-((halfAngleUnit θ : ℂ)⁻¹)) ^ (2 * k + 1) =
              -((halfAngleUnit θ : ℂ)⁻¹ ^ (2 * k + 1)) := by
            rw [zpow_add_one₀ (neg_ne_zero.mpr (inv_ne_zero (halfAngleUnit θ).ne_zero)),
              zpow_add_one₀ (inv_ne_zero (halfAngleUnit θ).ne_zero),
              zpow_mul, zpow_mul, zpow_two, zpow_two, neg_mul_neg]
            ring
          rw [hneg, inv_zpow', zpow_neg]
      rw [hcoeff_sym, hzpow, mul_neg]
    rw [hbij]
    refine Finset.sum_bij (fun s _ ↦ -s) ?_ ?_ ?_ ?_
    · intro s hs
      rw [mem_oddSupport_iff] at hs ⊢
      refine ⟨by omega, by omega, fun ⟨k, hk⟩ ↦ hs.2.2 ⟨-k, by omega⟩⟩
    · intro a _ b _ h; omega
    · intro s hs
      refine ⟨-s, ?_, neg_neg s⟩
      rw [mem_oddSupport_iff] at hs ⊢
      refine ⟨by omega, by omega, fun ⟨k, hk⟩ ↦ hs.2.2 ⟨-k, by omega⟩⟩
    · intro s _; rfl
  rw [hval, norm_neg]

/-- Unified Parseval identity for ALL $N \ge 2p + 2$ and any shift $\phi_0 \in \mathbb{R}$:
$$\frac{1}{N} \sum_{j=0}^{N-1} \left|F\left(e^{i(\phi_0 + \pi j / N)}\right)\right|^2
  = \sum_{s \in \mathrm{oddSupport}\ p} |c_s|^2.$$
Covers both even cycles ($N = 2k$, $\phi_0 = \pi/(4k)$) and odd cycles ($N = 2k+1$, $\phi_0 = 0$)
(`main.tex` §4, L427 & §4.3, L502). -/
theorem avg_norm_sq_amplitudeVal_eq_sum_sq {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p + 2 ≤ N)
    {AB : ℝ[T;T⁻¹] × ℝ[T;T⁻¹]} (hAB : AB ∈ laurentPairClass (2 * p - 1)) (φ₀ : ℝ) :
    (1 / (N : ℝ)) * ∑ j : Fin N,
        ‖amplitudeVal AB.1 AB.2
          (halfAngleUnit (2 * φ₀ + 2 * Real.pi * (j.val : ℝ) / (N : ℝ)))‖ ^ 2 =
      ∑ s ∈ oddSupport p, ‖(amplitudeLaurent AB.1 AB.2).coeff s‖ ^ 2 := by
  let F := amplitudeLaurent AB.1 AB.2
  let z : Fin N → ℂˣ := fun j ↦ halfAngleUnit (2 * φ₀ + 2 * Real.pi * (j.val : ℝ) / (N : ℝ))
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hN0R : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  suffices hC :
      ∑ j : Fin N, (‖amplitudeVal AB.1 AB.2 (z j)‖ ^ 2 : ℂ) =
        (N : ℂ) * ∑ s ∈ oddSupport p, (‖F.coeff s‖ ^ 2 : ℂ) by
    have hR : ∑ j : Fin N, ‖amplitudeVal AB.1 AB.2 (z j)‖ ^ 2 =
        (N : ℝ) * ∑ s ∈ oddSupport p, ‖F.coeff s‖ ^ 2 := by
      apply Complex.ofReal_injective
      push_cast
      exact hC
    rw [hR]
    field_simp [hN0R]
    rfl
  have hnorm_expand : ∀ j : Fin N,
      (‖amplitudeVal AB.1 AB.2 (z j)‖ ^ 2 : ℂ) =
        ∑ s ∈ oddSupport p, ∑ t ∈ oddSupport p,
          (F.coeff s * conj (F.coeff t)) * (((z j) ^ (s - t) : ℂˣ) : ℂ) := by
    intro j
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      amplitudeVal_eq_sum_oddSupport hp hAB (z j), map_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro t _
    rw [map_mul]
    have hconj_z : conj (((z j) ^ t : ℂˣ) : ℂ) = (((z j) ^ (-t) : ℂˣ) : ℂ) := by
      rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀, zpow_neg]
      dsimp only [z]
      rw [halfAngleUnit_val, ← Complex.exp_conj, ← inv_zpow, ← Complex.exp_neg]
      congr 2; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    rw [hconj_z]
    have hzmul : (((z j) ^ s : ℂˣ) : ℂ) * (((z j) ^ (-t) : ℂˣ) : ℂ) =
        (((z j) ^ (s - t) : ℂˣ) : ℂ) := by
      rw [← Units.val_mul, ← zpow_add, sub_eq_add_neg]
    rw [← hzmul]; ring
  simp_rw [hnorm_expand]
  rw [Finset.sum_comm]
  have hinner : ∀ s ∈ oddSupport p,
      ∑ j : Fin N, ∑ t ∈ oddSupport p,
          (F.coeff s * conj (F.coeff t)) * (((z j) ^ (s - t) : ℂˣ) : ℂ) =
        (N : ℂ) * (‖F.coeff s‖ ^ 2 : ℂ) := by
    intro s hs
    rw [Finset.sum_comm, Finset.sum_eq_single s]
    · simp only [sub_self, zpow_zero, Units.val_one, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    · intro t ht hts
      rw [← Finset.mul_sum]
      suffices h0 : ∑ j : Fin N, (((z j) ^ (s - t) : ℂˣ) : ℂ) = 0 by rw [h0, mul_zero]
      have hs_mem := mem_oddSupport_iff.mp hs
      have ht_mem := mem_oddSupport_iff.mp ht
      have hdiff_even : Even (s - t) := by
        rcases Int.even_or_odd s with he | ⟨a, ha⟩
        · exact (hs_mem.2.2 he).elim
        · rcases Int.even_or_odd t with he' | ⟨b, hb⟩
          · exact (ht_mem.2.2 he').elim
          · exact ⟨a - b, by omega⟩
      obtain ⟨d, hd⟩ := hdiff_even
      have hd_ne : d ≠ 0 := by intro h0; apply hts; omega
      have hd_abs : |d| < (N : ℤ) := by rw [abs_lt]; constructor <;> omega
      have hndvd : ¬ ((N : ℤ) ∣ d) := by
        rintro ⟨q, hq⟩
        rcases lt_trichotomy q 0 with hqneg | rfl | hqpos
        · have : (N : ℤ) * q ≤ -(N : ℤ) := by nlinarith
          rw [abs_lt] at hd_abs; omega
        · rw [mul_zero] at hq; exact hd_ne hq
        · have : (N : ℤ) ≤ (N : ℤ) * q := by nlinarith
          rw [abs_lt] at hd_abs; omega
      have hfac : ∀ j : Fin N,
          (((z j) ^ (s - t) : ℂˣ) : ℂ) =
            Complex.exp (Complex.I * ((2 * φ₀ * (d : ℝ) : ℝ) : ℂ)) *
              Complex.exp (Complex.I *
                ((2 * Real.pi * (d : ℝ) / (N : ℝ) * (j.val : ℝ) : ℝ) : ℂ)) := by
        intro j
        rw [Units.val_zpow_eq_zpow_val]
        dsimp only [z]
        rw [halfAngleUnit_val, ← Complex.exp_int_mul, ← Complex.exp_add]
        congr 1
        have hst : ((s - t : ℤ) : ℂ) = 2 * (d : ℂ) := by
          exact_mod_cast (show s - t = 2 * d by omega)
        rw [hst]
        push_cast
        field_simp [hN0]
      simp_rw [hfac, ← Finset.mul_sum]
      rw [sum_exp_nat_mul_eq_zero (by omega) hndvd, mul_zero]
    · intro h; exact (h hs).elim
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

/-- When $p < k$ ($n = 2k \ge 2p + 2$), `evenCycleLaurentObj k AB` reduces to
$1 - \sum_{s \in \mathrm{oddSupport}\ p} |c_s|^2$ (`main.tex` §4, L427). -/
theorem evenCycleLaurentObj_eq_one_sub_sum_sq {k p : ℕ} (hp : 1 ≤ p) (hpk : p < k)
    {AB : ℝ[T;T⁻¹] × ℝ[T;T⁻¹]} (hAB : AB ∈ laurentPairClass (2 * p - 1)) :
    evenCycleLaurentObj k AB =
      1 - ∑ s ∈ oddSupport p, ‖(amplitudeLaurent AB.1 AB.2).coeff s‖ ^ 2 := by
  have hk : 1 ≤ k := by omega
  rw [evenCycleLaurentObj_eq_amplitudeVal hk,
    ← avg_norm_sq_amplitudeVal_eq_sum_sq hp (N := 2 * k) (by omega) hAB
      (Real.pi / (4 * (k : ℝ)))]
  congr 1
  let f : Fin (2 * k) → ℝ := fun j ↦
    ‖amplitudeVal AB.1 AB.2
      (halfAngleUnit (2 * (Real.pi / (4 * (k : ℝ))) +
        2 * Real.pi * (j.val : ℝ) / ((2 * k : ℕ) : ℝ)))‖ ^ 2
  change (1 / (k : ℝ)) * ∑ j : Fin k, _ = (1 / ((2 * k : ℕ) : ℝ)) * ∑ j : Fin (2 * k), f j
  have hsplit : ∑ j : Fin (2 * k), f j =
      ∑ m : Fin k, (f ⟨m.val, by omega⟩ + f ⟨2 * k - 1 - m.val, by omega⟩) := by
    let embL : Fin k → Fin (2 * k) := fun m ↦ ⟨m.val, by omega⟩
    let embR : Fin k → Fin (2 * k) := fun m ↦ ⟨2 * k - 1 - m.val, by omega⟩
    change ∑ r : Fin (2 * k), f r = ∑ m : Fin k, (f (embL m) + f (embR m))
    rw [Finset.sum_add_distrib]
    have hu : (Finset.univ : Finset (Fin (2 * k))) =
        Finset.univ.image embL ∪ Finset.univ.image embR := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      by_cases hr : r.val < k
      · left; exact ⟨⟨r.val, hr⟩, by ext; rfl⟩
      · right; exact ⟨⟨2 * k - 1 - r.val, by omega⟩, by ext; dsimp only [embR]; omega⟩
    have hdj : Disjoint (Finset.univ.image embL) (Finset.univ.image embR) := by
      rw [Finset.disjoint_left]
      rintro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, _, hb⟩
      have hv := congr_arg Fin.val hb; dsimp only [embL, embR] at hv; omega
    have hinjL : Function.Injective embL := fun a b h ↦ by
      have hv := congr_arg Fin.val h; dsimp only [embL] at hv; exact Fin.ext hv
    have hinjR : Function.Injective embR := fun a b h ↦ by
      have hv := congr_arg Fin.val h; dsimp only [embR] at hv; exact Fin.ext (by omega)
    rw [hu, Finset.sum_union hdj, Finset.sum_image (fun a _ b _ h ↦ hinjL h),
      Finset.sum_image (fun a _ b _ h ↦ hinjR h)]
  rw [hsplit]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hpair : ∀ m : Fin k,
      f ⟨m.val, by omega⟩ + f ⟨2 * k - 1 - m.val, by omega⟩ =
        2 * ‖amplitudeVal AB.1 AB.2
          (halfAngleUnit (Real.pi * (2 * (m.val : ℝ) + 1) / (2 * (k : ℝ))))‖ ^ 2 := by
    intro m
    have hL : 2 * (Real.pi / (4 * (k : ℝ))) + 2 * Real.pi * (m.val : ℝ) / ((2 * k : ℕ) : ℝ) =
        Real.pi * (2 * (m.val : ℝ) + 1) / (2 * (k : ℝ)) := by
      push_cast; field_simp [hk0]; ring
    have hR : 2 * (Real.pi / (4 * (k : ℝ))) +
        2 * Real.pi * ((2 * k - 1 - m.val : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) =
        2 * Real.pi - Real.pi * (2 * (m.val : ℝ) + 1) / (2 * (k : ℝ)) := by
      have hcast : ((2 * k - 1 - m.val : ℕ) : ℝ) = 2 * (k : ℝ) - 1 - (m.val : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]; push_cast; field_simp [hk0]; ring
    dsimp only [f]
    rw [hL, hR, norm_sq_amplitudeVal_two_pi_sub hp hAB]
    ring
  simp_rw [hpair, ← Finset.mul_sum]
  set S := ∑ m : Fin k, ‖amplitudeVal AB.1 AB.2
    (halfAngleUnit (Real.pi * (2 * (m.val : ℝ) + 1) / (2 * (k : ℝ))))‖ ^ 2
  push_cast
  field_simp [hk0]

/-- When $p < k$ ($n = 2k + 1 \ge 2p + 2$), `oddCycleLaurentObj k AB` reduces to the exact same
Parseval sum $1 - \sum_{s \in \mathrm{oddSupport}\ p} |c_s|^2$. -/
theorem oddCycleLaurentObj_eq_one_sub_sum_sq {k p : ℕ} (hp : 1 ≤ p) (hpk : p < k)
    {AB : ℝ[T;T⁻¹] × ℝ[T;T⁻¹]} (hAB : AB ∈ laurentPairClass (2 * p - 1)) :
    oddCycleLaurentObj k AB =
      1 - ∑ s ∈ oddSupport p, ‖(amplitudeLaurent AB.1 AB.2).coeff s‖ ^ 2 := by
  rw [oddCycleLaurentObj_eq_amplitudeVal k,
    ← avg_norm_sq_amplitudeVal_eq_sum_sq hp (N := 2 * k + 1) (by omega) hAB 0]
  let f : Fin (2 * k + 1) → ℝ := fun j ↦
    ‖amplitudeVal AB.1 AB.2
      (halfAngleUnit (2 * (0 : ℝ) + 2 * Real.pi * (j.val : ℝ) / ((2 * k + 1 : ℕ) : ℝ)))‖ ^ 2
  change _ = 1 - (1 / ((2 * k + 1 : ℕ) : ℝ)) * ∑ j : Fin (2 * k + 1), f j
  have hsplit : ∑ j : Fin (2 * k + 1), f j =
      f ⟨0, by omega⟩ +
        ∑ m : Fin k, (f ⟨m.val + 1, by omega⟩ + f ⟨2 * k - m.val, by omega⟩) := by
    let m0 : Fin (2 * k + 1) := ⟨0, by omega⟩
    let embL : Fin k → Fin (2 * k + 1) := fun m ↦ ⟨m.val + 1, by omega⟩
    let embR : Fin k → Fin (2 * k + 1) := fun m ↦ ⟨2 * k - m.val, by omega⟩
    change ∑ r : Fin (2 * k + 1), f r = f m0 + ∑ m : Fin k, (f (embL m) + f (embR m))
    rw [Finset.sum_add_distrib]
    have hu : (Finset.univ : Finset (Fin (2 * k + 1))) =
        insert m0 (Finset.univ.image embL ∪ Finset.univ.image embR) := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_image, true_and,
        true_iff]
      by_cases hr0 : r.val = 0
      · left; ext; exact hr0
      · right
        by_cases hrk : r.val ≤ k
        · left; exact ⟨⟨r.val - 1, by omega⟩, by ext; dsimp only [embL]; omega⟩
        · right; exact ⟨⟨2 * k - r.val, by omega⟩, by ext; dsimp only [embR]; omega⟩
    have hm0_not : m0 ∉ Finset.univ.image embL ∪ Finset.univ.image embR := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, ha⟩; have hv := congr_arg Fin.val ha; dsimp only [embL, m0] at hv; omega
      · rintro ⟨a, ha⟩; have hv := congr_arg Fin.val ha; dsimp only [embR, m0] at hv; omega
    have hdj : Disjoint (Finset.univ.image embL) (Finset.univ.image embR) := by
      rw [Finset.disjoint_left]
      rintro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, _, hb⟩
      have hv := congr_arg Fin.val hb; dsimp only [embL, embR] at hv; omega
    have hinjL : Function.Injective embL := fun a b h ↦ by
      have hv := congr_arg Fin.val h; dsimp only [embL] at hv; exact Fin.ext (by omega)
    have hinjR : Function.Injective embR := fun a b h ↦ by
      have hv := congr_arg Fin.val h; dsimp only [embR] at hv; exact Fin.ext (by omega)
    rw [hu, Finset.sum_insert hm0_not, Finset.sum_union hdj,
      Finset.sum_image (fun a _ b _ h ↦ hinjL h), Finset.sum_image (fun a _ b _ h ↦ hinjR h)]
  rw [hsplit]
  have hf0 : f ⟨0, by omega⟩ = 1 := by
    dsimp only [f]
    have h0 : 2 * (0 : ℝ) + 2 * Real.pi * ((0 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) = 0 := by simp
    have hu0 : halfAngleUnit 0 = 1 := by ext; rw [halfAngleUnit_val]; simp
    rw [h0, hu0]
    exact norm_sq_amplitudeVal_one hAB
  have hk0 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hpair : ∀ m : Fin k,
      f ⟨m.val + 1, by omega⟩ + f ⟨2 * k - m.val, by omega⟩ =
        2 * ‖amplitudeVal AB.1 AB.2
          (halfAngleUnit (Real.pi * (2 * ((m.val : ℝ) + 1)) / (2 * (k : ℝ) + 1)))‖ ^ 2 := by
    intro m
    have hL : 2 * (0 : ℝ) + 2 * Real.pi * ((m.val + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) =
        Real.pi * (2 * ((m.val : ℝ) + 1)) / (2 * (k : ℝ) + 1) := by
      push_cast; field_simp [hk0]; ring
    have hR : 2 * (0 : ℝ) + 2 * Real.pi * ((2 * k - m.val : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) =
        2 * Real.pi - Real.pi * (2 * ((m.val : ℝ) + 1)) / (2 * (k : ℝ) + 1) := by
      have hcast : ((2 * k - m.val : ℕ) : ℝ) = 2 * (k : ℝ) - (m.val : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]; push_cast; field_simp [hk0]; ring
    dsimp only [f]
    rw [hL, hR, norm_sq_amplitudeVal_two_pi_sub hp hAB]
    ring
  rw [hf0]
  simp_rw [hpair, ← Finset.mul_sum]
  set S := ∑ m : Fin k, ‖amplitudeVal AB.1 AB.2
    (halfAngleUnit (Real.pi * (2 * ((m.val : ℝ) + 1)) / (2 * (k : ℝ) + 1)))‖ ^ 2
  push_cast
  field_simp [hk0]
  ring

/-! ### 2. When the QAOA cannot see the whole graph (`main.tex` §4) -/

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have hterm : ∀ i j, (f i - f j) ^ 2 = f i ^ 2 - 2 * (f i * f j) + f j ^ 2 := fun i j ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- **Claim (`main.tex` §4.1, L433 `\label{claim:qaoa_not_wholegraph_upper}`)**:
Suppose $n = 2k$. For any $k > p \ge 0$ and any depth-$p$ QAOA angles $(\vec{\gamma}, \vec{\beta})$,
$$\frac{1}{2k} \bra{\vec{\gamma}, \vec{\beta}} H_C \ket{\vec{\gamma}, \vec{\beta}}
  \le \frac{2p + 1}{2p + 2}.$$ -/
theorem qaoa_not_wholegraph_upper {k p : ℕ} (hpk : p < k) (γ β : Fin p → ℝ) :
    qaoaRatio (2 * k) p γ β ≤ (2 * (p : ℝ) + 1) / (2 * (p : ℝ) + 2) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [qaoaRatio_zero (by omega)]
    norm_num
  · have hmem : qaoaRatio (2 * k) p γ β ∈
        evenCycleLaurentObj k '' laurentPairClass (2 * p - 1) := by
      rw [← qaoa_even_cycle_range_eq_laurent (by omega) hp]
      exact ⟨(γ, β), rfl⟩
    obtain ⟨AB, hAB, hEq⟩ := hmem
    rw [← hEq, evenCycleLaurentObj_eq_one_sub_sum_sq hp hpk hAB]
    have hF1 : ‖∑ s ∈ oddSupport p, (amplitudeLaurent AB.1 AB.2).coeff s‖ ^ 2 = 1 := by
      have h1 := norm_sq_amplitudeVal_one hAB
      rw [amplitudeVal_eq_sum_oddSupport hp hAB 1] at h1
      simpa using h1
    have hcs : (1 : ℝ) ≤ (2 * (p : ℝ) + 2) *
        ∑ s ∈ oddSupport p, ‖(amplitudeLaurent AB.1 AB.2).coeff s‖ ^ 2 := by
      calc
        (1 : ℝ) = ‖∑ s ∈ oddSupport p, (amplitudeLaurent AB.1 AB.2).coeff s‖ ^ 2 := hF1.symm
        _ ≤ (∑ s ∈ oddSupport p, ‖(amplitudeLaurent AB.1 AB.2).coeff s‖) ^ 2 := by
            gcongr
            exact norm_sum_le _ _
        _ ≤ ((oddSupport p).card : ℝ) *
              ∑ s ∈ oddSupport p, ‖(amplitudeLaurent AB.1 AB.2).coeff s‖ ^ 2 :=
            sq_sum_le_card_mul_sum_sq _ _
        _ = (2 * (p : ℝ) + 2) *
              ∑ s ∈ oddSupport p, ‖(amplitudeLaurent AB.1 AB.2).coeff s‖ ^ 2 := by
            rw [card_oddSupport]; push_cast; ring
    have hpos : (0 : ℝ) < 2 * (p : ℝ) + 2 := by positivity
    have hge : 1 / (2 * (p : ℝ) + 2) ≤
        ∑ s ∈ oddSupport p, ‖(amplitudeLaurent AB.1 AB.2).coeff s‖ ^ 2 := by
      rw [div_le_iff₀ hpos]; linarith
    have hsub : 1 - 1 / (2 * (p : ℝ) + 2) = (2 * (p : ℝ) + 1) / (2 * (p : ℝ) + 2) := by
      field_simp [hpos.ne']; ring
    linarith

/-- Evaluation $U_p(1) = p + 1$ for Chebyshev polynomials of the second kind. -/
theorem chebyshevU_eval_one (p : ℕ) :
    (Polynomial.Chebyshev.U ℝ (p : ℤ)).eval 1 = (p : ℝ) + 1 := by
  suffices h :
      (Polynomial.Chebyshev.U ℝ (p : ℤ)).eval 1 = (p : ℝ) + 1 ∧
      (Polynomial.Chebyshev.U ℝ ((p : ℤ) - 1)).eval 1 = (p : ℝ) from h.1
  induction p with
  | zero => simp [Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_neg_one]
  | succ p ih =>
    have hrec := Polynomial.Chebyshev.U_add_one (R := ℝ) (p : ℤ)
    refine ⟨?_, ?_⟩
    · have hcast : ((p + 1 : ℕ) : ℤ) = (p : ℤ) + 1 := by omega
      rw [hcast, hrec]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        ih.1, ih.2]
      push_cast; ring
    · have hsub : ((p + 1 : ℕ) : ℤ) - 1 = (p : ℤ) := by omega
      rw [hsub, ih.1]; push_cast; ring

/-- Degree and leading coefficient of $U_p$: $\deg U_p = p$ and leading coefficient $2^p$. -/
theorem chebyshevU_natDegree_and_lc (p : ℕ) :
    (Polynomial.Chebyshev.U ℝ (p : ℤ)).natDegree = p ∧
    (Polynomial.Chebyshev.U ℝ (p : ℤ)).leadingCoeff = (2 : ℝ) ^ p := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    match p with
    | 0 => simp [Polynomial.Chebyshev.U_zero]
    | 1 =>
      have hU1 : Polynomial.Chebyshev.U ℝ (1 : ℤ) = Polynomial.C (2 : ℝ) * Polynomial.X := by
        have h := Polynomial.Chebyshev.U_add_one (R := ℝ) (0 : ℤ)
        simp only [zero_add, zero_sub, Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_neg_one,
          mul_one, sub_zero] at h
        rw [h]; rfl
      rw [Nat.cast_one, hU1, Polynomial.natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0),
        Polynomial.natDegree_X, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_X, mul_one, pow_one]
      exact ⟨rfl, rfl⟩
    | q + 2 =>
      have hrec := Polynomial.Chebyshev.U_add_one (R := ℝ) ((q + 1 : ℕ) : ℤ)
      have hcast1 : ((q + 2 : ℕ) : ℤ) = ((q + 1 : ℕ) : ℤ) + 1 := by omega
      have hcast2 : ((q + 1 : ℕ) : ℤ) - 1 = (q : ℤ) := by omega
      rw [hcast1, hrec, hcast2]
      obtain ⟨hd1, hlc1⟩ := ih (q + 1) (by omega)
      obtain ⟨hd0, _⟩ := ih q (by omega)
      have hU1_ne : Polynomial.Chebyshev.U ℝ ((q + 1 : ℕ) : ℤ) ≠ 0 := by
        intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlc1
        exact absurd hlc1.symm (by positivity)
      have hmul_deg : (2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((q + 1 : ℕ) : ℤ)).natDegree =
          q + 2 := by
        have h2X : (2 * Polynomial.X : ℝ[X]) = Polynomial.C 2 * Polynomial.X := rfl
        rw [h2X, mul_assoc, Polynomial.natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0),
          Polynomial.natDegree_X_mul hU1_ne, hd1]
      have hmul_lc : (2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((q + 1 : ℕ) : ℤ)).leadingCoeff =
          (2 : ℝ) ^ (q + 2) := by
        have h2X : (2 * Polynomial.X : ℝ[X]) = Polynomial.C 2 * Polynomial.X := rfl
        rw [h2X, mul_assoc, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul, hlc1]
        ring
      have hlt : (Polynomial.Chebyshev.U ℝ (q : ℤ)).natDegree <
          (2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((q + 1 : ℕ) : ℤ)).natDegree := by
        rw [hd0, hmul_deg]; omega
      refine ⟨?_, ?_⟩
      · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hmul_deg]
      · rw [Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hlt), hmul_lc]

/-- **Claim (`main.tex` §4.2, L466 `\label{claim:qaoa_not_whole_graph_lower}`)**:
Suppose $n = 2k$. For any $k > p \ge 0$, there exist depth-$p$ QAOA angles achieving cut fraction
$\frac{2p + 1}{2p + 2}$. -/
theorem qaoa_not_whole_graph_lower {k p : ℕ} (hpk : p < k) :
    ∃ γ β : Fin p → ℝ,
      qaoaRatio (2 * k) p γ β ≥ (2 * (p : ℝ) + 1) / (2 * (p : ℝ) + 2) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine ⟨Fin.elim0, Fin.elim0, ?_⟩
    rw [qaoaRatio_zero (by omega)]
    norm_num
  · let V : ℝ[X] := Polynomial.Chebyshev.U ℝ (p : ℤ)
    have hVdeg : V.natDegree = p := (chebyshevU_natDegree_and_lc p).1
    have hV1_eq : V.eval 1 = (p : ℝ) + 1 := chebyshevU_eval_one p
    have hV1 : 0 < V.eval 1 := by rw [hV1_eq]; positivity
    have hVgt : ∀ y : ℝ, 1 < y → V.eval 1 ≤ V.eval y := fun y hy ↦ by
      rw [hV1_eq]; exact chebyshevU_ge_of_one_le p hy.le
    have hVle : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → |V.eval y| ≤ V.eval 1 := fun y hy1 hy2 ↦ by
      rw [hV1_eq]; exact abs_chebyshevU_le_of_abs_le_one p hy1 hy2
    obtain ⟨A, B, hAB, _, hamp⟩ := exists_laurentPair_of_chebyshev_hyp hp hVdeg hV1 hVgt hVle
    have hmem : evenCycleLaurentObj k (A, B) ∈
        Set.range (fun params : (Fin p → ℝ) × (Fin p → ℝ) ↦
          qaoaRatio (2 * k) p params.1 params.2) := by
      rw [qaoa_even_cycle_range_eq_laurent (by omega) hp]
      exact ⟨(A, B), hAB, rfl⟩
    obtain ⟨⟨γ, β⟩, hγβ⟩ := hmem
    refine ⟨γ, β, ?_⟩
    dsimp only at hγβ
    rw [hγβ, evenCycleLaurentObj_eq_one_sub_sum_sq hp hpk hAB]
    -- Every coefficient of `amplitudeLaurent A B` on `oddSupport p` equals `1 / (2p + 2)`.
    have hF_sum : amplitudeLaurent A B =
        LaurentPolynomial.C (((2 * (p : ℝ) + 2)⁻¹ : ℝ) : ℂ) *
          ∑ s ∈ oddSupport p, (LaurentPolynomial.T s : ℂ[T;T⁻¹]) := by
      rw [hamp]
      have hmul : (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) *
            LaurentPolynomial.C ((2 * V.eval 1)⁻¹) * Polynomial.aeval laurentCosTwo V =
          LaurentPolynomial.C ((2 * (p : ℝ) + 2)⁻¹) *
            ∑ s ∈ oddSupport p, (LaurentPolynomial.T s : ℝ[T;T⁻¹]) := by
        have hre : (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) *
              LaurentPolynomial.C ((2 * V.eval 1)⁻¹) * Polynomial.aeval laurentCosTwo V =
            LaurentPolynomial.C ((2 * V.eval 1)⁻¹) *
              ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) *
                Polynomial.aeval laurentCosTwo V) := by ring
        rw [hre, mul_add_inv_chebyshevU p, hV1_eq]
        have hc : (2 * ((p : ℝ) + 1))⁻¹ = (2 * (p : ℝ) + 2)⁻¹ := by ring
        rw [hc]
        congr 1
        -- Reindex ∑ m ∈ range (p + 1), (T (2m+1) + T (-(2m+1))) = ∑ s ∈ oddSupport p, T s.
        let posImg : Finset ℤ := (Finset.range (p + 1)).image (fun m : ℕ ↦ 2 * (m : ℤ) + 1)
        let negImg : Finset ℤ := (Finset.range (p + 1)).image (fun m : ℕ ↦ -(2 * (m : ℤ) + 1))
        have hu : oddSupport p = posImg ∪ negImg := by
          ext s
          rw [mem_oddSupport_iff, Finset.mem_union]
          simp only [posImg, negImg, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨hlo, hhi, hodd⟩
            rcases Int.even_or_odd s with he | ⟨r, hr⟩
            · exact (hodd he).elim
            · by_cases hr0 : 0 ≤ r
              · left; exact ⟨r.toNat, by omega, by omega⟩
              · right; exact ⟨(-r - 1).toNat, by omega, by omega⟩
          · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
            · refine ⟨by omega, by omega, fun ⟨k, hk⟩ ↦ by omega⟩
            · refine ⟨by omega, by omega, fun ⟨k, hk⟩ ↦ by omega⟩
        have hdj : Disjoint posImg negImg := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [posImg, negImg, Finset.mem_image, Finset.mem_range] at hx1 hx2
          rcases hx1 with ⟨a, _, rfl⟩
          rcases hx2 with ⟨b, _, hb⟩
          omega
        rw [hu, Finset.sum_union hdj,
          Finset.sum_image (fun a _ b _ h ↦ by omega),
          Finset.sum_image (fun a _ b _ h ↦ by omega),
          ← Finset.sum_add_distrib]
      rw [hmul, map_mul, map_sum, lift_C]
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      exact lift_T s
    have hcoeff_s : ∀ s ∈ oddSupport p,
        (amplitudeLaurent A B).coeff s = (((2 * (p : ℝ) + 2)⁻¹ : ℝ) : ℂ) := by
      intro s hs
      rw [hF_sum, coeff_C_mul, coeff_finset_sum]
      have hTsum : ∑ t ∈ oddSupport p, (LaurentPolynomial.T t : ℂ[T;T⁻¹]).coeff s = 1 := by
        rw [Finset.sum_eq_single s]
        · simp [LaurentPolynomial.T_apply]
        · intro t _ hts; simp [LaurentPolynomial.T_apply, hts]
        · intro h; exact (h hs).elim
      rw [hTsum, mul_one]
    have hsum_val : ∑ s ∈ oddSupport p, ‖(amplitudeLaurent A B).coeff s‖ ^ 2 =
        1 / (2 * (p : ℝ) + 2) := by
      have hterm : ∀ s ∈ oddSupport p,
          ‖(amplitudeLaurent A B).coeff s‖ ^ 2 = ((2 * (p : ℝ) + 2)⁻¹) ^ 2 := by
        intro s hs
        rw [hcoeff_s s hs, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_oddSupport, nsmul_eq_mul]
      have hpos : (2 * (p : ℝ) + 2) ≠ 0 := by positivity
      push_cast
      field_simp [hpos]
    rw [hsum_val]
    have hpos : (2 * (p : ℝ) + 2) ≠ 0 := by positivity
    apply le_of_eq
    field_simp [hpos]
    ring

/-- **Fact (`main.tex` §4.3, L502 `\label{fact:scale_invariance}`)**:
For any depth $p$ and any angles $(\vec{\gamma}, \vec{\beta})$, the cut fraction
`qaoaRatio n p γ β` is independent of $n$ for all $n \ge 2p + 2$ (both even and odd cycles). -/
theorem qaoa_scale_invariance {p n₁ n₂ : ℕ} (hn₁ : 2 * p + 2 ≤ n₁) (hn₂ : 2 * p + 2 ≤ n₂)
    (γ β : Fin p → ℝ) :
    qaoaRatio n₁ p γ β = qaoaRatio n₂ p γ β := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [qaoaRatio_zero (by omega), qaoaRatio_zero (by omega)]
  · let φ' : Fin (2 * p - 1 + 1) → ℝ :=
      qspAnglesOfQaoa (fun i ↦ -γ i) (fun i ↦ 2 * β i) ∘ Fin.cast (by omega)
    let AB : ℝ[T;T⁻¹] × ℝ[T;T⁻¹] := qspPolyVec (2 * p - 1) φ'
    have hAB : AB ∈ laurentPairClass (2 * p - 1) := by
      rw [← qspPolyVec_range_eq_laurentPairClass]; exact ⟨φ', rfl⟩
    have hθ : ∀ θ : ℝ,
        oneQubitExpectation p θ (fun i ↦ -γ i) (fun i ↦ 2 * β i) =
          -1 + 2 * ‖amplitudeVal AB.1 AB.2 (halfAngleUnit θ)‖ ^ 2 := fun θ ↦
      oneQubitExpectation_of_qspPair hp θ (fun i ↦ -γ i) (fun i ↦ 2 * β i) rfl
    have hval : ∀ n : ℕ, 2 * p + 2 ≤ n →
        qaoaRatio n p γ β =
          1 - ∑ s ∈ oddSupport p, ‖(amplitudeLaurent AB.1 AB.2).coeff s‖ ^ 2 := by
      intro n hn
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h2k : k + k = 2 * k := by omega
        rw [h2k]
        have hk : 1 ≤ k := by omega
        have hpk : p < k := by omega
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        have heq : qaoaRatio (2 * k) p γ β = evenCycleLaurentObj k AB := by
          rw [qaoaRatio_eq, qaoa_even_cycle_eq_oneQubit_sum hk p γ β,
            evenCycleLaurentObj_eq_amplitudeVal hk AB]
          simp_rw [hθ]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          set S := ∑ j : Fin k, ‖amplitudeVal AB.1 AB.2
            (halfAngleUnit (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (k : ℝ))))‖ ^ 2
          push_cast; field_simp [hk0]; ring
        rw [heq, evenCycleLaurentObj_eq_one_sub_sum_sq hp hpk hAB]
      · have hk : 1 ≤ k := by omega
        have hpk : p < k := by omega
        have hk0 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        have heq : qaoaRatio (2 * k + 1) p γ β = oddCycleLaurentObj k AB := by
          rw [qaoaRatio_eq, qaoa_odd_cycle_eq_oneQubit_sum hk p γ β,
            oddCycleLaurentObj_eq_amplitudeVal k AB]
          simp_rw [hθ]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          set S := ∑ j : Fin k, ‖amplitudeVal AB.1 AB.2
            (halfAngleUnit (Real.pi * (2 * ((j.val : ℝ) + 1)) / (2 * (k : ℝ) + 1)))‖ ^ 2
          push_cast; field_simp [hk0]; ring
        rw [heq, oddCycleLaurentObj_eq_one_sub_sum_sq hp hpk hAB]
    rw [hval n₁ hn₁, hval n₂ hn₂]


end Papers.arxiv_2606_29562
