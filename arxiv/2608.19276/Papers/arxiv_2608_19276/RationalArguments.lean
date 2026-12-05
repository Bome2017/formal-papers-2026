module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "${}_5F_4$
   evaluations and a family of $\pi^2+\log^2$ identities", arXiv:2608.19276v1,
   https://arxiv.org/abs/2608.19276. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19276.Defs
public import Papers.arxiv_2608_19276.MatchingAndMain
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.NumberTheory.Niven
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Rational Arguments, Niven Angles, Irrationality, and Remark Refinements

This module formalizes the rational-argument remark in Section 4 (`main.tex:546-559`) of
`arXiv:2608.19276v1` under standard Lean axioms, together with two remark counterexamples and the
sharp repaired general irrationality theorem:

* Equivalence of rationality of $z$ and rationality of the ${}_5F_4$ argument $27z / 256$;
* Characterization of $\kappa(\theta) \in \mathbb{Q}$ at rational angles
  $\theta \in (0, \pi)$ via Niven's theorem: $\theta \in \{\pi/3, \pi/2, 2\pi/3\}$;
* Irrationality of both $r$ and $z$ at $\theta = \pi/3$ and $\theta = 2\pi/3$;
* Exact analysis at $\theta = \pi/2$: $r = 1 / \sqrt{3}$ is irrational (fixing `"rational r and z"`
  at `main.tex:553`), while $z = 9 / 8 \in \mathbb{Q}$ has $S^2 - 4P = -5/3 < 0$ (inadmissible);
* Counterexample at $\theta = \pi/10$ showing `"rationality of z requires \kappa \in \Q"`
  (`main.tex:551-552`) fails without admissibility: $\kappa(\pi/10)$ is irrational while
  $r = \sqrt{1 + 2\sqrt{5}/5}$ gives $z = 5 \in \mathbb{Q}$ (with $S^2 - 4P < 0$, inadmissible);
* Sharp repaired theorem `no_rational_z_admissibleMember`: for every admissible triple
  $(\theta, r, z)$ at any rational angle $\theta = j\pi / N$, both $z$ and $27z / 256$ are
  irrational (`main.tex:556`), proved via Galois invariance of the splitting field of
  `fiberPoly`.

## Main declarations

* `rational_z_iff_rational_5F4_arg`, `irrational_z_iff_irrational_5F4_arg`
* `kappa_rat_iff_niven_angles`
* `pi_div_three_isRoot_irrational`, `pi_div_three_matchingZ_irrational`,
  `two_pi_div_three_isRoot_irrational`, `two_pi_div_three_matchingZ_irrational`
* `pi_div_two_niven_analysis`
* `pi_div_ten_rational_z_irrational_kappa`
* `no_rational_z_admissibleMember`

## Source correspondence

* Section 4 (`sec:examples`), Remark on rational arguments (`main.tex:546-559`)

## Formalization notes

* At `main.tex:551-552`, the remark asserts without admissibility that rationality of $z$ requires
  $\kappa \in \mathbb{Q}$; `pi_div_ten_rational_z_irrational_kappa` exhibits a counterexample at
  $\theta = \pi / 10$, $r = \sqrt{1 + 2\sqrt{5}/5}$, $z = 5$.
* At `main.tex:553`, the remark writes `"only \theta = \pi/2 in fact yields rational r and z"`,
  whereas `pi_div_two_niven_analysis` proves $r = 1/\sqrt{3}$ is irrational (while $z = 9/8$ is
  rational and inadmissible).
-/

public section

namespace Papers.arxiv_2608_19276

open Polynomial
open scoped Real

section NivenAndRationalArguments

/-- Rationality of `z` is equivalent to rationality of the ${}_5F_4$ argument `27 * z / 256`
(`main.tex:548-549`). -/
theorem rational_z_iff_rational_5F4_arg (z : ℝ) :
    (∃ q : ℚ, z = q) ↔ (∃ q : ℚ, 27 * z / 256 = q) := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨27 * q / 256, by push_cast; ring⟩
  · rintro ⟨q, hq⟩
    refine ⟨256 * q / 27, ?_⟩
    push_cast
    linarith

/-- Irrationality form of `rational_z_iff_rational_5F4_arg`. -/
theorem irrational_z_iff_irrational_5F4_arg (z : ℝ) :
    Irrational z ↔ Irrational (27 * z / 256) := by
  simp only [Irrational, Set.mem_range, not_exists, eq_comm]
  constructor
  · intro h q hq
    exact h (256 * q / 27) (by push_cast; linarith)
  · intro h q hq
    exact h (27 * q / 256) (by push_cast; linarith)

/-- By Niven's theorem (`main.tex:549-551`), for $\theta = q\pi$ with $0 < \theta < \pi$,
$\kappa(\theta) = 2\cos\theta \in \mathbb{Q}$ if and only if
$\theta \in \{\pi/3, \pi/2, 2\pi/3\}$. -/
theorem kappa_rat_iff_niven_angles {θ : ℝ} (hθ_rat : ∃ q : ℚ, θ = q * Real.pi)
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    (∃ c : ℚ, kappa θ = c) ↔
      θ = Real.pi / 3 ∨ θ = Real.pi / 2 ∨ θ = Real.pi * (2 / 3) := by
  constructor
  · rintro ⟨c, hc⟩
    have hcos : ∃ q : ℚ, Real.cos θ = q := by
      refine ⟨c / 2, ?_⟩
      rw [kappa_def] at hc
      push_cast
      linarith
    have hmem := niven_angle_eq hθ_rat hcos ⟨hθ0.le, hθπ.le⟩
    rcases hmem with rfl | rfl | rfl | rfl | hpi
    · exact absurd hθ0 (lt_irrefl 0)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · simp only [Set.mem_singleton_iff] at hpi
      exact absurd hpi hθπ.ne
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by rw [kappa_def, Real.cos_pi_div_three]; norm_num⟩
    · exact ⟨0, by rw [kappa_def, Real.cos_pi_div_two]; norm_num⟩
    · have hcos : Real.cos (Real.pi * (2 / 3)) = -(1 / 2) := by
        rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
      exact ⟨-1, by rw [kappa_def, hcos]; norm_num⟩

private lemma rational_root_cubic_three_one {q : ℚ}
    (hq : (q : ℝ) ^ 3 - 3 * (q : ℝ) + 1 = 0) : False := by
  let p : ℤ[X] := X ^ 3 - 3 * X + 1
  have hp_monic : p.Monic := by
    dsimp [p]
    monicity!
  have haeval : aeval q p = 0 := by
    have hq_rat : q ^ 3 - 3 * q + 1 = 0 := by exact_mod_cast hq
    simp only [p, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one]
    exact hq_rat
  obtain ⟨m, hm_eq, hm_dvd⟩ := exists_integer_of_is_root_of_monic hp_monic haeval
  have hm_dvd1 : m ∣ (1 : ℤ) := by
    simpa [p] using hm_dvd
  have hm_unit : IsUnit m := isUnit_of_dvd_one hm_dvd1
  rcases Int.isUnit_iff.mp hm_unit with rfl | rfl <;>
    · rw [hm_eq] at hq
      norm_num at hq

private lemma rational_root_cubic_three_neg_one {q : ℚ}
    (hq : (q : ℝ) ^ 3 - 3 * (q : ℝ) - 1 = 0) : False := by
  let p : ℤ[X] := X ^ 3 - 3 * X - 1
  have hp_monic : p.Monic := by
    dsimp [p]
    monicity!
  have haeval : aeval q p = 0 := by
    have hq_rat : q ^ 3 - 3 * q - 1 = 0 := by exact_mod_cast hq
    simp only [p, map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one]
    exact hq_rat
  obtain ⟨m, hm_eq, hm_dvd⟩ := exists_integer_of_is_root_of_monic hp_monic haeval
  have hm_dvd1 : m ∣ (1 : ℤ) := by
    simpa [p] using hm_dvd
  have hm_unit : IsUnit m := isUnit_of_dvd_one hm_dvd1
  rcases Int.isUnit_iff.mp hm_unit with rfl | rfl <;>
    · rw [hm_eq] at hq
      norm_num at hq

/-- At the Niven angle $\theta = \pi / 3$, every root $r$ of the matching cubic
$-(r^3 - 3r + 1) = 0$ is irrational. -/
theorem pi_div_three_isRoot_irrational {r : ℝ}
    (hr : (matchingCubic (kappa (Real.pi / 3))).IsRoot r) : Irrational r := by
  have hκ : kappa (Real.pi / 3) = 1 := by rw [kappa_def, Real.cos_pi_div_three]; norm_num
  rw [IsRoot.def, hκ, matchingCubic_eval] at hr
  rintro ⟨q, rfl⟩
  exact rational_root_cubic_three_one (by linarith)

/-- At $\theta = \pi / 3$, for every positive root $r$ of the matching cubic,
`matchingZ (π / 3) r` is irrational (`main.tex:552-553`). -/
theorem pi_div_three_matchingZ_irrational {r : ℝ} (hr0 : 0 < r)
    (hr : (matchingCubic (kappa (Real.pi / 3))).IsRoot r) :
    Irrational (matchingZ (Real.pi / 3) r) := by
  have hirr : Irrational r := pi_div_three_isRoot_irrational hr
  have hκ : kappa (Real.pi / 3) = 1 := by rw [kappa_def, Real.cos_pi_div_three]; norm_num
  have hcub : r ^ 3 - 3 * r + 1 = 0 := by
    have hev := hr
    rw [IsRoot.def, hκ, matchingCubic_eval] at hev
    linarith
  have hP : cofactorProd (Real.pi / 3) r = 3 - 3 * r := by
    rw [cofactorProd_def, hκ]
    ring
  have hP_ne : cofactorProd (Real.pi / 3) r ≠ 0 :=
    cofactorProd_ne_zero_of_isRoot (by positivity) (by linarith [Real.pi_pos]) hr0 hr
  rintro ⟨q, hq⟩
  have hz_ne : (q : ℝ) ≠ 0 := by
    rw [hq, matchingZ_def]
    exact inv_ne_zero (mul_ne_zero hP_ne (pow_ne_zero 2 hr0.ne'))
  have hinv : (q : ℝ)⁻¹ = (3 - 3 * r) * r ^ 2 := by
    rw [hq, matchingZ_def, inv_inv, hP]
  have hquad : 3 * r ^ 2 - 9 * r + (3 - (q : ℝ)⁻¹) = 0 := by
    linear_combination -hinv + 3 * hcub
  have hlin : (15 + (q : ℝ)⁻¹) * r = 6 - 3 * (q : ℝ)⁻¹ := by
    linear_combination -(r + 3) * hquad + 3 * hcub
  have hden : 15 + (q : ℝ)⁻¹ ≠ 0 := by
    intro h0
    have hqinv : (q : ℝ)⁻¹ = -15 := by linarith
    rw [h0, zero_mul, hqinv] at hlin
    norm_num at hlin
  apply hirr
  refine ⟨(6 - 3 * q⁻¹) / (15 + q⁻¹), ?_⟩
  push_cast
  rw [div_eq_iff hden]
  linarith [hlin]

/-- At the Niven angle $\theta = 2\pi / 3$, every root $r$ of the matching cubic
$r^3 - 3r - 1 = 0$ is irrational. -/
theorem two_pi_div_three_isRoot_irrational {r : ℝ}
    (hr : (matchingCubic (kappa (2 * Real.pi / 3))).IsRoot r) : Irrational r := by
  have hκ : kappa (2 * Real.pi / 3) = -1 := by
    rw [kappa_def, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  rw [IsRoot.def, hκ, matchingCubic_eval] at hr
  rintro ⟨q, rfl⟩
  exact rational_root_cubic_three_neg_one (by linarith)

/-- At $\theta = 2\pi / 3$, for every positive root $r$ of the matching cubic,
`matchingZ (2 * π / 3) r` is irrational (`main.tex:552-553`). -/
theorem two_pi_div_three_matchingZ_irrational {r : ℝ} (hr0 : 0 < r)
    (hr : (matchingCubic (kappa (2 * Real.pi / 3))).IsRoot r) :
    Irrational (matchingZ (2 * Real.pi / 3) r) := by
  have hirr : Irrational r := two_pi_div_three_isRoot_irrational hr
  have hκ : kappa (2 * Real.pi / 3) = -1 := by
    rw [kappa_def, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  have hcub : r ^ 3 - 3 * r - 1 = 0 := by
    have hev := hr
    rw [IsRoot.def, hκ, matchingCubic_eval] at hev
    linarith
  have hP : cofactorProd (2 * Real.pi / 3) r = 3 + 3 * r := by
    rw [cofactorProd_def, hκ]
    ring
  have hP_ne : cofactorProd (2 * Real.pi / 3) r ≠ 0 :=
    cofactorProd_ne_zero_of_isRoot (by positivity) (by linarith [Real.pi_pos]) hr0 hr
  rintro ⟨q, hq⟩
  have hinv : (q : ℝ)⁻¹ = (3 + 3 * r) * r ^ 2 := by
    rw [hq, matchingZ_def, inv_inv, hP]
  have hquad : 3 * r ^ 2 + 9 * r + (3 - (q : ℝ)⁻¹) = 0 := by
    linear_combination -hinv - 3 * hcub
  have hlin : (15 + (q : ℝ)⁻¹) * r = 3 * (q : ℝ)⁻¹ - 6 := by
    linear_combination -(r - 3) * hquad + 3 * hcub
  have hden : 15 + (q : ℝ)⁻¹ ≠ 0 := by
    intro h0
    have hqinv : (q : ℝ)⁻¹ = -15 := by linarith
    rw [h0, zero_mul, hqinv] at hlin
    norm_num at hlin
  apply hirr
  refine ⟨(3 * q⁻¹ - 6) / (15 + q⁻¹), ?_⟩
  push_cast
  rw [div_eq_iff hden]
  linarith [hlin]

/-- Analysis at $\theta = \pi / 2$ (`main.tex:553-555`, fixing `"rational r and z"`):
$\kappa(\pi / 2) = 0$, the unique positive root of `matchingCubic 0 = 3X^2 - 1` is the irrational
radius $r = 1 / \sqrt{3}$, yielding the rational parameter $z = 9 / 8$ ($27z / 256 = 243 / 2048$)
with discriminant $S^2 - 4P = -5 / 3 < 0$, and no choice of $(r', z')$ is admissible at $\pi / 2$.
-/
theorem pi_div_two_niven_analysis :
    let r : ℝ := 1 / Real.sqrt 3
    kappa (Real.pi / 2) = 0 ∧
      matchingCubic (kappa (Real.pi / 2)) = 3 * X ^ 2 - 1 ∧
      0 < r ∧
      Irrational r ∧
      (matchingCubic (kappa (Real.pi / 2))).IsRoot r ∧
      (∀ r' : ℝ, 0 < r' → (matchingCubic (kappa (Real.pi / 2))).IsRoot r' → r' = r) ∧
      matchingZ (Real.pi / 2) r = 9 / 8 ∧
      (27 * (9 / 8 : ℝ) / 256 = 243 / 2048) ∧
      cofactorDisc (Real.pi / 2) r = -(5 / 3 : ℝ) ∧
      ¬ AdmissibleMember (Real.pi / 2) r (9 / 8) ∧
      (∀ r' z' : ℝ, ¬ AdmissibleMember (Real.pi / 2) r' z') := by
  dsimp only
  set r : ℝ := 1 / Real.sqrt 3
  have hκ : kappa (Real.pi / 2) = 0 := by rw [kappa_def, Real.cos_pi_div_two, mul_zero]
  have hcub : matchingCubic (kappa (Real.pi / 2)) = 3 * X ^ 2 - 1 := by
    rw [hκ, matchingCubic_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      map_zero, zero_mul, mul_one, map_ofNat]
    ring
  have hr_pos : 0 < r := by positivity
  have hirr3 : Irrational (Real.sqrt 3) := (by decide : Nat.Prime 3).irrational_sqrt
  have hirr_r : Irrational r := by
    simpa [r] using hirr3.natCast_div (m := 1) one_ne_zero
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr2 : r ^ 2 = 1 / 3 := by
    dsimp [r]
    rw [div_pow, one_pow, hsq3]
  have hroot : (matchingCubic (kappa (Real.pi / 2))).IsRoot r := by
    rw [IsRoot.def, hcub]
    simp only [eval_sub, eval_mul, eval_pow, eval_ofNat, eval_X, eval_one]
    rw [hr2]
    norm_num
  have huniq : ∀ r' : ℝ, 0 < r' → (matchingCubic (kappa (Real.pi / 2))).IsRoot r' → r' = r := by
    intro r' hr'0 hr'
    rw [IsRoot.def, hcub] at hr'
    simp only [eval_sub, eval_mul, eval_pow, eval_ofNat, eval_X, eval_one] at hr'
    have hdiff : (r' - r) * (r' + r) = 0 := by
      have h1 : 3 * r' ^ 2 - 1 = 0 := hr'
      have h2 : 3 * r ^ 2 - 1 = 0 := by rw [hr2]; norm_num
      linear_combination (1 / 3 : ℝ) * (h1 - h2)
    have hplus : r' + r ≠ 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hplus)
  have hP : cofactorProd (Real.pi / 2) r = 8 / 3 := by
    rw [cofactorProd_def, hκ, hr2]
    ring
  have hz : matchingZ (Real.pi / 2) r = 9 / 8 := by
    rw [matchingZ_def, hP, hr2]
    norm_num
  have hdisc : cofactorDisc (Real.pi / 2) r = -(5 / 3 : ℝ) := by
    rw [cofactorDisc_def, cofactorSum_def, hκ, hP]
    norm_num
  have hnot_here : ¬ AdmissibleMember (Real.pi / 2) r (9 / 8) := by
    intro h
    rw [admissibleMember_iff] at h
    linarith [h.2.2.2.2.2.1]
  have hnot_any : ∀ r' z' : ℝ, ¬ AdmissibleMember (Real.pi / 2) r' z' := by
    intro r' z' h
    exact lt_irrefl (Real.pi / 2) (modulus_formula_of_admissibleMember h).1
  exact ⟨hκ, hcub, hr_pos, hirr_r, hroot, huniq, hz, by norm_num, hdisc, hnot_here, hnot_any⟩

/-- Counterexample to the overstatement `"rationality of z requires \kappa \in \Q"` at
`main.tex:551-552` (when admissibility is omitted): at $\theta = \pi / 10$,
$\kappa(\pi / 10) = 2\cos(\pi / 10)$ is irrational, yet
$r = \sqrt{1 + 2\sqrt{5}/5} > 0$ solves the matching cubic and produces the rational parameter
$z = 5 \in \mathbb{Q}$ (with $|z| < 256 / 27$ and $S^2 - 4P < 0$, hence inadmissible). -/
theorem pi_div_ten_rational_z_irrational_kappa :
    let θ := Real.pi / 10
    let r := Real.sqrt (1 + 2 * Real.sqrt 5 / 5)
    Irrational (kappa θ) ∧
      0 < r ∧
      (matchingCubic (kappa θ)).IsRoot r ∧
      matchingZ θ r = (5 : ℚ) ∧
      cofactorDisc θ r < 0 ∧
      ¬ AdmissibleMember θ r 5 := by
  dsimp only
  set θ : ℝ := Real.pi / 10
  set r : ℝ := Real.sqrt (1 + 2 * Real.sqrt 5 / 5)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hκ_pos : 0 < kappa θ := by
    rw [kappa_def]
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
      ⟨by dsimp [θ]; linarith [Real.pi_pos], by dsimp [θ]; linarith [Real.pi_pos]⟩
    positivity
  have hκ_sq : kappa θ ^ 2 = (5 + Real.sqrt 5) / 2 := by
    rw [kappa_def]
    have htwo : Real.cos (Real.pi / 5) = 2 * Real.cos θ ^ 2 - 1 := by
      rw [show Real.pi / 5 = 2 * θ by dsimp [θ]; ring, Real.cos_two_mul]
    rw [Real.cos_pi_div_five] at htwo
    linarith
  have hirr5 : Irrational (Real.sqrt 5) := (by decide : Nat.Prime 5).irrational_sqrt
  have hirr_κ : Irrational (kappa θ) := by
    rintro ⟨q, hq⟩
    rw [← hq] at hκ_sq
    apply hirr5
    refine ⟨2 * q ^ 2 - 5, ?_⟩
    push_cast
    linarith
  have hr_pos : 0 < r := by
    dsimp [r]
    positivity
  have hr_sq : r ^ 2 = 1 + 2 * Real.sqrt 5 / 5 := by
    dsimp [r]
    exact Real.sq_sqrt (by positivity)
  have hκr_sq : (kappa θ * r) ^ 2 = ((3 + Real.sqrt 5) / 2) ^ 2 := by
    rw [mul_pow, hκ_sq, hr_sq]
    linear_combination -(1 / 20 : ℝ) * hsq5
  have hκr : kappa θ * r = (3 + Real.sqrt 5) / 2 := by
    have hprod_nonneg : 0 ≤ kappa θ * r := mul_nonneg hκ_pos.le hr_pos.le
    have hrhs_nonneg : 0 ≤ (3 + Real.sqrt 5) / 2 := by positivity
    have h1 := congrArg Real.sqrt hκr_sq
    rwa [Real.sqrt_sq hprod_nonneg, Real.sqrt_sq hrhs_nonneg] at h1
  have hS : cofactorSum θ r = (3 - Real.sqrt 5) / 2 := by
    rw [cofactorSum_def, hκr]
    ring
  have hP : cofactorProd θ r = (5 - 2 * Real.sqrt 5) / 5 := by
    rw [cofactorProd_def, mul_assoc 3 (kappa θ) r, ← mul_pow, hκr_sq, hr_sq, hκr]
    linear_combination (1 / 4 : ℝ) * hsq5
  have hPr2 : cofactorProd θ r * r ^ 2 = 1 / 5 := by
    rw [hP, hr_sq]
    linear_combination -(4 / 25 : ℝ) * hsq5
  have hz : matchingZ θ r = (5 : ℚ) := by
    rw [matchingZ_def, hPr2]
    norm_num
  have hroot : (matchingCubic (kappa θ)).IsRoot r := by
    rw [IsRoot.def, matchingCubic_eval_eq, hκr, hS, hP, hr_sq]
    linear_combination -(2 / 5 : ℝ) * hsq5
  have hdisc : cofactorDisc θ r < 0 := by
    have hD : cofactorDisc θ r = (Real.sqrt 5 - 5) / 10 := by
      rw [cofactorDisc_def, hS, hP]
      linear_combination (1 / 4 : ℝ) * hsq5
    have hlt5 : Real.sqrt 5 < 5 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  have hnot : ¬ AdmissibleMember θ r 5 := by
    intro hadm
    rw [admissibleMember_iff] at hadm
    linarith [hadm.2.2.2.2.2.1]
  exact ⟨hirr_κ, hr_pos, hroot, hz, hdisc, hnot⟩

end NivenAndRationalArguments

section GaloisIrrationalityTheorem

private lemma norm_one_sub_forced_sq (θ r : ℝ) :
    ‖1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = 1 - kappa θ * r + r ^ 2 := by
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
      ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [show (θ : ℂ) * Complex.I = ((θ : ℝ) : ℂ) * Complex.I by rfl, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hexp]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one,
    Complex.sub_im, Complex.one_im, zero_sub, Complex.mul_im, Complex.add_im, zero_mul, add_zero]
  have hpyth := Real.sin_sq_add_cos_sq θ
  rw [kappa_def]
  linear_combination r ^ 2 * hpyth

private lemma admissible_root_norms_distinct {θ r z : ℝ} (h : AdmissibleMember θ r z) :
    let a := cofactorRootLarge θ r
    let b := cofactorRootSmall θ r
    a ≠ |b| ∧ a ≠ r ∧ |b| ≠ r := by
  dsimp only
  have hsigns := admissibleMember_signs h
  have hadm := (admissibleMember_iff θ r z).mp h
  rcases hsigns with ⟨hz_lt, hb_neg, ha_gt_one, _, _, hvieta⟩
  rcases hadm with ⟨hθ0, hθπ, hr, hroot, hz, hd, _⟩
  set a := cofactorRootLarge θ r
  set b := cofactorRootSmall θ r
  set ρ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hP_eq : cofactorProd θ r = a * b := (cofactorRootLarge_mul_cofactorRootSmall hd.le).symm
  have hP_neg : cofactorProd θ r < 0 := by
    rw [hP_eq]
    exact mul_neg_of_pos_of_neg (by linarith) hb_neg
  have ha_ne_abs_b : a ≠ |b| := by
    intro heq
    have hS0 : cofactorSum θ r = 0 := by
      rw [← cofactorRootLarge_add_cofactorRootSmall]
      rw [abs_of_neg hb_neg] at heq
      linarith
    have hκr : kappa θ * r = 3 := by rw [cofactorSum_def] at hS0; linarith
    have hPr2 : cofactorProd θ r = 3 - r ^ 2 := by
      rw [cofactorProd_def]
      linear_combination (kappa θ * r) * hκr
    have hm := matchingCubic_eval_eq θ r
    rw [hroot.eq_zero] at hm
    rw [hκr, hS0, mul_zero, add_zero] at hm
    linarith
  have h1ρ_sq : ‖1 - ρ‖ ^ 2 = 1 - kappa θ * r + r ^ 2 := norm_one_sub_forced_sq θ r
  have hfac := admissibleMember_fiberPolyC_factorization h
  dsimp only at hfac
  have hρ_isRoot : (fiberPolyC (z : ℂ)).IsRoot ρ := by
    simp only [IsRoot.def, hfac, Fin.prod_univ_four, eval_mul, eval_sub, eval_X, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp [ρ]
    ring
  have hρ_fiber : ρ * (1 - ρ) ^ 3 = (z : ℂ)⁻¹ := by
    rw [IsRoot.def, fiberPolyC_eval] at hρ_isRoot
    linear_combination -hρ_isRoot
  have hρ_norm_eq : r * ‖1 - ρ‖ ^ 3 = -z⁻¹ := by
    have hn := congrArg norm hρ_fiber
    have hρn : ‖ρ‖ = r := by
      dsimp [ρ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        show (θ : ℂ) * Complex.I = ((θ : ℝ) : ℂ) * Complex.I by rfl,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [norm_mul, norm_pow, hρn, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (inv_lt_zero.mpr hz_lt)] at hn
    exact hn
  have hz_roots := matchingZ_eq_inv_cofactorRootLarge hroot hz hd.le
  have ha_ne_r : a ≠ r := by
    intro har
    have hza : -z⁻¹ = r * (r - 1) ^ 3 := by
      have h1 := congrArg Inv.inv hz_roots.1
      rw [inv_inv] at h1
      change z⁻¹ = a * (1 - a) ^ 3 at h1
      rw [har] at h1
      linarith
    have hcube : ‖1 - ρ‖ ^ 3 = (r - 1) ^ 3 := by
      have : r * ‖1 - ρ‖ ^ 3 = r * (r - 1) ^ 3 := hρ_norm_eq.trans hza
      exact mul_left_cancel₀ hr.ne' this
    have hr1 : 0 ≤ r - 1 := by linarith
    have hnorm_eq : ‖1 - ρ‖ = r - 1 := by
      have h1 := congrArg (fun t : ℝ ↦ t) hcube
      exact (pow_left_inj₀ (norm_nonneg _) hr1 (by norm_num : 3 ≠ 0)).mp h1
    have hsq_eq : ‖1 - ρ‖ ^ 2 = (r - 1) ^ 2 := by rw [hnorm_eq]
    rw [h1ρ_sq] at hsq_eq
    have hκ2 : (kappa θ - 2) * r = 0 := by linear_combination -hsq_eq
    have hκ_eq : kappa θ = 2 := by linarith [(mul_eq_zero.mp hκ2).resolve_right hr.ne']
    have hcos_eq : Real.cos θ = 1 := by rw [kappa_def] at hκ_eq; linarith
    have hcos_lt : Real.cos θ < 1 := by
      simpa [Real.cos_zero] using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨hθ0.le, hθπ.le⟩ hθ0
    linarith
  have hb_ne_r : |b| ≠ r := by
    intro hbr
    have hbe : b = -r := by rw [abs_of_neg hb_neg] at hbr; linarith
    have hzb : -z⁻¹ = r * (1 + r) ^ 3 := by
      have h1 := congrArg Inv.inv hz_roots.2
      rw [inv_inv] at h1
      change z⁻¹ = b * (1 - b) ^ 3 at h1
      rw [hbe] at h1
      linarith
    have hcube : ‖1 - ρ‖ ^ 3 = (1 + r) ^ 3 := by
      have : r * ‖1 - ρ‖ ^ 3 = r * (1 + r) ^ 3 := hρ_norm_eq.trans hzb
      exact mul_left_cancel₀ hr.ne' this
    have hnorm_eq : ‖1 - ρ‖ = 1 + r :=
      (pow_left_inj₀ (norm_nonneg _) (by linarith) (by norm_num : 3 ≠ 0)).mp hcube
    have hsq_eq : ‖1 - ρ‖ ^ 2 = (1 + r) ^ 2 := by rw [hnorm_eq]
    rw [h1ρ_sq] at hsq_eq
    have hκ2 : (kappa θ + 2) * r = 0 := by linear_combination -hsq_eq
    have hκ_eq : kappa θ = -2 := by linarith [(mul_eq_zero.mp hκ2).resolve_right hr.ne']
    have hcos_eq : Real.cos θ = -1 := by rw [kappa_def] at hκ_eq; linarith
    have hcos_gt : -1 < Real.cos θ := by
      simpa [Real.cos_pi] using Real.strictAntiOn_cos ⟨hθ0.le, hθπ.le⟩
        (Set.right_mem_Icc.mpr Real.pi_pos.le) hθπ
    linarith
  exact ⟨ha_ne_abs_b, ha_ne_r, hb_ne_r⟩

private lemma rational_root_pi_div_six_aux {u : ℚ}
    (hu : (u : ℝ) ^ 3 - 6 * (u : ℝ) ^ 2 + 9 * (u : ℝ) - 3 = 0) : False := by
  let p : ℤ[X] := X ^ 3 - 6 * X ^ 2 + 9 * X - 3
  have hp_monic : p.Monic := by
    dsimp [p]
    monicity!
  have haeval : aeval u p = 0 := by
    have hu_rat : u ^ 3 - 6 * u ^ 2 + 9 * u - 3 = 0 := by exact_mod_cast hu
    simp only [p, map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat]
    exact hu_rat
  obtain ⟨m, hm_eq, hm_dvd⟩ := exists_integer_of_is_root_of_monic hp_monic haeval
  have hm_dvd3 : m ∣ (3 : ℤ) := by
    have h0 : p.coeff 0 = -3 := by simp [p]
    rw [h0] at hm_dvd
    exact Int.dvd_neg.mp hm_dvd
  have hm_le : m ≤ 3 := Int.le_of_dvd (by norm_num) hm_dvd3
  have hm_ge : -3 ≤ m := by
    have hneg : -m ≤ 3 := Int.le_of_dvd (by norm_num) (Int.neg_dvd.mpr hm_dvd3)
    omega
  rw [hm_eq] at hu
  interval_cases m <;> norm_num at hu

/-- Sharp repaired irrationality theorem (`main.tex:556`): for any admissible triple
$(\theta, r, z)$ at a rational angle $\theta = j\pi / N$, both $z$ and the ${}_5F_4$ argument
$27z / 256$ are irrational. -/
theorem no_rational_z_admissibleMember {j N : ℕ} {r z : ℝ}
    (h : AdmissibleMember ((j : ℝ) * Real.pi / (N : ℝ)) r z) :
    Irrational z ∧ Irrational (27 * z / 256) := by
  have hirr_z : Irrational z := by
    rintro ⟨q, hq⟩
    have hadm := (admissibleMember_iff _ _ _).mp h
    have heval := main_evaluation h
    have hsigns := admissibleMember_signs h
    have hdist := admissible_root_norms_distinct h
    dsimp only at heval hsigns hdist
    set θ : ℝ := (j : ℝ) * Real.pi / (N : ℝ)
    set a : ℝ := cofactorRootLarge θ r
    set b : ℝ := cofactorRootSmall θ r
    set ρ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    rcases heval with ⟨_, hjN, hz_lt, hb_neg, ha_pos, hfac, _⟩
    have hθ0 : 0 < θ := hadm.1
    have hθ2 : θ < Real.pi / 2 := (modulus_formula_of_admissibleMember h).1
    have hr_pos : 0 < r := hadm.2.2.1
    have hroot : (matchingCubic (kappa θ)).IsRoot r := hadm.2.2.2.1
    have hN0 : N ≠ 0 := by omega
    have hq_neg : q < 0 := by
      have : (q : ℝ) < 0 := hq ▸ hz_lt
      exact_mod_cast this
    let p : ℚ[X] := X ^ 4 - 3 * X ^ 3 + 3 * X ^ 2 - X + C q⁻¹
    have hp_ne : p ≠ 0 := by
      intro h0
      have hev := congrArg (fun g : ℚ[X] ↦ g.eval 0) h0
      simp [p, hq_neg.ne] at hev
    have hp_map : p.map (algebraMap ℚ ℂ) = fiberPolyC (z : ℂ) := by
      simp only [p, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat, fiberPolyC_def]
      have hqC : algebraMap ℚ ℂ q⁻¹ = (z : ℂ)⁻¹ := by
        rw [← hq, map_inv₀]
        simp only [eq_ratCast, Complex.ofReal_ratCast]
      rw [hqC]
    have hp_splits : (p.map (algebraMap ℚ ℂ)).Splits := by
      rw [hp_map, hfac]
      exact (((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
        (Polynomial.Splits.X_sub_C _)).mul (Polynomial.Splits.X_sub_C _)
    let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (p.rootSet ℂ)
    have hsplit : p.IsSplittingField ℚ E :=
      IntermediateField.adjoin_rootSet_isSplittingField hp_splits
    have hfd : FiniteDimensional ℚ E := Polynomial.IsSplittingField.finiteDimensional E p
    have hnorm : Normal ℚ E := Normal.of_isSplittingField p
    have hgal : IsGalois ℚ E := {}
    have hmem_E : ∀ w : ℂ, (fiberPolyC (z : ℂ)).eval w = 0 → w ∈ E := fun w hw ↦ by
      have hrw : w ∈ p.rootSet ℂ := by
        rw [Polynomial.mem_rootSet]
        refine ⟨hp_ne, ?_⟩
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp_map]
        exact hw
      exact IntermediateField.subset_adjoin ℚ (p.rootSet ℂ) hrw
    have hfac_eval : ∀ w : ℂ, (fiberPolyC (z : ℂ)).eval w =
        (w - a) * (w - b) * (w - ρ) * (w - starRingEnd ℂ ρ) := fun w ↦ by
      simp only [hfac, eval_mul, eval_sub, eval_X, eval_C]
    have haE_mem : (a : ℂ) ∈ E := hmem_E (a : ℂ) (by rw [hfac_eval]; ring)
    have hbE_mem : (b : ℂ) ∈ E := hmem_E (b : ℂ) (by rw [hfac_eval]; ring)
    have hρE_mem : ρ ∈ E := hmem_E ρ (by rw [hfac_eval]; ring)
    have hρbarE_mem : starRingEnd ℂ ρ ∈ E := hmem_E (starRingEnd ℂ ρ) (by rw [hfac_eval]; ring)
    let ρE : E := ⟨ρ, hρE_mem⟩
    let ρbarE : E := ⟨starRingEnd ℂ ρ, hρbarE_mem⟩
    have hρbar_conj : starRingEnd ℂ ρ = (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
      dsimp [ρ]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I]
      ring_nf
    have hρbar_ne0 : (ρbarE : ℂ) ≠ 0 := by
      dsimp [ρbarE]
      rw [hρbar_conj]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
    have hρbarE_ne0 : ρbarE ≠ 0 := fun h0 ↦ hρbar_ne0 (by simp [h0])
    have hζ_pow : (ρE / ρbarE) ^ N = 1 := by
      apply Subtype.ext
      push_cast
      have hdiv : (ρE : ℂ) / (ρbarE : ℂ) = Complex.exp ((2 * θ : ℂ) * Complex.I) := by
        dsimp [ρE, ρbarE, ρ]
        rw [hρbar_conj]
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        rw [mul_div_mul_left _ _ hrC, ← Complex.exp_sub]
        congr 1
        ring
      rw [hdiv, ← Complex.exp_nat_mul]
      have harg : (N : ℂ) * ((2 * θ : ℂ) * Complex.I) = (j : ℂ) * (2 * Real.pi * Complex.I) := by
        have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
        have hθC : (θ : ℂ) = (j : ℂ) * (Real.pi : ℂ) / (N : ℂ) := by
          dsimp [θ]
          push_cast
          rfl
        rw [hθC]
        field_simp [hNC]
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
    have hρ_im_pos : 0 < ρ.im := by
      dsimp [ρ]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
      exact mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos]))
    have hρ_ne_conj : ρE ≠ ρbarE := by
      intro h0
      have him := congrArg (fun x : E ↦ (x : ℂ).im) h0
      change ρ.im = (starRingEnd ℂ ρ).im at him
      rw [Complex.conj_im] at him
      linarith
    have hρ_norm : ‖ρ‖ = r := by
      dsimp [ρ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        show (θ : ℂ) * Complex.I = ((θ : ℝ) : ℂ) * Complex.I by rfl,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hρbar_norm : ‖starRingEnd ℂ ρ‖ = r := by rw [Complex.norm_conj, hρ_norm]
    have ha_norm : ‖(a : ℂ)‖ = a := by
      rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    have hb_norm : ‖(b : ℂ)‖ = |b| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have hfixed : ∀ σ : Gal(E/ℚ), σ (ρE + ρbarE) = ρE + ρbarE ∧ σ (ρE * ρbarE) = ρE * ρbarE := by
      intro σ
      have hroot_mem : ∀ x : E, aeval x p = 0 →
          (x : ℂ) = (a : ℂ) ∨ (x : ℂ) = (b : ℂ) ∨ (x : ℂ) = ρ ∨ (x : ℂ) = starRingEnd ℂ ρ := by
        intro x hx
        have hev : (fiberPolyC (z : ℂ)).eval (x : ℂ) = 0 := by
          rw [← hp_map, ← eval₂_eq_eval_map, ← aeval_def]
          change aeval (E.val x) p = 0
          rw [Polynomial.aeval_algHom_apply, hx, map_zero]
        rw [hfac_eval (x : ℂ)] at hev
        rcases mul_eq_zero.mp hev with h123 | h4
        · rcases mul_eq_zero.mp h123 with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2
            · exact Or.inl (sub_eq_zero.mp h1)
            · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
          · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3)))
        · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h4)))
      have hρ_aeval : aeval ρE p = 0 := by
        apply Subtype.ext
        change E.val (aeval ρE p) = 0
        rw [← Polynomial.aeval_algHom_apply, aeval_def, eval₂_eq_eval_map, hp_map, hfac_eval]
        change (ρ - a) * (ρ - b) * (ρ - ρ) * (ρ - starRingEnd ℂ ρ) = 0
        ring
      have hρbar_aeval : aeval ρbarE p = 0 := by
        apply Subtype.ext
        change E.val (aeval ρbarE p) = 0
        rw [← Polynomial.aeval_algHom_apply, aeval_def, eval₂_eq_eval_map, hp_map, hfac_eval]
        change (starRingEnd ℂ ρ - a) * (starRingEnd ℂ ρ - b) *
          (starRingEnd ℂ ρ - ρ) * (starRingEnd ℂ ρ - starRingEnd ℂ ρ) = 0
        ring
      have hσρ_aeval : aeval (σ ρE) p = 0 := by
        change aeval ((σ : E →ₐ[ℚ] E) ρE) p = 0
        rw [Polynomial.aeval_algHom_apply, hρ_aeval, map_zero]
      have hσρbar_aeval : aeval (σ ρbarE) p = 0 := by
        change aeval ((σ : E →ₐ[ℚ] E) ρbarE) p = 0
        rw [Polynomial.aeval_algHom_apply, hρbar_aeval, map_zero]
      have hσ_ne : (σ ρE : ℂ) ≠ (σ ρbarE : ℂ) := fun h0 ↦
        hρ_ne_conj (σ.injective (Subtype.ext h0))
      have hσ_div : ((σ ρE : ℂ) / (σ ρbarE : ℂ)) ^ N = 1 := by
        have hσ_ζ : (σ ρE / σ ρbarE) ^ N = 1 := by
          calc
            (σ ρE / σ ρbarE) ^ N = (σ (ρE / ρbarE)) ^ N := by rw [map_div₀]
            _ = σ ((ρE / ρbarE) ^ N) := by rw [map_pow]
            _ = σ 1 := by rw [hζ_pow]
            _ = 1 := map_one σ
        have hval := congrArg (fun x : E ↦ (x : ℂ)) hσ_ζ
        simpa using hval
      have hnorm_eq : ‖(σ ρE : ℂ)‖ = ‖(σ ρbarE : ℂ)‖ := by
        have hpow : (‖(σ ρE : ℂ)‖ / ‖(σ ρbarE : ℂ)‖) ^ N = 1 := by
          have := congrArg norm hσ_div
          simpa only [norm_pow, norm_div, norm_one] using this
        have hdiv1 : ‖(σ ρE : ℂ)‖ / ‖(σ ρbarE : ℂ)‖ = 1 :=
          (pow_eq_one_iff_of_nonneg (by positivity) hN0).mp hpow
        have hσbar0 : (σ ρbarE : ℂ) ≠ 0 := fun h0 ↦ by
          have := hroot_mem (σ ρbarE) hσρbar_aeval
          rcases this with h1 | h2 | h3 | h4
          · rw [h0] at h1; exact ha_pos.ne' (Complex.ofReal_inj.mp h1.symm)
          · rw [h0] at h2; exact hb_neg.ne (Complex.ofReal_inj.mp h2.symm)
          · rw [h0] at h3; exact hρ_im_pos.ne' (by rw [← h3]; rfl)
          · rw [h0] at h4; exact hρbar_ne0 h4.symm
        exact eq_of_div_eq_one hdiv1
      have hcases := hroot_mem (σ ρE) hσρ_aeval
      have hcases' := hroot_mem (σ ρbarE) hσρbar_aeval
      have hpair : ((σ ρE : ℂ) = ρ ∧ (σ ρbarE : ℂ) = starRingEnd ℂ ρ) ∨
          ((σ ρE : ℂ) = starRingEnd ℂ ρ ∧ (σ ρbarE : ℂ) = ρ) := by
        rcases hcases with h1 | h1 | h1 | h1 <;>
          rcases hcases' with h2 | h2 | h2 | h2
        all_goals rw [h1, h2] at hσ_ne hnorm_eq
        · exact absurd rfl hσ_ne
        · rw [ha_norm, hb_norm] at hnorm_eq; exact absurd hnorm_eq hdist.1
        · rw [ha_norm, hρ_norm] at hnorm_eq; exact absurd hnorm_eq hdist.2.1
        · rw [ha_norm, hρbar_norm] at hnorm_eq; exact absurd hnorm_eq hdist.2.1
        · rw [hb_norm, ha_norm] at hnorm_eq; exact absurd hnorm_eq.symm hdist.1
        · exact absurd rfl hσ_ne
        · rw [hb_norm, hρ_norm] at hnorm_eq; exact absurd hnorm_eq hdist.2.2
        · rw [hb_norm, hρbar_norm] at hnorm_eq; exact absurd hnorm_eq hdist.2.2
        · rw [hρ_norm, ha_norm] at hnorm_eq; exact absurd hnorm_eq.symm hdist.2.1
        · rw [hρ_norm, hb_norm] at hnorm_eq; exact absurd hnorm_eq.symm hdist.2.2
        · exact absurd rfl hσ_ne
        · exact Or.inl ⟨h1, h2⟩
        · rw [hρbar_norm, ha_norm] at hnorm_eq; exact absurd hnorm_eq.symm hdist.2.1
        · rw [hρbar_norm, hb_norm] at hnorm_eq; exact absurd hnorm_eq.symm hdist.2.2
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd rfl hσ_ne
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
        · simp only [map_add, IntermediateField.coe_add, h1, h2]
          rfl
        · simp only [map_mul, IntermediateField.coe_mul, h1, h2]
          rfl
      · refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
        · simp only [map_add, IntermediateField.coe_add, h1, h2]
          rw [add_comm]
        · simp only [map_mul, IntermediateField.coe_mul, h1, h2]
          rw [mul_comm]
    obtain ⟨u, hu⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (ρE + ρbarE)).mpr
      fun σ ↦ (hfixed σ).1
    obtain ⟨v, hv⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (ρE * ρbarE)).mpr
      fun σ ↦ (hfixed σ).2
    have hκr_eq : kappa θ * r = (u : ℝ) := by
      have huC := congrArg (fun x : E ↦ (x : ℂ)) hu
      simp only [IntermediateField.coe_add] at huC
      have hsumC : (ρE : ℂ) + (ρbarE : ℂ) = ((kappa θ * r : ℝ) : ℂ) := by
        dsimp [ρE, ρbarE, ρ]
        rw [hρbar_conj, ← mul_add,
          show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          show (θ : ℂ) * Complex.I = ((θ : ℝ) : ℂ) * Complex.I by rfl,
          Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, kappa_def]
        push_cast
        ring
      rw [hsumC] at huC
      have hratC : (↑(algebraMap ℚ E u) : ℂ) = ((u : ℝ) : ℂ) := by
        change E.val (algebraMap ℚ E u) = ((u : ℝ) : ℂ)
        rw [AlgHom.commutes]
        simp only [eq_ratCast, Complex.ofReal_ratCast]
      rw [hratC] at huC
      exact (Complex.ofReal_inj.mp huC).symm
    have hr2_eq : r ^ 2 = (v : ℝ) := by
      have hvC := congrArg (fun x : E ↦ (x : ℂ)) hv
      simp only [IntermediateField.coe_mul] at hvC
      have hprodC : (ρE : ℂ) * (ρbarE : ℂ) = ((r ^ 2 : ℝ) : ℂ) := by
        dsimp [ρE, ρbarE]
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hρ_norm]
      rw [hprodC] at hvC
      have hratC : (↑(algebraMap ℚ E v) : ℂ) = ((v : ℝ) : ℂ) := by
        change E.val (algebraMap ℚ E v) = ((v : ℝ) : ℂ)
        rw [AlgHom.commutes]
        simp only [eq_ratCast, Complex.ofReal_ratCast]
      rw [hratC] at hvC
      exact (Complex.ofReal_inj.mp hvC).symm
    have hκ_pos : 0 < kappa θ := by
      rw [kappa_def]
      have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos], hθ2⟩
      positivity
    have hv_pos : (0 : ℚ) < v := by
      have : (0 : ℝ) < (v : ℝ) := hr2_eq ▸ sq_pos_of_pos hr_pos
      exact_mod_cast this
    have hcos2θ : ∃ w : ℚ, Real.cos (2 * θ) = w := by
      refine ⟨u ^ 2 / (2 * v) - 1, ?_⟩
      have hκ2 : kappa θ ^ 2 = (u : ℝ) ^ 2 / (v : ℝ) := by
        rw [eq_div_iff (by exact_mod_cast hv_pos.ne'), ← hκr_eq, ← hr2_eq]
        ring
      rw [Real.cos_two_mul]
      have hc : Real.cos θ ^ 2 = kappa θ ^ 2 / 4 := by rw [kappa_def]; ring
      rw [hc, hκ2]
      push_cast
      ring
    have h2θ_rat : ∃ w : ℚ, 2 * θ = w * Real.pi := by
      refine ⟨2 * (j : ℚ) / (N : ℚ), ?_⟩
      dsimp [θ]
      push_cast
      ring
    have hniven := niven_angle_eq h2θ_rat hcos2θ ⟨by linarith, by linarith⟩
    have hcases_θ : θ = Real.pi / 6 ∨ θ = Real.pi / 4 ∨ θ = Real.pi / 3 := by
      rcases hniven with h0 | h1 | h2 | h3 | hpi
      · exact absurd h0 (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
      · simp only [Set.mem_singleton_iff] at hpi
        exact absurd hpi (by linarith)
    rcases hcases_θ with h6 | h4 | h3
    · have hκ : kappa θ = Real.sqrt 3 := by
        rw [h6, kappa_def, Real.cos_pi_div_six]
        ring
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have huv : 3 * (v : ℝ) = (u : ℝ) ^ 2 := by
        rw [← hκr_eq, ← hr2_eq, hκ, mul_pow, hsq3]
      have hcub : Real.sqrt 3 * r ^ 3 - 6 * r ^ 2 + 3 * Real.sqrt 3 * r - 1 = 0 := by
        have hev := hroot
        rw [IsRoot.def, hκ, matchingCubic_eval] at hev
        linear_combination hev - r ^ 3 * (Real.sqrt 3 * hsq3) + 3 * r ^ 2 * hsq3
      have hrel : (u : ℝ) * (v : ℝ) - 6 * (v : ℝ) + 3 * (u : ℝ) - 1 = 0 := by
        have h1 : (kappa θ * r) * r ^ 2 - 6 * r ^ 2 + 3 * (kappa θ * r) - 1 = 0 := by
          rw [hκ]
          linear_combination hcub
        rw [hκr_eq, hr2_eq] at h1
        exact h1
      exact rational_root_pi_div_six_aux (by linear_combination 3 * hrel - ((u : ℝ) - 6) * huv)
    · have hκ : kappa θ = Real.sqrt 2 := by
        rw [h4, kappa_def, Real.cos_pi_div_four]
        ring
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have huv : (u : ℝ) ^ 2 = 2 * (v : ℝ) := by
        rw [← hκr_eq, ← hr2_eq, hκ, mul_pow, hsq2]
      have hcub : 3 * r ^ 2 - 3 * Real.sqrt 2 * r + 1 = 0 := by
        have hev := hroot
        rw [IsRoot.def, hκ, matchingCubic_eval] at hev
        linear_combination -hev + r ^ 3 * (Real.sqrt 2 * hsq2) - 3 * r ^ 2 * hsq2
      have hlin : 3 * (v : ℝ) - 3 * (u : ℝ) + 1 = 0 := by
        have h1 : 3 * r ^ 2 - 3 * (kappa θ * r) + 1 = 0 := by
          rw [hκ]
          linear_combination hcub
        rw [hr2_eq, hκr_eq] at h1
        exact h1
      have h3v : (3 * (v : ℝ) - 2) ^ 2 = 3 := by
        linear_combination hlin * (3 * (v : ℝ) + 3 * (u : ℝ) + 1) + 9 * huv
      have hirr3 : Irrational (Real.sqrt 3) := (by decide : Nat.Prime 3).irrational_sqrt
      apply hirr3
      refine ⟨|3 * v - 2|, ?_⟩
      have hsqrt_eq : |3 * (v : ℝ) - 2| = Real.sqrt 3 := by
        rw [← Real.sqrt_sq_eq_abs, h3v]
      push_cast
      exact hsqrt_eq
    · have hirr_r : Irrational r := pi_div_three_isRoot_irrational (h3 ▸ hroot)
      have hκ : kappa θ = 1 := by rw [h3, kappa_def, Real.cos_pi_div_three]; norm_num
      rw [hκ, one_mul] at hκr_eq
      exact hirr_r ⟨u, hκr_eq.symm⟩
  exact ⟨hirr_z, (irrational_z_iff_irrational_5F4_arg z).mp hirr_z⟩

end GaloisIrrationalityTheorem

end Papers.arxiv_2608_19276
