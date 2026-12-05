module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Scheuerle, "Direct Generation of a
   Somos-4 Sequence from an Algebraic Generating Function", arXiv:2609.15754,
   https://arxiv.org/abs/2609.15754. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15754.AlgebraicGF
public import Papers.arxiv_2609_15754.CompanionAndNonuniqueness
public import Papers.arxiv_2609_15754.BranchesAndRecurrence
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Generic Five-Parameter Base Field, Master Theorem, and Rational Witnesses

This module formalizes the generic base-field nondegeneracy construction over `ℚ(λ, m, r, η, τ)`,
establishes the unconditional end-to-end master theorem combining all algebraic
generating-function, Hankel-realization, residual curve genus, branch-selection, D-finiteness, and
nonuniqueness results, and gives concrete rational specialization witnesses for both `m ≠ 1` and
the classic Somos-4 boundary case `m = 1` over `ℚ`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_15754.GenericSomosField`, `Papers.arxiv_2609_15754.genericLambda`,
  `Papers.arxiv_2609_15754.genericM`, `Papers.arxiv_2609_15754.genericR`,
  `Papers.arxiv_2609_15754.genericEta`, `Papers.arxiv_2609_15754.genericTau`: generic
  five-parameter rational function field `ℚ(λ, m, r, η, τ)` and its five coordinate generators.
* `Papers.arxiv_2609_15754.generic_somosStieltjesCoeff_ne_zero`,
  `Papers.arxiv_2609_15754.generic_somos4Seq_ne_zero`,
  `Papers.arxiv_2609_15754.generic_initial_nondegeneracy`,
  `Papers.arxiv_2609_15754.genericM_ne_one`,
  `Papers.arxiv_2609_15754.generic_genus_one_nonsingular`: unconditional nondegeneracy over
  `GenericSomosField` via positivity at `(1, 2, 1, 1, 1)`.
* `Papers.arxiv_2609_15754.generic_somos4_algebraic_gf_master`: unconditional generic master
  theorem assembling the full Somos-4 Hankel orbit, companion Hankel identity, unique quadratic
  equation, explicit radical branch, residual genus-one curve, algebraicity, D-finiteness,
  P-recursiveness, paired-Hankel uniqueness, and binomial-transform nonuniqueness.
* `Papers.arxiv_2609_15754.rat_witness_one_two_one_one_one`,
  `Papers.arxiv_2609_15754.rat_witness_classic_somos4`: concrete rational specializations at
  `(1, 2, 1, 1, 1)` (`m ≠ 1`) and `(1, 1, 1, 1, 1)` (classic Somos-4, `m = 1`).
-/

public section

namespace Papers.arxiv_2609_15754

open scoped Polynomial PowerSeries

section GenericFiveParameterField

/-- Generic five-parameter rational function field `ℚ(λ, m, r, η, τ)`. -/
abbrev GenericSomosField : Type := FractionRing (MvPolynomial (Fin 5) ℚ)

/-- Generic first Hankel parameter `λ` in `GenericSomosField`. -/
noncomputable def genericLambda : GenericSomosField :=
  algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField (MvPolynomial.X 0)

/-- Definitional expansion of `genericLambda`. -/
theorem genericLambda_def :
    genericLambda = algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField (MvPolynomial.X 0) := by
  rfl

/-- Generic second Hankel parameter `m` in `GenericSomosField`. -/
noncomputable def genericM : GenericSomosField :=
  algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField (MvPolynomial.X 1)

/-- Definitional expansion of `genericM`. -/
theorem genericM_def :
    genericM = algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField (MvPolynomial.X 1) := by
  rfl

/-- Generic third Hankel parameter `r` in `GenericSomosField`. -/
noncomputable def genericR : GenericSomosField :=
  algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField (MvPolynomial.X 2)

/-- Definitional expansion of `genericR`. -/
theorem genericR_def :
    genericR = algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField (MvPolynomial.X 2) := by
  rfl

/-- Generic fourth Hankel parameter `η` in `GenericSomosField`. -/
noncomputable def genericEta : GenericSomosField :=
  algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField (MvPolynomial.X 3)

/-- Definitional expansion of `genericEta`. -/
theorem genericEta_def :
    genericEta = algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField (MvPolynomial.X 3) := by
  rfl

/-- Generic Somos-4 parameter `τ` in `GenericSomosField`. -/
noncomputable def genericTau : GenericSomosField :=
  algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField (MvPolynomial.X 4)

/-- Definitional expansion of `genericTau`. -/
theorem genericTau_def :
    genericTau = algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField (MvPolynomial.X 4) := by
  rfl

private def eval12111 : MvPolynomial (Fin 5) ℚ →+* ℚ :=
  MvPolynomial.eval ![1, 2, 1, 1, 1]

private def PosAt12111 (x : GenericSomosField) : Prop :=
  ∃ p q : MvPolynomial (Fin 5) ℚ,
    x = algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField p /
        algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField q ∧
      0 < eval12111 p ∧ 0 < eval12111 q

private lemma algebraMap_ne_zero_of_eval12111_ne_zero {p : MvPolynomial (Fin 5) ℚ}
    (hp : eval12111 p ≠ 0) :
    algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField p ≠ 0 := by
  have hp0 : p ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hp
    exact hp rfl
  exact (map_ne_zero_iff (algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField)
    (IsFractionRing.injective (MvPolynomial (Fin 5) ℚ) GenericSomosField)).mpr hp0

private lemma PosAt12111.ne_zero {x : GenericSomosField} (hx : PosAt12111 x) : x ≠ 0 := by
  rcases hx with ⟨p, q, rfl, hp, hq⟩
  exact div_ne_zero (algebraMap_ne_zero_of_eval12111_ne_zero hp.ne')
    (algebraMap_ne_zero_of_eval12111_ne_zero hq.ne')

private lemma PosAt12111.add {x y : GenericSomosField} (hx : PosAt12111 x) (hy : PosAt12111 y) :
    PosAt12111 (x + y) := by
  rcases hx with ⟨p₁, q₁, rfl, hp₁, hq₁⟩
  rcases hy with ⟨p₂, q₂, rfl, hp₂, hq₂⟩
  have hq₁_ne := algebraMap_ne_zero_of_eval12111_ne_zero hq₁.ne'
  have hq₂_ne := algebraMap_ne_zero_of_eval12111_ne_zero hq₂.ne'
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, ?_, ?_, ?_⟩
  · simp only [map_add, map_mul]
    field_simp
  · simp only [map_add, map_mul]
    positivity
  · simp only [map_mul]
    positivity

private lemma PosAt12111.mul {x y : GenericSomosField} (hx : PosAt12111 x) (hy : PosAt12111 y) :
    PosAt12111 (x * y) := by
  rcases hx with ⟨p₁, q₁, rfl, hp₁, hq₁⟩
  rcases hy with ⟨p₂, q₂, rfl, hp₂, hq₂⟩
  refine ⟨p₁ * p₂, q₁ * q₂, ?_, ?_, ?_⟩
  · simp only [map_mul]
    ring
  · simp only [map_mul]
    positivity
  · simp only [map_mul]
    positivity

private lemma PosAt12111.div {x y : GenericSomosField} (hx : PosAt12111 x) (hy : PosAt12111 y) :
    PosAt12111 (x / y) := by
  rcases hx with ⟨p₁, q₁, rfl, hp₁, hq₁⟩
  rcases hy with ⟨p₂, q₂, rfl, hp₂, hq₂⟩
  have hp₂_ne := algebraMap_ne_zero_of_eval12111_ne_zero hp₂.ne'
  have hq₁_ne := algebraMap_ne_zero_of_eval12111_ne_zero hq₁.ne'
  have hq₂_ne := algebraMap_ne_zero_of_eval12111_ne_zero hq₂.ne'
  refine ⟨p₁ * q₂, q₁ * p₂, ?_, ?_, ?_⟩
  · simp only [map_mul]
    field_simp
  · simp only [map_mul]
    positivity
  · simp only [map_mul]
    positivity

private lemma posAt12111_one : PosAt12111 (1 : GenericSomosField) :=
  ⟨1, 1, by simp, by simp, by simp⟩

private lemma posAt12111_X (i : Fin 5) :
    PosAt12111 (algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField (MvPolynomial.X i)) := by
  refine ⟨MvPolynomial.X i, 1, by simp, ?_, by simp⟩
  fin_cases i <;> simp [eval12111]

private lemma posAt12111_somosStieltjesCoeff (k : ℕ) :
    PosAt12111 (somosStieltjesCoeff genericLambda genericM genericR genericEta genericTau k) := by
  induction k using Nat.strong_induction_on with | _ k ih =>
  have hl : PosAt12111 genericLambda := by rw [genericLambda_def]; exact posAt12111_X 0
  have hm : PosAt12111 genericM := by rw [genericM_def]; exact posAt12111_X 1
  have hr : PosAt12111 genericR := by rw [genericR_def]; exact posAt12111_X 2
  have hη : PosAt12111 genericEta := by rw [genericEta_def]; exact posAt12111_X 3
  have hτ : PosAt12111 genericTau := by rw [genericTau_def]; exact posAt12111_X 4
  rcases k with _ | _ | _ | _ | _ | _ | j
  · simpa using hl
  · change
        PosAt12111 (somosStieltjesCoeff genericLambda genericM genericR genericEta genericTau 1)
    rw [somosStieltjesCoeff_one]
    exact hr.div hl
  · change
        PosAt12111 (somosStieltjesCoeff genericLambda genericM genericR genericEta genericTau 2)
    rw [somosStieltjesCoeff_two]
    exact hm.div (hl.mul hr)
  · change
        PosAt12111 (somosStieltjesCoeff genericLambda genericM genericR genericEta genericTau 3)
    rw [somosStieltjesCoeff_three]
    exact (hl.mul hη).div (hm.mul hr)
  · change
        PosAt12111 (somosStieltjesCoeff genericLambda genericM genericR genericEta genericTau 4)
    rw [somosStieltjesCoeff_four, sq]
    exact (hr.mul hr).div (hm.mul hη)
  · change
        PosAt12111 (somosStieltjesCoeff genericLambda genericM genericR genericEta genericTau 5)
    rw [somosStieltjesCoeff_five, sq]
    exact (((hτ.mul hm).mul hr).div (hl.mul hη)).add ((hm.mul hm).div (hl.mul hr))
  · rcases Nat.even_or_odd j with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [show s + s + 6 = 2 * (s + 3) by omega, somosStieltjesCoeff_even (by omega)]
      exact posAt12111_one.div
        ((ih (2 * (s + 3) - 2) (by omega)).mul (ih (2 * (s + 3) - 1) (by omega)))
    · rw [show 2 * s + 1 + 6 = 2 * (s + 3) + 1 by omega, somosStieltjesCoeff_odd (by omega)]
      exact (ih (2 * (s + 3) - 2) (by omega)).add
        (hτ.div (ih (2 * (s + 3) - 1) (by omega)))

/-- Unconditional nonvanishing of all Stieltjes continued-fraction coefficients over the generic
five-parameter field `ℚ(λ, m, r, η, τ)`. -/
theorem generic_somosStieltjesCoeff_ne_zero (k : ℕ) :
    somosStieltjesCoeff genericLambda genericM genericR genericEta genericTau k ≠ 0 :=
  (posAt12111_somosStieltjesCoeff k).ne_zero

/-- Unconditional nonvanishing of the full generic Somos-4 sequence `somos4Seq` over
`ℚ(λ, m, r, η, τ)`. -/
theorem generic_somos4Seq_ne_zero (n : ℕ) :
    somos4Seq genericLambda genericM genericR genericEta genericTau n ≠ 0 := by
  have hsel := selectedStieltjesGF_hankel_somos4 generic_somosStieltjesCoeff_ne_zero
  rw [← hsel.2.2.2.1 n]
  exact hsel.2.1 n

/-- Unconditional initial five-parameter nondegeneracy `λ m r η (m η + τ r^2) ≠ 0` over
`ℚ(λ, m, r, η, τ)`. -/
theorem generic_initial_nondegeneracy :
    genericLambda * genericM * genericR * genericEta *
        (genericM * genericEta + genericTau * genericR ^ 2) ≠ 0 := by
  obtain ⟨hl, hm, hr, hη, h5⟩ :=
    params_ne_zero_of_somosStieltjesCoeff_ne_zero generic_somosStieltjesCoeff_ne_zero
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hl hm) hr) hη) h5

/-- Over the generic five-parameter field `ℚ(λ, m, r, η, τ)`, `genericM ≠ 1`. -/
theorem genericM_ne_one : genericM ≠ 1 := by
  intro hm1
  have hzero :
      algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField (MvPolynomial.X 1 - 1) = 0 := by
    rw [map_sub, map_one, ← genericM_def, hm1, sub_self]
  exact algebraMap_ne_zero_of_eval12111_ne_zero (by simp [eval12111]; norm_num) hzero

/-- Unconditional residual curve nonsingularity over `ℚ(λ, m, r, η, τ)`:
`J^4 τ + J^3 - 8 J^2 τ^2 - 36 J τ + 16 τ^3 - 27 ≠ 0`. -/
theorem generic_genus_one_nonsingular :
    let J := somosInvariantJ genericLambda genericM genericR genericEta genericTau
    J ^ 4 * genericTau + J ^ 3 - 8 * J ^ 2 * genericTau ^ 2 - 36 * J * genericTau +
        16 * genericTau ^ 3 - 27 ≠ 0 := by
  intro J
  obtain ⟨hl, hm, hr, hη, _⟩ :=
    params_ne_zero_of_somosStieltjesCoeff_ne_zero generic_somosStieltjesCoeff_ne_zero
  let x0 : MvPolynomial (Fin 5) ℚ := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 5) ℚ := MvPolynomial.X 1
  let x2 : MvPolynomial (Fin 5) ℚ := MvPolynomial.X 2
  let x3 : MvPolynomial (Fin 5) ℚ := MvPolynomial.X 3
  let x4 : MvPolynomial (Fin 5) ℚ := MvPolynomial.X 4
  let pD : MvPolynomial (Fin 5) ℚ := x0 * x1 * x2 * x3
  let pJ : MvPolynomial (Fin 5) ℚ :=
    x0 ^ 2 * x3 ^ 2 + x1 ^ 3 * x3 + x0 * x2 ^ 3 + x4 * x1 ^ 2 * x2 ^ 2
  let pNS : MvPolynomial (Fin 5) ℚ :=
    pJ ^ 4 * x4 + pD * pJ ^ 3 - 8 * pD ^ 2 * pJ ^ 2 * x4 ^ 2 - 36 * pD ^ 3 * pJ * x4 +
      pD ^ 4 * (16 * x4 ^ 3 - 27)
  let D : GenericSomosField := algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField pD
  have hDJ : D * J = algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField pJ := by
    dsimp [D, J, pD, pJ, x0, x1, x2, x3, x4]
    rw [somosInvariantJ_def, genericLambda_def, genericM_def, genericR_def, genericEta_def,
      genericTau_def]
    simp only [map_add, map_mul, map_pow]
    have hlam : algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField (MvPolynomial.X 0) ≠ 0 := by
      rwa [← genericLambda_def]
    have hm' : algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField (MvPolynomial.X 1) ≠ 0 := by
      rwa [← genericM_def]
    have hr' : algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField (MvPolynomial.X 2) ≠ 0 := by
      rwa [← genericR_def]
    have hη' : algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField (MvPolynomial.X 3) ≠ 0 := by
      rwa [← genericEta_def]
    field_simp
  have hclear :
      D ^ 4 * (J ^ 4 * genericTau + J ^ 3 - 8 * J ^ 2 * genericTau ^ 2 - 36 * J * genericTau +
          16 * genericTau ^ 3 - 27) =
        algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField pNS := by
    have hD4 : D ^ 4 * (J ^ 4 * genericTau + J ^ 3 - 8 * J ^ 2 * genericTau ^ 2 -
        36 * J * genericTau + 16 * genericTau ^ 3 - 27) =
        (D * J) ^ 4 * genericTau + D * (D * J) ^ 3 - 8 * D ^ 2 * (D * J) ^ 2 * genericTau ^ 2 -
          36 * D ^ 3 * (D * J) * genericTau + D ^ 4 * (16 * genericTau ^ 3 - 27) := by
      ring
    rw [hD4, hDJ]
    dsimp [D, pNS, x4]
    rw [genericTau_def]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  have hpNS_eval : eval12111 pNS ≠ 0 := by
    dsimp [pNS, pJ, pD, x0, x1, x2, x3, x4]
    simp only [eval12111, map_add, map_sub, map_mul, map_pow, map_ofNat,
      MvPolynomial.eval_X]
    norm_num
  have hrhs_ne : algebraMap (MvPolynomial (Fin 5) ℚ) GenericSomosField pNS ≠ 0 :=
    algebraMap_ne_zero_of_eval12111_ne_zero hpNS_eval
  intro hzero
  rw [hzero, mul_zero] at hclear
  exact hrhs_ne hclear.symm

/-- Nonvanishing of `2` in `GenericSomosField`. -/
theorem generic_two_ne_zero : (2 : GenericSomosField) ≠ 0 := by
  simp

end GenericFiveParameterField

section GenericMasterTheorem

/-- **Unconditional Generic Master Theorem over `ℚ(λ, m, r, η, τ)`**:
combines the Hankel-determinant realization, Somos-4 recurrence, two-step companion Hankel
transform, unique quadratic generating-function equation, explicit radical branch, genus-one
residual curve, algebraicity, D-finiteness, P-recursiveness, paired-Hankel uniqueness, and
binomial-transform nonuniqueness unconditionally over `GenericSomosField`. -/
theorem generic_somos4_algebraic_gf_master :
    let _ : Invertible (2 : GenericSomosField) := invertibleOfNonzero generic_two_ne_zero
    let G := selectedStieltjesGF genericLambda genericM genericR genericEta genericTau
    let H := PowerSeries.shiftedHankelDet G 0
    let J := somosInvariantJ genericLambda genericM genericR genericEta genericTau
    ((H 0, H 1, H 2, H 3, H 4) =
        (1, genericLambda, genericM, genericR, genericEta) ∧
      IsSomos4 genericTau H ∧
      (∀ n, H n = somos4Seq genericLambda genericM genericR genericEta genericTau n)) ∧
    ((∀ n ≥ 1, PowerSeries.shiftedHankelDet G 1 n = H (n + 2)) ∧
      (∀ n ≥ 1, PowerSeries.shiftedHankelDet (coeffTailSeries G) 0 n = H (n + 2))) ∧
    (somosQuadEval genericLambda genericM genericR genericEta genericTau G = 0 ∧
      PowerSeries.coeff 0 G = genericLambda ∧
      PowerSeries.coeff 1 G = genericR ∧
      ∀ G' : GenericSomosField⟦X⟧,
        somosQuadEval genericLambda genericM genericR genericEta genericTau G' = 0 →
        PowerSeries.coeff 0 G' = genericLambda →
        PowerSeries.coeff 1 G' = genericR →
        G' = G) ∧
    (IsUnit (2 * (somosPolyA genericLambda genericM genericR genericEta genericTau :
        GenericSomosField⟦X⟧)) ∧
      G = (-(somosPolyB genericLambda genericM genericR genericEta genericTau :
          GenericSomosField⟦X⟧) -
          somosSqrtDiscr genericLambda genericM genericR genericEta genericTau) *
        (2 * (somosPolyA genericLambda genericM genericR genericEta genericTau :
          GenericSomosField⟦X⟧))⁻¹) ∧
    TauCeti.genus GenericSomosField (ResidualCurveField J genericTau) = 1 ∧
    (IsAlgebraic GenericSomosField[X] G ∧
      PowerSeries.IsDFinite GenericSomosField G ∧
      ∃ (d : ℕ) (p : Fin (d + 1) → GenericSomosField[X]),
        p (Fin.last d) ≠ 0 ∧
        ∀ n : ℕ, ∑ i, (p i).eval (n : GenericSomosField) • PowerSeries.coeff (n + i) G = 0) ∧
    ((∀ G' : GenericSomosField⟦X⟧,
        (∀ n, PowerSeries.shiftedHankelDet G' 0 n = H n) →
        (∀ n ≥ 1, PowerSeries.shiftedHankelDet G' 1 n = H (n + 2)) →
        G' = G) ∧
      (∀ n, PowerSeries.shiftedHankelDet (PowerSeries.posBinomTransform G) 0 n = H n) ∧
      PowerSeries.posBinomTransform G ≠ G) := by
  intro _ G H J
  have hc := generic_somosStieltjesCoeff_ne_zero
  rcases selectedStieltjesGF_hankel_somos4 hc with
    ⟨⟨hH0, hH1, hH2, hH3, hH4⟩, _, hrec, hseq, hKH, hg0, hg1⟩
  have hcomp := coeffTailSeries_hankel_eq_shift_two hc
  have hquad := selectedStieltjesGF_quadratic hc
  have hrad := selectedStieltjesGF_eq_radical_branch hc genericM_ne_one
  have hgenus : TauCeti.genus GenericSomosField (ResidualCurveField J genericTau) = 1 :=
    genus_residualCurveField generic_two_ne_zero generic_genus_one_nonsingular
  have halg := isAlgebraic_selectedStieltjesGF hc
  have hdfin := isDFinite_selectedStieltjesGF hc
  have hprec := exists_pRecursive_selectedStieltjesGF hc
  have hbinom := posBinomTransform_selectedStieltjesGF_hankel hc
  refine ⟨⟨?_, hrec, hseq⟩, ⟨hKH, fun n hn ↦ hcomp.1 n hn⟩,
    ⟨hquad, hg0, hg1, fun G' hq' h0' h1' ↦ eq_selectedStieltjesGF_of_quadratic hc hq' h0' h1'⟩,
    hrad, hgenus, ⟨halg, hdfin, hprec⟩, ⟨?_, fun n ↦ ?_, hbinom.2.2.2.2.2⟩⟩
  · dsimp only [H, G]
    rw [hH0, hH1, hH2, hH3, hH4]
  · intro G' h0' h1'
    exact eq_selectedStieltjesGF_of_paired_hankel hc h0' h1'
  · exact (hbinom.2.2.1 n).trans (hseq n).symm

end GenericMasterTheorem

section RationalSpecializationWitnesses

private lemma genus_residualCurveField_rat {J τ : ℚ}
    (hns : J ^ 4 * τ + J ^ 3 - 8 * J ^ 2 * τ ^ 2 - 36 * J * τ + 16 * τ ^ 3 - 27 ≠ 0) :
    TauCeti.genus ℚ (ResidualCurveField J τ) = 1 := by
  have hsub := genus_residualCurveField (by norm_num) hns
  convert hsub
  exact Algebra.algebra_ext _ _ fun q ↦ RingHom.congr_fun (RingHom.ext_rat _ _) q

/-- Concrete rational specialization witness at `(λ, m, r, η, τ) = (1, 2, 1, 1, 1)` (`m ≠ 1`):
all Stieltjes coefficients are strictly positive, `J = 7`, the residual curve has genus `1`,
and the explicit radical branch formula realizes the Somos-4 Hankel orbit. -/
theorem rat_witness_one_two_one_one_one :
    let G := selectedStieltjesGF (1 : ℚ) 2 1 1 1
    let H := PowerSeries.shiftedHankelDet G 0
    let J := somosInvariantJ (1 : ℚ) 2 1 1 1
    (∀ k : ℕ, 0 < somosStieltjesCoeff (1 : ℚ) 2 1 1 1 k) ∧
      (2 : ℚ) ≠ 1 ∧
      J = 7 ∧
      TauCeti.genus ℚ (ResidualCurveField J 1) = 1 ∧
      somosQuadEval (1 : ℚ) 2 1 1 1 G = 0 ∧
      IsSomos4 (1 : ℚ) H ∧
      (∀ n, H n = somos4Seq (1 : ℚ) 2 1 1 1 n) ∧
      IsUnit (2 * (somosPolyA (1 : ℚ) 2 1 1 1 : ℚ⟦X⟧)) ∧
      G = (-(somosPolyB (1 : ℚ) 2 1 1 1 : ℚ⟦X⟧) - somosSqrtDiscr (1 : ℚ) 2 1 1 1) *
        (2 * (somosPolyA (1 : ℚ) 2 1 1 1 : ℚ⟦X⟧))⁻¹ := by
  intro G H J
  have hpos : ∀ k : ℕ, 0 < somosStieltjesCoeff (1 : ℚ) 2 1 1 1 k :=
    somosStieltjesCoeff_rat_pos zero_lt_one (by norm_num) zero_lt_one zero_lt_one
      (by norm_num)
  have hc : ∀ k : ℕ, somosStieltjesCoeff (1 : ℚ) 2 1 1 1 k ≠ 0 := fun k ↦ (hpos k).ne'
  have hJ : J = 7 := by
    dsimp [J]
    rw [somosInvariantJ_def]
    norm_num
  have hns : J ^ 4 * 1 + J ^ 3 - 8 * J ^ 2 * 1 ^ 2 - 36 * J * 1 + 16 * 1 ^ 3 - 27 ≠ 0 := by
    rw [hJ]
    norm_num
  have hgenus : TauCeti.genus ℚ (ResidualCurveField J 1) = 1 :=
    genus_residualCurveField_rat hns
  have hsel := selectedStieltjesGF_hankel_somos4 hc
  have hrad := selectedStieltjesGF_eq_radical_branch hc (by norm_num : (2 : ℚ) ≠ 1)
  exact ⟨hpos, by norm_num, hJ, hgenus, selectedStieltjesGF_quadratic hc,
    hsel.2.2.1, hsel.2.2.2.1, hrad.1, hrad.2⟩

/-- Concrete rational specialization witness at the classic Michael Somos sequence
`(λ, m, r, η, τ) = (1, 1, 1, 1, 1)` (`m = 1` sporadic boundary case): all Stieltjes coefficients
are strictly positive, the Somos-4 sequence begins `1, 1, 1, 1, 1, 2, 3, 7, 23, 59`, `J = 4`, the
residual curve has genus `1`, both the full and `X`-cancelled quadratic equations hold, the
rationalized branch identity `G * (B - somosSqrtDiscr) = -2 * C` holds, and `G` is D-finite. -/
theorem rat_witness_classic_somos4 :
    let G := selectedStieltjesGF (1 : ℚ) 1 1 1 1
    let H := PowerSeries.shiftedHankelDet G 0
    let J := somosInvariantJ (1 : ℚ) 1 1 1 1
    let S := somos4Seq (1 : ℚ) 1 1 1 1
    (∀ k : ℕ, 0 < somosStieltjesCoeff (1 : ℚ) 1 1 1 1 k) ∧
      (S 0 = 1 ∧ S 1 = 1 ∧ S 2 = 1 ∧ S 3 = 1 ∧ S 4 = 1 ∧
        S 5 = 2 ∧ S 6 = 3 ∧ S 7 = 7 ∧ S 8 = 23 ∧ S 9 = 59) ∧
      J = 4 ∧
      TauCeti.genus ℚ (ResidualCurveField J 1) = 1 ∧
      somosQuadEval (1 : ℚ) 1 1 1 1 G = 0 ∧
      ((1 - 2 * PowerSeries.X) * G ^ 2 +
        (-PowerSeries.X ^ 2 + 6 * PowerSeries.X - 3) * G + (-3 * PowerSeries.X + 2) = 0) ∧
      G * ((somosPolyB (1 : ℚ) 1 1 1 1 : ℚ⟦X⟧) - somosSqrtDiscr (1 : ℚ) 1 1 1 1) =
        -2 * (somosPolyC (1 : ℚ) 1 1 1 1 : ℚ⟦X⟧) ∧
      IsSomos4 (1 : ℚ) H ∧
      (∀ n, H n = S n) ∧
      PowerSeries.IsDFinite ℚ G := by
  intro G H J S
  have hpos : ∀ k : ℕ, 0 < somosStieltjesCoeff (1 : ℚ) 1 1 1 1 k :=
    somosStieltjesCoeff_rat_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one (by norm_num)
  have hc : ∀ k : ℕ, somosStieltjesCoeff (1 : ℚ) 1 1 1 1 k ≠ 0 := fun k ↦ (hpos k).ne'
  have hs0 : S 0 = 1 := somos4Seq_zero _ _ _ _ _
  have hs1 : S 1 = 1 := somos4Seq_one _ _ _ _ _
  have hs2 : S 2 = 1 := somos4Seq_two _ _ _ _ _
  have hs3 : S 3 = 1 := somos4Seq_three _ _ _ _ _
  have hs4 : S 4 = 1 := somos4Seq_four _ _ _ _ _
  have hs5 : S 5 = 2 := by dsimp [S]; rw [somos4Seq_five]; norm_num
  have hs6 : S 6 = 3 := by dsimp [S]; rw [somos4Seq_six one_ne_zero]; norm_num
  have hs7 : S 7 = 7 := by
    dsimp [S]
    rw [show (7 : ℕ) = 3 + 4 by rfl, somos4Seq_add_four _ _ _ _ _ (by omega)]
    change (S 6 * S 4 + 1 * S 5 ^ 2) / S 3 = 7
    rw [hs6, hs4, hs5, hs3]; norm_num
  have hs8 : S 8 = 23 := by
    dsimp [S]
    rw [show (8 : ℕ) = 4 + 4 by rfl, somos4Seq_add_four _ _ _ _ _ (by omega)]
    change (S 7 * S 5 + 1 * S 6 ^ 2) / S 4 = 23
    rw [hs7, hs5, hs6, hs4]; norm_num
  have hs9 : S 9 = 59 := by
    dsimp [S]
    rw [show (9 : ℕ) = 5 + 4 by rfl, somos4Seq_add_four _ _ _ _ _ (by omega)]
    change (S 8 * S 6 + 1 * S 7 ^ 2) / S 5 = 59
    rw [hs8, hs6, hs7, hs5]; norm_num
  have hJ : J = 4 := by dsimp [J]; rw [somosInvariantJ_def]; norm_num
  have hns : J ^ 4 * 1 + J ^ 3 - 8 * J ^ 2 * 1 ^ 2 - 36 * J * 1 + 16 * 1 ^ 3 - 27 ≠ 0 := by
    rw [hJ]; norm_num
  have hgenus : TauCeti.genus ℚ (ResidualCurveField J 1) = 1 :=
    genus_residualCurveField_rat hns
  have hquad : somosQuadEval (1 : ℚ) 1 1 1 1 G = 0 := selectedStieltjesGF_quadratic hc
  have hquad_red : (1 - 2 * PowerSeries.X) * G ^ 2 +
      (-PowerSeries.X ^ 2 + 6 * PowerSeries.X - 3) * G + (-3 * PowerSeries.X + 2) = 0 := by
    have hA : (somosPolyA (1 : ℚ) 1 1 1 1 : ℚ⟦X⟧) =
        PowerSeries.X * (1 - 2 * PowerSeries.X) := by
      rw [somosPolyA_def]
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_C, Polynomial.coe_X]
      norm_num
      simp only [map_ofNat]
      ring
    have hB : (somosPolyB (1 : ℚ) 1 1 1 1 : ℚ⟦X⟧) =
        PowerSeries.X * (-PowerSeries.X ^ 2 + 6 * PowerSeries.X - 3) := by
      rw [somosPolyB_def]
      simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_C, Polynomial.coe_X]
      norm_num
      simp only [map_ofNat]
      ring
    have hC : (somosPolyC (1 : ℚ) 1 1 1 1 : ℚ⟦X⟧) =
        PowerSeries.X * (-3 * PowerSeries.X + 2) := by
      rw [somosPolyC_def]
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_C, Polynomial.coe_X]
      norm_num
      simp only [map_ofNat]
      ring
    have hfac : PowerSeries.X * ((1 - 2 * PowerSeries.X) * G ^ 2 +
        (-PowerSeries.X ^ 2 + 6 * PowerSeries.X - 3) * G + (-3 * PowerSeries.X + 2)) = 0 := by
      calc
        PowerSeries.X * ((1 - 2 * PowerSeries.X) * G ^ 2 +
            (-PowerSeries.X ^ 2 + 6 * PowerSeries.X - 3) * G + (-3 * PowerSeries.X + 2))
          = (somosPolyA (1 : ℚ) 1 1 1 1 : ℚ⟦X⟧) * G ^ 2 +
              (somosPolyB (1 : ℚ) 1 1 1 1 : ℚ⟦X⟧) * G +
              (somosPolyC (1 : ℚ) 1 1 1 1 : ℚ⟦X⟧) := by
              rw [hA, hB, hC]; ring
        _ = somosQuadEval (1 : ℚ) 1 1 1 1 G := (somosQuadEval_def _ _ _ _ _ _).symm
        _ = 0 := hquad
    exact (mul_eq_zero.mp hfac).resolve_left PowerSeries.X_ne_zero
  have hsel := selectedStieltjesGF_hankel_somos4 hc
  exact ⟨hpos, ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9⟩, hJ, hgenus, hquad,
    hquad_red, selectedStieltjesGF_rationalized_branch hc,
    hsel.2.2.1, hsel.2.2.2.1, isDFinite_selectedStieltjesGF hc⟩

end RationalSpecializationWitnesses

end Papers.arxiv_2609_15754
