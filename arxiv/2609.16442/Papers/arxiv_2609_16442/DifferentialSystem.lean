module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Valencia-Negrete, J. Flores, M. Perez,
   M. Romero de Terreros, M. Favela, "A Differential Algebraic Framework for Boundary Layer
   $α$-Models", arXiv:2609.16442, https://arxiv.org/abs/2609.16442v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: C. Valencia-Negrete, J. Flores, M. Perez,
M. Romero de Terreros, and M. Favela, "A Differential Algebraic Framework for Boundary Layer
alpha-Models", arXiv:2609.16442 (v1), https://arxiv.org/abs/2609.16442v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_16442/README.md.
-/

public import Papers.arxiv_2609_16442.TriangularElimination
public import Papers.arxiv_2609_16442.SmoothWallBridge

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Saturation Monoid, Coherent Autoreduced Form, and Solvability of the Leray-$\alpha$ System

This module formalizes the differential-algebraic regularity, ranking contrast, Ritt radical
splitting, Rosenfeld coherence, and canonical autoreduction theory of Section 4 of
C. Valencia-Negrete, J. Flores, M. Perez, M. Romero de Terreros, and M. Favela,
*A Differential Algebraic Framework for Boundary Layer $\alpha$-Models* (`arXiv:2609.16442v1`),
building on `Papers.arxiv_2609_16442.TriangularElimination` and
`Papers.arxiv_2609_16442.SmoothWallBridge` under standard Lean axioms:

1. **Elimination vs. orderly rankings and Prandtl contrast**: proves that under `wallElimRanking`
   (`0 < α`, `0 < ν`) each `lerayAlphaWallPoly α ν m` has leader $a_{m + 4}$ and strictly positive
   constant separant $\alpha^2 \nu (m + 4)! / m!$, contrasts this with `wallOrderlyRanking` at
   $m = 1$ (leader $\dot{a}_2$, separant $-2 \alpha^2 a_1$) and with the classical Prandtl
   ($\alpha = 0$) equation at $m = 2$ (non-unit Goldstein separant $\frac{1}{2} a_1$).
2. **Saturation monoids, Ritt radical splitting, coherent autoreduction, and parametric
   solvability**: proves unit saturation for both the full initial–separant monoid and
   $M_\alpha = \langle \alpha^2 \nu \rangle^\infty$, instantiates Ritt's radical splitting with
   trivial (`⊤`) singular branch and empty singular differential zero locus, proves that the raw
   family $\{P_{\alpha, m}\}$ is not autoreduced, constructs the equivalent canonical purely
   parametric autoreduced family `lerayAlphaAutoreducedPoly`, establishes unique solution extension
   from arbitrary parametric data $(p, a_1, a_2, a_3)$ (including $a_1 = 0$), and proves Rosenfeld
   coherence `Q ∈ lerayAlphaDiffIdeal α ν ↔ Q = 0` for purely parametric `Q`.

## Main declarations

* `Papers.arxiv_2609_16442.lerayAlphaSeparantConst`,
  `Papers.arxiv_2609_16442.lerayAlphaSeparantConst_pos`,
  `Papers.arxiv_2609_16442.isUnit_lerayAlphaSeparantConst`,
  `Papers.arxiv_2609_16442.lerayAlphaElimIdx`,
  `Papers.arxiv_2609_16442.lerayAlphaElimIdx_injective`,
  `Papers.arxiv_2609_16442.hasLeader_lerayAlphaWallPoly_elim`: structural constant separants,
  eliminated-variable indexing, and elimination-ranking leader/initial/separant identities.
* `Papers.arxiv_2609_16442.wallOrderlyRanking_displayed_inequalities`,
  `Papers.arxiv_2609_16442.hasLeader_lerayAlphaWallPoly_one_orderly`,
  `Papers.arxiv_2609_16442.prandtlWallPoly_two_eq`,
  `Papers.arxiv_2609_16442.prandtlWallPoly_two_leader_and_separant`: orderly-ranking $m = 1$
  discrepancy witness and classical Prandtl $\alpha = 0$ Goldstein separant contrast.
* `Papers.arxiv_2609_16442.lerayAlphaScaleMonoid`,
  `Papers.arxiv_2609_16442.isUnit_mem_saturationMonoid_lerayAlpha`,
  `Papers.arxiv_2609_16442.isUnit_mem_lerayAlphaScaleMonoid`,
  `Papers.arxiv_2609_16442.saturationBy_lerayAlphaDiffIdeal_eq_self`,
  `Papers.arxiv_2609_16442.lerayAlphaDiffIdeal_sup_span_separant_eq_top`,
  `Papers.arxiv_2609_16442.radical_lerayAlphaDiffIdeal_eq_regular_branch`,
  `Papers.arxiv_2609_16442.singular_zero_locus_lerayAlpha_eq_empty`: globally regular unit
  saturation monoids, Ritt radical splitting collapse to the regular branch, and empty singular
  differential zero locus.
* `Papers.arxiv_2609_16442.not_isAutoreduced_range_lerayAlphaWallPoly`,
  `Papers.arxiv_2609_16442.lerayAlphaAutoreducedRhs`,
  `Papers.arxiv_2609_16442.lerayAlphaAutoreducedPoly`,
  `Papers.arxiv_2609_16442.mem_vars_lerayAlphaAutoreducedRhs_parametric`,
  `Papers.arxiv_2609_16442.isAutoreduced_range_lerayAlphaAutoreducedPoly`,
  `Papers.arxiv_2609_16442.isAutoreduced_image_Iic_lerayAlphaAutoreducedPoly`,
  `Papers.arxiv_2609_16442.differentialSpan_range_lerayAlphaAutoreducedPoly`,
  `Papers.arxiv_2609_16442.differentialSpan_image_Iic_lerayAlphaAutoreducedPoly`,
  `Papers.arxiv_2609_16442.existsUnique_lerayAlpha_wall_solution`,
  `Papers.arxiv_2609_16442.mem_lerayAlphaDiffIdeal_iff_eq_zero_of_parametric`: non-autoreduced
  raw generator witness, canonical purely parametric autoreduced family, ideal equivalence, unique
  parametric wall-data extension, and Rosenfeld coherence criterion.

## Source correspondence

Corresponds to Sections 3–4 (`template.tex`, lines 433–510):

* Elimination leader $a_{m + 4}$ and structural separant $S_\alpha = \alpha^2 \nu (m + 4)! / m!$
  (lines 433, 462–479): `lerayAlphaSeparantConst`, `hasLeader_lerayAlphaWallPoly_elim`.
* Prandtl ($\alpha = 0$) leader $\dot{a}_1$ and vanishing flow-dependent separant (lines 434, 465):
  `prandtlWallPoly_two_eq`, `prandtlWallPoly_two_leader_and_separant`.
* Globally regular saturation monoid $M_\alpha = \langle \alpha^2 \nu \rangle^\infty$, Ritt
  radical splitting, coherent autoreduced form, Rosenfeld coherence, and elimination of Goldstein
  division-by-zero (Theorem 1 proof & Theorem 2 algebraic statement, lines 439, 469–471, 503–505):
  `lerayAlphaScaleMonoid`, `saturationBy_lerayAlphaDiffIdeal_eq_self`,
  `radical_lerayAlphaDiffIdeal_eq_regular_branch`, `singular_zero_locus_lerayAlpha_eq_empty`,
  `lerayAlphaAutoreducedPoly`, `isAutoreduced_range_lerayAlphaAutoreducedPoly`,
  `differentialSpan_range_lerayAlphaAutoreducedPoly`, `existsUnique_lerayAlpha_wall_solution`,
  `mem_lerayAlphaDiffIdeal_iff_eq_zero_of_parametric`.

## Formalization Notes

* **Displayed ranking inequalities vs. leader $a_{m + 4}$ (lines 433 vs. 462–465)**: Line 433
  specifies a spatial elimination ranking ($a_k \prec a_{k + 1}$), whereas lines 463–464 display
  $p \prec a_1 \prec a_2 \prec \dots \prec \dot{a}_1 \prec \dot{a}_2 \prec \dots$ (an orderly
  ranking). Under any orderly ranking satisfying $a_j \prec \dot{a}_k$, at $m = 1$ ($\alpha \ne 0$)
  the term $-2 \alpha^2 a_1 \dot{a}_2$ makes $\dot{a}_2$ (not $a_5$) the leader of $P_{\alpha, 1}$
  with non-constant separant $-2 \alpha^2 a_1$ (`hasLeader_lerayAlphaWallPoly_one_orderly`). Under
  `wallElimRanking`, $a_{m + 4}$ is the leader of $P_{\alpha, m}$ for all $m$ with constant
  separant $\alpha^2 \nu (m + 4)! / m!$ (`hasLeader_lerayAlphaWallPoly_elim`).
* **Raw triangular generators vs. canonical autoreduced family (lines 460, 504)**: In
  $P_{\alpha, 2}$ (`m = 2`), the viscous term $-12 \nu a_4$ contains the leader $a_4$ of
  $P_{\alpha, 0}$, so $\{P_{\alpha, m}\}$ is triangular but not autoreduced
  (`not_isAutoreduced_range_lerayAlphaWallPoly`). Recursive elimination yields the canonical purely
  parametric autoreduced family `lerayAlphaAutoreducedPoly` generating the same differential ideal
  globally and on every finite truncation $\{0, \dots, N\}$.
-/

@[expose] public section

namespace Papers.arxiv_2609_16442

/-! ### 1. Leaders, Separants, Ranking Discrepancy, and Prandtl Contrast -/

section LeadersAndPrandtlContrast

private lemma vars_C_mul_subset_wall (r : ℝ) (P : MvPolynomial (WallIndet × ℕ) ℝ) :
    (MvPolynomial.C r * P).vars ⊆ P.vars := by
  intro v hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with hvC | hvP
  · rw [MvPolynomial.vars_C] at hvC
    exact absurd hvC (Finset.notMem_empty v)
  · exact hvP

private lemma mem_vars_C_mul_X_eq {r : ℝ} {q v : WallIndet × ℕ}
    (hv : v ∈ (MvPolynomial.C r * MvPolynomial.X q).vars) : v = q := by
  have hvX := vars_C_mul_subset_wall _ _ hv
  rwa [MvPolynomial.vars_X, Finset.mem_singleton] at hvX

/-- Scalar leading coefficient / separant constant
$S_{\alpha, m} = \alpha^2 \nu \frac{(m + 4)!}{m!}$ of `lerayAlphaWallPoly α ν m`. -/
noncomputable def lerayAlphaSeparantConst (α ν : ℝ) (m : ℕ) : ℝ :=
  α ^ 2 * ν * (((m + 4).factorial : ℝ) / (m.factorial : ℝ))

/-- Definitional unfolding of `lerayAlphaSeparantConst`. -/
theorem lerayAlphaSeparantConst_def (α ν : ℝ) (m : ℕ) :
    lerayAlphaSeparantConst α ν m =
      α ^ 2 * ν * (((m + 4).factorial : ℝ) / (m.factorial : ℝ)) := rfl

/-- For `0 < α` and `0 < ν`, `lerayAlphaSeparantConst α ν m` is strictly positive for all `m`. -/
theorem lerayAlphaSeparantConst_pos {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) (m : ℕ) :
    0 < lerayAlphaSeparantConst α ν m := by
  rw [lerayAlphaSeparantConst_def]
  have hm4 : (0 : ℝ) < ((m + 4).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (m + 4))
  have hm0 : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  positivity

/-- For `0 < α` and `0 < ν`, `lerayAlphaSeparantConst α ν m` is a unit in `ℝ`. -/
theorem isUnit_lerayAlphaSeparantConst {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) (m : ℕ) :
    IsUnit (lerayAlphaSeparantConst α ν m) :=
  (lerayAlphaSeparantConst_pos hα hν m).ne'.isUnit

/-- Eliminated variable indexing `m ↦ WallIndet.wallA (m + 3)` ($a_{m + 4}$) for the Leray-$\alpha$
wall system. -/
def lerayAlphaElimIdx (m : ℕ) : WallIndet :=
  WallIndet.wallA (m + 3)

/-- Definitional unfolding of `lerayAlphaElimIdx`. -/
theorem lerayAlphaElimIdx_def (m : ℕ) : lerayAlphaElimIdx m = WallIndet.wallA (m + 3) := rfl

/-- `lerayAlphaElimIdx` is injective. -/
theorem lerayAlphaElimIdx_injective : Function.Injective lerayAlphaElimIdx := by
  intro m₁ m₂ h
  injection h with hk
  omega

private lemma lerayAlphaWallPoly_eq_fun (α ν : ℝ) :
    lerayAlphaWallPoly α ν = fun m ↦
      MvPolynomial.C (lerayAlphaSeparantConst α ν m) *
          MvPolynomial.X (lerayAlphaElimIdx m, 0) -
        lerayAlphaWallRhs α ν m :=
  funext fun m ↦ by
    rw [lerayAlphaWallPoly_eq_sub_rhs, lerayAlphaSeparantConst_def, lerayAlphaElimIdx_def]

/-- Under `wallElimRanking` (`0 < α`, `0 < ν`), `lerayAlphaWallPoly α ν m` has leader
`(WallIndet.wallA (m + 3), 0)` ($a_{m + 4}$) of degree `1`, and both its initial and separant equal
the strictly positive structural constant `C (α ^ 2 * ν * ((m + 4)! / m!))`. -/
theorem hasLeader_lerayAlphaWallPoly_elim {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) (m : ℕ) :
    wallElimRanking.HasLeader (lerayAlphaWallPoly α ν m) (WallIndet.wallA (m + 3), 0) ∧
      (lerayAlphaWallPoly α ν m).degreeOf (WallIndet.wallA (m + 3), 0) = 1 ∧
      wallElimRanking.initial (lerayAlphaWallPoly α ν m) =
        MvPolynomial.C (α ^ 2 * ν * (((m + 4).factorial : ℝ) / (m.factorial : ℝ))) ∧
      wallElimRanking.separant (lerayAlphaWallPoly α ν m) =
        MvPolynomial.C (α ^ 2 * ν * (((m + 4).factorial : ℝ) / (m.factorial : ℝ))) := by
  have h := hasLeader_triangular_input wallElimRanking
    lerayAlphaElimIdx (lerayAlphaSeparantConst α ν) (isUnit_lerayAlphaSeparantConst hα hν)
    (fun k ↦ (lerayAlphaWallRhs_lt_and_triangular α ν k).1) m
  rw [lerayAlphaWallPoly_eq_fun, ← lerayAlphaSeparantConst_def]
  exact h

/-- `wallOrderlyRanking` satisfies all three chains of inequalities displayed in
$p \prec a_1 \prec a_2 \prec \dots \prec \dot{a}_1 \prec \dot{a}_2 \prec \dots$. -/
theorem wallOrderlyRanking_displayed_inequalities :
    (∀ k : ℕ, wallOrderlyRanking.lt (WallIndet.pressure, 0) (WallIndet.wallA k, 0)) ∧
      (∀ k : ℕ, wallOrderlyRanking.lt (WallIndet.wallA k, 0) (WallIndet.wallA (k + 1), 0)) ∧
      (∀ j k : ℕ, wallOrderlyRanking.lt (WallIndet.wallA j, 0) (WallIndet.wallA k, 1)) :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Orderly-ranking discrepancy witness at $m = 1$ ($\alpha \ne 0$): under `wallOrderlyRanking`,
`lerayAlphaWallPoly α ν 1` has leader `(WallIndet.wallA 1, 1)` ($\dot{a}_2$, hence not $a_5 =
(\mathrm{wallA}\; 4, 0)$) and non-constant separant `-2 α² a_1`. -/
theorem hasLeader_lerayAlphaWallPoly_one_orderly {α : ℝ} (hα : α ≠ 0) (ν : ℝ) :
    wallOrderlyRanking.HasLeader (lerayAlphaWallPoly α ν 1) (WallIndet.wallA 1, 1) ∧
      ¬ wallOrderlyRanking.HasLeader (lerayAlphaWallPoly α ν 1) (WallIndet.wallA 4, 0) ∧
      wallOrderlyRanking.separant (lerayAlphaWallPoly α ν 1) =
        MvPolynomial.C (-2 * α ^ 2) * MvPolynomial.X (WallIndet.wallA 0, 0) := by
  let A : MvPolynomial (WallIndet × ℕ) ℝ :=
    MvPolynomial.C (-2 * α ^ 2) * MvPolynomial.X (WallIndet.wallA 0, 0)
  let B : MvPolynomial (WallIndet × ℕ) ℝ :=
    MvPolynomial.C (α ^ 2 * ν * (((1 + 4).factorial : ℝ) / ((1 : ℕ).factorial : ℝ))) *
        MvPolynomial.X (WallIndet.wallA 4, 0) -
      MvPolynomial.C (ν * ((1 + 2 : ℕ) : ℝ) * ((1 + 1 : ℕ) : ℝ)) *
        MvPolynomial.X (WallIndet.wallA 2, 0)
  have hlin : lerayAlphaWallPoly α ν 1 = A * MvPolynomial.X (WallIndet.wallA 1, 1) + B := by
    rw [lerayAlphaWallPoly_def, convectiveWallPoly_one, kroneckerZero_succ, map_zero, zero_mul,
      add_zero, wallJet_succ]
    dsimp [A, B]
    have hcneg : (MvPolynomial.C (-2 * α ^ 2) : MvPolynomial (WallIndet × ℕ) ℝ) =
        -MvPolynomial.C (2 * α ^ 2) := by
      rw [← MvPolynomial.C_neg]; congr 1; ring
    rw [hcneg]; ring
  have hAne : A ≠ 0 := by
    intro h0
    have hc := congrArg (fun P ↦ P.coeff (Finsupp.single (WallIndet.wallA 0, 0) 1)) h0
    simp only [A, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_true, mul_one,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hα) hc
  have hAv : ∀ v ∈ A.vars, wallOrderlyRanking.lt v (WallIndet.wallA 1, 1) := fun _ hv ↦ by
    rw [mem_vars_C_mul_X_eq hv]; simp
  have hBv : ∀ v ∈ B.vars, wallOrderlyRanking.lt v (WallIndet.wallA 1, 1) := fun _ hv ↦ by
    rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hv) with hv1 | hv2
    · rw [mem_vars_C_mul_X_eq hv1]; simp
    · rw [mem_vars_C_mul_X_eq hv2]; simp
  obtain ⟨hL, _, _, hS⟩ :=
    wallOrderlyRanking.hasLeader_degreeOf_initial_separant_of_linear hlin hAne hAv hBv
  refine ⟨hL, fun hL4 ↦ ?_, hS⟩
  have heq := hL.unique hL4
  simp at heq

/-- Explicit formula for the Prandtl ($\alpha = 0$) wall momentum polynomial at order $m = 2$:
$P_{0, 2} = -12 \nu a_4 + \frac{1}{2} a_1 \dot{a}_1$. -/
theorem prandtlWallPoly_two_eq (ν : ℝ) :
    prandtlWallPoly ν 2 =
      -MvPolynomial.C (12 * ν) * MvPolynomial.X (WallIndet.wallA 3, 0) +
        MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (WallIndet.wallA 0, 0) *
          MvPolynomial.X (WallIndet.wallA 0, 1) := by
  rw [prandtlWallPoly_def, lerayAlphaWallPoly_def, convectiveWallPoly_zero_two, kroneckerZero_succ,
    wallJet_succ]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, map_zero,
    zero_sub, add_zero, Nat.reduceAdd, Nat.cast_ofNat]
  have hc : ν * 4 * 3 = 12 * ν := by ring
  rw [hc]; ring

private lemma differentialAeval_zero_wallJet (j r : ℕ) :
    MvPolynomial.differentialAeval (0 : Derivation ℝ ℝ ℝ) (0 : WallIndet → ℝ) (wallJet j r) =
      0 := by
  rcases j with _ | k
  · simp
  · rw [wallJet_succ, MvPolynomial.differentialAeval_X, Pi.zero_apply]
    rcases r with _ | r <;> simp [Function.iterate_succ_apply']

/-- Classical Prandtl ($\alpha = 0$) Goldstein separation contrast at order $m = 2$: under
`wallOrderlyRanking`, `prandtlWallPoly ν 2` has leader `(WallIndet.wallA 0, 1)` ($\dot{a}_1$) and
dynamic flow-dependent separant $\frac{1}{2} a_1$, which is not a unit in
`MvPolynomial (WallIndet × ℕ) ℝ` and vanishes together with every `prandtlWallPoly ν m` at zero
wall assignment `φ = 0` ($a_1 = 0$). -/
theorem prandtlWallPoly_two_leader_and_separant (ν : ℝ) :
    wallOrderlyRanking.HasLeader (prandtlWallPoly ν 2) (WallIndet.wallA 0, 1) ∧
      wallOrderlyRanking.separant (prandtlWallPoly ν 2) =
        MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (WallIndet.wallA 0, 0) ∧
      ¬ IsUnit (wallOrderlyRanking.separant (prandtlWallPoly ν 2)) ∧
      MvPolynomial.differentialAeval (0 : Derivation ℝ ℝ ℝ) (0 : WallIndet → ℝ)
        (wallOrderlyRanking.separant (prandtlWallPoly ν 2)) = 0 ∧
      ∀ m : ℕ, MvPolynomial.differentialAeval (0 : Derivation ℝ ℝ ℝ) (0 : WallIndet → ℝ)
        (prandtlWallPoly ν m) = 0 := by
  let A : MvPolynomial (WallIndet × ℕ) ℝ :=
    MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (WallIndet.wallA 0, 0)
  let B : MvPolynomial (WallIndet × ℕ) ℝ :=
    -MvPolynomial.C (12 * ν) * MvPolynomial.X (WallIndet.wallA 3, 0)
  have hlin : prandtlWallPoly ν 2 = A * MvPolynomial.X (WallIndet.wallA 0, 1) + B := by
    rw [prandtlWallPoly_two_eq]; dsimp [A, B]; ring
  have hAne : A ≠ 0 := by
    intro h0
    have hc := congrArg (fun P ↦ P.coeff (Finsupp.single (WallIndet.wallA 0, 0) 1)) h0
    simp only [A, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_true, mul_one,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
    norm_num at hc
  have hAv : ∀ v ∈ A.vars, wallOrderlyRanking.lt v (WallIndet.wallA 0, 1) := fun _ hv ↦ by
    rw [mem_vars_C_mul_X_eq hv]; simp
  have hBv : ∀ v ∈ B.vars, wallOrderlyRanking.lt v (WallIndet.wallA 0, 1) := fun _ hv ↦ by
    have hb : B = MvPolynomial.C (-12 * ν) * MvPolynomial.X (WallIndet.wallA 3, 0) := by
      dsimp [B]; rw [← MvPolynomial.C_neg]; congr 2; ring
    rw [hb] at hv; rw [mem_vars_C_mul_X_eq hv]; simp
  obtain ⟨hL, _, _, hS⟩ :=
    wallOrderlyRanking.hasLeader_degreeOf_initial_separant_of_linear hlin hAne hAv hBv
  have hnotUnit : ¬ IsUnit A := fun hU ↦ by
    have hc := hU.map MvPolynomial.constantCoeff; simp [A] at hc
  refine ⟨hL, hS, hS ▸ hnotUnit, by simp [hS, A], fun m ↦ ?_⟩
  simp [prandtlWallPoly_def, lerayAlphaWallPoly_def, convectiveWallPoly_def,
    differentialAeval_zero_wallJet]

end LeadersAndPrandtlContrast

/-! ### 2. Saturation Monoids, Ritt Radical Splitting, and Coherent Autoreduction -/

section SaturationAndAutoreduction

/-- Scale saturation monoid $M_\alpha = \langle \alpha^2 \nu \rangle^\infty$ generated by the
regularization parameter product `C (α ^ 2 * ν)` in `MvPolynomial (WallIndet × ℕ) ℝ`. -/
noncomputable def lerayAlphaScaleMonoid (α ν : ℝ) :
    Submonoid (MvPolynomial (WallIndet × ℕ) ℝ) :=
  Submonoid.powers (MvPolynomial.C (α ^ 2 * ν))

/-- Definitional unfolding of `lerayAlphaScaleMonoid`. -/
theorem lerayAlphaScaleMonoid_def (α ν : ℝ) :
    lerayAlphaScaleMonoid α ν = Submonoid.powers (MvPolynomial.C (α ^ 2 * ν)) := rfl

private lemma isUnit_separant_lerayAlphaWallPoly {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) (m : ℕ) :
    IsUnit (wallElimRanking.separant (lerayAlphaWallPoly α ν m)) := by
  rw [(hasLeader_lerayAlphaWallPoly_elim hα hν m).2.2.2, ← lerayAlphaSeparantConst_def]
  exact (isUnit_lerayAlphaSeparantConst hα hν m).map MvPolynomial.C

/-- For `0 < α` and `0 < ν`, every element of the full initial–separant monoid
`wallElimRanking.saturationMonoid (Set.range (lerayAlphaWallPoly α ν))` is a unit in
`MvPolynomial (WallIndet × ℕ) ℝ`. -/
theorem isUnit_mem_saturationMonoid_lerayAlpha {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    {H : MvPolynomial (WallIndet × ℕ) ℝ}
    (hH : H ∈ wallElimRanking.saturationMonoid (Set.range (lerayAlphaWallPoly α ν))) :
    IsUnit H := by
  rw [lerayAlphaWallPoly_eq_fun] at hH
  exact isUnit_mem_saturationMonoid_triangular wallElimRanking
    lerayAlphaElimIdx (lerayAlphaSeparantConst α ν) (isUnit_lerayAlphaSeparantConst hα hν)
    (fun m ↦ (lerayAlphaWallRhs_lt_and_triangular α ν m).1) hH

/-- For `0 < α` and `0 < ν`, every element of `lerayAlphaScaleMonoid α ν` is a unit in
`MvPolynomial (WallIndet × ℕ) ℝ`. -/
theorem isUnit_mem_lerayAlphaScaleMonoid {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    {H : MvPolynomial (WallIndet × ℕ) ℝ} (hH : H ∈ lerayAlphaScaleMonoid α ν) :
    IsUnit H := by
  rw [lerayAlphaScaleMonoid_def] at hH
  obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff H (MvPolynomial.C (α ^ 2 * ν))).mp hH
  have hpos : 0 < α ^ 2 * ν := by positivity
  exact (hpos.ne'.isUnit.map MvPolynomial.C).pow k

/-- For `0 < α` and `0 < ν`, saturating `lerayAlphaDiffIdeal α ν` at either
`wallElimRanking.saturationMonoid (Set.range (lerayAlphaWallPoly α ν))` or
`lerayAlphaScaleMonoid α ν` leaves `lerayAlphaDiffIdeal α ν` unchanged. -/
theorem saturationBy_lerayAlphaDiffIdeal_eq_self {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) :
    (lerayAlphaDiffIdeal α ν).saturationBy
        (wallElimRanking.saturationMonoid (Set.range (lerayAlphaWallPoly α ν))) =
      lerayAlphaDiffIdeal α ν ∧
    (lerayAlphaDiffIdeal α ν).saturationBy (lerayAlphaScaleMonoid α ν) =
      lerayAlphaDiffIdeal α ν :=
  ⟨(lerayAlphaDiffIdeal α ν).saturationBy_eq_self_of_isUnit
      fun _ hH ↦ isUnit_mem_saturationMonoid_lerayAlpha hα hν hH,
    (lerayAlphaDiffIdeal α ν).saturationBy_eq_self_of_isUnit
      fun _ hH ↦ isUnit_mem_lerayAlphaScaleMonoid hα hν hH⟩

/-- For `0 < α` and `0 < ν`, the singular branch ideal obtained by adjoining any separant
`wallElimRanking.separant (lerayAlphaWallPoly α ν m)` (or `C (α ^ 2 * ν)`) to
`lerayAlphaDiffIdeal α ν` equals the unit ideal `⊤`. -/
theorem lerayAlphaDiffIdeal_sup_span_separant_eq_top {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (m : ℕ) :
    lerayAlphaDiffIdeal α ν ⊔
        Ideal.span {wallElimRanking.separant (lerayAlphaWallPoly α ν m)} = ⊤ ∧
      lerayAlphaDiffIdeal α ν ⊔ Ideal.span {MvPolynomial.C (α ^ 2 * ν)} = ⊤ :=
  ⟨Ideal.sup_span_singleton_eq_top_of_isUnit _ (isUnit_separant_lerayAlphaWallPoly hα hν m),
    Ideal.sup_span_singleton_eq_top_of_isUnit _
      ((by positivity : (0 : ℝ) < α ^ 2 * ν).ne'.isUnit.map MvPolynomial.C)⟩

/-- **Ritt Radical Splitting of the Leray-$\alpha$ Wall Differential Ideal**: for `0 < α`,
`0 < ν`, and any order `m : ℕ`, Ritt's radical decomposition at
`wallElimRanking.separant (lerayAlphaWallPoly α ν m)` splits `(lerayAlphaDiffIdeal α ν).radical`
into a regular saturated branch and a singular branch, with the singular branch equal to `⊤` and
the regular branch equal to `(lerayAlphaDiffIdeal α ν).radical`. -/
theorem radical_lerayAlphaDiffIdeal_eq_regular_branch {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (m : ℕ) :
    (lerayAlphaDiffIdeal α ν).radical =
        Ideal.radical ((lerayAlphaDiffIdeal α ν).saturationBy
          (Submonoid.powers (wallElimRanking.separant (lerayAlphaWallPoly α ν m)))) ⊓
          (lerayAlphaDiffIdeal α ν ⊔
            Ideal.span {wallElimRanking.separant (lerayAlphaWallPoly α ν m)}).radical ∧
      (lerayAlphaDiffIdeal α ν ⊔
        Ideal.span {wallElimRanking.separant (lerayAlphaWallPoly α ν m)}).radical = ⊤ ∧
      Ideal.radical ((lerayAlphaDiffIdeal α ν).saturationBy
        (Submonoid.powers (wallElimRanking.separant (lerayAlphaWallPoly α ν m)))) =
        (lerayAlphaDiffIdeal α ν).radical := by
  refine ⟨Ideal.radical_eq_inf_radical_saturationBy_sup_span (lerayAlphaDiffIdeal α ν)
      (wallElimRanking.separant (lerayAlphaWallPoly α ν m)), ?_, ?_⟩
  · rw [(lerayAlphaDiffIdeal_sup_span_separant_eq_top hα hν m).1]
    exact top_le_iff.mp Ideal.le_radical
  · rw [(lerayAlphaDiffIdeal α ν).saturationBy_powers_eq_self_of_isUnit
      (isUnit_separant_lerayAlphaWallPoly hα hν m)]

/-- **Empty Singular Differential Zero Locus**: for `0 < α`, `0 < ν`, and any nontrivial
differential `ℝ`-algebra `(B, DB)`, the differential zero locus of the singular ideal branch
`lerayAlphaDiffIdeal α ν ⊔ Ideal.span {wallElimRanking.separant (lerayAlphaWallPoly α ν m)}` is
empty. -/
theorem singular_zero_locus_lerayAlpha_eq_empty {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    {B : Type*} [CommRing B] [Algebra ℝ B] [Nontrivial B] (DB : Derivation ℝ B B) (m : ℕ) :
    {φ : WallIndet → B |
        ∀ P ∈ lerayAlphaDiffIdeal α ν ⊔
          Ideal.span {wallElimRanking.separant (lerayAlphaWallPoly α ν m)},
        MvPolynomial.differentialAeval DB φ P = 0} = ∅ := by
  ext φ
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
  refine ⟨1, ?_, by simp⟩
  rw [(lerayAlphaDiffIdeal_sup_span_separant_eq_top hα hν m).1]
  exact Submodule.mem_top

/-- In the unreduced equation `lerayAlphaWallPoly α ν 2` (`0 < ν`), the leader
`(WallIndet.wallA 3, 0)` ($a_4$) of `lerayAlphaWallPoly α ν 0` appears with nonzero coefficient
`-12 ν`, so `Set.range (lerayAlphaWallPoly α ν)` is not yet autoreduced under
`wallElimRanking`. -/
theorem not_isAutoreduced_range_lerayAlphaWallPoly {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) :
    (WallIndet.wallA 3, 0) ∈ (lerayAlphaWallPoly α ν 2).vars ∧
      ¬ wallElimRanking.IsAutoreduced (Set.range (lerayAlphaWallPoly α ν)) := by
  have hmem : (WallIndet.wallA 3, 0) ∈ (lerayAlphaWallPoly α ν 2).vars := by
    rw [MvPolynomial.mem_vars_iff_mem_support]
    refine ⟨Finsupp.single (WallIndet.wallA 3, 0) 1, ?_, by simp⟩
    rw [MvPolynomial.mem_support_iff]
    have hnotConv :
        (convectiveWallPoly α 2).coeff (Finsupp.single (WallIndet.wallA 3, 0) 1) = 0 := by
      by_contra hne
      have hv : (WallIndet.wallA 3, 0) ∈ (convectiveWallPoly α 2).vars :=
        (MvPolynomial.mem_vars_iff_mem_support _).mpr
          ⟨Finsupp.single (WallIndet.wallA 3, 0) 1, MvPolynomial.mem_support_iff.mpr hne, by simp⟩
      obtain ⟨⟨k, hk, hvk⟩, _⟩ := mem_vars_convectiveWallPoly hv
      cases hvk; omega
    rw [lerayAlphaWallPoly_def, kroneckerZero_succ, map_zero, zero_mul, add_zero, wallJet_succ]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, MvPolynomial.coeff_sub,
      hnotConv, add_zero, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Nat.reduceAdd]
    have hne53 : Finsupp.single (WallIndet.wallA 5, (0 : ℕ)) 1 ≠
        Finsupp.single (WallIndet.wallA 3, (0 : ℕ)) 1 := fun heq ↦ by
      have h5 := Finsupp.ext_iff.mp heq (WallIndet.wallA 5, 0); simp at h5
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne53), ite_true, mul_zero, mul_one, zero_sub]
    have hpos : 0 < ν * ((4 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) := by positivity
    exact neg_ne_zero.mpr hpos.ne'
  refine ⟨hmem, fun hAuto ↦ ?_⟩
  obtain ⟨hL0, hdeg0, _, _⟩ := hasLeader_lerayAlphaWallPoly_elim hα hν 0
  obtain ⟨hL2, _, _, _⟩ := hasLeader_lerayAlphaWallPoly_elim hα hν 2
  have hne : lerayAlphaWallPoly α ν 2 ≠ lerayAlphaWallPoly α ν 0 := fun heq ↦ by
    have hu := (heq ▸ hL2).unique hL0; simp at hu
  have hred := hAuto.2 ⟨2, rfl⟩ ⟨0, rfl⟩ hne
  rw [wallElimRanking.isReducedWrt_of_hasLeader_zero_of_degreeOf_eq_one hL0 hdeg0] at hred
  exact hred 0 hmem

private lemma notMem_range_lerayAlphaElimIdx_iff {u : WallIndet} :
    u ∉ Set.range lerayAlphaElimIdx ↔
      u = WallIndet.pressure ∨ u = WallIndet.wallA 0 ∨ u = WallIndet.wallA 1 ∨
        u = WallIndet.wallA 2 := by
  cases u with
  | pressure => simp [lerayAlphaElimIdx]
  | wallA k =>
    simp only [Set.mem_range, lerayAlphaElimIdx, WallIndet.wallA.injEq, reduceCtorEq, false_or]
    constructor
    · intro h
      by_contra hnot
      push Not at hnot
      exact h ⟨k - 3, by omega⟩
    · rintro (rfl | rfl | rfl) ⟨m, hm⟩ <;> omega

/-- Canonically eliminated purely parametric right-hand side $\widetilde{G}_{\alpha, \nu, m}$ of
the Leray-$\alpha$ wall differential system (`0 < α`, `0 < ν`). -/
noncomputable def lerayAlphaAutoreducedRhs {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) (m : ℕ) :
    MvPolynomial (WallIndet × ℕ) ℝ :=
  triangularElimG lerayAlphaElimIdx (lerayAlphaSeparantConst α ν)
    (isUnit_lerayAlphaSeparantConst hα hν) (lerayAlphaWallRhs α ν) m

/-- Definitional unfolding of `lerayAlphaAutoreducedRhs`. -/
theorem lerayAlphaAutoreducedRhs_def {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) (m : ℕ) :
    lerayAlphaAutoreducedRhs hα hν m =
      triangularElimG lerayAlphaElimIdx (lerayAlphaSeparantConst α ν)
        (isUnit_lerayAlphaSeparantConst hα hν) (lerayAlphaWallRhs α ν) m := rfl

/-- Canonical coherent autoreduced Leray-$\alpha$ wall differential polynomial family
$\widetilde{P}_{\alpha, m} = C(S_{\alpha, m})\, X_{a_{m + 4}, 0} - \widetilde{G}_{\alpha, \nu, m}$
(`0 < α`, `0 < ν`). -/
noncomputable def lerayAlphaAutoreducedPoly {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) (m : ℕ) :
    MvPolynomial (WallIndet × ℕ) ℝ :=
  triangularElimA lerayAlphaElimIdx (lerayAlphaSeparantConst α ν)
    (isUnit_lerayAlphaSeparantConst hα hν) (lerayAlphaWallRhs α ν) m

/-- Definitional unfolding of `lerayAlphaAutoreducedPoly`. -/
theorem lerayAlphaAutoreducedPoly_def {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) (m : ℕ) :
    lerayAlphaAutoreducedPoly hα hν m =
      MvPolynomial.C (lerayAlphaSeparantConst α ν m) *
          MvPolynomial.X (WallIndet.wallA (m + 3), 0) -
        lerayAlphaAutoreducedRhs hα hν m :=
  triangularElimA_def lerayAlphaElimIdx (lerayAlphaSeparantConst α ν)
    (isUnit_lerayAlphaSeparantConst hα hν) (lerayAlphaWallRhs α ν) m

/-- Every jet variable occurring in `lerayAlphaAutoreducedRhs hα hν m` belongs to the four
parametric indeterminates `{pressure, wallA 0, wallA 1, wallA 2}` ($p, a_1, a_2, a_3$). -/
theorem mem_vars_lerayAlphaAutoreducedRhs_parametric {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (m : ℕ) {v : WallIndet × ℕ} (hv : v ∈ (lerayAlphaAutoreducedRhs hα hν m).vars) :
    v.1 = WallIndet.pressure ∨ v.1 = WallIndet.wallA 0 ∨ v.1 = WallIndet.wallA 1 ∨
      v.1 = WallIndet.wallA 2 := by
  rw [← notMem_range_lerayAlphaElimIdx_iff]
  rintro ⟨k, hk⟩
  exact notMem_vars_triangularElimG (lerayAlphaSeparantConst α ν)
    (isUnit_lerayAlphaSeparantConst hα hν)
    (fun n ↦ (lerayAlphaWallRhs_lt_and_triangular α ν n).2) m k v.2
    (by rwa [← Prod.eta v, ← hk] at hv)

/-- For `0 < α` and `0 < ν`, `Set.range (lerayAlphaAutoreducedPoly hα hν)` is autoreduced under
`wallElimRanking`. -/
theorem isAutoreduced_range_lerayAlphaAutoreducedPoly {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) :
    wallElimRanking.IsAutoreduced (Set.range (lerayAlphaAutoreducedPoly hα hν)) :=
  isAutoreduced_range_triangularElimA wallElimRanking lerayAlphaElimIdx_injective
    (lerayAlphaSeparantConst α ν) (isUnit_lerayAlphaSeparantConst hα hν)
    (fun m ↦ (lerayAlphaWallRhs_lt_and_triangular α ν m).1)
    (fun m ↦ (lerayAlphaWallRhs_lt_and_triangular α ν m).2)

/-- For `0 < α` and `0 < ν`, every finite truncation
`lerayAlphaAutoreducedPoly hα hν '' {m | m ≤ N}` is autoreduced under `wallElimRanking`. -/
theorem isAutoreduced_image_Iic_lerayAlphaAutoreducedPoly {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (N : ℕ) :
    wallElimRanking.IsAutoreduced (lerayAlphaAutoreducedPoly hα hν '' {m : ℕ | m ≤ N}) :=
  isAutoreduced_image_Iic_triangularElimA wallElimRanking lerayAlphaElimIdx_injective
    (lerayAlphaSeparantConst α ν) (isUnit_lerayAlphaSeparantConst hα hν)
    (fun m ↦ (lerayAlphaWallRhs_lt_and_triangular α ν m).1)
    (fun m ↦ (lerayAlphaWallRhs_lt_and_triangular α ν m).2) N

/-- Global differential ideal equivalence: `lerayAlphaAutoreducedPoly hα hν` generates the exact
same differential ideal as `lerayAlphaWallPoly α ν`. -/
theorem differentialSpan_range_lerayAlphaAutoreducedPoly {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) :
    Ideal.differentialSpan (MvPolynomial.differentialDeriv ℝ WallIndet)
        (Set.range (lerayAlphaAutoreducedPoly hα hν)) =
      lerayAlphaDiffIdeal α ν := by
  rw [lerayAlphaDiffIdeal_def, lerayAlphaWallPoly_eq_fun]
  exact differentialSpan_range_triangularElimA lerayAlphaElimIdx
    (lerayAlphaSeparantConst α ν) (isUnit_lerayAlphaSeparantConst hα hν) (lerayAlphaWallRhs α ν)

/-- Finite-truncation differential ideal equivalence: for every `N : ℕ`,
`lerayAlphaAutoreducedPoly hα hν '' {m | m ≤ N}` and
`lerayAlphaWallPoly α ν '' {m | m ≤ N}` generate the exact same differential ideal. -/
theorem differentialSpan_image_Iic_lerayAlphaAutoreducedPoly {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (N : ℕ) :
    Ideal.differentialSpan (MvPolynomial.differentialDeriv ℝ WallIndet)
        (lerayAlphaAutoreducedPoly hα hν '' {m : ℕ | m ≤ N}) =
      Ideal.differentialSpan (MvPolynomial.differentialDeriv ℝ WallIndet)
        (lerayAlphaWallPoly α ν '' {m : ℕ | m ≤ N}) := by
  rw [lerayAlphaWallPoly_eq_fun]
  exact differentialSpan_image_Iic_triangularElimA lerayAlphaElimIdx
    (lerayAlphaSeparantConst α ν) (isUnit_lerayAlphaSeparantConst hα hν) (lerayAlphaWallRhs α ν) N

/-- **Unique Parametric Wall-Data Solution Extension**: for `0 < α`, `0 < ν`, any commutative
`ℝ`-algebra `B` equipped with an `ℝ`-derivation `DB : Derivation ℝ B B`, and any prescribed
parametric wall data `p_B, a₁_B, a₂_B, a₃_B : B` (including vanishing wall shear `a₁_B = 0`, where
classical Prandtl Goldstein recursion encounters division by zero), there exists a unique
differential assignment `φ : WallIndet → B` extending `(p_B, a₁_B, a₂_B, a₃_B)` and annihilating
`lerayAlphaWallPoly α ν m` for all `m : ℕ`. -/
theorem existsUnique_lerayAlpha_wall_solution {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    {B : Type*} [CommRing B] [Algebra ℝ B] (DB : Derivation ℝ B B)
    (p_B a₁_B a₂_B a₃_B : B) :
    ∃! φ : WallIndet → B,
      φ WallIndet.pressure = p_B ∧
        φ (WallIndet.wallA 0) = a₁_B ∧
        φ (WallIndet.wallA 1) = a₂_B ∧
        φ (WallIndet.wallA 2) = a₃_B ∧
        ∀ m : ℕ, MvPolynomial.differentialAeval DB φ (lerayAlphaWallPoly α ν m) = 0 := by
  let φ₀ : WallIndet → B
    | .pressure => p_B
    | .wallA 0 => a₁_B
    | .wallA 1 => a₂_B
    | .wallA 2 => a₃_B
    | .wallA (_ + 3) => 0
  have hiff : ∀ φ : WallIndet → B,
      (∀ u ∉ Set.range lerayAlphaElimIdx, φ u = φ₀ u) ↔
        (φ WallIndet.pressure = p_B ∧ φ (WallIndet.wallA 0) = a₁_B ∧
          φ (WallIndet.wallA 1) = a₂_B ∧ φ (WallIndet.wallA 2) = a₃_B) := fun φ ↦ by
    simp only [notMem_range_lerayAlphaElimIdx_iff]
    refine ⟨fun h ↦ ⟨h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)),
        h _ (Or.inr (Or.inr (Or.inl rfl))), h _ (Or.inr (Or.inr (Or.inr rfl)))⟩, ?_⟩
    rintro ⟨hp, ha0, ha1, ha2⟩ u (rfl | rfl | rfl | rfl)
    exacts [hp, ha0, ha1, ha2]
  obtain ⟨φ, ⟨hφ₀, hφA⟩, huniq⟩ := existsUnique_differentialAeval_eq_zero_of_triangular
    DB lerayAlphaElimIdx_injective (lerayAlphaSeparantConst α ν)
    (isUnit_lerayAlphaSeparantConst hα hν)
    (fun m ↦ (lerayAlphaWallRhs_lt_and_triangular α ν m).2) φ₀
  obtain ⟨hp, ha0, ha1, ha2⟩ := (hiff φ).mp hφ₀
  refine ⟨φ, ⟨hp, ha0, ha1, ha2, fun m ↦ by rw [lerayAlphaWallPoly_eq_fun]; exact hφA m⟩, ?_⟩
  rintro ψ ⟨hψp, hψ0, hψ1, hψ2, hψA⟩
  exact huniq ψ ⟨(hiff ψ).mpr ⟨hψp, hψ0, hψ1, hψ2⟩,
    fun m ↦ by rw [← congrFun (lerayAlphaWallPoly_eq_fun α ν) m]; exact hψA m⟩

/-- **Rosenfeld Coherence for the Leray-$\alpha$ Wall Differential Ideal**: for `0 < α`, `0 < ν`,
and any purely parametric differential polynomial `Q : MvPolynomial (WallIndet × ℕ) ℝ` (all
variables of `Q` belong to `{pressure, wallA 0, wallA 1, wallA 2}`), `Q` lies in
`lerayAlphaDiffIdeal α ν` if and only if `Q = 0`. In particular, no nontrivial differential
integrability constraint is induced on the free parametric wall data $(p, a_1, a_2, a_3)$. -/
theorem mem_lerayAlphaDiffIdeal_iff_eq_zero_of_parametric {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    {Q : MvPolynomial (WallIndet × ℕ) ℝ}
    (hQ : ∀ v ∈ Q.vars, v.1 = WallIndet.pressure ∨ v.1 = WallIndet.wallA 0 ∨
      v.1 = WallIndet.wallA 1 ∨ v.1 = WallIndet.wallA 2) :
    Q ∈ lerayAlphaDiffIdeal α ν ↔ Q = 0 := by
  rw [lerayAlphaDiffIdeal_def, lerayAlphaWallPoly_eq_fun]
  refine mem_differentialSpan_range_triangular_iff_eq_zero lerayAlphaElimIdx_injective
    (lerayAlphaSeparantConst α ν) (isUnit_lerayAlphaSeparantConst hα hν)
    (fun m ↦ (lerayAlphaWallRhs_lt_and_triangular α ν m).2) fun k r hmem ↦ ?_
  exact (notMem_range_lerayAlphaElimIdx_iff.mpr (hQ (lerayAlphaElimIdx k, r) hmem)) ⟨k, rfl⟩

end SaturationAndAutoreduction

end Papers.arxiv_2609_16442
