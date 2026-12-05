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

public import PaperLib.RingTheory.Derivation.Ranking
public import Papers.arxiv_2609_16442.WallCalculus

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Wall Differential Indeterminates, Rankings, and Leray-$\alpha$ Wall Polynomials

This module constructs the wall differential polynomial ring `MvPolynomial (WallIndet × ℕ) ℝ`,
the canonical elimination and orderly Ritt–Kolchin rankings, and the Leray-$\alpha$ and classical
Prandtl ($\alpha = 0$) wall momentum differential polynomials from Sections 2–3 of
C. Valencia-Negrete, J. Flores, M. Perez, M. Romero de Terreros, and M. Favela,
*A Differential Algebraic Framework for Boundary Layer $\alpha$-Models* (`arXiv:2609.16442v1`),
under standard Lean axioms:

1. **Wall differential indeterminates and rankings**: models the streamwise pressure $p$ and
   wall-normal velocity Taylor indeterminates $a_1, a_2, \dots$ (with $a_0 = 0$ enforced by
   no-slip via `wallJet`), together with `wallElimRanking` and `wallOrderlyRanking`.
2. **Leray-$\alpha$ and Prandtl wall differential polynomials**: constructs the Helmholtz-filtered
   polynomials $w_j$, convective Cauchy-product polynomials $C_m$, wall momentum polynomials
   $P_{\alpha, m}$, their $\alpha = 0$ Prandtl limit $P_{0, m}$, and the lower-order right-hand
   side $G_{\alpha, \nu, m}$, proving sharp variable-support bounds ($C_m$ involves only
   $a_1, \dots, a_{m + 1}$ with streamwise derivative order at most $1$) and order-zero
   triangularity in the eliminated block $a_4, a_5, \dots$.

## Main declarations

* `Papers.arxiv_2609_16442.WallIndet`, `Papers.arxiv_2609_16442.WallIndet.toNat`,
  `Papers.arxiv_2609_16442.wallJet`, `Papers.arxiv_2609_16442.wallElimRanking`,
  `Papers.arxiv_2609_16442.wallOrderlyRanking`: wall differential indeterminates, no-slip jet
  monomial helper, and canonical elimination and orderly Ritt–Kolchin differential rankings.
* `Papers.arxiv_2609_16442.filteredWallPoly`, `Papers.arxiv_2609_16442.convectiveWallPoly`,
  `Papers.arxiv_2609_16442.lerayAlphaWallPoly`, `Papers.arxiv_2609_16442.prandtlWallPoly`,
  `Papers.arxiv_2609_16442.lerayAlphaWallRhs`,
  `Papers.arxiv_2609_16442.lerayAlphaWallPoly_eq_sub_rhs`: Helmholtz-filtered, convective,
  Leray-$\alpha$, and Prandtl wall differential polynomials and order-zero linear isolation form.
* `Papers.arxiv_2609_16442.mem_vars_convectiveWallPoly`,
  `Papers.arxiv_2609_16442.mem_vars_convectiveWallPoly_one`,
  `Papers.arxiv_2609_16442.mem_vars_lerayAlphaWallRhs`,
  `Papers.arxiv_2609_16442.lerayAlphaWallRhs_lt_and_triangular`: sharp variable-support bounds,
  $m = 1$ sharpness witness ($\dot{a}_2$ occurrence for $\alpha \ne 0$), and elimination-ranking
  triangularity.

## Source correspondence

Corresponds to Sections 2–3 (`template.tex`, lines 264–479):

* Differential polynomial ring and rankings (Section 2, lines 264–310; Section 3, lines 433,
  462–465): `Papers.arxiv_2609_16442.WallIndet`, `Papers.arxiv_2609_16442.wallJet`,
  `Papers.arxiv_2609_16442.wallElimRanking`, `Papers.arxiv_2609_16442.wallOrderlyRanking`.
* Wall differential polynomials $w_j$, $C_m$, $P_{\alpha, m}$, $P_{0, m}$, and triangular
  variable support (Section 3, lines 433–479): `Papers.arxiv_2609_16442.filteredWallPoly`,
  `Papers.arxiv_2609_16442.convectiveWallPoly`, `Papers.arxiv_2609_16442.lerayAlphaWallPoly`,
  `Papers.arxiv_2609_16442.prandtlWallPoly`, `Papers.arxiv_2609_16442.lerayAlphaWallRhs`,
  `Papers.arxiv_2609_16442.mem_vars_convectiveWallPoly`,
  `Papers.arxiv_2609_16442.lerayAlphaWallRhs_lt_and_triangular`.

## Formalization Notes

* **Displayed ranking inequalities vs. leader $a_{m + 4}$ (lines 433 vs. 462–465)**: Line 433
  specifies a spatial elimination ranking ($a_k \prec a_{k + 1}$), whereas lines 463–464 display
  the orderly chain $p \prec a_1 \prec a_2 \prec \dots \prec \dot{a}_1 \prec \dot{a}_2 \prec \dots$
  placing first streamwise derivatives above all order-zero variables. Both rankings are defined
  here (`Papers.arxiv_2609_16442.wallElimRanking` and
  `Papers.arxiv_2609_16442.wallOrderlyRanking`);
  `Papers.arxiv_2609_16442.convectiveWallPoly_one` and
  `Papers.arxiv_2609_16442.mem_vars_convectiveWallPoly_one` exhibit the convective term
  $-2 \alpha^2 a_1 \dot{a}_2$ in $C_1$ ($\alpha \ne 0$), while
  `Papers.arxiv_2609_16442.lerayAlphaWallRhs_lt_and_triangular` establishes the strict
  lower-order bound for $G_{\alpha, \nu, m}$ below $a_{m + 4}$ under
  `Papers.arxiv_2609_16442.wallElimRanking`.
-/

@[expose] public section

namespace Papers.arxiv_2609_16442

/-! ### 1. Wall Differential Indeterminates and Rankings -/

section WallIndetAndRankings

/-- Differential indeterminates along the wall $y = 0$: `pressure` represents the streamwise
pressure $p(x)$ and `wallA k` ($k \in \mathbb{N}$) represents the $(k + 1)$-th wall-normal velocity
Taylor coefficient $a_{k + 1}(x)$ (with $a_0 = 0$ enforced by no-slip). -/
inductive WallIndet
  /-- Streamwise pressure differential indeterminate $p$. -/
  | pressure
  /-- $(k + 1)$-th wall-normal velocity Taylor indeterminate $a_{k + 1}$. -/
  | wallA (k : ℕ)
  deriving DecidableEq

/-- Canonical natural-number encoding of `WallIndet` sending `pressure ↦ 0` and
`wallA k ↦ k + 1`. -/
def WallIndet.toNat : WallIndet → ℕ
  | .pressure => 0
  | .wallA k => k + 1

/-- `WallIndet.toNat` maps `pressure` to `0`. -/
@[simp, grind =]
theorem WallIndet.toNat_pressure : WallIndet.pressure.toNat = 0 := rfl

/-- `WallIndet.toNat` maps `wallA k` to `k + 1`. -/
@[simp, grind =]
theorem WallIndet.toNat_wallA (k : ℕ) : (WallIndet.wallA k).toNat = k + 1 := rfl

/-- `WallIndet.toNat` is injective. -/
theorem WallIndet.toNat_injective : Function.Injective WallIndet.toNat
  | .pressure, .pressure, _ => rfl
  | .pressure, .wallA k, h => absurd h (Nat.zero_ne_add_one k)
  | .wallA k, .pressure, h => absurd h (Nat.add_one_ne_zero k)
  | .wallA _, .wallA _, h => congrArg WallIndet.wallA (Nat.succ.inj h)

/-- Canonical linear order $p < a_1 < a_2 < a_3 < \dots$ on `WallIndet`. -/
instance instLinearOrderWallIndet : LinearOrder WallIndet where
  le u v := u.toNat ≤ v.toNat
  lt u v := u.toNat < v.toNat
  le_refl u := Nat.le_refl u.toNat
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge u v := Nat.lt_iff_le_and_not_ge
  le_antisymm _ _ h1 h2 := WallIndet.toNat_injective (Nat.le_antisymm h1 h2)
  le_total u v := Nat.le_total u.toNat v.toNat
  toDecidableLE u v := inferInstanceAs (Decidable (u.toNat ≤ v.toNat))
  toDecidableLT u v := inferInstanceAs (Decidable (u.toNat < v.toNat))
  toDecidableEq := inferInstance
  min u v := if u.toNat ≤ v.toNat then u else v
  max u v := if u.toNat ≤ v.toNat then v else u

/-- Well-foundedness of `<` on `WallIndet`. -/
instance instWellFoundedLTWallIndet : WellFoundedLT WallIndet :=
  InvImage.wf WallIndet.toNat wellFounded_lt

/-- `pressure` ranks strictly below every `wallA k`. -/
@[simp]
theorem WallIndet.pressure_lt_wallA (k : ℕ) : WallIndet.pressure < WallIndet.wallA k :=
  Nat.zero_lt_succ k

/-- No `WallIndet` ranks strictly below `pressure`. -/
@[simp]
theorem WallIndet.not_lt_pressure (u : WallIndet) : ¬ u < WallIndet.pressure :=
  Nat.not_lt_zero u.toNat

/-- `pressure` is the least element of `WallIndet`. -/
@[simp]
theorem WallIndet.pressure_le (u : WallIndet) : WallIndet.pressure ≤ u :=
  Nat.zero_le u.toNat

/-- Strict comparison between velocity Taylor indeterminates `wallA j` and `wallA k`. -/
@[simp, grind =]
theorem WallIndet.wallA_lt_wallA_iff {j k : ℕ} :
    WallIndet.wallA j < WallIndet.wallA k ↔ j < k :=
  Nat.succ_lt_succ_iff

/-- Reflexive comparison between velocity Taylor indeterminates `wallA j` and `wallA k`. -/
@[simp, grind =]
theorem WallIndet.wallA_le_wallA_iff {j k : ℕ} :
    WallIndet.wallA j ≤ WallIndet.wallA k ↔ j ≤ k :=
  Nat.succ_le_succ_iff

/-- Jet monomial helper representing $\partial_x^r a_j$ in `MvPolynomial (WallIndet × ℕ) ℝ`,
incorporating the no-slip boundary condition $a_0 = 0$ at $j = 0$ and sending $j = k + 1$ to
`X (WallIndet.wallA k, r)`. -/
noncomputable def wallJet (j r : ℕ) : MvPolynomial (WallIndet × ℕ) ℝ :=
  if j = 0 then 0 else MvPolynomial.X (WallIndet.wallA (j - 1), r)

/-- Definitional unfolding of `wallJet`. -/
theorem wallJet_def (j r : ℕ) :
    wallJet j r = if j = 0 then 0 else MvPolynomial.X (WallIndet.wallA (j - 1), r) := rfl

/-- No-slip vanishing `wallJet 0 r = 0` ($a_0 = 0$). -/
@[simp, grind =]
theorem wallJet_zero (r : ℕ) : wallJet 0 r = 0 := rfl

/-- Evaluation of `wallJet (k + 1) r` as `X (WallIndet.wallA k, r)`. -/
@[simp, grind =]
theorem wallJet_succ (k r : ℕ) :
    wallJet (k + 1) r = MvPolynomial.X (WallIndet.wallA k, r) := rfl

/-- Streamwise formal differentiation `differentialDeriv ℝ WallIndet` shifts the jet order of
`wallJet j r` to `wallJet j (r + 1)`. -/
@[simp, grind =]
theorem differentialDeriv_wallJet (j r : ℕ) :
    MvPolynomial.differentialDeriv ℝ WallIndet (wallJet j r) = wallJet j (r + 1) := by
  rcases j with _ | k <;> simp

/-- Canonical spatial elimination ranking on `WallIndet × ℕ`, comparing `WallIndet` indices first
and streamwise derivative orders second. -/
def wallElimRanking : MvPolynomial.DifferentialRanking WallIndet :=
  MvPolynomial.DifferentialRanking.elimination WallIndet

/-- Definitional unfolding of `wallElimRanking`. -/
theorem wallElimRanking_def :
    wallElimRanking = MvPolynomial.DifferentialRanking.elimination WallIndet := rfl

/-- Strict inequality characterization for `wallElimRanking`. -/
@[simp, grind =]
theorem wallElimRanking_lt_iff {p q : WallIndet × ℕ} :
    wallElimRanking.lt p q ↔ p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2 :=
  MvPolynomial.DifferentialRanking.elimination_lt_iff

/-- Reflexive inequality characterization for `wallElimRanking`. -/
@[simp, grind =]
theorem wallElimRanking_le_iff {p q : WallIndet × ℕ} :
    wallElimRanking.le p q ↔ p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2 :=
  MvPolynomial.DifferentialRanking.elimination_le_iff

/-- Canonical streamwise-orderly ranking on `WallIndet × ℕ`, comparing streamwise derivative orders
first and `WallIndet` indices second. -/
def wallOrderlyRanking : MvPolynomial.DifferentialRanking WallIndet :=
  MvPolynomial.DifferentialRanking.orderly WallIndet

/-- Definitional unfolding of `wallOrderlyRanking`. -/
theorem wallOrderlyRanking_def :
    wallOrderlyRanking = MvPolynomial.DifferentialRanking.orderly WallIndet := rfl

/-- Strict inequality characterization for `wallOrderlyRanking`. -/
@[simp, grind =]
theorem wallOrderlyRanking_lt_iff {p q : WallIndet × ℕ} :
    wallOrderlyRanking.lt p q ↔ p.2 < q.2 ∨ p.2 = q.2 ∧ p.1 < q.1 :=
  MvPolynomial.DifferentialRanking.orderly_lt_iff

/-- Reflexive inequality characterization for `wallOrderlyRanking`. -/
@[simp, grind =]
theorem wallOrderlyRanking_le_iff {p q : WallIndet × ℕ} :
    wallOrderlyRanking.le p q ↔ p.2 < q.2 ∨ p.2 = q.2 ∧ p.1 ≤ q.1 :=
  MvPolynomial.DifferentialRanking.orderly_le_iff

end WallIndetAndRankings

/-! ### 2. Leray-$\alpha$ and Prandtl Wall Differential Polynomials -/

section WallPolynomials

/-- Helmholtz-filtered wall Taylor differential polynomial
$w_j = a_j - \alpha^2 (j + 2)(j + 1) a_{j + 2}$ in `MvPolynomial (WallIndet × ℕ) ℝ`. -/
noncomputable def filteredWallPoly (α : ℝ) (j : ℕ) : MvPolynomial (WallIndet × ℕ) ℝ :=
  wallJet j 0 -
    MvPolynomial.C (α ^ 2 * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) * wallJet (j + 2) 0

/-- Definitional unfolding of `filteredWallPoly`. -/
theorem filteredWallPoly_def (α : ℝ) (j : ℕ) :
    filteredWallPoly α j =
      wallJet j 0 -
        MvPolynomial.C (α ^ 2 * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) * wallJet (j + 2) 0 := rfl

/-- At $\alpha = 0$, `filteredWallPoly 0 j` reduces to the unfiltered jet `wallJet j 0`. -/
@[simp]
theorem filteredWallPoly_zero_left (j : ℕ) : filteredWallPoly 0 j = wallJet j 0 := by
  simp [filteredWallPoly_def]

/-- Streamwise formal derivative of `filteredWallPoly α j`. -/
theorem differentialDeriv_filteredWallPoly (α : ℝ) (j : ℕ) :
    MvPolynomial.differentialDeriv ℝ WallIndet (filteredWallPoly α j) =
      wallJet j 1 -
        MvPolynomial.C (α ^ 2 * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) * wallJet (j + 2) 1 := by
  rw [filteredWallPoly_def, map_sub, ← MvPolynomial.smul_eq_C_mul, Derivation.map_smul,
    MvPolynomial.smul_eq_C_mul, differentialDeriv_wallJet, differentialDeriv_wallJet]

/-- Convective Cauchy-product differential polynomial $C_m \in \mathbb{R}\{p, a_1, a_2, \dots\}$ at
wall-normal order $y^m$:
$C_m = \sum_{i=1}^m a_i \dot{w}_{m - i} - \sum_{i=2}^m \frac{m - i + 1}{i} \dot{a}_{i - 1}
w_{m - i + 1}$. -/
noncomputable def convectiveWallPoly (α : ℝ) (m : ℕ) : MvPolynomial (WallIndet × ℕ) ℝ :=
  (∑ i ∈ Finset.Icc 1 m,
      wallJet i 0 * MvPolynomial.differentialDeriv ℝ WallIndet (filteredWallPoly α (m - i))) -
    (∑ i ∈ Finset.Icc 2 m,
      MvPolynomial.C (((m - i + 1 : ℕ) : ℝ) / (i : ℝ)) * wallJet (i - 1) 1 *
        filteredWallPoly α (m - i + 1))

/-- Definitional unfolding of `convectiveWallPoly`. -/
theorem convectiveWallPoly_def (α : ℝ) (m : ℕ) :
    convectiveWallPoly α m =
      (∑ i ∈ Finset.Icc 1 m,
          wallJet i 0 *
            MvPolynomial.differentialDeriv ℝ WallIndet (filteredWallPoly α (m - i))) -
        (∑ i ∈ Finset.Icc 2 m,
          MvPolynomial.C (((m - i + 1 : ℕ) : ℝ) / (i : ℝ)) * wallJet (i - 1) 1 *
            filteredWallPoly α (m - i + 1)) := rfl

/-- At order $m = 0$, `convectiveWallPoly α 0 = 0` by no-slip. -/
@[simp, grind =]
theorem convectiveWallPoly_zero (α : ℝ) : convectiveWallPoly α 0 = 0 := by
  simp [convectiveWallPoly_def]

/-- Explicit formula for `convectiveWallPoly α 1`:
$C_1 = -2 \alpha^2 a_1 \dot{a}_2 = -C(2 \alpha^2) X_{a_1, 0} X_{a_2, 1}$. -/
theorem convectiveWallPoly_one (α : ℝ) :
    convectiveWallPoly α 1 =
      -MvPolynomial.C (2 * α ^ 2) * MvPolynomial.X (WallIndet.wallA 0, 0) *
        MvPolynomial.X (WallIndet.wallA 1, 1) := by
  have hIcc2 : (Finset.Icc 2 1 : Finset ℕ) = ∅ := Finset.Icc_eq_empty (by omega)
  rw [convectiveWallPoly_def, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, hIcc2,
    Finset.sum_empty, sub_zero, differentialDeriv_filteredWallPoly, wallJet_zero, zero_sub,
    wallJet_succ, wallJet_succ]
  have hc : α ^ 2 * ((0 + 2 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ) = 2 * α ^ 2 := by push_cast; ring
  rw [hc]
  ring

/-- Explicit formula for the Prandtl ($\alpha = 0$) convective polynomial at order $m = 2$:
$C_2|_{\alpha = 0} = \frac{1}{2} a_1 \dot{a}_1$. -/
theorem convectiveWallPoly_zero_two :
    convectiveWallPoly 0 2 =
      MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (WallIndet.wallA 0, 0) *
        MvPolynomial.X (WallIndet.wallA 0, 1) := by
  have h12 : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  rw [convectiveWallPoly_def, h12, Finset.sum_pair (by decide), Finset.Icc_self,
    Finset.sum_singleton]
  simp_rw [filteredWallPoly_zero_left, differentialDeriv_wallJet]
  simp only [Nat.reduceSub, Nat.reduceAdd, wallJet_succ, wallJet_zero, mul_zero, add_zero,
    Nat.cast_one, Nat.cast_ofNat]
  have hc : (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.C (1 / 2 : ℝ) :
      MvPolynomial (WallIndet × ℕ) ℝ) = 1 := by
    rw [← map_add]; norm_num
  linear_combination -hc *
    (MvPolynomial.X (WallIndet.wallA 0, 0) * MvPolynomial.X (WallIndet.wallA 0, 1))

/-- Order-`m` Leray-$\alpha$ wall momentum differential polynomial
$P_{\alpha, m} = \alpha^2 \nu \frac{(m + 4)!}{m!} a_{m + 4} - \nu (m + 2)(m + 1) a_{m + 2} +
C_m + \dot{p}\, \delta_{m, 0}$. -/
noncomputable def lerayAlphaWallPoly (α ν : ℝ) (m : ℕ) : MvPolynomial (WallIndet × ℕ) ℝ :=
  MvPolynomial.C (α ^ 2 * ν * (((m + 4).factorial : ℝ) / (m.factorial : ℝ))) *
      MvPolynomial.X (WallIndet.wallA (m + 3), 0) -
    MvPolynomial.C (ν * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * wallJet (m + 2) 0 +
    convectiveWallPoly α m +
    MvPolynomial.C (kroneckerZero m) * MvPolynomial.X (WallIndet.pressure, 1)

/-- Definitional unfolding of `lerayAlphaWallPoly`. -/
theorem lerayAlphaWallPoly_def (α ν : ℝ) (m : ℕ) :
    lerayAlphaWallPoly α ν m =
      MvPolynomial.C (α ^ 2 * ν * (((m + 4).factorial : ℝ) / (m.factorial : ℝ))) *
          MvPolynomial.X (WallIndet.wallA (m + 3), 0) -
        MvPolynomial.C (ν * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * wallJet (m + 2) 0 +
        convectiveWallPoly α m +
        MvPolynomial.C (kroneckerZero m) * MvPolynomial.X (WallIndet.pressure, 1) := rfl

/-- Classical Prandtl ($\alpha = 0$) wall momentum differential polynomial
$P_{0, m} = -\nu (m + 2)(m + 1) a_{m + 2} + C_m|_{\alpha = 0} + \dot{p}\, \delta_{m, 0}$. -/
noncomputable def prandtlWallPoly (ν : ℝ) (m : ℕ) : MvPolynomial (WallIndet × ℕ) ℝ :=
  lerayAlphaWallPoly 0 ν m

/-- Definitional unfolding of `prandtlWallPoly`. -/
theorem prandtlWallPoly_def (ν : ℝ) (m : ℕ) : prandtlWallPoly ν m = lerayAlphaWallPoly 0 ν m := rfl

/-- Lower-order right-hand side $G_{\alpha, \nu, m}$ isolated when rewriting
$P_{\alpha, m} = C(S_{\alpha, m})\, X_{a_{m + 4}, 0} - G_{\alpha, \nu, m}$. -/
noncomputable def lerayAlphaWallRhs (α ν : ℝ) (m : ℕ) : MvPolynomial (WallIndet × ℕ) ℝ :=
  MvPolynomial.C (ν * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * wallJet (m + 2) 0 -
    convectiveWallPoly α m -
    MvPolynomial.C (kroneckerZero m) * MvPolynomial.X (WallIndet.pressure, 1)

/-- Definitional unfolding of `lerayAlphaWallRhs`. -/
theorem lerayAlphaWallRhs_def (α ν : ℝ) (m : ℕ) :
    lerayAlphaWallRhs α ν m =
      MvPolynomial.C (ν * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * wallJet (m + 2) 0 -
        convectiveWallPoly α m -
        MvPolynomial.C (kroneckerZero m) * MvPolynomial.X (WallIndet.pressure, 1) := rfl

/-- Order-zero linear isolation form of `lerayAlphaWallPoly`:
$P_{\alpha, m} = C\bigl(\alpha^2 \nu \frac{(m + 4)!}{m!}\bigr) X_{a_{m + 4}, 0} -
G_{\alpha, \nu, m}$. -/
theorem lerayAlphaWallPoly_eq_sub_rhs (α ν : ℝ) (m : ℕ) :
    lerayAlphaWallPoly α ν m =
      MvPolynomial.C (α ^ 2 * ν * (((m + 4).factorial : ℝ) / (m.factorial : ℝ))) *
          MvPolynomial.X (WallIndet.wallA (m + 3), 0) -
        lerayAlphaWallRhs α ν m := by
  rw [lerayAlphaWallPoly_def, lerayAlphaWallRhs_def]
  ring

private lemma vars_C_mul_subset_wall (r : ℝ) (P : MvPolynomial (WallIndet × ℕ) ℝ) :
    (MvPolynomial.C r * P).vars ⊆ P.vars := by
  intro v hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with hvC | hvP
  · rw [MvPolynomial.vars_C] at hvC
    exact absurd hvC (Finset.notMem_empty v)
  · exact hvP

private lemma mem_vars_wallJet {j r : ℕ} {v : WallIndet × ℕ} (hv : v ∈ (wallJet j r).vars) :
    1 ≤ j ∧ v = (WallIndet.wallA (j - 1), r) := by
  rcases j with _ | k
  · simp at hv
  · rw [wallJet_succ, MvPolynomial.vars_X, Finset.mem_singleton] at hv
    exact ⟨Nat.succ_pos k, hv⟩

private lemma mem_vars_filteredWallPoly {α : ℝ} {j : ℕ} {v : WallIndet × ℕ}
    (hv : v ∈ (filteredWallPoly α j).vars) :
    ∃ k ≤ j + 1, v = (WallIndet.wallA k, 0) := by
  rw [filteredWallPoly_def] at hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hv) with hv1 | hv2
  · obtain ⟨hj, rfl⟩ := mem_vars_wallJet hv1
    exact ⟨j - 1, by omega, rfl⟩
  · obtain ⟨_, rfl⟩ := mem_vars_wallJet (vars_C_mul_subset_wall _ _ hv2)
    exact ⟨j + 1, le_rfl, rfl⟩

private lemma mem_vars_deriv_filteredWallPoly {α : ℝ} {j : ℕ} {v : WallIndet × ℕ}
    (hv : v ∈ (MvPolynomial.differentialDeriv ℝ WallIndet (filteredWallPoly α j)).vars) :
    ∃ k ≤ j + 1, v = (WallIndet.wallA k, 1) := by
  rw [differentialDeriv_filteredWallPoly] at hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hv) with hv1 | hv2
  · obtain ⟨hj, rfl⟩ := mem_vars_wallJet hv1
    exact ⟨j - 1, by omega, rfl⟩
  · obtain ⟨_, rfl⟩ := mem_vars_wallJet (vars_C_mul_subset_wall _ _ hv2)
    exact ⟨j + 1, le_rfl, rfl⟩

/-- Sharp variable-support bound for `convectiveWallPoly α m`: every jet variable `(u, r)`
appearing in $C_m$ satisfies $u = \mathrm{wallA}\; k$ with $k \le m$ (i.e., only $a_1, \dots,
a_{m + 1}$ appear, and no pressure or $a_{m + 2}, a_{m + 3}$ terms occur) and $r \le 1$. -/
theorem mem_vars_convectiveWallPoly {α : ℝ} {m : ℕ} {v : WallIndet × ℕ}
    (hv : v ∈ (convectiveWallPoly α m).vars) :
    (∃ k ≤ m, v.1 = WallIndet.wallA k) ∧ v.2 ≤ 1 := by
  rw [convectiveWallPoly_def] at hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hv) with hvS1 | hvS2
  · obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hvS1)
    rw [Finset.mem_Icc] at hi
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hvi) with hvA | hvW
    · obtain ⟨_, rfl⟩ := mem_vars_wallJet hvA
      exact ⟨⟨i - 1, by omega, rfl⟩, by omega⟩
    · obtain ⟨k, hk, rfl⟩ := mem_vars_deriv_filteredWallPoly hvW
      exact ⟨⟨k, by omega, rfl⟩, le_rfl⟩
  · obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hvS2)
    rw [Finset.mem_Icc] at hi
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hvi) with hvCA | hvW
    · obtain ⟨_, rfl⟩ := mem_vars_wallJet (vars_C_mul_subset_wall _ _ hvCA)
      exact ⟨⟨i - 2, by omega, rfl⟩, le_rfl⟩
    · obtain ⟨k, hk, rfl⟩ := mem_vars_filteredWallPoly hvW
      exact ⟨⟨k, by omega, rfl⟩, by omega⟩

/-- Sharpness of the `k ≤ m` bound in `mem_vars_convectiveWallPoly`: for `α ≠ 0` and `m = 1`, the
jet variable `(WallIndet.wallA 1, 1)` ($\dot{a}_2$) genuinely occurs in
`convectiveWallPoly α 1`. -/
theorem mem_vars_convectiveWallPoly_one {α : ℝ} (hα : α ≠ 0) :
    (WallIndet.wallA 1, 1) ∈ (convectiveWallPoly α 1).vars := by
  rw [convectiveWallPoly_one, MvPolynomial.mem_vars_iff_mem_support]
  let s : (WallIndet × ℕ) →₀ ℕ :=
    Finsupp.single (WallIndet.wallA 0, 0) 1 + Finsupp.single (WallIndet.wallA 1, 1) 1
  have hmon : -MvPolynomial.C (2 * α ^ 2) * MvPolynomial.X (WallIndet.wallA 0, 0) *
      MvPolynomial.X (WallIndet.wallA 1, 1) = MvPolynomial.monomial s (-2 * α ^ 2) := by
    rw [← MvPolynomial.C_neg, MvPolynomial.C_apply, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]
    simp [s]
  rw [hmon]
  refine ⟨s, ?_, ?_⟩
  · simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, ↓reduceIte]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hα)
  · simp [s]

/-- Variable-support classification for `lerayAlphaWallRhs α ν m`: every variable `(u, r)`
occurring in `lerayAlphaWallRhs α ν m` is either `pressure` or `wallA k` with `k ≤ m + 1`. -/
theorem mem_vars_lerayAlphaWallRhs {α ν : ℝ} {m : ℕ} {v : WallIndet × ℕ}
    (hv : v ∈ (lerayAlphaWallRhs α ν m).vars) :
    v.1 = WallIndet.pressure ∨ ∃ k ≤ m + 1, v.1 = WallIndet.wallA k := by
  rw [lerayAlphaWallRhs_def] at hv
  rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hv) with hv12 | hvP
  · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hv12) with hvVisc | hvConv
    · obtain ⟨_, rfl⟩ := mem_vars_wallJet (vars_C_mul_subset_wall _ _ hvVisc)
      exact Or.inr ⟨m + 1, le_rfl, rfl⟩
    · obtain ⟨⟨k, hk, hk1⟩, _⟩ := mem_vars_convectiveWallPoly hvConv
      exact Or.inr ⟨k, by omega, hk1⟩
  · have hvX := vars_C_mul_subset_wall _ _ hvP
    rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvX
    rw [hvX]
    exact Or.inl rfl

/-- Exact elimination-ranking and triangular-support bounds for `lerayAlphaWallRhs`: every variable
`v ∈ (lerayAlphaWallRhs α ν m).vars` ranks strictly below `(WallIndet.wallA (m + 3), 0)` in
`wallElimRanking` and involves `WallIndet.wallA (k + 3)` only for `k < m`. -/
theorem lerayAlphaWallRhs_lt_and_triangular (α ν : ℝ) (m : ℕ) :
    (∀ v ∈ (lerayAlphaWallRhs α ν m).vars,
        wallElimRanking.lt v (WallIndet.wallA (m + 3), 0)) ∧
      (∀ v ∈ (lerayAlphaWallRhs α ν m).vars,
        ∀ k : ℕ, v.1 = WallIndet.wallA (k + 3) → k < m) := by
  refine ⟨fun v hv ↦ ?_, fun v hv k hvk ↦ ?_⟩
  · rcases mem_vars_lerayAlphaWallRhs hv with hp | ⟨k, hk, hvk⟩
    · rw [wallElimRanking_lt_iff, hp]
      exact Or.inl (WallIndet.pressure_lt_wallA (m + 3))
    · rw [wallElimRanking_lt_iff, hvk]
      exact Or.inl (WallIndet.wallA_lt_wallA_iff.mpr (by omega))
  · rcases mem_vars_lerayAlphaWallRhs hv with hp | ⟨j, hj, hvj⟩
    · rw [hp] at hvk
      cases hvk
    · rw [hvj] at hvk
      cases hvk
      omega

end WallPolynomials

end Papers.arxiv_2609_16442
