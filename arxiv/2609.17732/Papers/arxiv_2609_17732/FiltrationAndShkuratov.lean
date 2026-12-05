module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artyom Kuninets, Ekaterina Malygina,
   Evgeniy Melnichuk, "A Polynomial-Time Attack on the McEliece Cryptosystem on Elliptic Codes
   with Arbitrary Divisors", arXiv:2609.17732 (v1), https://arxiv.org/abs/2609.17732. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.FunctionField.GoppaFiltration
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2609_17732.Defs
public import Papers.arxiv_2609_17732.RiemannRochSingle

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree

/-!
# `[CMP17]` `P`-Filtration, Error-Correcting Pairs, and Shkuratov Constraints (`arXiv:2609.17732v1`)

Formalization of §3.1.1 (`sec:filtration`: `prop:V_i`, `prop:U_i`, base cases `V_0` and `V_{-1}`,
and the `[CMP17]` error-correcting-pair decoding step) and §3.2 (`sec:sh25`: `alg:a1`, `eq1`, and
Shkuratov's algebraic & curve-isomorphism constraints `l = 0, c₃ = a/c, c₂ = -e, c₁ = a₂ a - b,
b = 0`).

## Main declarations

* `Papers.«arxiv-2609.17732».pFiltrationV_zero`, `Papers.«arxiv-2609.17732».pFiltrationV_neg_one`:
  base identifications of `V_0` (punctured code) and `V_{-1}` (shortened code).
* `Papers.«arxiv-2609.17732».pFiltrationV_neg_rec`,
  `Papers.«arxiv-2609.17732».pFiltrationV_pos_rec`:
  sharp `[CMP17]` Proposition 20 recurrences (`prop:V_i`), with sharp threshold `i ≤ deg G - 2g - 1`
  on the negative side and `i ≤ (n - 4)/2 - deg G` on the positive side.
* `Papers.«arxiv-2609.17732».pFiltrationU_eq_schurConductor`,
  `Papers.«arxiv-2609.17732».pFiltrationV_eq_schurConductor`,
  `Papers.«arxiv-2609.17732».pFiltration_recover_U2_V2`:
  `[CMP17]` Proposition 23 (`prop:U_i`) and recovery of `V_{-2}`, `U_2`, and `V_2` across the
  full paper regime `5 ≤ deg G ≤ n/2 - 1`.
* `Papers.«arxiv-2609.17732».isErrorCorrectingPair_shortenAt_euclideanDual`,
  `Papers.«arxiv-2609.17732».eq_of_restrict_compl_mem_euclideanDual_ellipticGoppaCode`:
  shortened `[CMP17]` `t`-ECP decoding and unique recovery of the dropped coordinate `i₀`.
* `Papers.«arxiv-2609.17732».systematicGeneratorMatrix_eq_mul_of_generatedBy`:
  McEliece key-generation left/right matrix equivalences (`S * G_gen = (I_k | G_pub)` and
  evaluation-point permutation `G_gen.submatrix id e = G_gen * e⁻¹.permMatrix F`).
* `Papers.«arxiv-2609.17732».linearIndependent_one_shkuratovG1`,
  `Papers.«arxiv-2609.17732».shkuratov_eq1_iff`,
  `Papers.«arxiv-2609.17732».shkuratovCurveIso_quadratic_vanishing`,
  `Papers.«arxiv-2609.17732».shkuratovSystem_nonvacuous`:
  exact algebraic equivalence for Shkuratov's `eq1`, quadratic vanishing `b = 0`, and joint
  non-vacuity over `ℚ`.

## Source correspondence

* `Attack.tex`:
  - `alg:McEliece_keygen` (lines 310–340), `prop:V_i` (lines 360–373),
    `prop:U_i` (lines 375–387), `V_0`/`V_{-1}` & ECP (lines 392–404)
  - §3.2 `alg:a1` & `eq1` constraints (lines 432–491)

All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17732

open Polynomial TauCeti AlgebraicGeometry
open WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

/-! ### 1. `[CMP17]` `P`-filtration base cases and Propositions 20 & 23 (§3.1.1) -/

section PFiltration

variable {F ι : Type*} [Field F]

/-- Congruence for `ellipticGoppaCode` when two divisors are equal. -/
theorem ellipticGoppaCode_congr (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    {A B : TauCeti.Divisor F W.toAffine.FunctionField} (hAB : A = B)
    (hA : ∀ i, A.coeff (ellipticPlace W (P i)) = 0)
    (hB : ∀ i, B.coeff (ellipticPlace W (P i)) = 0) :
    ellipticGoppaCode W P A hA = ellipticGoppaCode W P B hB := by
  subst hAB
  rfl

private lemma card_compl_singleton_int [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    (Fintype.card ({i₀}ᶜ : Set ι) : ℤ) = (Fintype.card ι : ℤ) - 1 := by
  have hcard : Fintype.card ({i₀}ᶜ : Set ι) = Fintype.card ι - 1 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ Set.mem_compl_iff {i₀} x),
      Fintype.card_subtype_compl]
    simp
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  omega

/-- Base element `V_0 = C_L(D - P_{i₀}, G)` is the punctured code at `i₀` (§3.1.1, L393). -/
theorem pFiltrationV_zero (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (hPinj : Function.Injective P) {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (i₀ : ι) :
    pFiltrationV W P hPinj G hG i₀ 0 = TauCeti.punctureAt (ellipticGoppaCode W P G hG) i₀ := by
  rw [pFiltrationV_def, ellipticGoppaCode_def, ellipticGoppaCode_def,
    TauCeti.Divisor.punctureAt_goppaEvalCode]
  exact TauCeti.Divisor.goppaEvalCode_congr (P := ellipticPlace W ∘ P ∘ Subtype.val)
    (fun j ↦ ellipticPlace_degree W (P j.1)) (by simp) _ _

/-- Base element `V_{-1} = C_L(D - P_{i₀}, G - P_{i₀})` is the shortened code at `i₀`
(§3.1.1, L395). -/
theorem pFiltrationV_neg_one (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (hPinj : Function.Injective P) {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (i₀ : ι) :
    pFiltrationV W P hPinj G hG i₀ (-1) = TauCeti.shortenAt (ellipticGoppaCode W P G hG) i₀ := by
  have hPinj' : Function.Injective (ellipticPlace W ∘ P) := (ellipticPlace_injective W).comp hPinj
  rw [pFiltrationV_def, ellipticGoppaCode_def, ellipticGoppaCode_def,
    TauCeti.Divisor.shortenAt_goppaEvalCode hPinj']
  exact TauCeti.Divisor.goppaEvalCode_congr (P := ellipticPlace W ∘ P ∘ Subtype.val)
    (fun j ↦ ellipticPlace_degree W (P j.1))
    (by rw [neg_one_smul, ← sub_eq_add_neg]; rfl) _ _

private lemma ellipticPlace_comp_compl_injective (W : WeierstrassCurve F) [W.IsElliptic]
    {P : ι → W.toAffine.Point} (hPinj : Function.Injective P) (i₀ : ι) :
    Function.Injective (ellipticPlace W ∘ P ∘ Subtype.val : ({i₀}ᶜ : Set ι) → _) :=
  (ellipticPlace_injective W).comp (hPinj.comp Subtype.val_injective)

private lemma ellipticPlace_compl_ne_self (W : WeierstrassCurve F) [W.IsElliptic]
    {P : ι → W.toAffine.Point} (hPinj : Function.Injective P) (i₀ : ι)
    (j : ({i₀}ᶜ : Set ι)) : ellipticPlace W (P j.1) ≠ ellipticPlace W (P i₀) :=
  (ellipticPlace_injective W).ne (hPinj.ne j.2)

section PerfectFintype

variable [PerfectField F] [Fintype ι]

/-- **`[CMP17]` Proposition 20 (`prop:V_i`, negative side)** on an elliptic curve (`g = 1`),
under the sharp upper bound `i ≤ deg G - 2g - 1 = deg G - 3` (and `2(deg G - i) ≤ n - 3`). -/
theorem pFiltrationV_neg_rec (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (hPinj : Function.Injective P) {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (i₀ : ι) {i : ℤ}
    (hlow : 2 * (TauCeti.Divisor.degree G - i) ≤ (Fintype.card ι : ℤ) - 3)
    (hhigh : i ≤ TauCeti.Divisor.degree G - 3) :
    Submodule.schurConductor
        (pFiltrationV W P hPinj G hG i₀ (-i + 1))
        (Submodule.schurSquare (pFiltrationV W P hPinj G hG i₀ (-i))) =
      pFiltrationV W P hPinj G hG i₀ (-i - 1) ∧
    pFiltrationV W P hPinj G hG i₀ (-i) ⊓
        Submodule.schurConductor
          (pFiltrationV W P hPinj G hG i₀ (-i + 1))
          (Submodule.schurSquare (pFiltrationV W P hPinj G hG i₀ (-i))) =
      pFiltrationV W P hPinj G hG i₀ (-i - 1) := by
  classical
  have hcard := card_compl_singleton_int i₀
  have hres := TauCeti.Divisor.schurConductor_goppaEvalCode_filtration_neg
    W.toAffine.isFunctionField W.toAffine.isIntegrallyClosedIn_functionField
    (ellipticPlace_comp_compl_injective W hPinj i₀)
    (fun j ↦ ellipticPlace_degree W (P j.1)) (ellipticPlace_degree W (P i₀))
    (ellipticPlace_compl_ne_self W hPinj i₀) (fun j ↦ hG j.1) (i := i)
    (by rw [W.toAffine.genus_functionField]; omega) (by omega)
  simpa only [pFiltrationV_def, ellipticGoppaCode_def] using hres

/-- Elementwise form of `prop:V_i` (negative side, L364) with sharp threshold `i ≤ deg G - 3`. -/
theorem mem_pFiltrationV_neg_rec_iff (W : WeierstrassCurve F) [W.IsElliptic]
    (P : ι → W.toAffine.Point) (hPinj : Function.Injective P)
    {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (i₀ : ι) {i : ℤ}
    (hlow : 2 * (TauCeti.Divisor.degree G - i) ≤ (Fintype.card ι : ℤ) - 3)
    (hhigh : i ≤ TauCeti.Divisor.degree G - 3) (z : ({i₀}ᶜ : Set ι) → F) :
    z ∈ pFiltrationV W P hPinj G hG i₀ (-i - 1) ↔
      z ∈ pFiltrationV W P hPinj G hG i₀ (-i) ∧
        ∀ v ∈ pFiltrationV W P hPinj G hG i₀ (-i + 1),
          z * v ∈ Submodule.schurSquare (pFiltrationV W P hPinj G hG i₀ (-i)) := by
  have h := (pFiltrationV_neg_rec W P hPinj hG i₀ hlow hhigh).2
  rw [← h, Submodule.mem_inf, Submodule.mem_schurConductor]

/-- **`[CMP17]` Proposition 20 (`prop:V_i`, positive side)** on an elliptic curve (`g = 1`):
for `3 - deg G ≤ i` and `2(deg G + i) ≤ n - 4`, `V_{i+1} = V_{i-1} : V_i^(2)`. -/
theorem pFiltrationV_pos_rec (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (hPinj : Function.Injective P) {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (i₀ : ι) {i : ℤ}
    (hlow : 3 - TauCeti.Divisor.degree G ≤ i)
    (hhigh : 2 * (TauCeti.Divisor.degree G + i) ≤ (Fintype.card ι : ℤ) - 4) :
    Submodule.schurConductor
        (pFiltrationV W P hPinj G hG i₀ (i - 1))
        (Submodule.schurSquare (pFiltrationV W P hPinj G hG i₀ i)) =
      pFiltrationV W P hPinj G hG i₀ (i + 1) := by
  classical
  have hcard := card_compl_singleton_int i₀
  have hres := TauCeti.Divisor.schurConductor_goppaEvalCode_filtration_pos
    W.toAffine.isFunctionField W.toAffine.isIntegrallyClosedIn_functionField
    (ellipticPlace_comp_compl_injective W hPinj i₀)
    (fun j ↦ ellipticPlace_degree W (P j.1)) (ellipticPlace_degree W (P i₀))
    (ellipticPlace_compl_ne_self W hPinj i₀) (fun j ↦ hG j.1) (i := i)
    (by rw [W.toAffine.genus_functionField]; omega) (by omega)
  simpa only [pFiltrationV_def, ellipticGoppaCode_def] using hres

/-- Elementwise form of `prop:V_i` (positive side, L369). -/
theorem mem_pFiltrationV_pos_rec_iff (W : WeierstrassCurve F) [W.IsElliptic]
    (P : ι → W.toAffine.Point) (hPinj : Function.Injective P)
    {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (i₀ : ι) {i : ℤ}
    (hlow : 3 - TauCeti.Divisor.degree G ≤ i)
    (hhigh : 2 * (TauCeti.Divisor.degree G + i) ≤ (Fintype.card ι : ℤ) - 4)
    (z : ({i₀}ᶜ : Set ι) → F) :
    z ∈ pFiltrationV W P hPinj G hG i₀ (i + 1) ↔
      ∀ v ∈ pFiltrationV W P hPinj G hG i₀ (i - 1),
        z * v ∈ Submodule.schurSquare (pFiltrationV W P hPinj G hG i₀ i) := by
  rw [← pFiltrationV_pos_rec W P hPinj hG i₀ hlow hhigh, Submodule.mem_schurConductor]

/-- **`[CMP17]` Proposition 23 (`prop:U_i`, part 1)**: for `i + j = l`, `2g + 1 = 3 ≤ deg G + j`,
and `deg G + l ≤ n - 3`, `U_i = V_j : V_l`. -/
theorem pFiltrationU_eq_schurConductor (W : WeierstrassCurve F) [W.IsElliptic]
    (P : ι → W.toAffine.Point) (hPinj : Function.Injective P)
    {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (i₀ : ι) {i j l : ℤ} (hsum : i + j = l)
    (hlow : 3 ≤ TauCeti.Divisor.degree G + j)
    (hhigh : TauCeti.Divisor.degree G + l ≤ (Fintype.card ι : ℤ) - 3) :
    Submodule.schurConductor
        (pFiltrationV W P hPinj G hG i₀ j) (pFiltrationV W P hPinj G hG i₀ l) =
      pFiltrationU W P hPinj i₀ i := by
  classical
  have hcard := card_compl_singleton_int i₀
  have hres := TauCeti.Divisor.schurConductor_goppaEvalCode_filtration_U
    W.toAffine.isFunctionField W.toAffine.isIntegrallyClosedIn_functionField
    (ellipticPlace_comp_compl_injective W hPinj i₀)
    (fun m ↦ ellipticPlace_degree W (P m.1)) (ellipticPlace_degree W (P i₀))
    (ellipticPlace_compl_ne_self W hPinj i₀) (fun m ↦ hG m.1) hsum
    (by rw [W.toAffine.genus_functionField]; omega) (by omega)
  simpa only [pFiltrationV_def, pFiltrationU_def, ellipticGoppaCode_def] using hres

/-- **`[CMP17]` Proposition 23 (`prop:U_i`, part 2)**: for `i + j = l`, `2g + 1 = 3 ≤ j`, and
`deg G + l ≤ n - 3`, `V_i = U_j : V_l`. -/
theorem pFiltrationV_eq_schurConductor (W : WeierstrassCurve F) [W.IsElliptic]
    (P : ι → W.toAffine.Point) (hPinj : Function.Injective P)
    {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (i₀ : ι) {i j l : ℤ} (hsum : i + j = l)
    (hlow : 3 ≤ j) (hhigh : TauCeti.Divisor.degree G + l ≤ (Fintype.card ι : ℤ) - 3) :
    Submodule.schurConductor
        (pFiltrationU W P hPinj i₀ j) (pFiltrationV W P hPinj G hG i₀ l) =
      pFiltrationV W P hPinj G hG i₀ i := by
  classical
  have hcard := card_compl_singleton_int i₀
  have hres := TauCeti.Divisor.schurConductor_goppaEvalCode_filtration_V
    W.toAffine.isFunctionField W.toAffine.isIntegrallyClosedIn_functionField
    (ellipticPlace_comp_compl_injective W hPinj i₀)
    (fun m ↦ ellipticPlace_degree W (P m.1)) (ellipticPlace_degree W (P i₀))
    (ellipticPlace_compl_ne_self W hPinj i₀) (fun m ↦ hG m.1) hsum
    (by rw [W.toAffine.genus_functionField]; omega) (by omega)
  simpa only [pFiltrationV_def, pFiltrationU_def, ellipticGoppaCode_def] using hres

/-- Explicit computation of `V_{-2}`, `U_2`, `V_1`, and `V_2` from `C_L(D, G)` across the full
paper regime `5 ≤ deg G` and `2 * deg G + 2 ≤ n`. -/
theorem pFiltration_recover_U2_V2 (W : WeierstrassCurve F) [W.IsElliptic]
    (P : ι → W.toAffine.Point) (hPinj : Function.Injective P)
    {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (i₀ : ι)
    (hlow : 5 ≤ TauCeti.Divisor.degree G)
    (hhigh : 2 * TauCeti.Divisor.degree G + 2 ≤ (Fintype.card ι : ℤ)) :
    let V0 := TauCeti.punctureAt (ellipticGoppaCode W P G hG) i₀
    let Vm1 := TauCeti.shortenAt (ellipticGoppaCode W P G hG) i₀
    let Vm2 := Submodule.schurConductor V0 (Submodule.schurSquare Vm1)
    let U2 := Submodule.schurConductor Vm2 V0
    let V2 := Submodule.schurProduct V0 U2
    Vm2 = pFiltrationV W P hPinj G hG i₀ (-2) ∧
      U2 = pFiltrationU W P hPinj i₀ 2 ∧
      V2 = pFiltrationV W P hPinj G hG i₀ 2 := by
  intro V0 Vm1 Vm2 U2 V2
  have hV0 : V0 = pFiltrationV W P hPinj G hG i₀ 0 :=
    (pFiltrationV_zero W P hPinj hG i₀).symm
  have hVm1 : Vm1 = pFiltrationV W P hPinj G hG i₀ (-1) :=
    (pFiltrationV_neg_one W P hPinj hG i₀).symm
  have hVm2_eq : Vm2 = pFiltrationV W P hPinj G hG i₀ (-2) := by
    have hneg := (pFiltrationV_neg_rec W P hPinj hG i₀ (i := 1) (by omega) (by omega)).1
    have h0' : (-1 + 1 : ℤ) = 0 := by norm_num
    have hm2' : (-1 - 1 : ℤ) = -2 := by norm_num
    rw [h0', hm2'] at hneg
    rw [← hV0, ← hVm1] at hneg
    exact hneg
  have hU2_eq : U2 = pFiltrationU W P hPinj i₀ 2 := by
    dsimp only [U2]
    rw [hVm2_eq, hV0]
    exact pFiltrationU_eq_schurConductor W P hPinj hG i₀ (i := 2) (j := -2) (l := 0)
      (by norm_num) (by omega) (by omega)
  have hV2_eq : V2 = pFiltrationV W P hPinj G hG i₀ 2 := by
    dsimp only [V2]
    rw [hV0, hU2_eq, pFiltrationV_def, pFiltrationU_def, pFiltrationV_def,
      ellipticGoppaCode_def, ellipticGoppaCode_def, ellipticGoppaCode_def]
    have hG0 : 2 * (TauCeti.genus F W.toAffine.FunctionField : ℤ) + 1 ≤
        TauCeti.Divisor.degree (G + (0 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (P i₀))) := by
      rw [TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_zsmul,
        TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree, W.toAffine.genus_functionField]
      omega
    have hU2deg : 2 * (TauCeti.genus F W.toAffine.FunctionField : ℤ) ≤
        TauCeti.Divisor.degree ((2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (P i₀))) := by
      rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree,
        W.toAffine.genus_functionField]
    have hprod := TauCeti.Divisor.schurProduct_goppaEvalCode_eq'
      W.toAffine.isFunctionField W.toAffine.isIntegrallyClosedIn_functionField
      (fun j : ({i₀}ᶜ : Set ι) ↦ ellipticPlace_degree W (P j.1))
      (avoidingTailSupport W P hPinj hG i₀ 0) (avoidingTailSupport_zero W P hPinj i₀ 2)
      hG0 hU2deg
    refine hprod.trans (TauCeti.Divisor.goppaEvalCode_congr _ ?_ _ _)
    rw [zero_smul, add_zero]
  exact ⟨hVm2_eq, hU2_eq, hV2_eq⟩

/-- **`[CMP17]` error-correcting pair on the shortened dual code** (`Attack.tex` L402–404):
with `B = V_{-t-1}` and `A = (B ★ C')^⊥`, `(A, B)` is a `t`-ECP for `C' = C_L(D, G)^⊥` shortened
at `i₀` whenever `2t ≤ deg G - 2`, `2 ≤ deg G - (t + 1)`, and `deg G + 4 ≤ n`. -/
theorem isErrorCorrectingPair_shortenAt_euclideanDual [DecidableEq ι] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (hPinj : Function.Injective P) {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (i₀ : ι) (t : ℕ)
    (ht : 2 * (t : ℤ) ≤ TauCeti.Divisor.degree G - 2)
    (hsub : 2 ≤ TauCeti.Divisor.degree G - ((t : ℤ) + 1))
    (hG_upper : TauCeti.Divisor.degree G + 4 ≤ (Fintype.card ι : ℤ)) :
    let B := pFiltrationV W P hPinj G hG i₀ (-((t : ℤ) + 1))
    let C' := TauCeti.shortenAt (ellipticGoppaCode W P G hG).euclideanDual i₀
    let A := (Submodule.schurProduct B C').euclideanDual
    Submodule.IsErrorCorrectingPair C' A B t := by
  intro B C' A
  have hQ₀ := ellipticPlace_compl_ne_self W hPinj i₀
  have hcard := card_compl_singleton_int i₀
  have hC'_eq : C' = TauCeti.Divisor.goppaDiffCode (ellipticPlace W ∘ P ∘ Subtype.val) G := by
    dsimp only [C']
    rw [ellipticGoppaCode_def, TauCeti.Divisor.shortenAt_euclideanDual_goppaEvalCode,
      ← TauCeti.Divisor.goppaDiffCode_eq_euclideanDual_goppaEvalCode W.toAffine.isFunctionField
        W.toAffine.isIntegrallyClosedIn_functionField
        (ellipticPlace_comp_compl_injective W hPinj i₀)
        (fun j : ({i₀}ᶜ : Set ι) ↦ ellipticPlace_degree W (P j.1)) (fun j ↦ hG j.1)]
  have hB_coeff : ∀ j : ({i₀}ᶜ : Set ι),
      (G - ((t : ℤ) + TauCeti.genus F W.toAffine.FunctionField) •
        WeilDivisor.ofPoint (ellipticPlace W (P i₀))).coeff (ellipticPlace W (P j.1)) = 0 :=
    fun j ↦ by
      rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne (hQ₀ j), hG j.1, mul_zero, sub_zero]
  have hB_gen : TauCeti.Divisor.goppaEvalCode
      (fun j : ({i₀}ᶜ : Set ι) ↦ ellipticPlace_degree W (P j.1)) hB_coeff = B := by
    dsimp only [B]
    rw [pFiltrationV_def, ellipticGoppaCode_def]
    refine TauCeti.Divisor.goppaEvalCode_congr _ ?_ _ _
    rw [W.toAffine.genus_functionField, Nat.cast_one, neg_smul, ← sub_eq_add_neg]
  have hecp := TauCeti.Divisor.isErrorCorrectingPair_goppaDiffCode
    W.toAffine.isFunctionField W.toAffine.isIntegrallyClosedIn_functionField
    (ellipticPlace_comp_compl_injective W hPinj i₀)
    (fun j : ({i₀}ᶜ : Set ι) ↦ ellipticPlace_degree W (P j.1))
    (ellipticPlace_degree W (P i₀)) hQ₀ (fun j ↦ hG j.1) t
    (by rw [W.toAffine.genus_functionField]; omega)
    (by rw [W.toAffine.genus_functionField]; omega)
    (by omega) hB_coeff
  dsimp only at hecp
  dsimp only [A]
  rw [← hC'_eq, hB_gen] at hecp
  exact hecp

end PerfectFintype

/-- Shortening `C_L(D, G)^⊥` at `i₀` equals `C_L(D - P_{i₀}, G)^⊥ = C_Ω(D - P_{i₀}, G)`
(`[CMP17]` §3.1.1, L402). -/
theorem shortenAt_euclideanDual_ellipticGoppaCode [Fintype ι] [DecidableEq ι]
    (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (hPinj : Function.Injective P) {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (i₀ : ι) :
    TauCeti.shortenAt (ellipticGoppaCode W P G hG).euclideanDual i₀ =
      TauCeti.Divisor.goppaDiffCode (ellipticPlace W ∘ P ∘ Subtype.val) G := by
  rw [ellipticGoppaCode_def, TauCeti.Divisor.shortenAt_euclideanDual_goppaEvalCode,
    ← TauCeti.Divisor.goppaDiffCode_eq_euclideanDual_goppaEvalCode W.toAffine.isFunctionField
      W.toAffine.isIntegrallyClosedIn_functionField
      (ellipticPlace_comp_compl_injective W hPinj i₀)
      (fun j : ({i₀}ᶜ : Set ι) ↦ ellipticPlace_degree W (P j.1)) (fun j ↦ hG j.1)]

/-- Unique recovery of the dropped coordinate `i₀` in `C_L(D, G)^⊥` (`Attack.tex` L402–404):
if `deg G > 2` and `0 ≤ G`, then `c i₀ = -∑ j : {i₀}ᶜ, c j`. -/
theorem apply_eq_neg_sum_compl_of_mem_euclideanDual_ellipticGoppaCode [Fintype ι] [DecidableEq ι]
    (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0) (hGeff : 0 ≤ G)
    {c : ι → F} (hc : c ∈ (ellipticGoppaCode W P G hG).euclideanDual) (i₀ : ι) :
    c i₀ = -∑ j : ({i₀}ᶜ : Set ι), c j.1 :=
  TauCeti.Divisor.apply_eq_neg_sum_compl_of_mem_euclideanDual
    (fun i ↦ ellipticPlace_degree W (P i)) hG hGeff (by rwa [← ellipticGoppaCode_def]) i₀

/-- Two codewords in `C_L(D, G)^⊥` (`deg G > 2`) agreeing outside `i₀` are equal. -/
theorem eq_of_restrict_compl_mem_euclideanDual_ellipticGoppaCode [Fintype ι]
    (W : WeierstrassCurve F) [W.IsElliptic] (P : ι → W.toAffine.Point)
    (hPinj : Function.Injective P) {G : TauCeti.Divisor F W.toAffine.FunctionField}
    (hG : ∀ i, G.coeff (ellipticPlace W (P i)) = 0)
    (hdeg : 2 < TauCeti.Divisor.degree G)
    {c₁ c₂ : ι → F} (hc₁ : c₁ ∈ (ellipticGoppaCode W P G hG).euclideanDual)
    (hc₂ : c₂ ∈ (ellipticGoppaCode W P G hG).euclideanDual) (i₀ : ι)
    (hagree : ∀ j : ({i₀}ᶜ : Set ι), c₁ j.1 = c₂ j.1) :
    c₁ = c₂ :=
  TauCeti.Divisor.eq_of_restrict_compl_eq_of_two_mul_genus_lt_degree
    W.toAffine.isFunctionField W.toAffine.isIntegrallyClosedIn_functionField
    ((ellipticPlace_injective W).comp hPinj) (fun i ↦ ellipticPlace_degree W (P i)) hG
    (by rw [W.toAffine.genus_functionField]; omega)
    (by rwa [← ellipticGoppaCode_def]) (by rwa [← ellipticGoppaCode_def]) i₀ hagree

/-- McEliece key-generation matrix equivalence (`Attack.tex:340`):
1. Any generator matrix `G_gen` generating `ellipticGoppaCode key.pub.W key.P key.G key.hG` is
   left-equivalent via an invertible square matrix `S` (`S * G_gen = systematicGeneratorMatrix`) to
   the systematic public-key generator matrix `(I_k | G_pub)`.
2. Permuting the evaluation positions `P` by `e : Equiv.Perm ι` acts on the right by the
   permutation matrix `e⁻¹.permMatrix F`:
   `G_gen.submatrix id e = G_gen * e⁻¹.permMatrix F`.
-/
theorem systematicGeneratorMatrix_eq_mul_of_generatedBy [Fintype ι] [DecidableEq ι]
    (key : McElieceEllipticKey F ι) (G_gen : Matrix ↥(key.pub.infoSet : Set ι) ι F)
    (hGen : G_gen.generatedBy = ellipticGoppaCode key.pub.W key.P key.G key.hG)
    (e : Equiv.Perm ι) :
    (∃ S : Matrix ↥(key.pub.infoSet : Set ι) ↥(key.pub.infoSet : Set ι) F,
      IsUnit S ∧ S * G_gen = systematicGeneratorMatrix key.pub) ∧
      G_gen.submatrix id e = G_gen * e⁻¹.permMatrix F := by
  classical
  have hmem : ∀ r : ↥(key.pub.infoSet : Set ι),
      key.hInfo.generatorMatrix.row r ∈ G_gen.generatedBy := fun r ↦ by
    have hr := Matrix.row_mem_generatedBy key.hInfo.generatorMatrix r
    rw [key.hInfo.generatedBy_generatorMatrix] at hr
    exact Eq.mpr (congrArg (key.hInfo.generatorMatrix.row r ∈ ·) hGen) hr
  choose a ha using fun r ↦ Matrix.mem_generatedBy_iff.mp (hmem r)
  let S : Matrix ↥(key.pub.infoSet : Set ι) ↥(key.pub.infoSet : Set ι) F := Matrix.of a
  let U : Matrix ↥(key.pub.infoSet : Set ι) ↥(key.pub.infoSet : Set ι) F :=
    G_gen.submatrix id Subtype.val
  have hSG : S * G_gen = systematicGeneratorMatrix key.pub := by
    rw [systematicGeneratorMatrix_eq_generatorMatrix]
    ext r i
    have hrow := congrFun (ha r) i
    simpa [S, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.row] using hrow
  have hSU : S * U = 1 := by
    ext r j
    have h1 := congrFun (congrFun hSG r) j.1
    rw [systematicGeneratorMatrix_eq_generatorMatrix] at h1
    have hsub := congrFun (congrFun key.hInfo.generatorMatrix_submatrix r) j
    have hm : (S * U) r j = (S * G_gen) r j.1 := by
      simp [U, Matrix.mul_apply, Matrix.submatrix_apply]
    rw [hm, h1]
    simp only [Matrix.submatrix_apply, Matrix.one_apply, Subtype.ext_iff, id_eq] at hsub ⊢
    exact hsub
  have hUS : U * S = 1 := mul_eq_one_comm.mp hSU
  refine ⟨⟨S, ?_, hSG⟩, ?_⟩
  · exact ⟨⟨S, U, hSU, hUS⟩, rfl⟩
  · ext r i
    have hvec := congrFun (Matrix.vecMul_permMatrix (v := G_gen.row r) (R := F) (σ := e⁻¹)) i
    simp only [Equiv.Perm.inv_def, Equiv.symm_symm, Function.comp_apply, Matrix.row] at hvec
    simpa [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hvec.symm

end PFiltration

/-! ### 2. Shkuratov algebraic and curve-isomorphism constraints (§3.2 `alg:a1`, `eq1`) -/

section ShkuratovConstraints

variable {F : Type*} [Field F]

private lemma linear_poly_eq_zero_iff (x₀ u v : F) :
    C u + C v * (X - C x₀) = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have hu : u = 0 := by
      have hev := congrArg (fun p : F[X] ↦ p.eval x₀) h
      simpa using hev
    subst hu
    rw [map_zero, zero_add] at h
    have hv : C v = 0 := mul_eq_zero.mp h |>.resolve_right (X_sub_C_ne_zero x₀)
    exact ⟨rfl, C_eq_zero.mp hv⟩
  · rintro ⟨rfl, rfl⟩
    simp

private lemma algebraMap_F_eq_C (W : WeierstrassCurve F) (c : F) :
    algebraMap F W.toAffine.FunctionField c =
      algebraMap F[X] W.toAffine.FunctionField (C c) := by
  rw [Polynomial.C_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField]

private lemma eq_zero_of_polynomial_add_mul_genericY (W : WeierstrassCurve F) {p q : F[X]}
    (h : algebraMap F[X] W.toAffine.FunctionField p +
      algebraMap F[X] W.toAffine.FunctionField q * W.toAffine.genericY = 0) :
    p = 0 ∧ q = 0 := by
  have hcoe : algebraMap F[X] W.toAffine.FunctionField p +
        algebraMap F[X] W.toAffine.FunctionField q * W.toAffine.genericY =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (p • (1 : W.toAffine.CoordinateRing) + q • CoordinateRing.mk W.toAffine Y) := by
    rw [map_add, W.toAffine.algebraMap_smul_eq_mul, W.toAffine.algebraMap_smul_eq_mul,
      map_one, mul_one, ← genericY_def]
  rw [hcoe] at h
  have hmk := (map_eq_zero_iff _
    (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField)).mp h
  exact CoordinateRing.smul_basis_eq_zero hmk

/-- Linear independence of `{1, g₁}` over `F` in `S.W.toAffine.FunctionField` (§3.2, L453). -/
theorem linearIndependent_one_shkuratovG1 (S : ShkuratovSystem F) :
    LinearIndependent F ![((1 : S.W.toAffine.FunctionField)), shkuratovG1 S] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hx0 : S.W.toAffine.genericX - algebraMap F _ S.x₀ ≠ 0 :=
    genericX_sub_ne_zero S.W S.x₀
  have hsum : algebraMap F _ (c 0) + algebraMap F _ (c 1) * shkuratovG1 S = 0 := by
    have := hc
    rw [Fin.sum_univ_two] at this
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def] using this
  have hmul := congrArg (· * (S.W.toAffine.genericX - algebraMap F _ S.x₀) ^ 2) hsum
  rw [zero_mul, add_mul, mul_assoc, shkuratovG1_def, div_mul_cancel₀ _ (pow_ne_zero 2 hx0),
    Algebra.smul_def] at hmul
  have hcoe : algebraMap F[X] S.W.toAffine.FunctionField
        (C (c 0) * (X - C S.x₀) ^ 2 + C (c 1) * (C S.a₀ + C S.a₁ * (X - C S.x₀))) +
      algebraMap F[X] S.W.toAffine.FunctionField (C (c 1)) * S.W.toAffine.genericY = 0 := by
    simp only [map_add, map_mul, map_sub, map_pow, ← S.W.toAffine.genericX_eq_algebraMap,
      ← algebraMap_F_eq_C]
    linear_combination hmul
  have hpq := (eq_zero_of_polynomial_add_mul_genericY S.W hcoe).2
  have hc1 : c 1 = 0 := C_eq_zero.mp hpq
  have hc0 : c 0 = 0 := by
    have := (eq_zero_of_polynomial_add_mul_genericY S.W hcoe).1
    rw [hc1, map_zero, zero_mul, add_zero] at this
    exact C_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 (X_sub_C_ne_zero S.x₀)))
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

/-- Exact expansion of Shkuratov's equation `eq1` (`Attack.tex:444`) over `{1, g₁}` (§3.2,
L448–477): `ĝ₂ + c₂ = (ĝ₁ + c₁) / (c₃ (x - x₀))` holds in `S.W.toAffine.FunctionField` iff
`l = 0`, `c₃ = a / c`, `c₂ = -e`, and `c₁ = a₂ * a - b`. -/
theorem shkuratov_eq1_iff (S : ShkuratovSystem F) :
    shkuratovG2Hat S + algebraMap F _ S.c₂ =
        (shkuratovG1Hat S + algebraMap F _ S.c₁) / shkuratovCurveIsoX S ↔
      S.l = 0 ∧ S.c₃ = S.a / S.c ∧ S.c₂ = -S.e ∧ S.c₁ = S.a₂ * S.a - S.b := by
  have hx0 : S.W.toAffine.genericX - algebraMap F _ S.x₀ ≠ 0 :=
    genericX_sub_ne_zero S.W S.x₀
  have hc3 : algebraMap F S.W.toAffine.FunctionField S.c₃ ≠ 0 :=
    (_root_.map_ne_zero _).mpr S.hc₃
  have hg2_rel : shkuratovG2 S * (S.W.toAffine.genericX - algebraMap F _ S.x₀) =
      shkuratovG1 S + algebraMap F _ S.a₂ := by
    rw [shkuratovG2_def, shkuratovG1_def]
    simp only [Algebra.smul_def]
    field_simp [hx0]
  set P₁ : F[X] := C (S.c - S.a / S.c₃) + C S.l * (X - C S.x₀)
  set P₀ : F[X] := C (S.c * S.a₂ - (S.b + S.c₁) / S.c₃) + C (S.e + S.c₂) * (X - C S.x₀)
  have hexp :
      (shkuratovG2Hat S + algebraMap F _ S.c₂ -
        (shkuratovG1Hat S + algebraMap F _ S.c₁) / shkuratovCurveIsoX S) *
        (S.W.toAffine.genericX - algebraMap F _ S.x₀) =
      shkuratovG1 S * algebraMap F[X] S.W.toAffine.FunctionField P₁ +
        algebraMap F[X] S.W.toAffine.FunctionField P₀ := by
    rw [sub_mul, add_mul, shkuratovG2Hat_def, shkuratovG1Hat_def, shkuratovCurveIsoX_def]
    simp only [P₁, P₀, Algebra.smul_def, map_add, map_sub, map_mul, map_div₀,
      ← S.W.toAffine.genericX_eq_algebraMap, ← algebraMap_F_eq_C]
    have hg2' : algebraMap F S.W.toAffine.FunctionField S.c * shkuratovG2 S *
        (S.W.toAffine.genericX - algebraMap F S.W.toAffine.FunctionField S.x₀) =
        algebraMap F S.W.toAffine.FunctionField S.c * (shkuratovG1 S + algebraMap F _ S.a₂) := by
      rw [mul_assoc, hg2_rel]
    have hfrac : (algebraMap F S.W.toAffine.FunctionField S.a * shkuratovG1 S +
          algebraMap F S.W.toAffine.FunctionField S.b +
          algebraMap F S.W.toAffine.FunctionField S.c₁) /
          (algebraMap F S.W.toAffine.FunctionField S.c₃ *
            (S.W.toAffine.genericX - algebraMap F S.W.toAffine.FunctionField S.x₀)) *
          (S.W.toAffine.genericX - algebraMap F S.W.toAffine.FunctionField S.x₀) =
        (algebraMap F S.W.toAffine.FunctionField S.a * shkuratovG1 S +
          algebraMap F S.W.toAffine.FunctionField S.b +
          algebraMap F S.W.toAffine.FunctionField S.c₁) /
          algebraMap F S.W.toAffine.FunctionField S.c₃ := by
      field_simp [hc3, hx0]
    linear_combination hg2' - hfrac
  have hmain : shkuratovG2Hat S + algebraMap F _ S.c₂ =
        (shkuratovG1Hat S + algebraMap F _ S.c₁) / shkuratovCurveIsoX S ↔
      P₁ = 0 ∧ P₀ = 0 := by
    rw [← sub_eq_zero, ← mul_eq_zero_iff_right hx0, hexp]
    constructor
    · intro h
      have hmul := congrArg (· * (S.W.toAffine.genericX - algebraMap F _ S.x₀) ^ 2) h
      rw [zero_mul, add_mul, mul_assoc, mul_comm (algebraMap F[X] _ P₁), ← mul_assoc,
        shkuratovG1_def, div_mul_cancel₀ _ (pow_ne_zero 2 hx0), Algebra.smul_def] at hmul
      have hcoe : algebraMap F[X] S.W.toAffine.FunctionField
            (P₁ * (C S.a₀ + C S.a₁ * (X - C S.x₀)) + P₀ * (X - C S.x₀) ^ 2) +
          algebraMap F[X] S.W.toAffine.FunctionField P₁ * S.W.toAffine.genericY = 0 := by
        simp only [map_add, map_mul, map_pow, map_sub,
          ← S.W.toAffine.genericX_eq_algebraMap, ← algebraMap_F_eq_C]
        linear_combination hmul
      obtain ⟨h0, h1⟩ := eq_zero_of_polynomial_add_mul_genericY S.W hcoe
      rw [h1, zero_mul, zero_add] at h0
      exact ⟨h1, (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 (X_sub_C_ne_zero S.x₀))⟩
    · rintro ⟨h1, h0⟩
      rw [h1, h0, map_zero, mul_zero, add_zero]
  rw [hmain, linear_poly_eq_zero_iff, linear_poly_eq_zero_iff]
  constructor
  · rintro ⟨⟨hc3_eq, hl⟩, ⟨hc1_eq, hc2⟩⟩
    have hc3' : S.c₃ = S.a / S.c := by
      rw [eq_div_iff S.hc]
      rw [sub_eq_zero, eq_div_iff S.hc₃] at hc3_eq
      exact (mul_comm S.c₃ S.c).trans hc3_eq
    have hc2' : S.c₂ = -S.e := by linear_combination hc2
    have hc1' : S.c₁ = S.a₂ * S.a - S.b := by
      have hsub : S.c * S.a₂ = (S.b + S.c₁) / S.c₃ := sub_eq_zero.mp hc1_eq
      rw [hc3', div_div_eq_mul_div, eq_div_iff S.ha] at hsub
      have hmul : S.c * (S.a₂ * S.a - (S.b + S.c₁)) = 0 := by linear_combination hsub
      have h0 := (mul_eq_zero.mp hmul).resolve_left S.hc
      linear_combination -h0
    exact ⟨hl, hc3', hc2', hc1'⟩
  · rintro ⟨hl, hc3', hc2', hc1'⟩
    rw [hl, hc3', hc2', hc1']
    refine ⟨⟨?_, rfl⟩, ⟨?_, ?_⟩⟩
    · field_simp [S.ha, S.hc]
      ring
    · field_simp [S.ha, S.hc]
      ring
    · ring

private lemma natDegree_C_mul_le (c : F) (p : F[X]) : (C c * p).natDegree ≤ p.natDegree :=
  (natDegree_mul_le).trans (by rw [natDegree_C, zero_add])

/-- Curve-isomorphism quadratic vanishing (`Attack.tex:487-491`): if `(x', y')` lies on some
Weierstrass curve `W'` over `F`, then the quadratic coefficient `b` must vanish (`b = 0`). -/
theorem shkuratovCurveIso_quadratic_vanishing (S : ShkuratovSystem F) (W' : WeierstrassCurve F)
    (heq : (W'.baseChange S.W.toAffine.FunctionField).toAffine.Equation
      (shkuratovCurveIsoX S) (shkuratovCurveIsoY S)) :
    S.b = 0 := by
  have heqG := (WeierstrassCurve.Affine.equation_iff _ _).mp
    (WeierstrassCurve.Affine.equation_genericX_genericY S.W.toAffine)
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at heqG
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at heq
  set k₁ : F := S.a * S.c₃ ^ 2
  set k₂ : F := S.b * S.c₃ ^ 2
  set L : F[X] := C S.a₀ + C S.a₁ * (X - C S.x₀)
  set Q : F[X] := C k₂ * (X - C S.x₀) ^ 2
  set Px' : F[X] := C S.c₃ * (X - C S.x₀)
  set Gx : F[X] := X ^ 3 + C S.W.a₂ * X ^ 2 + C S.W.a₄ * X + C S.W.a₆
  set Hx : F[X] := C S.W.a₁ * X + C S.W.a₃
  set P₀ : F[X] :=
    (C (k₁ ^ 2) * (Gx + L ^ 2) + C (2 * k₁) * L * Q + Q ^ 2) +
      C W'.a₁ * Px' * (C k₁ * L + Q) + C W'.a₃ * (C k₁ * L + Q) -
      (Px' ^ 3 + C W'.a₂ * Px' ^ 2 + C W'.a₄ * Px' + C W'.a₆)
  set P₁ : F[X] :=
    C (k₁ ^ 2) * (C (2 : F) * L - Hx) + C (2 * k₁) * Q + C (k₁ * W'.a₁) * Px' + C (k₁ * W'.a₃)
  have hx' : shkuratovCurveIsoX S = algebraMap F[X] S.W.toAffine.FunctionField Px' := by
    rw [shkuratovCurveIsoX_def, Algebra.smul_def]
    simp only [Px', map_mul, map_sub, ← S.W.toAffine.genericX_eq_algebraMap, ← algebraMap_F_eq_C]
  have hy' : shkuratovCurveIsoY S =
      algebraMap F S.W.toAffine.FunctionField k₁ * S.W.toAffine.genericY +
        algebraMap F S.W.toAffine.FunctionField k₁ * algebraMap F[X] S.W.toAffine.FunctionField L +
        algebraMap F[X] S.W.toAffine.FunctionField Q := by
    rw [shkuratovCurveIsoY_def]
    simp only [k₁, k₂, L, Q, Algebra.smul_def, map_add, map_mul, map_sub, map_pow,
      ← S.W.toAffine.genericX_eq_algebraMap, ← algebraMap_F_eq_C]
    ring
  have hY2 : S.W.toAffine.genericY ^ 2 =
      algebraMap F[X] S.W.toAffine.FunctionField Gx -
        algebraMap F[X] S.W.toAffine.FunctionField Hx * S.W.toAffine.genericY := by
    simp only [Gx, Hx, map_add, map_mul, map_pow, ← S.W.toAffine.genericX_eq_algebraMap,
      ← algebraMap_F_eq_C]
    linear_combination heqG
  have hpoly : algebraMap F[X] S.W.toAffine.FunctionField P₀ +
      algebraMap F[X] S.W.toAffine.FunctionField P₁ * S.W.toAffine.genericY = 0 := by
    have heq' := sub_eq_zero.mpr heq
    rw [hx', hy'] at heq'
    have hY2' : (algebraMap F S.W.toAffine.FunctionField k₁ * S.W.toAffine.genericY) ^ 2 =
        algebraMap F S.W.toAffine.FunctionField (k₁ ^ 2) *
          (algebraMap F[X] S.W.toAffine.FunctionField Gx -
            algebraMap F[X] S.W.toAffine.FunctionField Hx * S.W.toAffine.genericY) := by
      rw [mul_pow, ← map_pow, hY2]
    rw [map_pow] at hY2'
    simp only [P₀, P₁, map_add, map_sub, map_mul, map_pow, map_ofNat, ← algebraMap_F_eq_C]
    linear_combination heq' - hY2'
  have hP0 : P₀ = 0 := (eq_zero_of_polynomial_add_mul_genericY S.W hpoly).1
  have hdegL : L.natDegree ≤ 1 := by
    dsimp only [L]
    exact (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; omega)
      ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])))
  have hdegGx : Gx.natDegree ≤ 3 := by
    dsimp only [Gx]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (by rw [natDegree_X_pow])
        ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega))))
      ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega)))) (by rw [natDegree_C]; omega))
  have hdegPx' : Px'.natDegree ≤ 1 := by
    dsimp only [Px']
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])
  have hdegQ : Q.natDegree ≤ 2 := by
    dsimp only [Q]
    exact (natDegree_C_mul_le _ _).trans
      ((natDegree_pow_le).trans (by rw [natDegree_X_sub_C]))
  have hcoeff4 : P₀.coeff 4 = k₂ ^ 2 := by
    have hlt {p : F[X]} (hp : p.natDegree < 4) : p.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt hp
    have hA : (C (k₁ ^ 2) * (Gx + L ^ 2)).natDegree < 4 := by
      have h1 : (C (k₁ ^ 2) * (Gx + L ^ 2)).natDegree ≤ 3 :=
        (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le
          hdegGx ((natDegree_pow_le).trans (by omega))))
      omega
    have hB : (C (2 * k₁) * L * Q).natDegree < 4 := by
      have h1 : (C (2 * k₁) * L * Q).natDegree ≤ 3 :=
        (natDegree_mul_le).trans (add_le_add ((natDegree_C_mul_le _ _).trans hdegL) hdegQ)
      omega
    have hC1 : (C W'.a₁ * Px' * (C k₁ * L + Q)).natDegree < 4 := by
      have h1 : (C W'.a₁ * Px' * (C k₁ * L + Q)).natDegree ≤ 3 :=
        (natDegree_mul_le).trans (add_le_add ((natDegree_C_mul_le _ _).trans hdegPx')
          ((natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by omega)) hdegQ)))
      omega
    have hC3 : (C W'.a₃ * (C k₁ * L + Q)).natDegree < 4 := by
      have h1 : (C W'.a₃ * (C k₁ * L + Q)).natDegree ≤ 2 :=
        (natDegree_C_mul_le _ _).trans
          ((natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by omega)) hdegQ))
      omega
    have hR : (Px' ^ 3 + C W'.a₂ * Px' ^ 2 + C W'.a₄ * Px' + C W'.a₆).natDegree < 4 := by
      have h1 : (Px' ^ 3 + C W'.a₂ * Px' ^ 2 + C W'.a₄ * Px' + C W'.a₆).natDegree ≤ 3 :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
          ((natDegree_add_le _ _).trans (max_le ((natDegree_pow_le).trans (by omega))
            ((natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans (by omega)))))
          ((natDegree_C_mul_le _ _).trans (by omega)))) (by rw [natDegree_C]; omega))
      omega
    have hQ2 : (Q ^ 2).coeff 4 = k₂ ^ 2 := by
      have hQ_eq : Q = C k₂ * X ^ 2 + C (-2 * k₂ * S.x₀) * X + C (k₂ * S.x₀ ^ 2) := by
        dsimp only [Q]
        simp only [map_mul, map_neg, map_ofNat, map_pow]
        ring
      have hQ_sq : Q ^ 2 = C (k₂ ^ 2) * X ^ 4 +
          (C (2 * k₂ * (-2 * k₂ * S.x₀)) * X ^ 3 +
            C ((-2 * k₂ * S.x₀) ^ 2 + 2 * k₂ * (k₂ * S.x₀ ^ 2)) * X ^ 2 +
            C (2 * (-2 * k₂ * S.x₀) * (k₂ * S.x₀ ^ 2)) * X +
            C ((k₂ * S.x₀ ^ 2) ^ 2)) := by
        rw [hQ_eq]
        simp only [map_add, map_mul, map_pow, map_ofNat]
        ring
      have hrem : (C (2 * k₂ * (-2 * k₂ * S.x₀)) * X ^ 3 +
          C ((-2 * k₂ * S.x₀) ^ 2 + 2 * k₂ * (k₂ * S.x₀ ^ 2)) * X ^ 2 +
          C (2 * (-2 * k₂ * S.x₀) * (k₂ * S.x₀ ^ 2)) * X +
          C ((k₂ * S.x₀ ^ 2) ^ 2)).natDegree < 4 := by
        have h1 : (C (2 * k₂ * (-2 * k₂ * S.x₀)) * X ^ 3 +
            C ((-2 * k₂ * S.x₀) ^ 2 + 2 * k₂ * (k₂ * S.x₀ ^ 2)) * X ^ 2 +
            C (2 * (-2 * k₂ * S.x₀) * (k₂ * S.x₀ ^ 2)) * X +
            C ((k₂ * S.x₀ ^ 2) ^ 2)).natDegree ≤ 3 :=
          (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
            (max_le ((natDegree_add_le _ _).trans (max_le
              ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]))
              ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega))))
              ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega))))
            (by rw [natDegree_C]; omega))
        omega
      rw [hQ_sq, coeff_add, hlt hrem, add_zero, coeff_C_mul_X_pow]
      simp
    dsimp only [P₀]
    rw [coeff_sub, coeff_add, coeff_add, coeff_add, coeff_add,
      hlt hA, hlt hB, hlt hC1, hlt hC3, hlt hR, hQ2]
    ring
  rw [hP0, coeff_zero] at hcoeff4
  have hk2 : k₂ = 0 := sq_eq_zero_iff.mp hcoeff4.symm
  exact (mul_eq_zero.mp hk2).resolve_right (pow_ne_zero 2 S.hc₃)

/-- Joint non-vacuity witness for `ShkuratovSystem ℚ`: an elliptic curve `S.W / ℚ` and an
isomorphic elliptic curve `W' / ℚ` with all free parameters `x₀, a₀, a₁, a₂, a, c, c₁, c₂, c₃, e`
nonzero, satisfying both `eq1` (`shkuratov_eq1_iff`) and the Weierstrass curve equation for
`(shkuratovCurveIsoX S, shkuratovCurveIsoY S)` on `W'` (`shkuratovCurveIso_quadratic_vanishing`).
-/
theorem shkuratovSystem_nonvacuous :
    ∃ (S : ShkuratovSystem ℚ) (W' : WeierstrassCurve ℚ),
      S.W.IsElliptic ∧ W'.IsElliptic ∧
      S.x₀ ≠ 0 ∧ S.a₀ ≠ 0 ∧ S.a₁ ≠ 0 ∧ S.a₂ ≠ 0 ∧ S.e ≠ 0 ∧
      S.c₁ ≠ 0 ∧ S.c₂ ≠ 0 ∧
      shkuratovG2Hat S + algebraMap ℚ _ S.c₂ =
        (shkuratovG1Hat S + algebraMap ℚ _ S.c₁) / shkuratovCurveIsoX S ∧
      (W'.baseChange S.W.toAffine.FunctionField).toAffine.Equation
        (shkuratovCurveIsoX S) (shkuratovCurveIsoY S) := by
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, 1, 1⟩
  let W' : WeierstrassCurve ℚ := ⟨-2, 2, -2, 2, 2⟩
  let S : ShkuratovSystem ℚ :=
    { W := W
      x₀ := 1, a₀ := 1, a₁ := 1, a₂ := 1
      a := 1, b := 0, c := 1, l := 0, e := 1
      c₁ := 1, c₂ := -1, c₃ := 1
      ha := one_ne_zero, hc := one_ne_zero, hc₃ := one_ne_zero }
  refine ⟨S, W', ?_, ?_, one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero,
    one_ne_zero, by norm_num, ?_, ?_⟩
  · rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num [W]
  · rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num [W']
  · rw [shkuratov_eq1_iff]
    norm_num [S]
  · have heqG := (WeierstrassCurve.Affine.equation_iff _ _).mp
      (WeierstrassCurve.Affine.equation_genericX_genericY S.W.toAffine)
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
      shkuratovCurveIsoX_def, shkuratovCurveIsoY_def] at heqG ⊢
    simp only [S, W, W', Algebra.smul_def, one_mul, mul_one, one_pow, zero_mul,
      map_neg, map_ofNat, map_one, map_zero] at heqG ⊢
    linear_combination heqG

end ShkuratovConstraints

end Papers.arxiv_2609_17732

end
