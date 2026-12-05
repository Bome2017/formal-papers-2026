module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Bias-Aware BP Decoding
   of Quantum Codes via Directional Degeneracy", arXiv:2601.07240 (v1),
   https://arxiv.org/abs/2601.07240. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode
public import PaperLib.InformationTheory.Coding.CompleteWeightEnumerator
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2601_07240.DirectionalEnumerator

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases

/-!
# Global Directional Enumerator, MacWilliams Representation, and Log-Partition Properties

This module formalizes the global directional enumerator `\Gamma(\bm w; \alpha)` on the CSS
code intersection `C = C_X \cap C_Z`, its specialization from the per-coordinate complete weight
enumerator and resulting MacWilliams-type dual representation, and the Gibbs coordinate
gradient, convexity, and `\ell_\infty`-Lipschitz regularity of `\log \Gamma(\bm w; \alpha)` from
Section 4.3 of Mohammad Rowshan, *Bias-Aware BP Decoding of Quantum Codes via Directional
Degeneracy* (`arXiv:2601.07240v1`).

## Main declarations

* `Papers.arxiv_2601_07240.codeIntersection`,
  `Papers.arxiv_2601_07240.mem_codeIntersection_iff`:
  intersection `Q.xCode ⊓ Q.zCode` of the `X`- and `Z`-parity-check kernel codes of a CSS code.
* `Papers.arxiv_2601_07240.globalDirectionalEnumerator`,
  `Papers.arxiv_2601_07240.globalDirectionalEnumerator_pos`,
  `Papers.arxiv_2601_07240.globalDirectionalEnumerator_eq_perCoordWeightEnumerator`,
  `Papers.arxiv_2601_07240.macWilliams_directional_enumerator`:
  global directional enumerator
  `\Gamma(\bm w; \alpha) = \sum_{v \in C} \exp(\alpha \langle \bm w, v \rangle)`,
  its identification with
  `InformationTheory.perCoordWeightEnumerator C 1 (fun i ↦ Real.exp (α * w i))`,
  and its MacWilliams-type dual factorization over `C.euclideanDual`.
* `Papers.arxiv_2601_07240.gibbsProb`,
  `Papers.arxiv_2601_07240.sum_gibbsProb`,
  `Papers.arxiv_2601_07240.hasDerivAt_log_globalDirectionalEnumerator_coord`,
  `Papers.arxiv_2601_07240.convexOn_log_globalDirectionalEnumerator`,
  `Papers.arxiv_2601_07240.abs_log_globalDirectionalEnumerator_sub_le`:
  Gibbs distribution `\pi_{\alpha, \bm w}` on `C`, partial derivative
  `\partial_{w_i} \log \Gamma(\bm w; \alpha) = \alpha \mathbb{E}_{\pi_{\alpha, \bm w}}[v_i]`,
  convexity of `\bm w \mapsto \log \Gamma(\bm w; \alpha)`, and global `\ell_\infty`-Lipschitz
  bound `|\log \Gamma(\bm w + \delta; \alpha) - \log \Gamma(\bm w; \alpha)| ≤ |\alpha| n ‖δ‖`.

## Source correspondence

Compiled source: `Anisotropic_Decoding_qLDPC_short.tex`
(`arXiv:2601.07240v1`):
* Section 4.3 (, Theorem 1 , ):
  `codeIntersection`, `globalDirectionalEnumerator`,
  `globalDirectionalEnumerator_eq_perCoordWeightEnumerator`,
  `macWilliams_directional_enumerator`, `gibbsProb`,
  `hasDerivAt_log_globalDirectionalEnumerator_coord`,
  `convexOn_log_globalDirectionalEnumerator`, `abs_log_globalDirectionalEnumerator_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_07240

open Finset
open scoped Matrix

/-! ### 1. Code intersection and global directional enumerator -/

section GlobalEnumerator

/-- The classical intersection code `C = C_X \cap C_Z` of a binary CSS code `Q`. -/
noncomputable def codeIntersection {mX mZ ι : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
    (Q : InformationTheory.CSSCode (ZMod 2) mX mZ ι) : TauCeti.LinearCode (ZMod 2) ι :=
  Q.xCode ⊓ Q.zCode

/-- Definitional unfolding of `codeIntersection`. -/
theorem codeIntersection_def {mX mZ ι : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
    (Q : InformationTheory.CSSCode (ZMod 2) mX mZ ι) :
    codeIntersection Q = Q.xCode ⊓ Q.zCode := rfl

/-- Membership characterization for `codeIntersection`. -/
@[simp]
theorem mem_codeIntersection_iff {mX mZ ι : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
    (Q : InformationTheory.CSSCode (ZMod 2) mX mZ ι) {v : ι → ZMod 2} :
    v ∈ codeIntersection Q ↔ Q.hX *ᵥ v = 0 ∧ Q.hZ *ᵥ v = 0 := by
  rw [codeIntersection_def, Submodule.mem_inf, InformationTheory.CSSCode.mem_xCode_iff,
    InformationTheory.CSSCode.mem_zCode_iff]

/-- The global directional enumerator
`\Gamma(\bm w; \alpha) = \sum_{v \in C} \exp(\alpha \langle \bm w, v \rangle)` of a binary linear
code `C : TauCeti.LinearCode (ZMod 2) ι`. -/
noncomputable def globalDirectionalEnumerator {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (w : ι → ℝ) (α : ℝ) : ℝ :=
  ∑ v : C, Real.exp (α * directionalCost w (v : ι → ZMod 2))

/-- Definitional unfolding of `globalDirectionalEnumerator`. -/
theorem globalDirectionalEnumerator_def {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (w : ι → ℝ) (α : ℝ) :
    globalDirectionalEnumerator C w α =
      ∑ v : C, Real.exp (α * directionalCost w (v : ι → ZMod 2)) := rfl

/-- The global directional enumerator is strictly positive for all weights `w` and `α : ℝ`. -/
theorem globalDirectionalEnumerator_pos {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (w : ι → ℝ) (α : ℝ) :
    0 < globalDirectionalEnumerator C w α := by
  rw [globalDirectionalEnumerator_def]
  have hne : (Finset.univ : Finset C).Nonempty := ⟨⟨0, C.zero_mem⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hne

/-- The global directional enumerator is nonzero for all weights `w` and `α : ℝ`. -/
theorem globalDirectionalEnumerator_ne_zero {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (w : ι → ℝ) (α : ℝ) :
    globalDirectionalEnumerator C w α ≠ 0 :=
  (globalDirectionalEnumerator_pos C w α).ne'

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Specialization identity `\Gamma(\bm w; \alpha) = W_C(\{1, e^{\alpha w_i}\})` expressing
the global directional enumerator as a per-coordinate complete weight enumerator. -/
theorem globalDirectionalEnumerator_eq_perCoordWeightEnumerator {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (w : ι → ℝ) (α : ℝ) :
    globalDirectionalEnumerator C w α =
      InformationTheory.perCoordWeightEnumerator C 1 (fun i ↦ Real.exp (α * w i)) := by
  rw [globalDirectionalEnumerator_def, InformationTheory.perCoordWeightEnumerator_eq_sum_subtype]
  have hv0 : (0 : ZMod 2).val = 0 := by decide
  have hv1 : (1 : ZMod 2).val = 1 := by decide
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hprod :
      (∏ i : ι, if (v : ι → ZMod 2) i = 0 then (1 : ι → ℝ) i else Real.exp (α * w i)) =
        ∏ i : ι, Real.exp (α * (w i * (((v : ι → ZMod 2) i).val : ℝ))) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rcases zmod2_cases ((v : ι → ZMod 2) i) with h | h <;> simp [h, hv0, hv1]
  rw [hprod, ← Real.exp_sum, ← Finset.mul_sum, directionalCost_def]

/-- **MacWilliams-type representation**: the global directional enumerator `\Gamma(\bm w; \alpha)`
equals `|C^\perp|^{-1} \sum_{u \in C^\perp} \prod_i (1 + (-1)^{u_i} e^{\alpha w_i})`. -/
theorem macWilliams_directional_enumerator {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] [Fintype C.euclideanDual]
    (w : ι → ℝ) (α : ℝ) :
    globalDirectionalEnumerator C w α =
      (Nat.card C.euclideanDual : ℝ)⁻¹ *
        ∑ u : C.euclideanDual,
          ∏ i : ι, (1 + (-1 : ℝ) ^ ((u : ι → ZMod 2) i).val * Real.exp (α * w i)) := by
  rw [globalDirectionalEnumerator_eq_perCoordWeightEnumerator,
    InformationTheory.perCoordWeightEnumerator_eq_inv_card_mul]
  rfl

end GlobalEnumerator

/-! ### 2. Gibbs distribution, gradient, convexity, and Lipschitz bound -/

section LogPartitionProperties

/-- The Gibbs probability distribution
`\pi_{\alpha, \bm w}(v) = \exp(\alpha \langle \bm w, v \rangle) / \Gamma(\bm w; \alpha)`
on a binary linear code `C`. -/
noncomputable def gibbsProb {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (w : ι → ℝ) (α : ℝ) (v : C) : ℝ :=
  Real.exp (α * directionalCost w (v : ι → ZMod 2)) / globalDirectionalEnumerator C w α

/-- Definitional unfolding of `gibbsProb`. -/
theorem gibbsProb_def {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (w : ι → ℝ) (α : ℝ) (v : C) :
    gibbsProb C w α v =
      Real.exp (α * directionalCost w (v : ι → ZMod 2)) / globalDirectionalEnumerator C w α := rfl

/-- Gibbs probabilities are nonnegative. -/
theorem gibbsProb_nonneg {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (w : ι → ℝ) (α : ℝ) (v : C) :
    0 ≤ gibbsProb C w α v :=
  div_nonneg (Real.exp_pos _).le (globalDirectionalEnumerator_pos C w α).le

/-- Gibbs probabilities sum to `1` over the code `C`. -/
theorem sum_gibbsProb {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (w : ι → ℝ) (α : ℝ) :
    ∑ v : C, gibbsProb C w α v = 1 := by
  simp only [gibbsProb_def, ← Finset.sum_div, ← globalDirectionalEnumerator_def]
  exact div_self (globalDirectionalEnumerator_ne_zero C w α)

/-- **Gibbs coordinate gradient**: for every coordinate `i : ι`,
`\frac{\partial}{\partial w_i} \log \Gamma(\bm w; \alpha) =`
`\alpha \mathbb{E}_{\pi_{\alpha, \bm w}}[v_i]`. -/
theorem hasDerivAt_log_globalDirectionalEnumerator_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (w : ι → ℝ) (α : ℝ) (i : ι) :
    HasDerivAt
      (fun t ↦ Real.log (globalDirectionalEnumerator C (Function.update w i t) α))
      (α * ∑ v : C, gibbsProb C w α v * (((v : ι → ZMod 2) i).val : ℝ))
      (w i) := by
  have hfun :
      (fun t ↦ globalDirectionalEnumerator C (Function.update w i t) α) =
        fun t ↦ ∑ v : C, Real.exp (α * directionalCost (Function.update w i t) (v : ι → ZMod 2)) :=
    rfl
  have hterm : ∀ v : C,
      HasDerivAt
        (fun t ↦ Real.exp (α * directionalCost (Function.update w i t) (v : ι → ZMod 2)))
        (Real.exp (α * directionalCost w (v : ι → ZMod 2)) *
          (α * (((v : ι → ZMod 2) i).val : ℝ)))
        (w i) := by
    intro v
    have hcost_eq :
        (fun t ↦ α * directionalCost (Function.update w i t) (v : ι → ZMod 2)) =
          fun t ↦
            α * (t * (((v : ι → ZMod 2) i).val : ℝ) +
              ∑ j ∈ Finset.univ.erase i, w j * (((v : ι → ZMod 2) j).val : ℝ)) := by
      ext t
      rw [directionalCost_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        Function.update_self]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hlin :
        HasDerivAt
          (fun t ↦
            α * (t * (((v : ι → ZMod 2) i).val : ℝ) +
              ∑ j ∈ Finset.univ.erase i, w j * (((v : ι → ZMod 2) j).val : ℝ)))
          (α * (((v : ι → ZMod 2) i).val : ℝ)) (w i) := by
      simpa using (((hasDerivAt_id (w i)).mul_const (((v : ι → ZMod 2) i).val : ℝ)).add_const
        (∑ j ∈ Finset.univ.erase i, w j * (((v : ι → ZMod 2) j).val : ℝ))).const_mul α
    rw [← hcost_eq] at hlin
    have hexp := hlin.exp
    have heval :
        α * directionalCost (Function.update w i (w i)) (v : ι → ZMod 2) =
          α * directionalCost w (v : ι → ZMod 2) := by
      rw [Function.update_eq_self]
    rwa [heval] at hexp
  have hsum :
      HasDerivAt (fun t ↦ globalDirectionalEnumerator C (Function.update w i t) α)
        (∑ v : C, Real.exp (α * directionalCost w (v : ι → ZMod 2)) *
          (α * (((v : ι → ZMod 2) i).val : ℝ)))
        (w i) := by
    rw [hfun]
    exact HasDerivAt.fun_sum fun v _ ↦ hterm v
  have hne : globalDirectionalEnumerator C (Function.update w i (w i)) α ≠ 0 := by
    rw [Function.update_eq_self]
    exact globalDirectionalEnumerator_ne_zero C w α
  have hlog := hsum.log hne
  have hgrad_eq :
      (∑ v : C, Real.exp (α * directionalCost w (v : ι → ZMod 2)) *
        (α * (((v : ι → ZMod 2) i).val : ℝ))) /
        globalDirectionalEnumerator C (Function.update w i (w i)) α =
      α * ∑ v : C, gibbsProb C w α v * (((v : ι → ZMod 2) i).val : ℝ) := by
    rw [Function.update_eq_self, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [gibbsProb_def]
    ring
  rwa [hgrad_eq] at hlog

/-- **Convexity of log-partition function**: `\bm w \mapsto \log \Gamma(\bm w; \alpha)` is
convex on `\mathbb{R}^\iota` for every `\alpha : \mathbb{R}`. -/
theorem convexOn_log_globalDirectionalEnumerator {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (α : ℝ) :
    ConvexOn ℝ Set.univ (fun w : ι → ℝ ↦ Real.log (globalDirectionalEnumerator C w α)) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  let A : ℝ := globalDirectionalEnumerator C w₁ α
  let B : ℝ := globalDirectionalEnumerator C w₂ α
  have hA : 0 < A := globalDirectionalEnumerator_pos C w₁ α
  have hB : 0 < B := globalDirectionalEnumerator_pos C w₂ α
  let f₁ : C → ℝ := fun v ↦ Real.exp (α * directionalCost w₁ (v : ι → ZMod 2))
  let f₂ : C → ℝ := fun v ↦ Real.exp (α * directionalCost w₂ (v : ι → ZMod 2))
  have hA_sum : ∑ v : C, f₁ v = A := rfl
  have hB_sum : ∑ v : C, f₂ v = B := rfl
  have hpoint : ∀ v : C,
      Real.exp (α * directionalCost (a • w₁ + b • w₂) (v : ι → ZMod 2)) =
        f₁ v ^ a * f₂ v ^ b := by
    intro v
    dsimp [f₁, f₂]
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, directionalCost_add_left,
      directionalCost_smul_left, directionalCost_smul_left]
    congr 1
    ring
  have hholder :
      (∑ v : C, f₁ v ^ a * f₂ v ^ b) / (A ^ a * B ^ b) ≤ 1 := by
    have hterm_le : ∀ v : C,
        (f₁ v ^ a * f₂ v ^ b) / (A ^ a * B ^ b) ≤ a * (f₁ v / A) + b * (f₂ v / B) := by
      intro v
      have hdiv_eq :
          (f₁ v ^ a * f₂ v ^ b) / (A ^ a * B ^ b) = (f₁ v / A) ^ a * (f₂ v / B) ^ b := by
        rw [Real.div_rpow (Real.exp_pos _).le hA.le, Real.div_rpow (Real.exp_pos _).le hB.le,
          div_mul_div_comm]
      rw [hdiv_eq]
      exact Real.geom_mean_le_arith_mean2_weighted ha hb
        (div_nonneg (Real.exp_pos _).le hA.le) (div_nonneg (Real.exp_pos _).le hB.le) hab
    calc
      (∑ v : C, f₁ v ^ a * f₂ v ^ b) / (A ^ a * B ^ b)
          = ∑ v : C, (f₁ v ^ a * f₂ v ^ b) / (A ^ a * B ^ b) := Finset.sum_div _ _ _
      _ ≤ ∑ v : C, (a * (f₁ v / A) + b * (f₂ v / B)) := Finset.sum_le_sum fun v _ ↦ hterm_le v
      _ = a * ((∑ v : C, f₁ v) / A) + b * ((∑ v : C, f₂ v) / B) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
              ← Finset.sum_div]
      _ = 1 := by
            rw [hA_sum, hB_sum, div_self hA.ne', div_self hB.ne', mul_one, mul_one, hab]
  have hAB_pos : 0 < A ^ a * B ^ b :=
    mul_pos (Real.rpow_pos_of_pos hA a) (Real.rpow_pos_of_pos hB b)
  have hge_le : globalDirectionalEnumerator C (a • w₁ + b • w₂) α ≤ A ^ a * B ^ b := by
    rw [globalDirectionalEnumerator_def]
    simp_rw [hpoint]
    exact (div_le_one hAB_pos).mp hholder
  have hge_pos : 0 < globalDirectionalEnumerator C (a • w₁ + b • w₂) α :=
    globalDirectionalEnumerator_pos C (a • w₁ + b • w₂) α
  calc
    Real.log (globalDirectionalEnumerator C (a • w₁ + b • w₂) α)
        ≤ Real.log (A ^ a * B ^ b) := Real.log_le_log hge_pos hge_le
    _ = a * Real.log A + b * Real.log B := by
          rw [Real.log_mul (Real.rpow_pos_of_pos hA a).ne' (Real.rpow_pos_of_pos hB b).ne',
            Real.log_rpow hA, Real.log_rpow hB]

private lemma abs_directionalCost_le {ι : Type*} [Fintype ι] (δ : ι → ℝ) (v : ι → ZMod 2) :
    |directionalCost δ v| ≤ (Fintype.card ι : ℝ) * ‖δ‖ := by
  have hv0 : (0 : ZMod 2).val = 0 := by decide
  have hv1 : (1 : ZMod 2).val = 1 := by decide
  calc
    |directionalCost δ v|
        ≤ ∑ i : ι, |δ i * ((v i).val : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ‖δ‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, Nat.abs_cast]
          rcases zmod2_cases (v i) with h | h
          · simp [h, hv0, norm_nonneg]
          · simp only [h, hv1, Nat.cast_one, mul_one]
            exact (Real.norm_eq_abs (δ i)).symm.trans_le (norm_le_pi_norm δ i)
    _ = (Fintype.card ι : ℝ) * ‖δ‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma log_globalDirectionalEnumerator_add_sub_le {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (w δ : ι → ℝ) (α : ℝ) :
    Real.log (globalDirectionalEnumerator C (w + δ) α) -
        Real.log (globalDirectionalEnumerator C w α) ≤
      |α| * (Fintype.card ι : ℝ) * ‖δ‖ := by
  let L : ℝ := |α| * (Fintype.card ι : ℝ) * ‖δ‖
  have hsum_le :
      globalDirectionalEnumerator C (w + δ) α ≤
        Real.exp L * globalDirectionalEnumerator C w α := by
    rw [globalDirectionalEnumerator_def, globalDirectionalEnumerator_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlin :
        α * directionalCost (w + δ) (v : ι → ZMod 2) =
          α * directionalCost w (v : ι → ZMod 2) + α * directionalCost δ (v : ι → ZMod 2) := by
      rw [directionalCost_add_left, mul_add]
    have hbound : α * directionalCost δ (v : ι → ZMod 2) ≤ L := by
      calc
        α * directionalCost δ (v : ι → ZMod 2)
            ≤ |α * directionalCost δ (v : ι → ZMod 2)| := le_abs_self _
        _ = |α| * |directionalCost δ (v : ι → ZMod 2)| := abs_mul _ _
        _ ≤ |α| * ((Fintype.card ι : ℝ) * ‖δ‖) :=
              mul_le_mul_of_nonneg_left (abs_directionalCost_le δ _) (abs_nonneg α)
        _ = L := by ring
    linarith
  have hpos1 : 0 < globalDirectionalEnumerator C (w + δ) α :=
    globalDirectionalEnumerator_pos C (w + δ) α
  have hpos2 : 0 < globalDirectionalEnumerator C w α :=
    globalDirectionalEnumerator_pos C w α
  have hlog :
      Real.log (globalDirectionalEnumerator C (w + δ) α) ≤
        L + Real.log (globalDirectionalEnumerator C w α) := by
    calc
      Real.log (globalDirectionalEnumerator C (w + δ) α)
          ≤ Real.log (Real.exp L * globalDirectionalEnumerator C w α) :=
              Real.log_le_log hpos1 hsum_le
      _ = L + Real.log (globalDirectionalEnumerator C w α) := by
            rw [Real.log_mul (Real.exp_pos L).ne' hpos2.ne', Real.log_exp]
  linarith

/-- **Global `\ell_\infty`-Lipschitz bound**: perturbing the weight vector `\bm w` by `\delta`
changes `\log \Gamma(\bm w; \alpha)` by at most `|\alpha| n \|\delta\|_\infty`. -/
theorem abs_log_globalDirectionalEnumerator_sub_le {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (w δ : ι → ℝ) (α : ℝ) :
    |Real.log (globalDirectionalEnumerator C (w + δ) α) -
        Real.log (globalDirectionalEnumerator C w α)| ≤
      |α| * (Fintype.card ι : ℝ) * ‖δ‖ := by
  rw [abs_le]
  refine ⟨?_, log_globalDirectionalEnumerator_add_sub_le C w δ α⟩
  have hrev := log_globalDirectionalEnumerator_add_sub_le C (w + δ) (-δ) α
  rw [add_neg_cancel_right, norm_neg] at hrev
  linarith

end LogPartitionProperties

end Papers.arxiv_2601_07240
