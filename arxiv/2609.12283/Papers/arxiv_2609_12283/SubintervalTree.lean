module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Schachermayer, Josef Teichmann,
   Valentin Tissot-Daguette, "An Elementary Proof of the Hambly-Lyons Uniqueness Theorem",
   arXiv:2609.12283, https://arxiv.org/abs/2609.12283. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12283.CompactTree
public import Papers.arxiv_2609_12283.Signature
public import Papers.arxiv_2609_12283.StieltjesIntegral

import Mathlib.Topology.TietzeExtension
import Papers.arxiv_2609_12283.WindingFormApprox
import TauCeti.Topology.JordanCurve.Basic

/-!
# Sub-Interval Lemma, Signature Quotient Tree, and Tree-Like Factorization

This module formalizes Section 4 and the converse direction of
Theorem 1.1 of Schachermayer, Teichmann, and Tissot-Daguette:

- `exists_proper_subinterval_pathSignature_eq_one` (Lemma 4.1): every
  continuous bounded-variation path `γ : [0, 1] → ℝ^d` with `Sig_{0, 1}(γ) = 1` admits a proper
  sub-interval `[s, t] ⊂ [0, 1]` (`s < t`, `t - s < 1`) on which `Sig_{s, t}(γ) = 1`.
- `isCompactTree_signatureRange` (Theorem 4.2): for every continuous
  bounded-variation path `γ` with `Sig_{0, 1}(γ) = 1`, the signature range `T_γ = Γ([0, 1])` is a
  compact metric tree.
- `exists_continuous_factor_signatureCurve` (Theorem 4.2): `γ` factors
  continuously through `signatureRange γ` via the level-`1` projection `a ↦ a^{(1)} + γ(0)`.
- `isTreeLikePath_of_pathSignature_eq_one`: any continuous bounded-variation path with trivial
  total signature is tree-like.

## Source correspondence

Citing Walter Schachermayer, Josef Teichmann, and Valentin Tissot-Daguette, *An Elementary Proof of
the Hambly--Lyons Uniqueness Theorem* (`arXiv:2609.12283`,
`hambly_lyons_20260528.tex`):
- Section 4, Lemma `\label{lem:subinterval}`:
  `exists_proper_subinterval_pathSignature_eq_one`.
- Section 4, Theorem `\label{thm:quotient-tree}`:
  `isCompactTree_signatureRange`, `exists_continuous_factor_signatureCurve`.
- Section 5, Theorem `\label{thm:main}` (converse direction):
  `isTreeLikePath_of_pathSignature_eq_one`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2609_12283

/-! ### Polynomial evaluation and Stieltjes vanishing on the signature curve -/

private lemma signatureCurve_one_of_eq_one {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)}
    (hsig : pathSignature γ 0 1 = 1) :
    signatureCurve γ 1 = 1 :=
  (signatureCurve_one γ).trans hsig

private lemma list_sum_mem_wordDualSubmodule_st {d : ℕ} {α : Type*} (L : List α)
    (f : α → Module.Dual ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))))
    (hf : ∀ x ∈ L, f x ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d)) :
    (L.map f).sum ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d) := by
  induction L with
  | nil => exact Submodule.zero_mem _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Submodule.add_mem _ (hf x (List.mem_cons_self ..))
      (ih fun z hz ↦ hf z (List.mem_cons_of_mem x hz))

private lemma exists_mul_wordDualSubmodule_on_signatureCurve_st {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    {ℓ₁ ℓ₂ : Module.Dual ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)))}
    (hℓ₁ : ℓ₁ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d))
    (hℓ₂ : ℓ₂ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d)) :
    ∃ ℓ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d),
      ∀ t : I, ℓ₁ (signatureCurve γ t) * ℓ₂ (signatureCurve γ t) = ℓ (signatureCurve γ t) := by
  let b := EuclideanSpace.stdBasis d
  induction hℓ₁ using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨u, rfl⟩
    induction hℓ₂ using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨v, rfl⟩
      refine ⟨List.shufSum (fun w ↦ ExtendedTensorAlgebra.wordCoordLinearMap b w) u v, ?_, ?_⟩
      · exact list_sum_mem_wordDualSubmodule_st _ _ fun w _ ↦
          ExtendedTensorAlgebra.wordCoordLinearMap_mem_wordDualSubmodule b w
      · intro t
        simp only [wordCoordLinearMap_signatureCurve]
        rw [sigWordLe_mul_sigWordLe hγ t.2.1 u v, List.shufSum_def, List.shufSum_def]
        induction List.shuffleWords u v with
        | nil => simp
        | cons w ws ih =>
          simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, ih]
          rw [wordCoordLinearMap_signatureCurve]
    | zero => exact ⟨0, Submodule.zero_mem _, fun _ ↦ by simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨ℓa, hℓa, ha⟩ := ih₁
      obtain ⟨ℓb, hℓb, hb⟩ := ih₂
      refine ⟨ℓa + ℓb, Submodule.add_mem _ hℓa hℓb, fun t ↦ ?_⟩
      simp only [LinearMap.add_apply, mul_add, ha t, hb t]
    | smul r _ _ ih =>
      obtain ⟨ℓa, hℓa, ha⟩ := ih
      refine ⟨r • ℓa, Submodule.smul_mem _ r hℓa, fun t ↦ ?_⟩
      simp only [LinearMap.smul_apply, smul_eq_mul, mul_left_comm, ha t]
  | zero => exact ⟨0, Submodule.zero_mem _, fun _ ↦ by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨ℓa, hℓa, ha⟩ := ih₁
    obtain ⟨ℓb, hℓb, hb⟩ := ih₂
    refine ⟨ℓa + ℓb, Submodule.add_mem _ hℓa hℓb, fun t ↦ ?_⟩
    simp only [LinearMap.add_apply, add_mul, ha t, hb t]
  | smul r _ _ ih =>
    obtain ⟨ℓa, hℓa, ha⟩ := ih
    refine ⟨r • ℓa, Submodule.smul_mem _ r hℓa, fun t ↦ ?_⟩
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_assoc, ha t]

private lemma exists_mvPolynomial_eval_wordDualSubmodule {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    {ℓ₁ ℓ₂ : Module.Dual ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)))}
    (hℓ₁ : ℓ₁ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d))
    (hℓ₂ : ℓ₂ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d))
    (P : MvPolynomial (Fin 2) ℝ) :
    ∃ ℓ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d),
      ∀ t : I, MvPolynomial.eval ![ℓ₁ (signatureCurve γ t), ℓ₂ (signatureCurve γ t)] P =
        ℓ (signatureCurve γ t) := by
  let b := EuclideanSpace.stdBasis d
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a • ExtendedTensorAlgebra.wordCoordLinearMap b [],
      Submodule.smul_mem _ a (ExtendedTensorAlgebra.wordCoordLinearMap_mem_wordDualSubmodule b []),
      fun t ↦ ?_⟩
    rw [MvPolynomial.eval_C, LinearMap.smul_apply, wordCoordLinearMap_signatureCurve,
      sigWordLe_nil, smul_eq_mul, mul_one]
  | add p q ihp ihq =>
    obtain ⟨ℓp, hℓp, hp⟩ := ihp
    obtain ⟨ℓq, hℓq, hq⟩ := ihq
    refine ⟨ℓp + ℓq, Submodule.add_mem _ hℓp hℓq, fun t ↦ ?_⟩
    simp only [MvPolynomial.eval_add, LinearMap.add_apply, hp t, hq t]
  | mul_X p i ihp =>
    obtain ⟨ℓp, hℓp, hp⟩ := ihp
    have hXi : ∃ ℓi ∈ ExtendedTensorAlgebra.wordDualSubmodule b,
        ∀ t : I, (![ℓ₁ (signatureCurve γ t), ℓ₂ (signatureCurve γ t)] i) =
          ℓi (signatureCurve γ t) := by
      fin_cases i
      · exact ⟨ℓ₁, hℓ₁, fun _ ↦ rfl⟩
      · exact ⟨ℓ₂, hℓ₂, fun _ ↦ rfl⟩
    obtain ⟨ℓi, hℓi, hi⟩ := hXi
    obtain ⟨ℓ, hℓ, hmul⟩ := exists_mul_wordDualSubmodule_on_signatureCurve_st hγ hℓp hℓi
    refine ⟨ℓ, hℓ, fun t ↦ ?_⟩
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, hp t, hi t, hmul t]

private noncomputable def linearSignatureCurve {d : ℕ}
    (ℓ₁ ℓ₂ : Module.Dual ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))))
    (γ : I → EuclideanSpace ℝ (Fin d)) (t : I) : EuclideanSpace ℝ (Fin 2) :=
  ofComplex ⟨ℓ₁ (signatureCurve γ t), ℓ₂ (signatureCurve γ t)⟩

private lemma continuous_linearSignatureCurve {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    {ℓ₁ ℓ₂ : Module.Dual ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)))}
    (hℓ₁ : ℓ₁ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d))
    (hℓ₂ : ℓ₂ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d)) :
    Continuous (linearSignatureCurve ℓ₁ ℓ₂ γ) := by
  have hc₁ : Continuous (fun t : I ↦ ℓ₁ (signatureCurve γ t)) :=
    ((ExtendedTensorAlgebra.continuous_iff_mem_wordDualSubmodule d ℓ₁).mpr hℓ₁).comp
      (continuous_signatureCurve hγ)
  have hc₂ : Continuous (fun t : I ↦ ℓ₂ (signatureCurve γ t)) :=
    ((ExtendedTensorAlgebra.continuous_iff_mem_wordDualSubmodule d ℓ₂).mpr hℓ₂).comp
      (continuous_signatureCurve hγ)
  have hcmplx : Continuous (fun t : I ↦
      (⟨ℓ₁ (signatureCurve γ t), ℓ₂ (signatureCurve γ t)⟩ : ℂ)) := by
    have heq : (fun t : I ↦ (⟨ℓ₁ (signatureCurve γ t), ℓ₂ (signatureCurve γ t)⟩ : ℂ)) =
        fun t ↦ (ℓ₁ (signatureCurve γ t) : ℂ) + (ℓ₂ (signatureCurve γ t) : ℂ) * Complex.I := by
      funext t
      apply Complex.ext <;> simp
    rw [heq]
    exact (Complex.continuous_ofReal.comp hc₁).add
      ((Complex.continuous_ofReal.comp hc₂).mul continuous_const)
  exact continuous_ofComplex.comp hcmplx

private lemma isContBVOn_wordDualSubmodule_projIcc {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    {ℓ : Module.Dual ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)))}
    (hℓ : ℓ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d)) :
    IsContBVOn (fun t ↦ ℓ (signatureCurve γ (Set.projIcc 0 1 zero_le_one t))) 0 1 := by
  induction hℓ using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨w, rfl⟩
    refine (isContBVOn_sigWordLe hγ w zero_le_one).congr fun t ht ↦ ?_
    dsimp only
    rw [Set.projIcc_of_mem zero_le_one ht, wordCoordLinearMap_signatureCurve]
  | zero => simpa using IsContBVOn.const 0 0 1
  | add _ _ _ _ hx hy => simpa using hx.add hy
  | smul r _ _ hx => simpa using hx.smul r

private lemma isContBV_linearSignatureCurve {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    {ℓ₁ ℓ₂ : Module.Dual ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)))}
    (hℓ₁ : ℓ₁ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d))
    (hℓ₂ : ℓ₂ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d)) :
    IsContBV (linearSignatureCurve ℓ₁ ℓ₂ γ) := by
  let Lℝ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    ofComplex ⟨ℓ₁ (signatureCurve γ (Set.projIcc 0 1 zero_le_one t)),
      ℓ₂ (signatureCurve γ (Set.projIcc 0 1 zero_le_one t))⟩
  have hLℝ : IsContBVOn Lℝ 0 1 :=
    isContBVOn_euclidean_iff.mpr fun i ↦ by
      fin_cases i
      · exact isContBVOn_wordDualSubmodule_projIcc hγ hℓ₁
      · exact isContBVOn_wordDualSubmodule_projIcc hγ hℓ₂
  have heq : (fun t : I ↦ Lℝ t) = linearSignatureCurve ℓ₁ ℓ₂ γ :=
    funext fun t ↦ by dsimp only [Lℝ, linearSignatureCurve]; rw [Set.projIcc_val]
  exact heq ▸ IsContBV.of_isContBVOn_Icc hLℝ

private lemma windingNumberBV_linearSignatureCurve_eq_zero {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ) (hsig : pathSignature γ 0 1 = 1)
    {ℓ₁ ℓ₂ : Module.Dual ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)))}
    (hℓ₁ : ℓ₁ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d))
    (hℓ₂ : ℓ₂ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d))
    (hz₀ : (0 : ℂ) ∉ Set.range (toComplex ∘ linearSignatureCurve ℓ₁ ℓ₂ γ)) :
    windingNumberBV (linearSignatureCurve ℓ₁ ℓ₂ γ)
      (continuous_linearSignatureCurve hγ hℓ₁ hℓ₂)
      (by simp only [linearSignatureCurve, signatureCurve_zero,
        signatureCurve_one_of_eq_one hsig])
      0 hz₀ = 0 := by
  let L := linearSignatureCurve ℓ₁ ℓ₂ γ
  have hL_bv : IsContBV L := isContBV_linearSignatureCurve hγ hℓ₁ hℓ₂
  have hL_closed : L 0 = L 1 := by
    simp only [L, linearSignatureCurve, signatureCurve_zero, signatureCurve_one_of_eq_one hsig]
  by_contra hwind
  obtain ⟨P, Q, hPQ⟩ := exists_mvPolynomial_windingNumberBV_ne_zero hL_bv hL_closed hz₀ hwind
  obtain ⟨ℓP, hℓP, hP_eq⟩ := exists_mvPolynomial_eval_wordDualSubmodule hγ hℓ₁ hℓ₂ P
  obtain ⟨ℓQ, hℓQ, hQ_eq⟩ := exists_mvPolynomial_eval_wordDualSubmodule hγ hℓ₁ hℓ₂ Q
  have hX_eq : Set.EqOn (planarX L)
      (fun t ↦ ℓ₁ (signatureCurve γ (Set.projIcc 0 1 zero_le_one t))) (Set.Icc 0 1) := by
    intro t ht; dsimp only; rw [Set.projIcc_of_mem zero_le_one ht]; exact planarX_apply L ⟨t, ht⟩
  have hY_eq : Set.EqOn (planarY L)
      (fun t ↦ ℓ₂ (signatureCurve γ (Set.projIcc 0 1 zero_le_one t))) (Set.Icc 0 1) := by
    intro t ht; dsimp only; rw [Set.projIcc_of_mem zero_le_one ht]; exact planarY_apply L ⟨t, ht⟩
  have hP_left : Set.EqOn (fun t ↦ MvPolynomial.eval ![planarX L t, planarY L t] P)
      (fun t ↦ ℓP (signatureCurve γ (Set.projIcc 0 1 zero_le_one t))) (Set.Icc 0 1) := by
    intro t ht; dsimp only; rw [hX_eq ht, hY_eq ht]; dsimp only
    rw [Set.projIcc_of_mem zero_le_one ht]; exact hP_eq ⟨t, ht⟩
  have hQ_left : Set.EqOn (fun t ↦ MvPolynomial.eval ![planarX L t, planarY L t] Q)
      (fun t ↦ ℓQ (signatureCurve γ (Set.projIcc 0 1 zero_le_one t))) (Set.Icc 0 1) := by
    intro t ht; dsimp only; rw [hX_eq ht, hY_eq ht]; dsimp only
    rw [Set.projIcc_of_mem zero_le_one ht]; exact hQ_eq ⟨t, ht⟩
  obtain ⟨ℓP', _, hP'0, hP'int⟩ := exists_wordDualSubmodule_stieltjesIntegral hγ hℓP hℓ₂
  obtain ⟨ℓQ', _, hQ'0, hQ'int⟩ := exists_wordDualSubmodule_stieltjesIntegral hγ hℓQ hℓ₁
  rw [stieltjesIntegral_congr_left hP_left, stieltjesIntegral_congr_right hY_eq,
    stieltjesIntegral_congr_left hQ_left, stieltjesIntegral_congr_right hX_eq,
    hP'int, hQ'int, hsig, hP'0, hQ'0, add_zero] at hPQ
  exact hPQ rfl

/-! ### Lemma 4.1: The sub-interval lemma -/

private noncomputable def circleUnitParam (t : I) : Circle :=
  Circle.exp (2 * Real.pi * (t : ℝ))

private lemma continuous_circleUnitParam : Continuous circleUnitParam :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)

private lemma circleUnitParam_surjective : Function.Surjective circleUnitParam := by
  intro z
  let θ : ℝ := if 0 ≤ Complex.arg (z : ℂ) then Complex.arg (z : ℂ)
    else Complex.arg (z : ℂ) + 2 * Real.pi
  have hpi : 0 < 2 * Real.pi := by positivity
  have hθ_nonneg : 0 ≤ θ := by
    dsimp [θ]
    split_ifs with h
    · exact h
    · linarith [Complex.neg_pi_lt_arg (z : ℂ)]
  have hθ_le : θ ≤ 2 * Real.pi := by
    dsimp [θ]
    split_ifs with h
    · linarith [Complex.arg_le_pi (z : ℂ), Real.pi_pos]
    · linarith [not_le.mp h]
  let t : I := ⟨θ / (2 * Real.pi), div_nonneg hθ_nonneg hpi.le, (div_le_one hpi).mpr hθ_le⟩
  refine ⟨t, ?_⟩
  have hmul : 2 * Real.pi * (t : ℝ) = θ := mul_div_cancel₀ θ hpi.ne'
  dsimp [circleUnitParam]
  rw [hmul]
  dsimp [θ]
  split_ifs with h
  · exact Circle.exp_arg z
  · rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    exact Circle.exp_arg z

private lemma circleUnitParam_eq_iff (s t : I) :
    circleUnitParam s = circleUnitParam t ↔ s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  constructor
  · intro heq
    rw [circleUnitParam, circleUnitParam, Circle.exp_eq_exp] at heq
    obtain ⟨n, hn⟩ := heq
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hdiff : (s : ℝ) = (t : ℝ) + (n : ℝ) := by
      apply mul_left_cancel₀ hpi
      linarith
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hle1 : (n : ℝ) ≤ 1 := by linarith
    have hge1 : (-1 : ℝ) ≤ (n : ℝ) := by linarith
    have hn_le : n ≤ 1 := by exact_mod_cast hle1
    have hn_ge : -1 ≤ n := by exact_mod_cast hge1
    interval_cases n
    · norm_num at hdiff
      right; left
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · change (s : ℝ) = 0; linarith
      · change (t : ℝ) = 1; linarith
    · norm_num at hdiff
      left; exact Subtype.ext (by linarith)
    · norm_num at hdiff
      right; right
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · change (s : ℝ) = 1; linarith
      · change (t : ℝ) = 0; linarith
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · simp [circleUnitParam, Circle.exp_two_pi]
    · simp [circleUnitParam, Circle.exp_two_pi]

/-- **Lemma 4.1 (`\label{lem:subinterval}`, Sub-interval lemma):** if `γ : [0, 1] → ℝ^d` is
continuous of bounded variation with `Sig_{0, 1}(γ) = 1`, then there exists a proper sub-interval
`[s, t] ⊂ [0, 1]` (`0 ≤ s < t ≤ 1` and `t - s < 1`) such that `Sig_{s, t}(γ) = 1`. -/
theorem exists_proper_subinterval_pathSignature_eq_one {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ) (hsig : pathSignature γ 0 1 = 1) :
    ∃ s t : I, (s : ℝ) < (t : ℝ) ∧ (t : ℝ) - (s : ℝ) < 1 ∧ pathSignature γ s t = 1 := by
  by_contra hno
  push Not at hno
  let Γ := signatureCurve γ
  have hΓ0 : Γ 0 = 1 := signatureCurve_zero γ
  have hΓ1 : Γ 1 = 1 := signatureCurve_one_of_eq_one hsig
  have hΓ_inj : ∀ s t : I, Γ s = Γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    intro s t heq
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    have h1 : ((1 : I) : ℝ) = 1 := rfl
    rcases lt_trichotomy s t with hst | rfl | hts
    · have hmul : Γ t = Γ s * pathSignature γ s t := pathSignature_mul hγ 0 s t
      rw [← heq] at hmul
      have h1_sig : pathSignature γ s t = 1 :=
        (isUnit_pathSignature γ 0 s).mul_left_cancel (hmul.symm.trans (mul_one _).symm)
      have hge1 : 1 ≤ (t : ℝ) - (s : ℝ) := by
        by_contra hlt1
        exact hno s t hst (not_le.mp hlt1) h1_sig
      right; left
      constructor <;> rw [Subtype.ext_iff] <;> linarith [h0, h1]
    · exact Or.inl rfl
    · have hmul : Γ s = Γ t * pathSignature γ t s := pathSignature_mul hγ 0 t s
      rw [heq] at hmul
      have h1_sig : pathSignature γ t s = 1 :=
        (isUnit_pathSignature γ 0 t).mul_left_cancel (hmul.symm.trans (mul_one _).symm)
      have hge1 : 1 ≤ (s : ℝ) - (t : ℝ) := by
        by_contra hlt1
        exact hno t s hts (not_le.mp hlt1) h1_sig
      right; right
      constructor <;> rw [Subtype.ext_iff] <;> linarith [h0, h1]
  have hq_quot : IsQuotientMap circleUnitParam :=
    continuous_circleUnitParam.isClosedMap.isQuotientMap
      continuous_circleUnitParam circleUnitParam_surjective
  have hfib : ∀ s t : I, circleUnitParam s = circleUnitParam t → Γ s = Γ t := by
    intro s t hst
    rcases (circleUnitParam_eq_iff s t).mp hst with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hΓ0.trans hΓ1.symm
    · exact hΓ1.trans hΓ0.symm
  let g : Circle → signatureRange γ := fun z ↦
    ⟨Γ (circleUnitParam_surjective z).choose, ⟨_, rfl⟩⟩
  have hg_apply : ∀ t : I, g (circleUnitParam t) = ⟨Γ t, ⟨t, rfl⟩⟩ := fun t ↦
    Subtype.ext (hfib _ t (circleUnitParam_surjective (circleUnitParam t)).choose_spec)
  have hg_cont : Continuous g := by
    rw [hq_quot.continuous_iff]
    refine (continuous_signatureCurve hγ).rangeFactorization.congr fun t ↦ ?_
    exact (hg_apply t).symm
  have hg_bij : Function.Bijective g := by
    refine ⟨fun z₁ z₂ heq ↦ ?_, fun ⟨_, t, rfl⟩ ↦ ⟨circleUnitParam t, hg_apply t⟩⟩
    obtain ⟨t₁, rfl⟩ := circleUnitParam_surjective z₁
    obtain ⟨t₂, rfl⟩ := circleUnitParam_surjective z₂
    rw [hg_apply, hg_apply] at heq
    exact (circleUnitParam_eq_iff t₁ t₂).mpr (hΓ_inj t₁ t₂ (congrArg Subtype.val heq))
  let e : Circle ≃ₜ signatureRange γ :=
    hg_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij)
  have he_symm : ∀ t : I, e.symm ⟨Γ t, ⟨t, rfl⟩⟩ = circleUnitParam t := fun t ↦ by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (hg_apply t).symm
  let f₁ : C(signatureRange γ, ℝ) :=
    ⟨fun x ↦ ((e.symm x : Circle) : ℂ).re,
      Complex.continuous_re.comp (continuous_subtype_val.comp e.symm.continuous)⟩
  let f₂ : C(signatureRange γ, ℝ) :=
    ⟨fun x ↦ ((e.symm x : Circle) : ℂ).im,
      Complex.continuous_im.comp (continuous_subtype_val.comp e.symm.continuous)⟩
  obtain ⟨ℓ₁, hℓ₁, happrox₁⟩ :=
    exists_mem_wordDualSubmodule_norm_sub_lt hγ f₁ (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨ℓ₂, hℓ₂, happrox₂⟩ :=
    exists_mem_wordDualSubmodule_norm_sub_lt hγ f₂ (by norm_num : (0 : ℝ) < 1 / 4)
  let L := linearSignatureCurve ℓ₁ ℓ₂ γ
  have hL_cont : Continuous L := continuous_linearSignatureCurve hγ hℓ₁ hℓ₂
  have hL_closed : L 0 = L 1 := by
    simp only [L, linearSignatureCurve, signatureCurve_zero, signatureCurve_one_of_eq_one hsig]
  have hdist_lt : ∀ t : I,
      ‖toComplex (L t) - toComplex (unitCirclePath t)‖ < ‖toComplex (unitCirclePath t)‖ := by
    intro t
    have hunit_norm : ‖toComplex (unitCirclePath t)‖ = 1 := by
      change ‖toComplex (ofComplex (circleUnitParam t))‖ = 1
      rw [toComplex_ofComplex]
      exact Circle.norm_coe _
    rw [hunit_norm]
    let xt : signatureRange γ := ⟨Γ t, ⟨t, rfl⟩⟩
    have h1 : |ℓ₁ (Γ t) - f₁ xt| < 1 / 4 := happrox₁ xt
    have h2 : |ℓ₂ (Γ t) - f₂ xt| < 1 / 4 := happrox₂ xt
    have hre : (toComplex (L t) - toComplex (unitCirclePath t)).re = ℓ₁ (Γ t) - f₁ xt := by
      change ℓ₁ (Γ t) - ((circleUnitParam t : Circle) : ℂ).re =
        ℓ₁ (Γ t) - ((e.symm xt : Circle) : ℂ).re
      rw [he_symm t]
    have him : (toComplex (L t) - toComplex (unitCirclePath t)).im = ℓ₂ (Γ t) - f₂ xt := by
      change ℓ₂ (Γ t) - ((circleUnitParam t : Circle) : ℂ).im =
        ℓ₂ (Γ t) - ((e.symm xt : Circle) : ℂ).im
      rw [he_symm t]
    calc
      ‖toComplex (L t) - toComplex (unitCirclePath t)‖
        ≤ |(toComplex (L t) - toComplex (unitCirclePath t)).re| +
            |(toComplex (L t) - toComplex (unitCirclePath t)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |ℓ₁ (Γ t) - f₁ xt| + |ℓ₂ (Γ t) - f₂ xt| := by rw [hre, him]
      _ < 1 / 4 + 1 / 4 := add_lt_add h1 h2
      _ < 1 := by norm_num
  have hz₀ : (0 : ℂ) ∉ Set.range (toComplex ∘ L) := by
    rintro ⟨t, ht⟩
    have h := hdist_lt t
    simp only [Function.comp_apply] at ht
    rw [ht, zero_sub, norm_neg] at h
    exact lt_irrefl _ h
  have hwind1 : windingNumberBV L hL_cont hL_closed 0 hz₀ = 1 := by
    rw [windingNumberBV_eq_of_norm_sub_lt hL_cont hL_closed continuous_unitCirclePath
      unitCirclePath_closed 0 hz₀ zero_notMem_range_unitCirclePath (by simpa using hdist_lt),
      windingNumberBV_unitCircle]
  have hwind0 : windingNumberBV L hL_cont hL_closed 0 hz₀ = 0 :=
    windingNumberBV_linearSignatureCurve_eq_zero hγ hsig hℓ₁ hℓ₂ hz₀
  omega

/-! ### Finite grid pigeonhole avoidance for planar BV curves -/

private lemma exists_norm_lt_notMem_range_of_isContBV {f : I → EuclideanSpace ℝ (Fin 2)}
    (hf : IsContBV f) {r : ℝ} (hr : 0 < r) :
    ∃ z₀ : ℂ, ‖z₀‖ < r ∧ z₀ ∉ Set.range (toComplex ∘ f) := by
  let V : ℝ := (eVariationOn (toComplex ∘ f) Set.univ).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  have hfin : eVariationOn (toComplex ∘ f) Set.univ ≠ ⊤ := by
    refine ne_top_of_le_ne_top hf.boundedVariationOn ?_
    refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
    have heq : ∑ k ∈ Finset.range n, edist ((toComplex ∘ f) (u (k + 1))) ((toComplex ∘ f) (u k)) =
        ∑ k ∈ Finset.range n, edist (f (u (k + 1))) (f (u k)) :=
      Finset.sum_congr rfl fun k _ ↦ isometry_toComplex.edist_eq _ _
    rw [heq]
    exact eVariationOn.sum_le (f := f) hu fun _ ↦ Set.mem_univ _
  let N : ℕ := Nat.ceil (4 * V / r) + 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let grid : ℤ × ℤ → ℂ := fun p ↦
    ⟨(p.1 : ℝ) * r / (4 * (N : ℝ)), (p.2 : ℝ) * r / (4 * (N : ℝ))⟩
  let S : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hgrid_norm : ∀ p ∈ S, ‖grid p‖ < r := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_Icc.mp hp1 with ⟨h1a, h1b⟩
    rcases Finset.mem_Icc.mp hp2 with ⟨h2a, h2b⟩
    have ha1 : |(p.1 : ℝ)| ≤ (N : ℝ) := abs_le.mpr ⟨by exact_mod_cast h1a, by exact_mod_cast h1b⟩
    have ha2 : |(p.2 : ℝ)| ≤ (N : ℝ) := abs_le.mpr ⟨by exact_mod_cast h2a, by exact_mod_cast h2b⟩
    have hre : |(grid p).re| ≤ r / 4 := by
      dsimp [grid]
      rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos (by positivity : 0 < 4 * (N : ℝ))]
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    have him : |(grid p).im| ≤ r / 4 := by
      dsimp [grid]
      rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos (by positivity : 0 < 4 * (N : ℝ))]
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    calc
      ‖grid p‖ ≤ |(grid p).re| + |(grid p).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ r / 4 + r / 4 := add_le_add hre him
      _ < r := by linarith
  have hgrid_sep : ∀ p q : ℤ × ℤ, p ≠ q → r / (4 * (N : ℝ)) ≤ dist (grid p) (grid q) := by
    intro p q hpq
    rw [Complex.dist_eq]
    have hcoord : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra hall
      push Not at hall
      exact hpq (Prod.ext hall.1 hall.2)
    rcases hcoord with h1 | h2
    · have habs1 : (1 : ℝ) ≤ |(p.1 : ℝ) - (q.1 : ℝ)| := by
        have hne : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr h1
        have h1z : (1 : ℤ) ≤ |p.1 - q.1| := Int.one_le_abs hne
        exact_mod_cast h1z
      calc
        r / (4 * (N : ℝ)) ≤ |(p.1 : ℝ) - (q.1 : ℝ)| * (r / (4 * (N : ℝ))) :=
          le_mul_of_one_le_left (by positivity) habs1
        _ = |(grid p - grid q).re| := by
          dsimp [grid]
          rw [← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_pos hr,
            abs_of_pos (by positivity : 0 < 4 * (N : ℝ))]
          ring
        _ ≤ ‖grid p - grid q‖ := Complex.abs_re_le_norm _
    · have habs2 : (1 : ℝ) ≤ |(p.2 : ℝ) - (q.2 : ℝ)| := by
        have hne : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr h2
        have h1z : (1 : ℤ) ≤ |p.2 - q.2| := Int.one_le_abs hne
        exact_mod_cast h1z
      calc
        r / (4 * (N : ℝ)) ≤ |(p.2 : ℝ) - (q.2 : ℝ)| * (r / (4 * (N : ℝ))) :=
          le_mul_of_one_le_left (by positivity) habs2
        _ = |(grid p - grid q).im| := by
          dsimp [grid]
          rw [← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_pos hr,
            abs_of_pos (by positivity : 0 < 4 * (N : ℝ))]
          ring
        _ ≤ ‖grid p - grid q‖ := Complex.abs_im_le_norm _
  by_contra hall
  push Not at hall
  have hcov : ∀ p ∈ S, ∃ t : I, toComplex (f t) = grid p := fun p hp ↦
    hall (grid p) (hgrid_norm p hp)
  choose τ hτ using hcov
  have hgrid_inj : Function.Injective grid := by
    intro p q heq
    by_contra hpq
    have hsep := hgrid_sep p q hpq
    rw [heq, dist_self] at hsep
    linarith [show (0 : ℝ) < r / (4 * (N : ℝ)) by positivity]
  let Tset : Finset I := S.attach.image fun p ↦ τ p.1 p.2
  have hT_card : Tset.card = S.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro p q heq
      apply Subtype.ext
      apply hgrid_inj
      exact (hτ p.1 p.2).symm.trans ((congrArg (toComplex ∘ f) heq).trans (hτ q.1 q.2))
  have hS_card : S.card = (2 * N + 1) ^ 2 := by
    rw [Finset.card_product, Int.card_Icc]
    have hcard1 : (N : ℤ) + 1 - -(N : ℤ) = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcard1, Int.toNat_natCast, sq]
  let M : ℕ := Tset.card
  have hM_eq_nat : M = (2 * N + 1) ^ 2 := hT_card.trans hS_card
  have hM_ge : 2 ≤ M := by
    have hN1 : 1 ≤ N := by dsimp [N]; omega
    have h2N : 2 ≤ (2 * N + 1) ^ 2 :=
      Nat.le_trans (by decide : 2 ≤ 3 ^ 2) (Nat.pow_le_pow_left (by omega) 2)
    exact hM_eq_nat ▸ h2N
  let u : Fin M ↪o I := Tset.orderEmbOfFin rfl
  have hstep_dist : ∀ k : ℕ, (hk : k < M - 1) →
      r / (4 * (N : ℝ)) ≤
        dist ((toComplex ∘ f) (u ⟨k + 1, by omega⟩)) ((toComplex ∘ f) (u ⟨k, by omega⟩)) := by
    intro k hk
    have hu1 : u ⟨k + 1, by omega⟩ ∈ Tset := Finset.orderEmbOfFin_mem Tset rfl _
    have hu0 : u ⟨k, by omega⟩ ∈ Tset := Finset.orderEmbOfFin_mem Tset rfl _
    rcases Finset.mem_image.mp hu1 with ⟨p₁, _, hp₁⟩
    rcases Finset.mem_image.mp hu0 with ⟨p₀, _, hp₀⟩
    have hp_ne : p₁ ≠ p₀ := by
      intro hpeq
      have hueq : (u ⟨k + 1, by omega⟩ : I) = u ⟨k, by omega⟩ := hp₁.symm.trans (hpeq ▸ hp₀)
      have hidx := u.injective hueq
      simp at hidx
    have hp_val_ne : p₁.1 ≠ p₀.1 := fun h ↦ hp_ne (Subtype.ext h)
    dsimp [Function.comp_apply]
    rw [← hp₁, ← hp₀, hτ p₁.1 p₁.2, hτ p₀.1 p₀.2]
    exact hgrid_sep p₁.1 p₀.1 hp_val_ne
  let w : ℕ → I := fun k ↦ u ⟨min k (M - 1), by omega⟩
  have hw_mono : Monotone w := fun i j hij ↦
    u.monotone (le_min (le_trans (Nat.min_le_left i _) hij) (Nat.min_le_right i _))
  have hvar_bound : ((M - 1 : ℕ) : ℝ) * (r / (4 * (N : ℝ))) ≤ V := by
    have hsum_le : ((M - 1 : ℕ) : ℝ) * (r / (4 * (N : ℝ))) ≤
        ∑ k ∈ Finset.range (M - 1), dist ((toComplex ∘ f) (w (k + 1))) ((toComplex ∘ f) (w k)) := by
      calc
        ((M - 1 : ℕ) : ℝ) * (r / (4 * (N : ℝ)))
          = ∑ _k ∈ Finset.range (M - 1), r / (4 * (N : ℝ)) := by simp
        _ ≤ ∑ k ∈ Finset.range (M - 1),
              dist ((toComplex ∘ f) (w (k + 1))) ((toComplex ∘ f) (w k)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk' : k < M - 1 := Finset.mem_range.mp hk
            have hm1 : min (k + 1) (M - 1) = k + 1 := Nat.min_eq_left (by omega)
            have hm0 : min k (M - 1) = k := Nat.min_eq_left hk'.le
            dsimp [w]
            simp only [hm1, hm0]
            exact hstep_dist k hk'
    have h1 :
        ENNReal.ofReal (∑ k ∈ Finset.range (M - 1),
            dist ((toComplex ∘ f) (w (k + 1))) ((toComplex ∘ f) (w k))) ≤
          eVariationOn (toComplex ∘ f) Set.univ := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
      simp_rw [← edist_dist]
      exact eVariationOn.sum_le (f := toComplex ∘ f) hw_mono fun _ ↦ Set.mem_univ _
    exact hsum_le.trans ((ENNReal.ofReal_le_iff_le_toReal hfin).mp h1)
  have hM_eq : ((M - 1 : ℕ) : ℝ) = ((2 * (N : ℝ) + 1) ^ 2 - 1) := by
    have hsub : M - 1 + 1 = M := Nat.sub_add_cancel (by omega)
    have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hsub
    have hMcast : (M : ℝ) = (2 * (N : ℝ) + 1) ^ 2 := by exact_mod_cast hM_eq_nat
    linarith
  have hN_ge : 4 * V / r ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 2)
  have h4V : 4 * V ≤ (N : ℝ) * r := (div_le_iff₀ hr).mp hN_ge
  rw [hM_eq, mul_div_assoc', div_le_iff₀ (by positivity : 0 < 4 * (N : ℝ))] at hvar_bound
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
    dsimp [N]
    push_cast
    linarith [show (0 : ℝ) ≤ (Nat.ceil (4 * V / r) : ℝ) by positivity]
  nlinarith

/-! ### Theorem 4.2: Quotient tree and continuous factorization -/

private def affineSubinterval (s t : I) (hst : s ≤ t) (u : I) : I :=
  ⟨(s : ℝ) + (u : ℝ) * ((t : ℝ) - (s : ℝ)),
    add_nonneg s.2.1 (mul_nonneg u.2.1 (sub_nonneg.mpr hst)),
    by
      have hst' : (s : ℝ) ≤ (t : ℝ) := hst
      have hu1 : (u : ℝ) ≤ 1 := u.2.2
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      nlinarith [u.2.1]⟩

private lemma continuous_affineSubinterval (s t : I) (hst : s ≤ t) :
    Continuous (affineSubinterval s t hst) :=
  Continuous.subtype_mk
    (continuous_const.add (continuous_subtype_val.mul continuous_const)) _

private lemma monotone_affineSubinterval (s t : I) (hst : s ≤ t) :
    Monotone (affineSubinterval s t hst) := fun u v huv ↦ by
  apply Subtype.mk_le_mk.mpr
  change (s : ℝ) + (u : ℝ) * ((t : ℝ) - (s : ℝ)) ≤ (s : ℝ) + (v : ℝ) * ((t : ℝ) - (s : ℝ))
  gcongr
  exact sub_nonneg.mpr hst

private lemma affineSubinterval_zero (s t : I) (hst : s ≤ t) :
    affineSubinterval s t hst 0 = s := by
  rw [Subtype.ext_iff]
  simp [affineSubinterval]

private lemma affineSubinterval_one (s t : I) (hst : s ≤ t) :
    affineSubinterval s t hst 1 = t := by
  rw [Subtype.ext_iff]
  simp [affineSubinterval]

private lemma signatureCurve_comp_affineSubinterval {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    {s t : I} (hst : s ≤ t) (u : I) :
    signatureCurve γ (affineSubinterval s t hst u) =
      signatureCurve γ s * signatureCurve (γ ∘ affineSubinterval s t hst) u := by
  let φ := affineSubinterval s t hst
  let ψu : I → I := fun v ↦ ⟨(v : ℝ) * (u : ℝ), mul_nonneg v.2.1 u.2.1,
    (mul_le_mul_of_nonneg_right v.2.2 u.2.1).trans (by linarith [u.2.2])⟩
  have hψu_cont : Continuous ψu :=
    Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
  have hψu_mono : Monotone ψu := fun a b hab ↦
    Subtype.mk_le_mk.mpr (mul_le_mul_of_nonneg_right hab u.2.1)
  have hψu0 : ψu 0 = 0 := by rw [Subtype.ext_iff]; simp [ψu]
  have hψu1 : ψu 1 = u := by rw [Subtype.ext_iff]; simp [ψu]
  have hφu_cont : Continuous (φ ∘ ψu) := (continuous_affineSubinterval s t hst).comp hψu_cont
  have hφu_mono : Monotone (φ ∘ ψu) := (monotone_affineSubinterval s t hst).comp hψu_mono
  have hφu0 : (φ ∘ ψu) 0 = s := by simp [φ, hψu0, affineSubinterval_zero]
  have hφu1 : (φ ∘ ψu) 1 = φ u := by simp [φ, hψu1]
  have hsu : s ≤ φ u := by
    rw [← affineSubinterval_zero s t hst]
    exact monotone_affineSubinterval s t hst u.2.1
  have hsig_u : signatureCurve (γ ∘ φ) u = pathSignature γ s (φ u) := by
    have h1 := pathSignature_comp_reparam
      (hγ.comp_reparam (continuous_affineSubinterval s t hst) (monotone_affineSubinterval s t hst))
      u.2.1 hψu_cont hψu_mono hψu0 hψu1
    have h2 := pathSignature_comp_reparam hγ hsu hφu_cont hφu_mono hφu0 hφu1
    exact h1.symm.trans h2
  rw [hsig_u]
  exact pathSignature_mul hγ 0 s (φ u)

private lemma windingNumberBV_linearSignatureCurve_subinterval_eq_zero {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ)
    {s t : I} (hst : s ≤ t) (heq : signatureCurve γ s = signatureCurve γ t)
    {ℓ₁ ℓ₂ : Module.Dual ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d)))}
    (hℓ₁ : ℓ₁ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d))
    (hℓ₂ : ℓ₂ ∈ ExtendedTensorAlgebra.wordDualSubmodule (EuclideanSpace.stdBasis d))
    {z₀ : ℂ} (hz₀ : z₀ ∉ Set.range (toComplex ∘ linearSignatureCurve ℓ₁ ℓ₂ γ)) :
    let L := linearSignatureCurve ℓ₁ ℓ₂ γ
    let φ := affineSubinterval s t hst
    let Lφ : I → EuclideanSpace ℝ (Fin 2) := fun u ↦ L (φ u) - ofComplex z₀
    have hLφ_cont : Continuous Lφ :=
      ((continuous_linearSignatureCurve hγ hℓ₁ hℓ₂).comp
        (continuous_affineSubinterval s t hst)).sub continuous_const
    have hLφ_closed : Lφ 0 = Lφ 1 := by
      simp only [Lφ, L, linearSignatureCurve, φ, affineSubinterval_zero,
        affineSubinterval_one, heq]
    have hz₀_φ : (0 : ℂ) ∉ Set.range (toComplex ∘ Lφ) := by
      rintro ⟨u, hu⟩
      simp only [Function.comp_apply, Lφ, toComplex_sub, toComplex_ofComplex, sub_eq_zero] at hu
      exact hz₀ ⟨φ u, hu⟩
    windingNumberBV Lφ hLφ_cont hLφ_closed 0 hz₀_φ = 0 := by
  intro L φ Lφ hLφ_cont hLφ_closed hz₀_φ
  let b := EuclideanSpace.stdBasis d
  let γ' := γ ∘ φ
  have hγ' : IsContBV γ' :=
    hγ.comp_reparam (continuous_affineSubinterval s t hst) (monotone_affineSubinterval s t hst)
  have hsig' : pathSignature γ' 0 1 = 1 := by
    rw [pathSignature_comp_reparam hγ hst (continuous_affineSubinterval s t hst)
      (monotone_affineSubinterval s t hst) (affineSubinterval_zero s t hst)
      (affineSubinterval_one s t hst)]
    have hmul : signatureCurve γ t = signatureCurve γ s * pathSignature γ s t :=
      pathSignature_mul hγ 0 s t
    rw [← heq] at hmul
    exact (isUnit_pathSignature γ 0 s).mul_left_cancel (hmul.symm.trans (mul_one _).symm)
  let ℓ₁' : Module.Dual ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) :=
    ℓ₁.comp (LinearMap.mulLeft ℝ (signatureCurve γ s)) -
      z₀.re • ExtendedTensorAlgebra.wordCoordLinearMap b []
  let ℓ₂' : Module.Dual ℝ (ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin d))) :=
    ℓ₂.comp (LinearMap.mulLeft ℝ (signatureCurve γ s)) -
      z₀.im • ExtendedTensorAlgebra.wordCoordLinearMap b []
  have hℓ₁' : ℓ₁' ∈ ExtendedTensorAlgebra.wordDualSubmodule b :=
    Submodule.sub_mem _
      (ExtendedTensorAlgebra.comp_mulLeft_mem_wordDualSubmodule b hℓ₁ _)
      (Submodule.smul_mem _ _ (ExtendedTensorAlgebra.wordCoordLinearMap_mem_wordDualSubmodule b []))
  have hℓ₂' : ℓ₂' ∈ ExtendedTensorAlgebra.wordDualSubmodule b :=
    Submodule.sub_mem _
      (ExtendedTensorAlgebra.comp_mulLeft_mem_wordDualSubmodule b hℓ₂ _)
      (Submodule.smul_mem _ _ (ExtendedTensorAlgebra.wordCoordLinearMap_mem_wordDualSubmodule b []))
  have hL'_eq : linearSignatureCurve ℓ₁' ℓ₂' γ' = Lφ := by
    funext u
    ext i
    fin_cases i
    · change ℓ₁ (signatureCurve γ s * signatureCurve γ' u) -
          z₀.re * ExtendedTensorAlgebra.wordCoordLinearMap b [] (signatureCurve γ' u) =
        ℓ₁ (signatureCurve γ (φ u)) - z₀.re
      rw [← signatureCurve_comp_affineSubinterval hγ hst u,
        wordCoordLinearMap_signatureCurve, sigWordLe_nil, mul_one]
    · change ℓ₂ (signatureCurve γ s * signatureCurve γ' u) -
          z₀.im * ExtendedTensorAlgebra.wordCoordLinearMap b [] (signatureCurve γ' u) =
        ℓ₂ (signatureCurve γ (φ u)) - z₀.im
      rw [← signatureCurve_comp_affineSubinterval hγ hst u,
        wordCoordLinearMap_signatureCurve, sigWordLe_nil, mul_one]
  have hcongr : windingNumberBV Lφ hLφ_cont hLφ_closed 0 hz₀_φ =
      windingNumberBV (linearSignatureCurve ℓ₁' ℓ₂' γ')
        (continuous_linearSignatureCurve hγ' hℓ₁' hℓ₂')
        (by simp only [linearSignatureCurve, signatureCurve_zero,
          signatureCurve_one_of_eq_one hsig'])
        0 (hL'_eq ▸ hz₀_φ) := by
    refine Circle.degree_congr _ _ fun u ↦ ?_
    apply Circle.ext
    simp [hL'_eq]
  rw [hcongr]
  exact windingNumberBV_linearSignatureCurve_eq_zero hγ' hsig' hℓ₁' hℓ₂' (hL'_eq ▸ hz₀_φ)

private lemma not_isJordanCurve_signatureRange {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ) (hsig : pathSignature γ 0 1 = 1)
    (C : Set (signatureRange γ)) : ¬ TauCeti.IsJordanCurve C := by
  intro hC
  obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hC
  let gC : C(C, Fin 2 → ℝ) :=
    ⟨fun y ↦ ![((e y : Circle) : ℂ).re, ((e y : Circle) : ℂ).im],
      continuous_pi fun i ↦ by
        fin_cases i
        · exact Complex.continuous_re.comp (continuous_subtype_val.comp e.continuous)
        · exact Complex.continuous_im.comp (continuous_subtype_val.comp e.continuous)⟩
  obtain ⟨H, hH⟩ := ContinuousMap.exists_restrict_eq hC.isClosed gC
  let H₀ : C(signatureRange γ, ℝ) := ⟨fun x ↦ H x 0, (continuous_apply 0).comp H.continuous⟩
  let H₁ : C(signatureRange γ, ℝ) := ⟨fun x ↦ H x 1, (continuous_apply 1).comp H.continuous⟩
  obtain ⟨ℓ₁, hℓ₁, happrox₁⟩ :=
    exists_mem_wordDualSubmodule_norm_sub_lt hγ H₀ (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨ℓ₂, hℓ₂, happrox₂⟩ :=
    exists_mem_wordDualSubmodule_norm_sub_lt hγ H₁ (by norm_num : (0 : ℝ) < 1 / 8)
  let L := linearSignatureCurve ℓ₁ ℓ₂ γ
  have hL_bv : IsContBV L := isContBV_linearSignatureCurve hγ hℓ₁ hℓ₂
  have hL_cont : Continuous L := hL_bv.continuous
  have hL_closed : L 0 = L 1 := by
    simp only [L, linearSignatureCurve, signatureCurve_zero, signatureCurve_one_of_eq_one hsig]
  obtain ⟨z₀, hz₀_norm, hz₀_range⟩ :=
    exists_norm_lt_notMem_range_of_isContBV hL_bv (by norm_num : (0 : ℝ) < 1 / 4)
  let L_shift : I → EuclideanSpace ℝ (Fin 2) := fun t ↦ L t - ofComplex z₀
  have hLs_cont : Continuous L_shift := hL_cont.sub continuous_const
  have hLs_closed : L_shift 0 = L_shift 1 := by simp [L_shift, hL_closed]
  have hz₀_shift : (0 : ℂ) ∉ Set.range (toComplex ∘ L_shift) := by
    rintro ⟨t, ht⟩
    simp only [Function.comp_apply, L_shift, toComplex_sub, toComplex_ofComplex, sub_eq_zero] at ht
    exact hz₀_range ⟨t, ht⟩
  obtain ⟨θ, hθ⟩ := Circle.exists_lift (unitLoop L_shift hLs_cont hLs_closed 0 hz₀_shift)
  have hθ_fibers : ∀ s t : I, signatureCurve γ s = signatureCurve γ t → θ s = θ t := by
    suffices hle : ∀ s t : I, s ≤ t → signatureCurve γ s = signatureCurve γ t → θ s = θ t by
      intro s t heq
      rcases le_total s t with hst | hts
      · exact hle s t hst heq
      · exact (hle t s hts heq.symm).symm
    intro s t hst heq
    let φ := affineSubinterval s t hst
    let Lφ : I → EuclideanSpace ℝ (Fin 2) := fun u ↦ L (φ u) - ofComplex z₀
    have hLφ_cont : Continuous Lφ :=
      (hL_cont.comp (continuous_affineSubinterval s t hst)).sub continuous_const
    have hLφ_closed : Lφ 0 = Lφ 1 := by
      simp only [Lφ, L, linearSignatureCurve, φ, affineSubinterval_zero,
        affineSubinterval_one, heq]
    have hz₀_φ : (0 : ℂ) ∉ Set.range (toComplex ∘ Lφ) := by
      rintro ⟨u, hu⟩
      simp only [Function.comp_apply, Lφ, toComplex_sub, toComplex_ofComplex, sub_eq_zero] at hu
      exact hz₀_range ⟨φ u, hu⟩
    have hdeg0 :=
      windingNumberBV_linearSignatureCurve_subinterval_eq_zero hγ hst heq hℓ₁ hℓ₂ hz₀_range
    have hsub := Circle.sub_eq_degree_mul (unitLoop Lφ hLφ_cont hLφ_closed 0 hz₀_φ)
      (θ.continuous.comp (continuous_affineSubinterval s t hst)) fun u ↦ by
        have hu := hθ (φ u)
        simpa [unitLoop_apply, Lφ, L_shift] using hu
    dsimp only [Function.comp_apply] at hsub
    rw [← windingNumberBV_def, hdeg0, Int.cast_zero, zero_mul,
      affineSubinterval_one, affineSubinterval_zero] at hsub
    linarith
  obtain ⟨Θ, hΘ_cont, hΘ_eq⟩ :=
    exists_continuousOn_range_factor_of_eq_on_fibers (continuous_signatureCurve hγ)
      θ.continuous hθ_fibers
  let Θ' : signatureRange γ → ℝ := Θ
  have hΘ'_cont : Continuous Θ' := hΘ_cont
  have huα_cont : Continuous (fun t : I ↦ Θ' (TauCeti.jordanParam e (circleUnitParam t))) :=
    hΘ'_cont.comp ((TauCeti.continuous_jordanParam e).comp continuous_circleUnitParam)
  let α : I → Circle := fun t ↦ Circle.exp (Θ' (TauCeti.jordanParam e (circleUnitParam t)))
  have hα_cont : Continuous α := Circle.exp.continuous.comp huα_cont
  have h01 : circleUnitParam 0 = circleUnitParam 1 :=
    (circleUnitParam_eq_iff 0 1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hα_closed : α 0 = α 1 := by simp [α, h01]
  let αPath : Path (α 0) (α 0) := ⟨⟨α, hα_cont⟩, rfl, hα_closed.symm⟩
  have hdeg_zero : Circle.degree αPath = 0 := by
    have huα1 : Θ' (TauCeti.jordanParam e (circleUnitParam 1)) =
        Θ' (TauCeti.jordanParam e (circleUnitParam 0)) := by simp [h01]
    refine Circle.degree_eq_of_sub_eq αPath huα_cont (fun _ ↦ rfl) ?_
    rw [huα1, sub_self, Int.cast_zero, zero_mul]
  let w : I → ℂ := fun t ↦
    ⟨ℓ₁ (e.symm (circleUnitParam t)).1.1, ℓ₂ (e.symm (circleUnitParam t)).1.1⟩ - z₀
  have hα_norm : ∀ t : I, (αPath t : ℂ) = w t / ‖w t‖ := by
    intro t
    let yt : C := e.symm (circleUnitParam t)
    obtain ⟨s, hs⟩ := yt.1.2
    have hyt_eq : yt.1 = rangeFactorization (signatureCurve γ) s := Subtype.ext hs.symm
    have hΘ_yt : Θ' yt.1 = θ s := by rw [hyt_eq]; exact hΘ_eq s
    have hL_yt : w t = toComplex (L_shift s) := by
      dsimp [w, L_shift, L, linearSignatureCurve]
      rw [← hs]; simp
    have hj : TauCeti.jordanParam e (circleUnitParam t) = yt.1 :=
      TauCeti.jordanParam_apply e (circleUnitParam t)
    change (Circle.exp (Θ' (TauCeti.jordanParam e (circleUnitParam t))) : ℂ) = w t / ‖w t‖
    rw [hj, hΘ_yt, hθ s, unitLoop_apply, coe_unitCircleElem, hL_yt, sub_zero]
  have hw_dist : ∀ t : I,
      ‖w t - (Circle.expLoop t : ℂ)‖ < ‖(Circle.expLoop t : ℂ)‖ := by
    intro t
    have hexp_norm : ‖(Circle.expLoop t : ℂ)‖ = 1 := Circle.norm_coe _
    rw [hexp_norm]
    let yt : C := e.symm (circleUnitParam t)
    have heyt : e yt = circleUnitParam t := e.apply_symm_apply _
    have hH0 : H yt.1 0 = ((circleUnitParam t : Circle) : ℂ).re := by
      have h := congrFun (congrArg DFunLike.coe hH) yt
      have h0 := congrFun h 0
      simpa [gC, heyt] using h0
    have hH1 : H yt.1 1 = ((circleUnitParam t : Circle) : ℂ).im := by
      have h := congrFun (congrArg DFunLike.coe hH) yt
      have h1 := congrFun h 1
      simpa [gC, heyt] using h1
    have h1 : |ℓ₁ yt.1.1 - ((circleUnitParam t : Circle) : ℂ).re| < 1 / 8 := by
      rw [← hH0]; exact happrox₁ yt.1
    have h2 : |ℓ₂ yt.1.1 - ((circleUnitParam t : Circle) : ℂ).im| < 1 / 8 := by
      rw [← hH1]; exact happrox₂ yt.1
    have hdiff : w t - (Circle.expLoop t : ℂ) =
        (⟨ℓ₁ yt.1.1, ℓ₂ yt.1.1⟩ - (circleUnitParam t : ℂ)) - z₀ := by
      apply Complex.ext <;> simp [w, yt, Circle.expLoop_apply, circleUnitParam] <;> ring
    have hpart1 : ‖(⟨ℓ₁ yt.1.1, ℓ₂ yt.1.1⟩ : ℂ) - (circleUnitParam t : ℂ)‖ < 1 / 4 := by
      calc
        ‖(⟨ℓ₁ yt.1.1, ℓ₂ yt.1.1⟩ : ℂ) - (circleUnitParam t : ℂ)‖
          ≤ |((⟨ℓ₁ yt.1.1, ℓ₂ yt.1.1⟩ : ℂ) - (circleUnitParam t : ℂ)).re| +
              |((⟨ℓ₁ yt.1.1, ℓ₂ yt.1.1⟩ : ℂ) - (circleUnitParam t : ℂ)).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ = |ℓ₁ yt.1.1 - ((circleUnitParam t : Circle) : ℂ).re| +
              |ℓ₂ yt.1.1 - ((circleUnitParam t : Circle) : ℂ).im| := rfl
        _ < 1 / 8 + 1 / 8 := add_lt_add h1 h2
        _ = 1 / 4 := by norm_num
    rw [hdiff]
    calc
      ‖((⟨ℓ₁ yt.1.1, ℓ₂ yt.1.1⟩ : ℂ) - (circleUnitParam t : ℂ)) - z₀‖
        ≤ ‖(⟨ℓ₁ yt.1.1, ℓ₂ yt.1.1⟩ : ℂ) - (circleUnitParam t : ℂ)‖ + ‖z₀‖ := norm_sub_le _ _
      _ < 1 / 4 + 1 / 4 := add_lt_add hpart1 hz₀_norm
      _ < 1 := by norm_num
  have hdeg_one : Circle.degree αPath = 1 := by
    rw [Circle.degree_eq_of_norm_sub_lt αPath Circle.expLoop hα_norm
      (fun t ↦ by rw [Circle.norm_coe, Complex.ofReal_one, div_one]) hw_dist,
      Circle.degree_expLoop]
  omega

/-- **Theorem 4.2 (`\label{thm:quotient-tree}`, Quotient tree):** if `γ : [0, 1] → ℝ^d` is
continuous of bounded variation with `Sig_{0, 1}(γ) = 1`, then its signature range
`T_γ = Γ([0, 1]) ⊂ T((ℝ^d))` is a compact metric tree. -/
theorem isCompactTree_signatureRange {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ) (hsig : pathSignature γ 0 1 = 1) :
    IsCompactTree (signatureRange γ) := by
  have hcomp : CompactSpace (signatureRange γ) :=
    isCompact_iff_compactSpace.mp (isCompact_signatureRange hγ)
  have hpath : PathConnectedSpace (signatureRange γ) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_range (continuous_signatureCurve hγ))
  exact isCompactTree_of_no_isJordanCurve (not_isJordanCurve_signatureRange hγ hsig)

/-- **Theorem 4.2 (`\label{thm:quotient-tree}`, Continuous factorization):** for every continuous
bounded-variation path `γ : [0, 1] → ℝ^d`, there exists a continuous map
`ψ : signatureRange γ → ℝ^d` (namely the shifted level-`1` projection `a ↦ a^{(1)} + γ(0)`)
such that `γ(t) = ψ(Γ_t)` for all `t ∈ [0, 1]`. -/
theorem exists_continuous_factor_signatureCurve {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ) :
    ∃ ψ : signatureRange γ → EuclideanSpace ℝ (Fin d),
      Continuous ψ ∧ ∀ t : I, γ t = ψ ⟨signatureCurve γ t, ⟨t, rfl⟩⟩ := by
  let ψ : signatureRange γ → EuclideanSpace ℝ (Fin d) := fun a ↦ a.1.levelOneLinearMap + γ 0
  have hψ_cont : Continuous ψ :=
    ((ExtendedTensorAlgebra.continuous_levelOneLinearMap d).comp continuous_subtype_val).add
      continuous_const
  refine ⟨ψ, hψ_cont, fun t ↦ ?_⟩
  ext i
  have hcoord : (signatureCurve γ t).levelOneLinearMap i =
      ExtendedTensorAlgebra.wordCoordLinearMap (EuclideanSpace.stdBasis d) [i]
        (signatureCurve γ t) := by
    rw [ExtendedTensorAlgebra.wordCoordLinearMap_singleton]
    rfl
  change γ t i = ((signatureCurve γ t).levelOneLinearMap + γ 0) i
  rw [PiLp.add_apply, hcoord, wordCoordLinearMap_signatureCurve, sigWordLe_singleton hγ i t.2.1,
    coordPath_apply_Icc γ i t.2, coordPath_apply_Icc γ i (Set.left_mem_Icc.mpr zero_le_one)]
  simp

/-- **Converse of Hambly–Lyons uniqueness:** every continuous bounded-variation
path `γ : [0, 1] → ℝ^d` with `Sig_{0, 1}(γ) = 1` is tree-like. -/
theorem isTreeLikePath_of_pathSignature_eq_one {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ) (hsig : pathSignature γ 0 1 = 1) :
    IsTreeLikePath γ := by
  have hTree : IsCompactTree (signatureRange γ) := isCompactTree_signatureRange hγ hsig
  obtain ⟨ψ, hψ_cont, hψ_eq⟩ := exists_continuous_factor_signatureCurve hγ
  refine @IsTreeLikePath.of_compactTree (signatureRange γ) _ hTree _ _ _ _ _
    (continuous_signatureCurve hγ).rangeFactorization
    (Subtype.ext ((signatureCurve_zero γ).trans (signatureCurve_one_of_eq_one hsig).symm))
    hψ_cont ?_
  funext t
  exact hψ_eq t

end Papers.arxiv_2609_12283

end
