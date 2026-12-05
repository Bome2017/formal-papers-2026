module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wyatt Benno, Alberto Centelles, Antoine
   Douchet, Khalil Gibran, "Jolt Atlas: Verifiable Inference via Lookup Arguments in Zero
   Knowledge", arXiv:2602.17452, https://arxiv.org/abs/2602.17452. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Interactive.GKR.Protocol
public import CslibFrontier.Computability.Interactive.Sumcheck
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel

import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Jolt Atlas Proof DAG Sumcheck Identities and Tensor Verification

This module formalizes the algebraic sumcheck identities, completeness, and soundness theorems for
Stages 1–5 of the Jolt Atlas Proof DAG (Section 2.2, `main.tex:217-303`) and multilinear
Schwartz–Zippel tensor verification (Section 5.4, `main.tex:706-713`) of `arXiv:2602.17452`,
building directly on `Cslib.BitString.multilinearExtension`, `Cslib.Interactive.Sumcheck`, and
`MvPolynomial.schwartz_zippel_totalDegree_fintype`.

## Main definitions

* `Papers.arxiv_2602_17452.eqMLE`, `eqPoly`: multilinear equality extension `eq̃(τ, x)`.
* `Papers.arxiv_2602_17452.outerSumcheckPoly`: Stage 1 Spartan outer sumcheck polynomial
  (`main.tex:227`).
* `Papers.arxiv_2602_17452.liftMatVec`: uniform-across-cycles matrix-vector product for Stage 2
  inner sumcheck (`main.tex:235`).
* `Papers.arxiv_2602_17452.bitsToNat`, `eqPlusOne`, `eqPlusOneMLE`: Stage 3 `PCSumcheck`
  increment indicator (`main.tex:255-257`).
* `Papers.arxiv_2602_17452.ltIndicator`, `ltMLE`, `memVal`: Stage 5 memory-value polynomial
  (`main.tex:293-297`).

## Main results

* `outerSumcheck_complete`, `outerSumcheck_soundness`, `outerSumcheck_interactive_complete`,
  `outerSumcheck_interactive_sound`: Stage 1 outer sumcheck completeness and soundness.
* `innerSumcheck_identity`, `innerSumcheck_batch_soundness`, `productVirtualization_identity`,
  `productVirtualization_soundness`: Stage 2 inner sumcheck and product virtualisation.
* `pcSumcheck_identity`, `readRaf_literal_counterexample`, `readRaf_repaired_identity`,
  `booleanity_iff`, `hammingWeight_complete`, `hammingWeight_soundness`,
  `oneHot_of_boolean_and_sum_eq_one`: Stage 3 instruction and lookup sumchecks (including a
  counterexample and sharp repair for the literal `ReadRafSumcheck` equation at
  `main.tex:261-263`).
* `ra_chunk_product_eq_indicator`, `ra_group_product`: Stage 4 random-address chunk product.
* `memoryValEval_identity`: Stage 5 memory-value multilinear identity (`main.tex:293-295`).
* `tensor_mle_schwartz_zippel_card`, `tensor_mle_schwartz_zippel_prob`: Section 5.4 Schwartz–Zippel
  soundness for multilinear tensor equality checks (`main.tex:710`).
-/

public section

namespace Papers.arxiv_2602_17452

open Cslib.BitString MvPolynomial
open scoped ENNReal

/-! ### Multilinear Equality Extension and Hypercube Utilities -/

/-- Multilinear equality extension `eq̃(τ, x) = ∏ i, (τ i * x i + (1 - τ i) * (1 - x i))`. -/
def eqMLE {R ι : Type*} [CommRing R] [Fintype ι] (τ x : ι → R) : R :=
  ∏ i : ι, (τ i * x i + (1 - τ i) * (1 - x i))

/-- Polynomial form `eqPoly τ ∈ R[X_i]` evaluating to `eqMLE τ x` at every `x`. -/
noncomputable def eqPoly {R ι : Type*} [CommRing R] [Fintype ι] (τ : ι → R) :
    MvPolynomial ι R :=
  ∏ i : ι, (C (τ i) * X i + C (1 - τ i) * (1 - X i))

/-- Evaluating `eqPoly τ` at `x` yields `eqMLE τ x`. -/
theorem eval_eqPoly {R ι : Type*} [CommRing R] [Fintype ι] (τ x : ι → R) :
    eval x (eqPoly τ) = eqMLE τ x := by
  simp [eqPoly, eqMLE]

/-- Every coordinate degree of `eqPoly τ` is at most `1`. -/
theorem degreeOf_eqPoly_le {R ι : Type*} [CommRing R] [Fintype ι] (τ : ι → R) (j : ι) :
    (eqPoly τ).degreeOf j ≤ 1 := by
  classical
  by_cases hR : Nontrivial R
  · refine (degreeOf_prod_le j _ _).trans ?_
    calc ∑ k : ι, (C (τ k) * X k + C (1 - τ k) * (1 - X k) : MvPolynomial ι R).degreeOf j
        ≤ ∑ k : ι, if j = k then 1 else 0 := Finset.sum_le_sum fun k _ ↦ by
          have hX : (X k : MvPolynomial ι R).degreeOf j = if j = k then 1 else 0 := degreeOf_X j k
          refine (degreeOf_add_le j _ _).trans (max_le ?_ ?_)
          · refine (degreeOf_mul_le j _ _).trans ?_
            rw [degreeOf_C, zero_add, hX]
          · refine (degreeOf_mul_le j _ _).trans ?_
            rw [degreeOf_C, zero_add]
            refine (degreeOf_sub_le j _ _).trans (max_le ?_ (le_of_eq hX))
            rw [← C_1, degreeOf_C]
            exact Nat.zero_le _
      _ = 1 := by simp
  · have hsub : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    have h0 : eqPoly τ = 0 := Subsingleton.elim _ _
    rw [h0, degreeOf_zero]
    exact Nat.zero_le 1

/-- On a Boolean point `bitPoint b`, `eqMLE τ (bitPoint b)` equals `eval τ (indicatorPoly b)`. -/
theorem eqMLE_bitPoint {R ι : Type*} [CommRing R] [Fintype ι] (τ : ι → R) (b : ι → Bool) :
    eqMLE τ (bitPoint b) = eval τ (indicatorPoly b) := by
  rw [eqMLE, eval_indicatorPoly_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases hbi : b i <;> simp [bitPoint, bitVal, hbi]

/-- On two Boolean points, `eqMLE` is the Kronecker delta. -/
theorem eqMLE_bitPoint_bitPoint {R ι : Type*} [CommRing R] [Fintype ι] (a b : ι → Bool) :
    eqMLE (bitPoint (R := R) a) (bitPoint b) = if a = b then 1 else 0 := by
  rw [eqMLE_bitPoint, eval_indicatorPoly]
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    simp [h, h']

/-- Reproducing identity: `∑ b, eqMLE τ (bitPoint b) * f b = eval τ (multilinearExtension f)`. -/
theorem sum_eqMLE_mul {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (τ : ι → R) (f : (ι → Bool) → R) :
    ∑ b : ι → Bool, eqMLE τ (bitPoint b) * f b = eval τ (multilinearExtension f) := by
  rw [eval_multilinearExtension_eq_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [eqMLE_bitPoint, mul_comm]

/-- Partition-of-unity identity: `∑ b, eqMLE τ (bitPoint b) = 1`. -/
theorem sum_eqMLE_eq_one {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (τ : ι → R) :
    ∑ b : ι → Bool, eqMLE τ (bitPoint b) = 1 := by
  have h1 : ∀ i : ι, (τ i + (1 - τ i) : R) = 1 := fun i ↦ by ring
  have hprod : ∏ i : ι, (τ i + (1 - τ i) : R) = 1 :=
    Finset.prod_eq_one fun i _ ↦ h1 i
  have hexp : ∑ b : ι → Bool, eqMLE τ (bitPoint b) = ∏ i : ι, (τ i + (1 - τ i) : R) := by
    have hsum : ∀ i : ι, (τ i + (1 - τ i) : R) = ∑ c : Bool, if c then τ i else 1 - τ i :=
      fun i ↦ by simp
    simp_rw [hsum, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [eqMLE_bitPoint, eval_indicatorPoly_apply]
  rw [hexp, hprod]

/-- Factorization of `indicatorPoly` across a disjoint sum `ι ⊕ κ`. -/
theorem eval_indicatorPoly_sum {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    (a : ι ⊕ κ → Bool) (x : ι → R) (y : κ → R) :
    eval (Sum.elim x y) (indicatorPoly a : MvPolynomial (ι ⊕ κ) R) =
      eval x (indicatorPoly (a ∘ Sum.inl)) * eval y (indicatorPoly (a ∘ Sum.inr)) := by
  simp only [eval_indicatorPoly_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply]

/-- A multilinear extension vanishes as a polynomial iff the underlying table vanishes identically.
-/
theorem multilinearExtension_eq_zero_iff {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → R) :
    multilinearExtension f = 0 ↔ f = 0 := by
  constructor
  · intro h
    funext b
    have hb := eval_multilinearExtension f b
    rw [h, map_zero] at hb
    exact hb.symm
  · intro h
    subst h
    simp [multilinearExtension]

/-- Natural number encoded in little-endian binary by a bit-vector `x : Fin k → Bool`. -/
def bitsToNat {k : ℕ} (x : Fin k → Bool) : ℕ :=
  ∑ i : Fin k, if x i then 2 ^ i.val else 0

/-- Sum formula for `bitsToNat`. -/
theorem bitsToNat_eq_sum {k : ℕ} (x : Fin k → Bool) :
    bitsToNat x = ∑ i : Fin k, if x i then 2 ^ i.val else 0 := by
  rfl

/-- Cast of `bitsToNat` into a commutative ring in terms of `bitVal`. -/
theorem natCast_bitsToNat {R : Type*} [CommRing R] {k : ℕ} (x : Fin k → Bool) :
    (bitsToNat x : R) = ∑ i : Fin k, (2 ^ i.val : R) * bitVal R (x i) := by
  rw [bitsToNat_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> simp [bitVal]

/-- `bitsToNat` is strictly bounded by `2 ^ k`. -/
theorem bitsToNat_lt : ∀ {k : ℕ} (x : Fin k → Bool), bitsToNat x < 2 ^ k
  | 0, _ => by simp [bitsToNat]
  | k + 1, x => by
      have ih := bitsToNat_lt (fun i : Fin k ↦ x i.castSucc)
      have hsplit : bitsToNat x = bitsToNat (fun i : Fin k ↦ x i.castSucc) +
          if x (Fin.last k) then 2 ^ k else 0 := by
        simp only [bitsToNat, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      rw [hsplit, pow_succ]
      cases x (Fin.last k) <;> dsimp <;> omega

/-- `bitsToNat` is injective on `Fin k → Bool`. -/
theorem bitsToNat_injective : ∀ {k : ℕ}, Function.Injective (@bitsToNat k)
  | 0, x, y, _ => funext fun i ↦ Fin.elim0 i
  | k + 1, x, y, h => by
      have hx : bitsToNat x = bitsToNat (fun i : Fin k ↦ x i.castSucc) +
          if x (Fin.last k) then 2 ^ k else 0 := by
        simp only [bitsToNat, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      have hy : bitsToNat y = bitsToNat (fun i : Fin k ↦ y i.castSucc) +
          if y (Fin.last k) then 2 ^ k else 0 := by
        simp only [bitsToNat, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      have hxl := bitsToNat_lt (fun i : Fin k ↦ x i.castSucc)
      have hyl := bitsToNat_lt (fun i : Fin k ↦ y i.castSucc)
      rw [hx, hy] at h
      have hlast : x (Fin.last k) = y (Fin.last k) := by
        cases hxb : x (Fin.last k) <;> cases hyb : y (Fin.last k)
        · rfl
        · simp [hxb, hyb] at h; omega
        · simp [hxb, hyb] at h; omega
        · rfl
      have hinit : bitsToNat (fun i : Fin k ↦ x i.castSucc) =
          bitsToNat (fun i : Fin k ↦ y i.castSucc) := by
        rw [hlast] at h
        omega
      have hpre := bitsToNat_injective hinit
      funext i
      refine Fin.lastCases hlast (fun j ↦ congrFun hpre j) i

/-! ### Stage 1: Outer Sumcheck (`SpartanDag`, `main.tex:225-229`) -/

/-- Stage 1 outer sumcheck polynomial
`P(x) = eq̃(τ, x) · (Ãz(x) · B̃z(x) - C̃z(x))` (`main.tex:227`). -/
noncomputable def outerSumcheckPoly {R : Type*} [CommRing R] {k : ℕ}
    (τ : Fin k → R) (Az Bz Cz : (Fin k → Bool) → R) : MvPolynomial (Fin k) R :=
  eqPoly τ * (multilinearExtension Az * multilinearExtension Bz - multilinearExtension Cz)

/-- Every variable has individual degree at most `3` in `outerSumcheckPoly`. -/
theorem degreeOf_outerSumcheckPoly_le {R : Type*} [CommRing R] {k : ℕ}
    (τ : Fin k → R) (Az Bz Cz : (Fin k → Bool) → R) (j : Fin k) :
    (outerSumcheckPoly τ Az Bz Cz).degreeOf j ≤ 3 := by
  have h1 : (eqPoly τ).degreeOf j ≤ 1 := degreeOf_eqPoly_le τ j
  have hA : (multilinearExtension Az).degreeOf j ≤ 1 :=
    degreeOf_le_iff.mpr fun m hm ↦
      (mem_restrictDegree _ _ 1).mp (multilinearExtension_mem_restrictDegree Az) m hm j
  have hB : (multilinearExtension Bz).degreeOf j ≤ 1 :=
    degreeOf_le_iff.mpr fun m hm ↦
      (mem_restrictDegree _ _ 1).mp (multilinearExtension_mem_restrictDegree Bz) m hm j
  have hC : (multilinearExtension Cz).degreeOf j ≤ 1 :=
    degreeOf_le_iff.mpr fun m hm ↦
      (mem_restrictDegree _ _ 1).mp (multilinearExtension_mem_restrictDegree Cz) m hm j
  refine (degreeOf_mul_le j _ _).trans ?_
  have hsub : (multilinearExtension Az * multilinearExtension Bz -
      multilinearExtension Cz).degreeOf j ≤ 2 :=
    (degreeOf_sub_le j _ _).trans (max_le ((degreeOf_mul_le j _ _).trans (by omega)) (by omega))
  omega

/-- Hypercube sum of `outerSumcheckPoly` equals the multilinear extension of `Az * Bz - Cz`
evaluated at `τ` (`main.tex:227`). -/
theorem sum_outerSumcheckPoly {R : Type*} [CommRing R] {k : ℕ}
    (τ : Fin k → R) (Az Bz Cz : (Fin k → Bool) → R) :
    ∑ x : Fin k → Bool, eval (bitPoint x) (outerSumcheckPoly τ Az Bz Cz) =
      eval τ (multilinearExtension fun x ↦ Az x * Bz x - Cz x) := by
  rw [← sum_eqMLE_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [outerSumcheckPoly, map_mul, map_sub, eval_eqPoly, eval_multilinearExtension]

/-- **Stage 1 Outer Sumcheck Completeness** (`main.tex:227`): if `Az x * Bz x = Cz x` for all
`x ∈ {0, 1}^k`, then the outer sumcheck sum vanishes for every `τ`. -/
theorem outerSumcheck_complete {R : Type*} [CommRing R] {k : ℕ}
    {Az Bz Cz : (Fin k → Bool) → R} (h : ∀ x, Az x * Bz x = Cz x) (τ : Fin k → R) :
    ∑ x : Fin k → Bool, eval (bitPoint x) (outerSumcheckPoly τ Az Bz Cz) = 0 := by
  rw [sum_outerSumcheckPoly]
  have hf : (fun x ↦ Az x * Bz x - Cz x) = 0 := funext fun x ↦ sub_eq_zero.mpr (h x)
  rw [hf, (multilinearExtension_eq_zero_iff (0 : (Fin k → Bool) → R)).mpr rfl, map_zero]

/-- **Stage 1 Outer Sumcheck Soundness (Schwartz–Zippel)** (`main.tex:227`): over a finite field
`F`, if any Boolean index violates `Az x * Bz x = Cz x`, at most a `k / |F|` fraction of random
points `τ : Fin k → F` make the outer sumcheck sum vanish. -/
theorem outerSumcheck_soundness {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    {Az Bz Cz : (Fin k → Bool) → F} (hne : ∃ x, Az x * Bz x ≠ Cz x) :
    (Finset.univ.filter fun τ : Fin k → F ↦
      ∑ x : Fin k → Bool, eval (bitPoint x) (outerSumcheckPoly τ Az Bz Cz) = 0).card *
        Fintype.card F ≤ k * Fintype.card F ^ k := by
  let f : (Fin k → Bool) → F := fun x ↦ Az x * Bz x - Cz x
  have hf_ne : f ≠ 0 := by
    intro h0
    rcases hne with ⟨x, hx⟩
    exact hx (sub_eq_zero.mp (congrFun h0 x))
  have hp_ne : multilinearExtension f ≠ 0 :=
    mt (multilinearExtension_eq_zero_iff f).mp hf_ne
  have hdeg : (multilinearExtension f).totalDegree ≤ k := by
    simpa using totalDegree_multilinearExtension_le f
  have hfilt : (Finset.univ.filter fun τ : Fin k → F ↦
      ∑ x : Fin k → Bool, eval (bitPoint x) (outerSumcheckPoly τ Az Bz Cz) = 0) =
      Finset.univ.filter fun τ : Fin k → F ↦ eval τ (multilinearExtension f) = 0 := by
    ext τ
    simp [sum_outerSumcheckPoly, f]
  rw [hfilt]
  exact card_filter_eval_eq_zero_mul_card_le hp_ne hdeg

/-- **Interactive Sumcheck Completeness for Stage 1**: wiring `outerSumcheckPoly` directly into
`Cslib.Interactive.Sumcheck.proof` with degree bound `d = 3`. -/
theorem outerSumcheck_interactive_complete {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (τ : Fin k → F) (Az Bz Cz : (Fin k → Bool) → F) :
    (Cslib.Interactive.Sumcheck.proof 3 (outerSumcheckPoly τ Az Bz Cz)).Complete
      Cslib.Interactive.World.plain
      (Cslib.Interactive.Sumcheck.rel (outerSumcheckPoly τ Az Bz Cz) 0)
      Cslib.Interactive.Accept 0 :=
  Cslib.Interactive.Sumcheck.proof_complete 3 (outerSumcheckPoly τ Az Bz Cz)
    (degreeOf_outerSumcheckPoly_le τ Az Bz Cz)

/-- **Interactive Sumcheck Soundness for Stage 1**: `Cslib.Interactive.Sumcheck.proof` on
`outerSumcheckPoly` is sound with error `k * (3 / |F|)`. -/
theorem outerSumcheck_interactive_sound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (τ : Fin k → F) (Az Bz Cz : (Fin k → Bool) → F) :
    (Cslib.Interactive.Sumcheck.proof 3 (outerSumcheckPoly τ Az Bz Cz)).verifier.Sound
      (oP := Cslib.OracleSpec.empty)
      Cslib.Interactive.World.plain
      (Cslib.Interactive.language
        (Cslib.Interactive.Sumcheck.rel (outerSumcheckPoly τ Az Bz Cz) 0))
      Set.univ (k * ((3 : ℝ≥0∞) / Fintype.card F)) :=
  Cslib.Interactive.Sumcheck.proof_sound 3 (outerSumcheckPoly τ Az Bz Cz)
    (degreeOf_outerSumcheckPoly_le τ Az Bz Cz)

/-! ### Stage 2: Inner Sumcheck and Product Virtualisation (`main.tex:231-249`) -/

/-- Uniform-across-cycles matrix-vector product `(M z)(c, v) = ∑ y, M(v, y) · P_y(c)` for
Stage 2 inner sumcheck (`main.tex:235-237`). -/
def liftMatVec {R : Type*} [CommRing R] {k_c k_v k_y : ℕ}
    (M : (Fin k_v → Bool) → (Fin k_y → Bool) → R)
    (P : (Fin k_y → Bool) → (Fin k_c → Bool) → R)
    (cv : Fin k_c ⊕ Fin k_v → Bool) : R :=
  ∑ y : Fin k_y → Bool, M (cv ∘ Sum.inr) y * P y (cv ∘ Sum.inl)

/-- Multilinear extension of a uniform-across-cycles matrix-vector product factors across
`(r_cycle, r_var)`. -/
theorem eval_multilinearExtension_liftMatVec {R : Type*} [CommRing R] {k_c k_v k_y : ℕ}
    (M : (Fin k_v → Bool) → (Fin k_y → Bool) → R)
    (P : (Fin k_y → Bool) → (Fin k_c → Bool) → R)
    (r_c : Fin k_c → R) (r_v : Fin k_v → R) :
    eval (Sum.elim r_c r_v) (multilinearExtension (liftMatVec M P)) =
      ∑ y : Fin k_y → Bool,
        eval (Sum.elim r_v (bitPoint y))
          (multilinearExtension fun vy : Fin k_v ⊕ Fin k_y → Bool ↦
            M (vy ∘ Sum.inl) (vy ∘ Sum.inr)) *
        eval r_c (multilinearExtension (P y)) := by
  have hM : ∀ y : Fin k_y → Bool,
      eval (Sum.elim r_v (bitPoint y))
        (multilinearExtension fun vy : Fin k_v ⊕ Fin k_y → Bool ↦
          M (vy ∘ Sum.inl) (vy ∘ Sum.inr)) =
      ∑ v : Fin k_v → Bool, M v y * eval r_v (indicatorPoly v) := by
    intro y
    rw [eval_multilinearExtension_eq_sum]
    have hsplit := Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin k_v) (Fin k_y) Bool)
      (fun vy : Fin k_v ⊕ Fin k_y → Bool ↦
        M (vy ∘ Sum.inl) (vy ∘ Sum.inr) * eval (Sum.elim r_v (bitPoint y)) (indicatorPoly vy))
      (fun p : (Fin k_v → Bool) × (Fin k_y → Bool) ↦
        M p.1 p.2 * (eval r_v (indicatorPoly p.1) * eval (bitPoint y) (indicatorPoly p.2)))
      (fun vy ↦ by
        simp only [eval_indicatorPoly_sum]
        rfl)
    rw [hsplit, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_eq_single y
      (fun y' _ hy' ↦ by
        rw [eval_indicatorPoly]
        simp [hy'])
      (fun h ↦ absurd (Finset.mem_univ y) h)]
    rw [eval_indicatorPoly]
    simp
  simp_rw [hM, eval_multilinearExtension_eq_sum]
  have hL := Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin k_c) (Fin k_v) Bool)
    (fun cv : Fin k_c ⊕ Fin k_v → Bool ↦
      liftMatVec M P cv * eval (Sum.elim r_c r_v) (indicatorPoly cv))
    (fun p : (Fin k_c → Bool) × (Fin k_v → Bool) ↦
      (∑ y : Fin k_y → Bool, M p.2 y * P y p.1) *
        (eval r_c (indicatorPoly p.1) * eval r_v (indicatorPoly p.2)))
    (fun cv ↦ by
      simp only [liftMatVec, eval_indicatorPoly_sum]
      rfl)
  rw [hL, Fintype.sum_prod_type]
  calc ∑ c : Fin k_c → Bool, ∑ v : Fin k_v → Bool,
        (∑ y : Fin k_y → Bool, M v y * P y c) *
          (eval r_c (indicatorPoly c) * eval r_v (indicatorPoly v))
      = ∑ c : Fin k_c → Bool, ∑ v : Fin k_v → Bool, ∑ y : Fin k_y → Bool,
          (M v y * eval r_v (indicatorPoly v)) * (P y c * eval r_c (indicatorPoly c)) := by
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ c : Fin k_c → Bool, ∑ y : Fin k_y → Bool, ∑ v : Fin k_v → Bool,
          (M v y * eval r_v (indicatorPoly v)) * (P y c * eval r_c (indicatorPoly c)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ y : Fin k_y → Bool, ∑ c : Fin k_c → Bool, ∑ v : Fin k_v → Bool,
          (M v y * eval r_v (indicatorPoly v)) * (P y c * eval r_c (indicatorPoly c)) :=
        Finset.sum_comm
    _ = ∑ y : Fin k_y → Bool, ∑ v : Fin k_v → Bool, ∑ c : Fin k_c → Bool,
          (M v y * eval r_v (indicatorPoly v)) * (P y c * eval r_c (indicatorPoly c)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ y : Fin k_y → Bool,
          (∑ v : Fin k_v → Bool, M v y * eval r_v (indicatorPoly v)) *
            ∑ c : Fin k_c → Bool, P y c * eval r_c (indicatorPoly c) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm

/-- **Stage 2 Inner Sumcheck Identity** (`main.tex:235`): for any batching coefficient `ρ`,
`Ãz(r) + ρ B̃z(r) + ρ² C̃z(r) = ∑_y (Ã_small(r_var, y) + ρ B̃_small(r_var, y) +
ρ² C̃_small(r_var, y)) · z(y)` where `z(y) = P̃_y(r_cycle)`. -/
theorem innerSumcheck_identity {R : Type*} [CommRing R] {k_c k_v k_y : ℕ}
    (A_s B_s C_s : (Fin k_v → Bool) → (Fin k_y → Bool) → R)
    (P : (Fin k_y → Bool) → (Fin k_c → Bool) → R)
    (r_c : Fin k_c → R) (r_v : Fin k_v → R) (ρ : R) :
    eval (Sum.elim r_c r_v) (multilinearExtension (liftMatVec A_s P)) +
        ρ * eval (Sum.elim r_c r_v) (multilinearExtension (liftMatVec B_s P)) +
        ρ ^ 2 * eval (Sum.elim r_c r_v) (multilinearExtension (liftMatVec C_s P)) =
      ∑ y : Fin k_y → Bool,
        (eval (Sum.elim r_v (bitPoint y))
            (multilinearExtension fun vy : Fin k_v ⊕ Fin k_y → Bool ↦
              A_s (vy ∘ Sum.inl) (vy ∘ Sum.inr)) +
          ρ * eval (Sum.elim r_v (bitPoint y))
            (multilinearExtension fun vy : Fin k_v ⊕ Fin k_y → Bool ↦
              B_s (vy ∘ Sum.inl) (vy ∘ Sum.inr)) +
          ρ ^ 2 * eval (Sum.elim r_v (bitPoint y))
            (multilinearExtension fun vy : Fin k_v ⊕ Fin k_y → Bool ↦
              C_s (vy ∘ Sum.inl) (vy ∘ Sum.inr))) *
        eval r_c (multilinearExtension (P y)) := by
  rw [eval_multilinearExtension_liftMatVec A_s P, eval_multilinearExtension_liftMatVec B_s P,
    eval_multilinearExtension_liftMatVec C_s P, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- **Stage 2 Inner Sumcheck Batching Soundness** (`main.tex:233-235`): over a finite field `F`,
if any of the three claims `(a, b, c)` disagrees with `(a', b', c')`, at most `2` values of the
random batching scalar `ρ` satisfy `a + ρ b + ρ² c = a' + ρ b' + ρ² c'`. -/
theorem innerSumcheck_batch_soundness {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a b c a' b' c' : F} (hne : a ≠ a' ∨ b ≠ b' ∨ c ≠ c') :
    (Finset.univ.filter fun ρ : F ↦ a + ρ * b + ρ ^ 2 * c = a' + ρ * b' + ρ ^ 2 * c').card ≤ 2 := by
  let p : Polynomial F :=
    Polynomial.C (a - a') + Polynomial.C (b - b') * Polynomial.X +
      Polynomial.C (c - c') * Polynomial.X ^ 2
  have hp_eval : ∀ ρ : F, p.eval ρ = 0 ↔ a + ρ * b + ρ ^ 2 * c = a' + ρ * b' + ρ ^ 2 * c' := by
    intro ρ
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    constructor <;> intro h <;> linear_combination h
  have hp_ne : p ≠ 0 := by
    intro h0
    have h0' := congrArg (fun q : Polynomial F ↦ q.coeff 0) h0
    have h1' := congrArg (fun q : Polynomial F ↦ q.coeff 1) h0
    have h2' := congrArg (fun q : Polynomial F ↦ q.coeff 2) h0
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_zero] at h0' h1' h2'
    rcases hne with ha | hb | hc
    · exact ha (sub_eq_zero.mp (by simpa using h0'))
    · exact hb (sub_eq_zero.mp (by simpa using h1'))
    · exact hc (sub_eq_zero.mp (by simpa using h2'))
  have hp_deg : p.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hsub : (Finset.univ.filter fun ρ : F ↦
      a + ρ * b + ρ ^ 2 * c = a' + ρ * b' + ρ ^ 2 * c').val ⊆ p.roots := by
    intro ρ hρ
    simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    exact (Polynomial.mem_roots hp_ne).mpr (by rw [Polynomial.IsRoot, hp_eval]; exact hρ)
  calc (Finset.univ.filter fun ρ : F ↦
        a + ρ * b + ρ ^ 2 * c = a' + ρ * b' + ρ ^ 2 * c').card
      = (Finset.univ.filter fun ρ : F ↦
          a + ρ * b + ρ ^ 2 * c = a' + ρ * b' + ρ ^ 2 * c').val.card := rfl
    _ ≤ p.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ 2 := hp_deg

/-- **Stage 2 Product Virtualisation Identity** (`main.tex:239-242`): whenever `V t = L t * R_val t`
on all Boolean cycles `t`, `Ṽ(r_cycle) = ∑ t, eq̃(r_cycle, t) · L(t) · R_val(t)`. -/
theorem productVirtualization_identity {R : Type*} [CommRing R] {k : ℕ}
    {V L R_val : (Fin k → Bool) → R} (h : ∀ t, V t = L t * R_val t) (r_cycle : Fin k → R) :
    eval r_cycle (multilinearExtension V) =
      ∑ t : Fin k → Bool, eqMLE r_cycle (bitPoint t) * L t * R_val t := by
  rw [← sum_eqMLE_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [h t, mul_assoc]

/-- **Stage 2 Product Virtualisation Soundness** (`main.tex:241`): if `∃ t, V t ≠ L t * R_val t`,
at most a `k / |F|` fraction of random points `r_cycle : Fin k → F` satisfy the virtualisation
identity. -/
theorem productVirtualization_soundness {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    {V L R_val : (Fin k → Bool) → F} (hne : ∃ t, V t ≠ L t * R_val t) :
    (Finset.univ.filter fun r : Fin k → F ↦
      eval r (multilinearExtension V) =
        ∑ t : Fin k → Bool, eqMLE r (bitPoint t) * L t * R_val t).card * Fintype.card F ≤
      k * Fintype.card F ^ k := by
  let diff : (Fin k → Bool) → F := fun t ↦ V t - L t * R_val t
  have hne' : diff ≠ 0 := by
    intro h0
    rcases hne with ⟨t, ht⟩
    exact ht (sub_eq_zero.mp (congrFun h0 t))
  have hp_ne : multilinearExtension diff ≠ 0 :=
    mt (multilinearExtension_eq_zero_iff diff).mp hne'
  have hdeg : (multilinearExtension diff).totalDegree ≤ k := by
    simpa using totalDegree_multilinearExtension_le diff
  have hfilt : (Finset.univ.filter fun r : Fin k → F ↦
      eval r (multilinearExtension V) =
        ∑ t : Fin k → Bool, eqMLE r (bitPoint t) * L t * R_val t) =
      Finset.univ.filter fun r : Fin k → F ↦ eval r (multilinearExtension diff) = 0 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← sum_eqMLE_mul]
    have hsub : ∑ t : Fin k → Bool, eqMLE r (bitPoint t) * diff t =
        (∑ t : Fin k → Bool, eqMLE r (bitPoint t) * V t) -
          ∑ t : Fin k → Bool, eqMLE r (bitPoint t) * L t * R_val t := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by simp only [diff]; ring
    rw [hsub, sub_eq_zero]
  rw [hfilt]
  exact card_filter_eval_eq_zero_mul_card_le hp_ne hdeg

/-- The four witness polynomials virtualised in Stage 2 of Jolt Atlas (`main.tex:243-249`). -/
structure JoltVirtualizedProducts (R : Type*) (k : ℕ) where
  /-- Left instruction lookup input `LeftInput(t)`. -/
  leftInput : (Fin k → Bool) → R
  /-- Right instruction lookup input `RightInput(t)`. -/
  rightInput : (Fin k → Bool) → R
  /-- Destination tensor address `td_addr(t)`. -/
  tdAddr : (Fin k → Bool) → R
  /-- Destination write flag `write_flag(t)`. -/
  writeFlag : (Fin k → Bool) → R
  /-- First source tensor value `ts1_val(t)`. -/
  ts1Val : (Fin k → Bool) → R
  /-- Destination write value `td_write_val(t)`. -/
  tdWriteVal : (Fin k → Bool) → R
  /-- Conditional selection flag `select_flag(t)`. -/
  selectFlag : (Fin k → Bool) → R

/-- All four virtualised products of Stage 2 satisfy the product virtualisation sumcheck identity
simultaneously (`main.tex:244-249`). -/
theorem joltVirtualizedProducts_identities {R : Type*} [CommRing R] {k : ℕ}
    (vp : JoltVirtualizedProducts R k) (r_cycle : Fin k → R) :
    eval r_cycle (multilinearExtension fun t ↦ vp.leftInput t * vp.rightInput t) =
        (∑ t, eqMLE r_cycle (bitPoint t) * vp.leftInput t * vp.rightInput t) ∧
      eval r_cycle (multilinearExtension fun t ↦ vp.tdAddr t * vp.writeFlag t) =
        (∑ t, eqMLE r_cycle (bitPoint t) * vp.tdAddr t * vp.writeFlag t) ∧
      eval r_cycle (multilinearExtension fun t ↦ vp.ts1Val t * vp.selectFlag t) =
        (∑ t, eqMLE r_cycle (bitPoint t) * vp.ts1Val t * vp.selectFlag t) ∧
      eval r_cycle (multilinearExtension fun t ↦ vp.tdWriteVal t * vp.selectFlag t) =
        (∑ t, eqMLE r_cycle (bitPoint t) * vp.tdWriteVal t * vp.selectFlag t) :=
  ⟨productVirtualization_identity (fun _ ↦ rfl) r_cycle,
   productVirtualization_identity (fun _ ↦ rfl) r_cycle,
   productVirtualization_identity (fun _ ↦ rfl) r_cycle,
   productVirtualization_identity (fun _ ↦ rfl) r_cycle⟩

/-! ### Stage 3: Lookups and Instruction Verification (`main.tex:251-282`) -/

/-- Successor indicator `eq₊₁(x, t) = [bitsToNat t = bitsToNat x + 1]` for `PCSumcheck`
(`main.tex:253-258`). -/
def eqPlusOne {R : Type*} [CommRing R] {k : ℕ} (x t : Fin k → Bool) : R :=
  if bitsToNat t = bitsToNat x + 1 then 1 else 0

/-- Multilinear extension `eq̃₊₁(r_cycle, t)` in the first argument (`main.tex:257`). -/
noncomputable def eqPlusOneMLE {R : Type*} [CommRing R] {k : ℕ}
    (r_cycle : Fin k → R) (t : Fin k → Bool) : R :=
  eval r_cycle (multilinearExtension fun x ↦ eqPlusOne x t)

/-- **Stage 3 `PCSumcheck` Identity** (`main.tex:255-257`): if `NextPC` agrees with the
next-cycle program counter (`NextPC x = ∑ t, PC t · eq₊₁(x, t)`), then
`NextPC̃(r_cycle) = ∑ t, PC(t) · eq̃₊₁(r_cycle, t)`. -/
theorem pcSumcheck_identity {R : Type*} [CommRing R] {k : ℕ}
    {PC NextPC : (Fin k → Bool) → R}
    (h : ∀ x, NextPC x = ∑ t : Fin k → Bool, PC t * eqPlusOne x t) (r_cycle : Fin k → R) :
    eval r_cycle (multilinearExtension NextPC) =
      ∑ t : Fin k → Bool, PC t * eqPlusOneMLE r_cycle t := by
  rw [eval_multilinearExtension_eq_sum]
  simp_rw [h, Finset.sum_mul, eqPlusOneMLE, eval_multilinearExtension_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- **Counterexample to the literal `ReadRafSumcheck` equation (`main.tex:261-263`)**:
In `main.tex:261-263`, the formula writes
`LookupOutput̃(r_cycle) = ∑_{k,j} eq̃(r_addr, k) · eq̃(r_cycle, j) · val(k) · ra(k)` with both an
extraneous `eq̃(r_addr, k)` factor and a cycle-independent `ra(k)`.
1. With any cycle-independent `ra₀(k)`, the right-hand side is independent of `r_cycle`, so it
   cannot equal a non-constant `LookupOutput̃(r_cycle)`.
2. Even with a cycle-dependent indicator `ra(k, j) = δ_{k, addr(j)}`, retaining `eq̃(r_addr, k)`
   yields `0` at `r_addr ≠ addr(r_cycle)` while the left-hand side is `val(addr(r_cycle)) = 1`. -/
theorem readRaf_literal_counterexample :
    ∃ (val : (Fin 1 → Bool) → ℚ) (addr : (Fin 1 → Bool) → (Fin 1 → Bool)),
      let lookupOut : (Fin 1 → Bool) → ℚ := fun j ↦ val (addr j)
      let ra : (Fin 1 → Bool) → (Fin 1 → Bool) → ℚ := fun k j ↦ if k = addr j then 1 else 0
      (∀ ra₀ : (Fin 1 → Bool) → ℚ, ∃ r_addr r_cycle : Fin 1 → ℚ,
        eval r_cycle (multilinearExtension lookupOut) ≠
          ∑ k : Fin 1 → Bool, ∑ j : Fin 1 → Bool,
            eqMLE r_addr (bitPoint k) * eqMLE r_cycle (bitPoint j) * val k * ra₀ k) ∧
      (∃ r_addr r_cycle : Fin 1 → ℚ,
        eval r_cycle (multilinearExtension lookupOut) ≠
          ∑ k : Fin 1 → Bool, ∑ j : Fin 1 → Bool,
            eqMLE r_addr (bitPoint k) * eqMLE r_cycle (bitPoint j) * val k * ra k j) := by
  let val : (Fin 1 → Bool) → ℚ := fun k ↦ if k 0 then 1 else 0
  let addr : (Fin 1 → Bool) → (Fin 1 → Bool) := fun j ↦ fun _ ↦ !(j 0)
  refine ⟨val, addr, ?_, ?_⟩
  · intro ra₀
    have hrhs_indep : ∀ r_addr r₁ r₂ : Fin 1 → ℚ,
        (∑ k : Fin 1 → Bool, ∑ j : Fin 1 → Bool,
            eqMLE r_addr (bitPoint k) * eqMLE r₁ (bitPoint j) * val k * ra₀ k) =
          ∑ k : Fin 1 → Bool, ∑ j : Fin 1 → Bool,
            eqMLE r_addr (bitPoint k) * eqMLE r₂ (bitPoint j) * val k * ra₀ k := by
      intro r_addr r₁ r₂
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfactor : ∀ r : Fin 1 → ℚ,
          (∑ j : Fin 1 → Bool,
              eqMLE r_addr (bitPoint k) * eqMLE r (bitPoint j) * val k * ra₀ k) =
            (eqMLE r_addr (bitPoint k) * val k * ra₀ k) *
              ∑ j : Fin 1 → Bool, eqMLE r (bitPoint j) :=
        fun r ↦ by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfactor r₁, hfactor r₂, sum_eqMLE_eq_one, sum_eqMLE_eq_one]
    let r₀ : Fin 1 → ℚ := bitPoint (fun _ ↦ false)
    let r₁ : Fin 1 → ℚ := bitPoint (fun _ ↦ true)
    by_contra h
    push Not at h
    have h0 := h r₀ r₀
    have h1 := h r₀ r₁
    have heq : eval r₀ (multilinearExtension fun j ↦ val (addr j)) =
        eval r₁ (multilinearExtension fun j ↦ val (addr j)) := by
      rw [h0, h1, hrhs_indep r₀ r₀ r₁]
    simp only [r₀, r₁, eval_multilinearExtension, val, addr] at heq
    norm_num at heq
  · refine ⟨bitPoint (fun _ ↦ false), bitPoint (fun _ ↦ false), ?_⟩
    rw [eval_multilinearExtension]
    have hlhs : val (addr (fun _ ↦ false)) = 1 := by simp [val, addr]
    have hrhs : (∑ k : Fin 1 → Bool, ∑ j : Fin 1 → Bool,
        eqMLE (bitPoint (R := ℚ) (fun _ ↦ false)) (bitPoint k) *
          eqMLE (bitPoint (R := ℚ) (fun _ ↦ false)) (bitPoint j) *
          val k * (if k = addr j then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [eqMLE_bitPoint_bitPoint, eqMLE_bitPoint_bitPoint]
      by_cases hk : (fun _ : Fin 1 ↦ false) = k
      · subst hk; simp [val]
      · simp [hk]
    rw [hlhs, hrhs]
    norm_num

/-- **Repaired Stage 3 `ReadRafSumcheck` Identity** (`main.tex:259-265`):
removing the extraneous `eq̃(r_addr, k)` factor and indexing the read indicator by both address `k`
and cycle `j` (`ra k j = δ_{k, addr j}`), if `LookupOutput j = val (addr j)` then
`LookupOutput̃(r_cycle) = ∑_{k,j} eq̃(r_cycle, j) · val(k) · ra(k, j)`. -/
theorem readRaf_repaired_identity {R : Type*} [CommRing R] {k_a k_c : ℕ}
    (val : (Fin k_a → Bool) → R) (addr : (Fin k_c → Bool) → (Fin k_a → Bool))
    (r_cycle : Fin k_c → R) :
    eval r_cycle (multilinearExtension fun j ↦ val (addr j)) =
      ∑ k : Fin k_a → Bool, ∑ j : Fin k_c → Bool,
        eqMLE r_cycle (bitPoint j) * val k * (if k = addr j then 1 else 0) := by
  rw [← sum_eqMLE_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (addr j)
    (fun k _ hk ↦ by simp [hk])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- **Stage 3 `BooleanitySumcheck` characterization** (`main.tex:266-269`):
over an integral domain, `x² - x = 0 ↔ x = 0 ∨ x = 1`. -/
theorem booleanity_iff {R : Type*} [CommRing R] [IsDomain R] (x : R) :
    x ^ 2 - x = 0 ↔ x = 0 ∨ x = 1 := by
  have hfac : x ^ 2 - x = x * (x - 1) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero]

/-- **Stage 3 `HammingWeightSumcheck` completeness** (`main.tex:270-274`):
if each chunk indicator `ra i` sums to `1`, then the batched sum equals `∑ i, γ^i`. -/
theorem hammingWeight_complete {R K : Type*} [CommSemiring R] [Fintype K] {D : ℕ}
    {ra : Fin D → K → R} (h : ∀ i : Fin D, ∑ k : K, ra i k = 1) (γ : R) :
    ∑ k : K, ∑ i : Fin D, γ ^ i.val * ra i k = ∑ i : Fin D, γ ^ i.val := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, h i, mul_one]

/-- **Stage 3 `HammingWeightSumcheck` soundness** (`main.tex:270-274`):
over a finite field `F`, if some chunk `i` fails `∑ k, ra i k = 1`, then at most `D - 1` values
of the Fiat–Shamir challenge `γ : F` satisfy the batched Hamming-weight check. -/
theorem hammingWeight_soundness {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype K]
    {D : ℕ} {ra : Fin D → K → F} (hne : ∃ i : Fin D, ∑ k : K, ra i k ≠ 1) :
    (Finset.univ.filter fun γ : F ↦
      ∑ k : K, ∑ i : Fin D, γ ^ i.val * ra i k = ∑ i : Fin D, γ ^ i.val).card ≤ D - 1 := by
  let coeff : Fin D → F := fun i ↦ (∑ k : K, ra i k) - 1
  let p : Polynomial F := ∑ i : Fin D, Polynomial.C (coeff i) * Polynomial.X ^ i.val
  have hp_eval : ∀ γ : F,
      p.eval γ = 0 ↔ ∑ k : K, ∑ i : Fin D, γ ^ i.val * ra i k = ∑ i : Fin D, γ ^ i.val := by
    intro γ
    rw [← Polynomial.coe_evalRingHom, map_sum]
    have hsum : (∑ i : Fin D, (Polynomial.evalRingHom γ) (Polynomial.C (coeff i) *
        Polynomial.X ^ i.val)) =
        (∑ k : K, ∑ i : Fin D, γ ^ i.val * ra i k) - ∑ i : Fin D, γ ^ i.val := by
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, coeff, ← Finset.mul_sum]
      ring
    rw [hsum, sub_eq_zero]
  have hp_ne : p ≠ 0 := by
    intro h0
    rcases hne with ⟨i₀, hi₀⟩
    have hcoeff : p.coeff i₀.val = coeff i₀ := by
      change (Polynomial.lcoeff F i₀.val) p = coeff i₀
      simp only [p, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i₀
        (fun i _ hi ↦ by
          have hv : i₀.val ≠ i.val := fun heq ↦ hi (Fin.ext heq).symm
          simp [hv])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      simp
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact hi₀ (sub_eq_zero.mp hcoeff.symm)
  have hp_deg : p.natDegree ≤ D - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le i.val).trans (by omega))
  have hsub : (Finset.univ.filter fun γ : F ↦
      ∑ k : K, ∑ i : Fin D, γ ^ i.val * ra i k = ∑ i : Fin D, γ ^ i.val).val ⊆ p.roots := by
    intro γ hγ
    simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    exact (Polynomial.mem_roots hp_ne).mpr (by rw [Polynomial.IsRoot, hp_eval]; exact hγ)
  calc (Finset.univ.filter fun γ : F ↦
        ∑ k : K, ∑ i : Fin D, γ ^ i.val * ra i k = ∑ i : Fin D, γ ^ i.val).card
      ≤ p.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ D - 1 := hp_deg

/-- **One-hotness from booleanity and unit sum** (`main.tex:270-274`):
if `ra k ∈ {0, 1}` for all `k : K`, `∑ k, ra k = 1`, and either `CharZero R` or
`Fintype.card K ≤ ringChar R`, then `ra` is a one-hot vector (`∃! k, ra k = 1`, with all other
entries `0`). -/
theorem oneHot_of_boolean_and_sum_eq_one {R K : Type*} [CommRing R] [Nontrivial R] [Fintype K]
    {ra : K → R} (hbool : ∀ k, ra k = 0 ∨ ra k = 1) (hsum : ∑ k, ra k = 1)
    (hchar : CharZero R ∨ Fintype.card K ≤ ringChar R) :
    ∃! k : K, ra k = 1 := by
  classical
  let ones : Finset K := Finset.univ.filter fun k ↦ ra k = 1
  have hcast : (ones.card : R) = 1 := by
    have h1 : ∑ k : K, ra k = ∑ k ∈ ones, (1 : R) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases hbool k with h0 | h1
      · simp [h0]
      · simp [h1]
    simpa [hsum] using h1.symm
  have hcard_le : ones.card ≤ Fintype.card K := Finset.card_le_univ ones
  have hone : ones.card = 1 := by
    rcases hchar with hcz | hle
    · exact Nat.cast_injective (R := R) (by simpa using hcast)
    · have hpos : ones.card ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero] at hcast
        exact zero_ne_one hcast
      have hdvd : ringChar R ∣ ones.card - 1 := by
        rw [← ringChar.spec]
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hpos), Nat.cast_one, hcast, sub_self]
      have hlt : ones.card - 1 < ringChar R := by omega
      have hzero : ones.card - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hone
  refine ⟨k, ?_, ?_⟩
  · have hmem : k ∈ ones := by rw [hk]; exact Finset.mem_singleton_self k
    exact (Finset.mem_filter.mp hmem).2
  · intro y hy
    have hmem : y ∈ ones := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
    rw [hk, Finset.mem_singleton] at hmem
    exact hmem

/-! ### Stage 4: Random-Address Chunk Virtualisation (`RASumCheck`, `main.tex:284-288`) -/

/-- **Stage 4 `RASumCheck` chunk product** (`main.tex:286`): the product of `D` per-chunk one-hot
indicators equals the full address one-hot indicator. -/
theorem ra_chunk_product_eq_indicator {R K : Type*} [CommRing R] [DecidableEq K] {D : ℕ}
    (a k : Fin D → K) :
    (∏ i : Fin D, if k i = a i then (1 : R) else 0) = if k = a then 1 else 0 := by
  by_cases h : k = a
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- **Stage 4 `RASumCheck` chunk grouping** (`main.tex:286`): grouping `D = d * g` chunk
indicators into `d` groups preserves the full product `∏ i, ra_i`. -/
theorem ra_group_product {R : Type*} [CommMonoid R] {d g : ℕ} (f : Fin (d * g) → R) :
    (∏ grp : Fin d, ∏ j : Fin g, f (finProdFinEquiv (grp, j))) = ∏ i : Fin (d * g), f i := by
  rw [← Fintype.prod_prod_type']
  exact Fintype.prod_equiv finProdFinEquiv _ _ fun _ ↦ rfl

/-! ### Stage 5: Memory Value Evaluation (`main.tex:290-299`) -/

/-- Boolean less-than indicator `lt(j, c) = [bitsToNat j < bitsToNat c]` (`main.tex:297`). -/
def ltIndicator {R : Type*} [CommRing R] {k_c : ℕ} (j c : Fin k_c → Bool) : R :=
  if bitsToNat j < bitsToNat c then 1 else 0

/-- Multilinear extension `Lt(j, r_cycle)` of `ltIndicator j` in the cycle variable
(`main.tex:295, 297`). -/
noncomputable def ltMLE {R : Type*} [CommRing R] {k_c : ℕ}
    (j : Fin k_c → Bool) (r_cycle : Fin k_c → R) : R :=
  eval r_cycle (multilinearExtension (ltIndicator j))

/-- Memory value `Val(a, c)` at address `a` and cycle `c` accumulated from initial-zero memory
and cycle writes `(td j, inc j)` occurring strictly before cycle `c` (`main.tex:293-297`). -/
def memVal {R : Type*} [CommRing R] {k_a k_c : ℕ}
    (td : (Fin k_c → Bool) → (Fin k_a → Bool)) (inc : (Fin k_c → Bool) → R)
    (ac : Fin k_a ⊕ Fin k_c → Bool) : R :=
  ∑ j : Fin k_c → Bool,
    if td j = ac ∘ Sum.inl ∧ bitsToNat j < bitsToNat (ac ∘ Sum.inr) then inc j else 0

/-- **Stage 5 Memory Value Evaluation Identity** (`main.tex:293-297`):
`Val̃(r_addr, r_cycle) = ∑_j Inc(j) · Wa(j) · Lt(j, r_cycle)` where
`Wa(j) = eq̃(r_addr, td(j))`. -/
theorem memoryValEval_identity {R : Type*} [CommRing R] {k_a k_c : ℕ}
    (td : (Fin k_c → Bool) → (Fin k_a → Bool)) (inc : (Fin k_c → Bool) → R)
    (r_addr : Fin k_a → R) (r_cycle : Fin k_c → R) :
    eval (Sum.elim r_addr r_cycle) (multilinearExtension (memVal td inc)) =
      ∑ j : Fin k_c → Bool, inc j * eqMLE r_addr (bitPoint (td j)) * ltMLE j r_cycle := by
  rw [eval_multilinearExtension_eq_sum]
  have hsplit := Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin k_a) (Fin k_c) Bool)
    (fun ac : Fin k_a ⊕ Fin k_c → Bool ↦
      memVal td inc ac * eval (Sum.elim r_addr r_cycle) (indicatorPoly ac))
    (fun p : (Fin k_a → Bool) × (Fin k_c → Bool) ↦
      (∑ j : Fin k_c → Bool,
          if td j = p.1 ∧ bitsToNat j < bitsToNat p.2 then inc j else 0) *
        (eval r_addr (indicatorPoly p.1) * eval r_cycle (indicatorPoly p.2)))
    (fun ac ↦ by
      simp only [memVal, eval_indicatorPoly_sum]
      rfl)
  rw [hsplit, Fintype.sum_prod_type]
  have hrew : ∀ (a : Fin k_a → Bool) (c : Fin k_c → Bool),
      (∑ j : Fin k_c → Bool, if td j = a ∧ bitsToNat j < bitsToNat c then inc j else 0) =
        ∑ j : Fin k_c → Bool, inc j * (if td j = a then 1 else 0) * ltIndicator j c := by
    intro a c
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : td j = a <;> by_cases h2 : bitsToNat j < bitsToNat c <;>
      simp [ltIndicator, h1, h2]
  simp_rw [hrew, Finset.sum_mul]
  calc ∑ a : Fin k_a → Bool, ∑ c : Fin k_c → Bool, ∑ j : Fin k_c → Bool,
        inc j * (if td j = a then 1 else 0) * ltIndicator j c *
          (eval r_addr (indicatorPoly a) * eval r_cycle (indicatorPoly c))
      = ∑ j : Fin k_c → Bool, ∑ a : Fin k_a → Bool, ∑ c : Fin k_c → Bool,
          inc j * ((if td j = a then 1 else 0) * eval r_addr (indicatorPoly a)) *
            (ltIndicator j c * eval r_cycle (indicatorPoly c)) := by
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext c
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    _ = ∑ j : Fin k_c → Bool,
          inc j * eqMLE r_addr (bitPoint (td j)) * ltMLE j r_cycle := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single (td j)
          (fun a _ ha ↦ Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm ha])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, one_mul, ← eqMLE_bitPoint, ltMLE,
          eval_multilinearExtension_eq_sum, Finset.mul_sum]

/-! ### Section 5.4: Tensor Verification via Multilinear Extensions and Schwartz–Zippel -/

/-- **Tensor Multilinear Schwartz–Zippel Counting Bound** (`main.tex:706-713`):
two distinct `k`-bit-indexed tensors `T₁ ≠ T₂ : (Fin k → Bool) → F` over a finite field `F` have
multilinear extensions agreeing on at most a `k / |F|` fraction of `F^k`. -/
theorem tensor_mle_schwartz_zippel_card {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    {T₁ T₂ : (Fin k → Bool) → F} (hne : T₁ ≠ T₂) :
    (Finset.univ.filter fun r : Fin k → F ↦
      eval r (multilinearExtension T₁) = eval r (multilinearExtension T₂)).card *
        Fintype.card F ≤ k * Fintype.card F ^ k := by
  have hne' : multilinearExtension T₁ - multilinearExtension T₂ ≠ 0 := by
    intro h0
    apply hne
    funext b
    have hb := congrArg (eval (bitPoint (R := F) b)) h0
    simp only [map_sub, map_zero, eval_multilinearExtension, sub_eq_zero] at hb
    exact hb
  have hdeg : (multilinearExtension T₁ - multilinearExtension T₂).totalDegree ≤ k := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · simpa using totalDegree_multilinearExtension_le T₁
    · simpa using totalDegree_multilinearExtension_le T₂
  have hfilt : (Finset.univ.filter fun r : Fin k → F ↦
      eval r (multilinearExtension T₁) = eval r (multilinearExtension T₂)) =
      Finset.univ.filter fun r : Fin k → F ↦
        eval r (multilinearExtension T₁ - multilinearExtension T₂) = 0 := by
    ext r
    simp [sub_eq_zero]
  rw [hfilt]
  exact card_filter_eval_eq_zero_mul_card_le hne' hdeg

/-- **Tensor Multilinear Schwartz–Zippel Probabilistic Bound** (`main.tex:710`), reusing
`Cslib.Interactive.GKR.LayeredCircuit.toOuterMeasure_eval_eq_zero_le`. -/
theorem tensor_mle_schwartz_zippel_prob {F : Type} [Field F] [Fintype F] {k : ℕ}
    {T₁ T₂ : (Fin k → Bool) → F} (hne : T₁ ≠ T₂) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin k → F)).toOuterMeasure
        {r | eval r (multilinearExtension T₁) = eval r (multilinearExtension T₂)} ≤
      (k : ℝ≥0∞) / Fintype.card F := by
  classical
  have hne' := Cslib.Interactive.GKR.LayeredCircuit.multilinearExtension_sub_ne_zero hne
  have hdeg := Cslib.Interactive.GKR.LayeredCircuit.totalDegree_multilinearExtension_sub_le T₁ T₂
  have hbound := Cslib.Interactive.GKR.LayeredCircuit.toOuterMeasure_eval_eq_zero_le hne' hdeg
  have hset :
      {r : Fin k → F | eval r (multilinearExtension T₁) = eval r (multilinearExtension T₂)} =
      {r : Fin k → F | eval r (multilinearExtension T₁ - multilinearExtension T₂) = 0} := by
    ext r
    simp [sub_eq_zero]
  rw [hset]
  simpa [Cslib.ProbComp.eval_uniform] using hbound

/-! ### Non-Vacuity Witness -/

/-- Non-degenerate intended-domain witness over `ZMod 7`: constructs a 2-bit (`4`-cycle) execution
trace satisfying Stage 1 outer sumcheck, Stage 3 booleanity + Hamming-weight one-hotness +
repaired ReadRaf, and Stage 5 memory-value evaluation simultaneously. -/
theorem nonvacuity_proofDAG :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ (Az Bz Cz : (Fin 2 → Bool) → ZMod 7)
      (td : (Fin 2 → Bool) → (Fin 2 → Bool)) (inc : (Fin 2 → Bool) → ZMod 7)
      (ra : Fin 2 → (Fin 2 → Bool) → ZMod 7)
      (r_addr r_cycle : Fin 2 → ZMod 7),
      Az ≠ 0 ∧
      (∀ x, Az x * Bz x = Cz x) ∧
      (∑ x : Fin 2 → Bool, eval (bitPoint x) (outerSumcheckPoly r_cycle Az Bz Cz) = 0) ∧
      (∀ i k, ra i k ^ 2 - ra i k = 0) ∧
      (∀ i, ∃! k, ra i k = 1) ∧
      eval (Sum.elim r_addr r_cycle) (multilinearExtension (memVal td inc)) =
        ∑ j : Fin 2 → Bool, inc j * eqMLE r_addr (bitPoint (td j)) * ltMLE j r_cycle := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let Az : (Fin 2 → Bool) → ZMod 7 := fun x ↦ (bitsToNat x : ZMod 7) + 1
  let Bz : (Fin 2 → Bool) → ZMod 7 := fun x ↦ (bitsToNat x : ZMod 7) + 2
  let Cz : (Fin 2 → Bool) → ZMod 7 := fun x ↦ Az x * Bz x
  let td : (Fin 2 → Bool) → (Fin 2 → Bool) := id
  let inc : (Fin 2 → Bool) → ZMod 7 := fun j ↦ (bitsToNat j : ZMod 7) + 1
  let a : Fin 2 → (Fin 2 → Bool) := fun i ↦ fun j ↦ decide (i.val = j.val)
  let ra : Fin 2 → (Fin 2 → Bool) → ZMod 7 := fun i k ↦ if k = a i then 1 else 0
  let r_addr : Fin 2 → ZMod 7 := ![2, 5]
  let r_cycle : Fin 2 → ZMod 7 := ![3, 4]
  refine ⟨Az, Bz, Cz, td, inc, ra, r_addr, r_cycle, ?_, fun _ ↦ rfl,
    outerSumcheck_complete (fun _ ↦ rfl) r_cycle, ?_, ?_,
    memoryValEval_identity td inc r_addr r_cycle⟩
  · intro h0
    have h := congrFun h0 (fun _ ↦ false)
    simp [Az, bitsToNat] at h
  · intro i k
    by_cases hk : k = a i <;> simp [ra, hk]
  · intro i
    refine ⟨a i, by simp [ra], fun k hk ↦ ?_⟩
    by_contra hne
    simp [ra, hne] at hk

end Papers.arxiv_2602_17452
