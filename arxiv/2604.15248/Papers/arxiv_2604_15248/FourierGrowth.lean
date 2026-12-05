module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Buzet, André Chailloux, "IQP
   circuits for 2-Forrelation", arXiv:2604.15248, https://arxiv.org/abs/2604.15248. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15248.ForrelationIQP
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier Growth Bounds for Single-Query and Multi-Query IQP Circuits

This module formalizes Section 5 of Buzet and Chailloux, *"IQP circuits for 2-Forrelation"*
(`arXiv:2604.15248`, `fourier3.tex`):

- **Lemma 2** (`lem:restriction-norm`, `fourier3.tex:26-42`): restricting coordinates can only
  decrease the Fourier `ℓ₁`-norm (`‖p̂_{|ρ}‖₁ ≤ ‖p̂‖₁`), and therefore
  `L_{1,ℓ}(p_{|ρ}) ≤ ‖p̂‖₁` for every `ℓ` and every restriction `ρ`.
- **Theorem 4** (`thm:level-2-bound`, `fourier3.tex:62-81`): the acceptance probability `p` of any
  single-query IQP circuit on `n + w` qubits with acceptance set `F` is a multilinear polynomial of
  degree at most `2` (in fact supported only on levels `0` and `2`) satisfying
  `‖p̂‖₁ ≤ √(min |F| 2^n)`. Consequently `L_{1,2}(p_{|ρ}) ≤ √(min |F| 2^n)` and
  `L_{1,ℓ}(p_{|ρ}) = 0` for all `ℓ > 2` and all restrictions `ρ`.
- **Corollary 1** (`cor:F-tight`, `fourier3.tex:86-89`): any single-query IQP circuit solving
  promise 2-Forrelation with constant advantage must satisfy `|F| = Ω(2^n)`, matching the
  `|F| = 2^n` acceptance set of Section 3 (`card_bentAcceptSet`).
- **Theorem 5** (`thm:d-query-bound`, `fourier3.tex:138-156`): the acceptance probability `r` of
  any `d`-query IQP circuit on an enlarged register of `n'` qubits and `w` ancillas with acceptance
  set `F` is a multilinear polynomial of degree at most `2d` satisfying
  `‖r̂‖₁ ≤ √(min |F| 2^{n'})`, together with the `d`-parallel worst-case bound `n' ≤ n · d`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_15248

open Finset Cslib Cslib.BitString
open scoped BigOperators Matrix ComplexOrder

/-! ## Section 5.1: Restrictions and Preliminary Lemmas (`lem:restriction-norm`) -/

private lemma abs_chi_real {ι : Type*} (S : Finset ι) (z : ι → Bool) :
    |chi ℝ S z| = 1 := by
  rw [chi_eq_neg_one_pow_parityOn]
  simp

private lemma neg_one_pow_toNat_eq_signVal (b : Bool) : (-1 : ℝ) ^ b.toNat = signVal b := by
  cases b <;> simp [signVal]

/-- **Lemma 2** (`lem:restriction-norm`, `fourier3.tex:26-42`): restricting coordinates never
increases the Fourier `ℓ₁`-norm, `‖p̂_{|ρ}‖₁ ≤ ‖p̂‖₁`. -/
theorem fourierL1_restrictFun_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : (ι → Bool) → ℝ) (ρ : Restriction ι) :
    fourierL1 (restrictFun p ρ) ≤ fourierL1 p := by
  have hfn : restrictFun p ρ = fun x ↦ p (ρ.freeSet.piecewise x ρ.fixedBits) := by
    funext x
    simp [restrictFun_apply, Restriction.apply_eq_piecewise]
  rw [fourierL1_eq_sum, fourierL1_eq_sum, hfn]
  calc ∑ T : Finset ι, |fourierCoeff (fun x ↦ p (ρ.freeSet.piecewise x ρ.fixedBits)) T|
      = ∑ T : Finset ι,
          |∑ U with U ∩ ρ.freeSet = T,
            fourierCoeff p U * chi ℝ (U \ ρ.freeSet) ρ.fixedBits| := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [fourierCoeff_piecewise]
    _ ≤ ∑ T : Finset ι,
          ∑ U with U ∩ ρ.freeSet = T, |fourierCoeff p U| := by
        refine Finset.sum_le_sum fun T _ ↦ ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun U _ ↦ ?_
        rw [abs_mul, abs_chi_real, mul_one]
    _ = ∑ U : Finset ι, |fourierCoeff p U| := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        simp

/-- Second part of **Lemma 2** (`lem:restriction-norm`, `fourier3.tex:29-31`): for every level `ℓ`
and every restriction `ρ`, `L_{1,ℓ}(p_{|ρ}) ≤ ‖p̂‖₁`. -/
theorem fourierGrowth_restrictFun_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ : ℕ) (p : (ι → Bool) → ℝ) (ρ : Restriction ι) :
    fourierGrowth ℓ (restrictFun p ρ) ≤ fourierL1 p :=
  (fourierGrowth_le_fourierL1 ℓ (restrictFun p ρ)).trans (fourierL1_restrictFun_le p ρ)

/-- Restrictions cannot increase Fourier degree: if `p̂(U) = 0` whenever `#U > d`, then
`p̂_{|ρ}(T) = 0` whenever `#T > d`. -/
theorem fourierCoeff_restrictFun_eq_zero_of_card_gt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : (ι → Bool) → ℝ} {d : ℕ} (hdeg : ∀ U : Finset ι, d < U.card → fourierCoeff p U = 0)
    (ρ : Restriction ι) {T : Finset ι} (hT : d < T.card) :
    fourierCoeff (restrictFun p ρ) T = 0 := by
  have hfn : restrictFun p ρ = fun x ↦ p (ρ.freeSet.piecewise x ρ.fixedBits) := by
    funext x
    simp [restrictFun_apply, Restriction.apply_eq_piecewise]
  rw [hfn, fourierCoeff_piecewise]
  refine Finset.sum_eq_zero fun U hU ↦ ?_
  have hUT : U ∩ ρ.freeSet = T := (Finset.mem_filter.mp hU).2
  have hle : T.card ≤ U.card := by
    rw [← hUT]
    exact Finset.card_le_card Finset.inter_subset_left
  rw [hdeg U (lt_of_lt_of_le hT hle), zero_mul]

/-- If `p` has Fourier degree at most `d`, then `L_{1,ℓ}(p_{|ρ}) = 0` for every `ℓ > d` and every
restriction `ρ`. -/
theorem fourierGrowth_restrictFun_eq_zero_of_gt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : (ι → Bool) → ℝ} {d : ℕ} (hdeg : ∀ U : Finset ι, d < U.card → fourierCoeff p U = 0)
    (ρ : Restriction ι) {ℓ : ℕ} (hℓ : d < ℓ) :
    fourierGrowth ℓ (restrictFun p ρ) = 0 := by
  rw [fourierGrowth_eq_sum]
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  have hcard : T.card = ℓ := (Finset.mem_filter.mp hT).2
  rw [fourierCoeff_restrictFun_eq_zero_of_card_gt hdeg ρ (hcard ▸ hℓ), abs_zero]

/-! ## Section 5.2: Single-Query IQP Circuits (`thm:level-2-bound`) -/

/-- Diagonal phase `D (O_x ⊗ I_w)` of a single-query IQP circuit on `n` oracle qubits and `w`
ancilla qubits (`fourier3.tex:47-50`). -/
@[expose]
def singleQueryPhase {n w : ℕ} (d : BitString (n + w) → ℂ) (x : BitString n → Bool) :
    BitString (n + w) → ℂ :=
  fun u ↦ d u * (signVal (x (u ∘ Fin.castAdd w)) : ℂ)

/-- Unit-modulus property of `singleQueryPhase`. -/
theorem norm_singleQueryPhase {n w : ℕ} {d : BitString (n + w) → ℂ} (hd : ∀ u, ‖d u‖ = 1)
    (x : BitString n → Bool) (u : BitString (n + w)) :
    ‖singleQueryPhase d x u‖ = 1 := by
  simp only [singleQueryPhase, norm_mul, hd u, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_signVal]

/-- Acceptance probability `p(x) ∈ [0, 1]` of a single-query IQP circuit
`H^{\otimes(n+w)} D (O_x ⊗ I_w) H^{\otimes(n+w)} |0^{n+w}⟩` with acceptance set
`F ⊆ {0, 1}^{n+w}` (`fourier3.tex:47-50`). -/
@[expose]
noncomputable def singleQueryIQPProb {n w : ℕ} (d : BitString (n + w) → ℂ)
    (hd : ∀ u, ‖d u‖ = 1) (F : Finset (BitString (n + w))) (x : BitString n → Bool) : ℝ :=
  iqpAcceptProb (singleQueryPhase d x) (norm_singleQueryPhase hd x) F

private def splitBitStringEquiv (n w : ℕ) :
    BitString n × BitString w ≃ BitString (n + w) where
  toFun p := Fin.append p.1 p.2
  invFun u := (u ∘ Fin.castAdd w, u ∘ Fin.natAdd n)
  left_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · exact Fin.append_left p.1 p.2 i
    · exact Fin.append_right p.1 p.2 j
  right_inv u := by
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ j

private lemma inv_sqrt_two_pow_mul_self (m : ℕ) :
    ((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℂ) =
      ((2 : ℂ) ^ m)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

private lemma singleQueryIQPProb_eq_quad {n w : ℕ} (d : BitString (n + w) → ℂ)
    (hd : ∀ u, ‖d u‖ = 1) (F : Finset (BitString (n + w))) :
    ∃ V : Matrix (BitString n) (BitString n) ℂ,
      frobeniusNorm V ≤ Real.sqrt (min F.card (2 ^ n)) ∧
      ∀ x : BitString n → Bool,
        singleQueryIQPProb d hd F x =
          ((2 : ℝ) ^ n)⁻¹ * ∑ i : BitString n, ∑ j : BitString n,
            (V i j).re * signVal (x i) * signVal (x j) := by
  let W : Matrix (BitString (n + w)) (BitString n) ℂ :=
    Matrix.of fun u y ↦
      if u ∘ Fin.castAdd w = y then ((Real.sqrt ((2 : ℝ) ^ w))⁻¹ : ℂ) * d u else 0
  have hWiso : Wᴴ * W = 1 := by
    ext y₁ y₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply, Matrix.one_apply]
    by_cases hy : y₁ = y₂
    · subst hy
      simp only [↓reduceIte]
      rw [← (splitBitStringEquiv n w).sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ (a : BitString n) (b : BitString w),
          star (if (splitBitStringEquiv n w (a, b)) ∘ Fin.castAdd w = y₁ then
              ((Real.sqrt ((2 : ℝ) ^ w))⁻¹ : ℂ) * d (splitBitStringEquiv n w (a, b)) else 0) *
            (if (splitBitStringEquiv n w (a, b)) ∘ Fin.castAdd w = y₁ then
              ((Real.sqrt ((2 : ℝ) ^ w))⁻¹ : ℂ) * d (splitBitStringEquiv n w (a, b)) else 0) =
          if a = y₁ then ((2 : ℂ) ^ w)⁻¹ else 0 := by
        intro a b
        have hleft : (splitBitStringEquiv n w (a, b)) ∘ Fin.castAdd w = a :=
          funext fun i ↦ Fin.append_left a b i
        rw [hleft]
        by_cases ha : a = y₁
        · simp only [ha, ↓reduceIte, star_mul']
          have hnorm : star (d (splitBitStringEquiv n w (y₁, b))) *
              d (splitBitStringEquiv n w (y₁, b)) = 1 := by
            rw [Complex.star_def, Complex.conj_mul', hd, Complex.ofReal_one, one_pow]
          have hstar_s : star ((Real.sqrt ((2 : ℝ) ^ w))⁻¹ : ℂ) =
              ((Real.sqrt ((2 : ℝ) ^ w))⁻¹ : ℂ) := by
            rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
          rw [hstar_s]
          calc ((Real.sqrt ((2 : ℝ) ^ w))⁻¹ : ℂ) * star (d (splitBitStringEquiv n w (y₁, b))) *
                (((Real.sqrt ((2 : ℝ) ^ w))⁻¹ : ℂ) * d (splitBitStringEquiv n w (y₁, b)))
              = (((Real.sqrt ((2 : ℝ) ^ w))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ w))⁻¹ : ℂ)) *
                  (star (d (splitBitStringEquiv n w (y₁, b))) *
                    d (splitBitStringEquiv n w (y₁, b))) := by ring
            _ = ((2 : ℂ) ^ w)⁻¹ := by rw [inv_sqrt_two_pow_mul_self w, hnorm, mul_one]
        · simp [ha]
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      have hne : (2 : ℂ) ^ w ≠ 0 := by positivity
      push_cast
      exact mul_inv_cancel₀ hne
    · simp only [hy, ↓reduceIte]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : u ∘ Fin.castAdd w = y₁
      · simp only [hu, hy, ↓reduceIte, mul_zero]
      · simp only [hu, ↓reduceIte, star_zero, zero_mul]
  let P : Matrix (BitString (n + w)) (BitString (n + w)) ℂ :=
    Matrix.diagonal fun a ↦ if a ∈ F then (1 : ℂ) else 0
  let U : Matrix.unitaryGroup (BitString (n + w)) ℂ :=
    ⟨hadamardMatrixN (n + w), hadamardMatrixN_mem_unitaryGroup (n + w)⟩
  let M : Matrix (BitString (n + w)) (BitString (n + w)) ℂ :=
    (U : Matrix (BitString (n + w)) (BitString (n + w)) ℂ)ᴴ * P *
      (U : Matrix (BitString (n + w)) (BitString (n + w)) ℂ)
  let V : Matrix (BitString n) (BitString n) ℂ := Wᴴ * M * W
  refine ⟨V, ?_, ?_⟩
  · have hF1 : frobeniusNorm V ≤ Real.sqrt (F.card : ℝ) := by
      calc frobeniusNorm V
          ≤ frobeniusNorm M := frobeniusNorm_isometry_conj_le W hWiso M
        _ = Real.sqrt (F.card : ℝ) := frobeniusNorm_orthProj U F
    have hF2 : frobeniusNorm V ≤ Real.sqrt ((2 : ℝ) ^ n) := by
      have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by simp
      calc frobeniusNorm V
          ≤ Real.sqrt (Fintype.card (BitString n) : ℝ) * matrixOpNorm V :=
            frobeniusNorm_le_sqrt_mul_matrixOpNorm V
        _ = Real.sqrt ((2 : ℝ) ^ n) * matrixOpNorm V := by rw [hcard]
        _ ≤ Real.sqrt ((2 : ℝ) ^ n) * matrixOpNorm M := by
            gcongr
            exact matrixOpNorm_isometry_conj_le W hWiso M
        _ ≤ Real.sqrt ((2 : ℝ) ^ n) * 1 := by
            gcongr
            exact matrixOpNorm_orthProj_le_one U F
        _ = Real.sqrt ((2 : ℝ) ^ n) := mul_one _
    rcases le_total (F.card : ℝ) ((2 : ℝ) ^ n) with hle | hle
    · rw [min_eq_left hle]
      exact hF1
    · rw [min_eq_right hle]
      exact hF2
  · intro x
    rw [singleQueryIQPProb, iqpAcceptProb_eq_sum]
    have hamp : ∀ a : BitString (n + w),
        (iqpState (singleQueryPhase d x) (norm_singleQueryPhase hd x)).ofLp a =
          ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) *
            ∑ y : BitString n, (hadamardMatrixN (n + w) * W) a y * (signVal (x y) : ℂ) := by
      intro a
      rw [iqpState_apply]
      have hsq : ((Real.sqrt ((2 : ℝ) ^ (n + w)))⁻¹ : ℂ) =
          ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ w))⁻¹ : ℂ) := by
        rw [pow_add, Real.sqrt_mul (by positivity), Complex.ofReal_mul, mul_inv]
      have hWsum : ∀ u : BitString (n + w),
          ((Real.sqrt ((2 : ℝ) ^ w))⁻¹ : ℂ) * singleQueryPhase d x u =
            ∑ y : BitString n, W u y * (signVal (x y) : ℂ) := by
        intro u
        simp only [W, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, singleQueryPhase, mul_assoc]
      calc ((2 : ℂ) ^ (n + w))⁻¹ * ∑ u : BitString (n + w),
              dotSign ℂ a u * singleQueryPhase d x u
          = ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) *
              ∑ u : BitString (n + w),
                hadamardMatrixN (n + w) a u *
                  (((Real.sqrt ((2 : ℝ) ^ w))⁻¹ : ℂ) * singleQueryPhase d x u) := by
            rw [← inv_sqrt_two_pow_mul_self (n + w)]
            simp only [hadamardMatrixN_apply, Complex.ofReal_inv]
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [hsq]
            ring
        _ = ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) *
              ∑ u : BitString (n + w),
                hadamardMatrixN (n + w) a u *
                  ∑ y : BitString n, W u y * (signVal (x y) : ℂ) := by
            congr 1
            refine Finset.sum_congr rfl fun u _ ↦ by rw [hWsum]
        _ = ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) *
              ∑ y : BitString n,
                (hadamardMatrixN (n + w) * W) a y * (signVal (x y) : ℂ) := by
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Matrix.mul_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
    have hVentry : ∀ i j : BitString n,
        V i j = ∑ a ∈ F,
          star ((hadamardMatrixN (n + w) * W) a i) * (hadamardMatrixN (n + w) * W) a j := by
      intro i j
      have hVeq : V = (hadamardMatrixN (n + w) * W)ᴴ * P * (hadamardMatrixN (n + w) * W) := by
        simp only [V, M, U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hVeq, Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.diagonal_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ite_mul, zero_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext a
      simp
    have hcomplex :
        ((∑ a ∈ F, ‖(iqpState (singleQueryPhase d x) (norm_singleQueryPhase hd x)).ofLp a‖ ^ 2 :
            ℝ) : ℂ) =
          ((2 : ℂ) ^ n)⁻¹ * ∑ i : BitString n, ∑ j : BitString n,
            V i j * (signVal (x i) : ℂ) * (signVal (x j) : ℂ) := by
      rw [Complex.ofReal_sum]
      have hnorm : ∀ a ∈ F,
          ((‖(iqpState (singleQueryPhase d x) (norm_singleQueryPhase hd x)).ofLp a‖ ^ 2 : ℝ) : ℂ) =
            star ((iqpState (singleQueryPhase d x) (norm_singleQueryPhase hd x)).ofLp a) *
              (iqpState (singleQueryPhase d x) (norm_singleQueryPhase hd x)).ofLp a := by
        intro a _
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [Finset.sum_congr rfl hnorm]
      simp_rw [hamp]
      have hsq : star ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) =
          ((2 : ℂ) ^ n)⁻¹ := by
        rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
        exact inv_sqrt_two_pow_mul_self n
      have hterm : ∀ a ∈ F,
          star (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) *
              ∑ i : BitString n, (hadamardMatrixN (n + w) * W) a i * (signVal (x i) : ℂ)) *
            (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) *
              ∑ j : BitString n, (hadamardMatrixN (n + w) * W) a j * (signVal (x j) : ℂ)) =
            ((2 : ℂ) ^ n)⁻¹ * ∑ i : BitString n, ∑ j : BitString n,
              star ((hadamardMatrixN (n + w) * W) a i) * (hadamardMatrixN (n + w) * W) a j *
                (signVal (x i) : ℂ) * (signVal (x j) : ℂ) := by
        intro a _
        rw [star_mul', star_sum]
        have hstep :
            (star ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) *
                ∑ i : BitString n,
                  star ((hadamardMatrixN (n + w) * W) a i * (signVal (x i) : ℂ))) *
              (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) *
                ∑ j : BitString n, (hadamardMatrixN (n + w) * W) a j * (signVal (x j) : ℂ)) =
              (star ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ)) *
                ((∑ i : BitString n,
                    star ((hadamardMatrixN (n + w) * W) a i * (signVal (x i) : ℂ))) *
                  ∑ j : BitString n, (hadamardMatrixN (n + w) * W) a j * (signVal (x j) : ℂ)) := by
          ring
        rw [hstep, hsq]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hVentry i j, Finset.sum_mul, Finset.sum_mul]
    have hre := congrArg Complex.re hcomplex
    rw [Complex.ofReal_re] at hre
    rw [hre]
    have hinv : ((2 : ℂ) ^ n)⁻¹ = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hinv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    ring

/-- **Theorem 4** (`thm:level-2-bound`, `fourier3.tex:62-81`): the acceptance probability `p` of
any single-query IQP circuit on `n` oracle qubits and `w` ancillas with acceptance set `F` has
Fourier degree at most `2` (zero on level `1` and all levels `> 2`), satisfies
`‖p̂‖₁ ≤ √(min |F| 2^n)`, and for every restriction `ρ` satisfies
`L_{1,2}(p_{|ρ}) ≤ √(min |F| 2^n)` and `L_{1,ℓ}(p_{|ρ}) = 0` for all `ℓ > 2`. -/
theorem singleQueryIQPProb_fourier_bound {n w : ℕ} (d : BitString (n + w) → ℂ)
    (hd : ∀ u, ‖d u‖ = 1) (F : Finset (BitString (n + w))) :
    (∀ S : Finset (BitString n), S.card = 1 ∨ 2 < S.card →
        fourierCoeff (singleQueryIQPProb d hd F) S = 0) ∧
    fourierL1 (singleQueryIQPProb d hd F) ≤ Real.sqrt (min F.card (2 ^ n)) ∧
    (∀ ρ : Restriction (BitString n),
        fourierGrowth 2 (restrictFun (singleQueryIQPProb d hd F) ρ) ≤
          Real.sqrt (min F.card (2 ^ n))) ∧
    (∀ ρ : Restriction (BitString n), ∀ ℓ : ℕ, 2 < ℓ →
        fourierGrowth ℓ (restrictFun (singleQueryIQPProb d hd F) ρ) = 0) := by
  obtain ⟨V, hVfrob, hquad⟩ := singleQueryIQPProb_eq_quad d hd F
  have hfn : singleQueryIQPProb d hd F =
      fun x ↦ ∑ p : BitString n × BitString n,
        (((2 : ℝ) ^ n)⁻¹ * (V p.1 p.2).re) * chi ℝ (symmDiff {p.1} {p.2}) x := by
    funext x
    rw [hquad, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hchi : chi ℝ (symmDiff ({i} : Finset (BitString n)) {j}) x =
        signVal (x i) * signVal (x j) := by
      rw [← chi_mul_chi, chi, chi]
      simp [neg_one_pow_toNat_eq_signVal]
    rw [hchi]
    ring
  have hcoeff : ∀ S : Finset (BitString n),
      fourierCoeff (singleQueryIQPProb d hd F) S =
        ∑ p : BitString n × BitString n,
          if symmDiff ({p.1} : Finset (BitString n)) {p.2} = S then
            ((2 : ℝ) ^ n)⁻¹ * (V p.1 p.2).re else 0 := by
    intro S
    rw [hfn, fourierCoeff_sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [fourierCoeff_chi]
    split_ifs <;> ring
  have hcard_sd : ∀ i j : BitString n,
      (symmDiff ({i} : Finset (BitString n)) {j}).card = 0 ∨
      (symmDiff ({i} : Finset (BitString n)) {j}).card = 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      left
      simp
    · right
      have hpair : symmDiff ({i} : Finset (BitString n)) {j} = {i, j} := by
        ext k
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp
        · rintro (rfl | rfl)
          · exact Or.inl ⟨rfl, hij⟩
          · exact Or.inr ⟨rfl, Ne.symm hij⟩
      rw [hpair, Finset.card_pair hij]
  have hdeg : ∀ S : Finset (BitString n), S.card = 1 ∨ 2 < S.card →
      fourierCoeff (singleQueryIQPProb d hd F) S = 0 := by
    intro S hS
    rw [hcoeff S]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne : symmDiff ({p.1} : Finset (BitString n)) {p.2} ≠ S := by
      intro heq
      have hc := hcard_sd p.1 p.2
      rw [heq] at hc
      omega
    simp [hne]
  have hL1 : fourierL1 (singleQueryIQPProb d hd F) ≤ Real.sqrt (min F.card (2 ^ n)) := by
    have h1 : fourierL1 (singleQueryIQPProb d hd F) ≤
        ((2 : ℝ) ^ n)⁻¹ * ∑ p : BitString n × BitString n, ‖V p.1 p.2‖ := by
      rw [fourierL1_eq_sum]
      calc ∑ S : Finset (BitString n), |fourierCoeff (singleQueryIQPProb d hd F) S|
          ≤ ∑ S : Finset (BitString n),
              ∑ p : BitString n × BitString n,
                if symmDiff ({p.1} : Finset (BitString n)) {p.2} = S then
                  ((2 : ℝ) ^ n)⁻¹ * |(V p.1 p.2).re| else 0 := by
            refine Finset.sum_le_sum fun S _ ↦ ?_
            rw [hcoeff S]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine Finset.sum_le_sum fun p _ ↦ ?_
            split_ifs
            · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹)]
            · simp
        _ = ∑ p : BitString n × BitString n, ((2 : ℝ) ^ n)⁻¹ * |(V p.1 p.2).re| := by
            rw [Finset.sum_comm]
            simp
        _ = ((2 : ℝ) ^ n)⁻¹ * ∑ p : BitString n × BitString n, |(V p.1 p.2).re| := by
            rw [Finset.mul_sum]
        _ ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ p : BitString n × BitString n, ‖V p.1 p.2‖ := by
            gcongr with p _
            exact Complex.abs_re_le_norm (V p.1 p.2)
    have hcs : ((2 : ℝ) ^ n)⁻¹ * ∑ p : BitString n × BitString n, ‖V p.1 p.2‖ ≤
        frobeniusNorm V := by
      have hsq : (((2 : ℝ) ^ n)⁻¹ * ∑ p : BitString n × BitString n, ‖V p.1 p.2‖) ^ 2 ≤
          frobeniusNorm V ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BitString n × BitString n))
          (fun _ ↦ (1 : ℝ)) (fun p ↦ ‖V p.1 p.2‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
        rw [frobeniusNorm_eq_sqrt, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg
          fun _ _ ↦ sq_nonneg _), ← Fintype.sum_prod_type', mul_pow]
        have hpos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 2 := by positivity
        calc (((2 : ℝ) ^ n)⁻¹) ^ 2 * (∑ p : BitString n × BitString n, ‖V p.1 p.2‖) ^ 2
            ≤ (((2 : ℝ) ^ n)⁻¹) ^ 2 *
                ((2 : ℝ) ^ n * (2 : ℝ) ^ n *
                  ∑ p : BitString n × BitString n, ‖V p.1 p.2‖ ^ 2) := by gcongr
          _ = ∑ p : BitString n × BitString n, ‖V p.1 p.2‖ ^ 2 := by field_simp
      have hnonneg : 0 ≤ frobeniusNorm V := Real.sqrt_nonneg _
      nlinarith [sq_nonneg (frobeniusNorm V -
        ((2 : ℝ) ^ n)⁻¹ * ∑ p : BitString n × BitString n, ‖V p.1 p.2‖)]
    exact (h1.trans hcs).trans hVfrob
  refine ⟨hdeg, hL1, ?_, ?_⟩
  · intro ρ
    exact (fourierGrowth_restrictFun_le 2 _ ρ).trans hL1
  · intro ρ ℓ hℓ
    exact fourierGrowth_restrictFun_eq_zero_of_gt (fun U hU ↦ hdeg U (Or.inr hU)) ρ hℓ

/-! ## Corollary 1: Tight Threshold on `|F|` (`cor:F-tight`) -/

/-- Pack a pair `(f, g)` of `n`-bit Boolean functions into an `(n + 1)`-qubit oracle table
`x(false :: a) = f(a)`, `x(true :: b) = g(b)`. -/
@[expose]
def pairToOracle {n : ℕ} (f g : BitString n → Bool) : BitString (n + 1) → Bool :=
  fun bx ↦ if bx 0 = false then f (Fin.tail bx) else g (Fin.tail bx)

theorem pairToOracle_apply {n : ℕ} (f g : BitString n → Bool) (bx : BitString (n + 1)) :
    pairToOracle f g bx = if bx 0 = false then f (Fin.tail bx) else g (Fin.tail bx) := rfl

theorem pairToOracle_cons_false {n : ℕ} (f g : BitString n → Bool) (x : BitString n) :
    pairToOracle f g (Fin.cons false x) = f x := by simp [pairToOracle]

theorem pairToOracle_cons_true {n : ℕ} (f g : BitString n → Bool) (x : BitString n) :
    pairToOracle f g (Fin.cons true x) = g x := by simp [pairToOracle]

/-- Random affine shift of `(f₀, g₀)` indexed by `(a, b, s) ∈ {0,1}^n × {0,1}^n × Bool`:
preserves `Φ(f, g) = Φ(f₀, g₀)` identically while matching the exact second moments of a
2-Forrelation distribution (`𝔼[f(x)g(y)] = (-1)^{x·y} Φ(f₀,g₀) / √(2^n)`). -/
@[expose]
def affineShiftPair {n : ℕ} (f₀ g₀ : BitString n → Bool)
    (a b : BitString n) (s : Bool) : (BitString n → Bool) × (BitString n → Bool) :=
  (fun x ↦ xor s (xor (dotBool b x) (f₀ (x + a))),
   fun y ↦ xor s (xor (xor (dotBool a y) (dotBool a b)) (g₀ (y + b))))

private lemma signVal_xor (a b : Bool) : signVal (xor a b) = signVal a * signVal b := by
  cases a <;> cases b <;> simp [signVal]

private lemma signVal_dotBool {n : ℕ} (x y : BitString n) :
    signVal (dotBool x y) = dotSign ℝ x y := by
  have hcard : (Finset.univ.filter fun i : Fin n ↦ x i && y i).card = dotNat x y := by
    rw [dotNat_eq_sum, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ by cases x i <;> cases y i <;> rfl
  rw [dotBool_eq_decide, hcard, dotSign_eq_neg_one_pow]
  by_cases h : dotNat x y % 2 = 1
  · have hodd : Odd (dotNat x y) := Nat.odd_iff.mpr h
    simp [signVal, h, hodd.neg_one_pow]
  · have heven : Even (dotNat x y) := Nat.even_iff.mpr (by omega)
    simp [signVal, h, heven.neg_one_pow]

private def xorShiftEquiv {n : ℕ} (a : BitString n) : BitString n ≃ BitString n where
  toFun x := x + a
  invFun x := x + a
  left_inv x := by funext i; simp only [Pi.add_apply]; cases x i <;> cases a i <;> rfl
  right_inv x := by funext i; simp only [Pi.add_apply]; cases x i <;> cases a i <;> rfl

/-- Every affine shift preserves 2-Forrelation identically. -/
theorem forrelation_affineShiftPair {n : ℕ} (f₀ g₀ : BitString n → Bool)
    (a b : BitString n) (s : Bool) :
    forrelation (affineShiftPair f₀ g₀ a b s).1 (affineShiftPair f₀ g₀ a b s).2 =
      forrelation f₀ g₀ := by
  rw [forrelation_eq_forrelationReal, forrelationReal_eq_sum, forrelation_eq_forrelationReal,
    forrelationReal_eq_sum]
  unfold affineShiftPair
  congr 1
  have hterm : ∀ x y : BitString n,
      dotSign ℝ x y *
        signVal (xor s (xor (dotBool b x) (f₀ (x + a)))) *
        signVal (xor s (xor (xor (dotBool a y) (dotBool a b)) (g₀ (y + b)))) =
      dotSign ℝ (x + a) (y + b) * signVal (f₀ (x + a)) * signVal (g₀ (y + b)) := by
    intro x y
    simp only [signVal_xor, signVal_dotBool]
    have hs2 : signVal s * signVal s = 1 := by cases s <;> norm_num [signVal]
    have hdot : dotSign ℝ (x + a) (y + b) =
        dotSign ℝ x y * dotSign ℝ x b * dotSign ℝ a y * dotSign ℝ a b := by
      rw [dotSign_add_left, dotSign_add_right, dotSign_add_right]
      ring
    rw [hdot, dotSign_comm ℝ b x]
    calc dotSign ℝ x y * (signVal s * (dotSign ℝ x b * signVal (f₀ (x + a)))) *
          (signVal s * (dotSign ℝ a y * dotSign ℝ a b * signVal (g₀ (y + b))))
        = (signVal s * signVal s) *
            (dotSign ℝ x y * dotSign ℝ x b * dotSign ℝ a y * dotSign ℝ a b *
              signVal (f₀ (x + a)) * signVal (g₀ (y + b))) := by ring
      _ = dotSign ℝ x y * dotSign ℝ x b * dotSign ℝ a y * dotSign ℝ a b *
            signVal (f₀ (x + a)) * signVal (g₀ (y + b)) := by rw [hs2, one_mul]
  simp_rw [hterm]
  rw [Fintype.sum_equiv (xorShiftEquiv a) _ (fun x' ↦ ∑ y' : BitString n,
    dotSign ℝ x' y' * signVal (f₀ x') * signVal (g₀ y'))]
  intro x
  exact Fintype.sum_equiv (xorShiftEquiv b) _ _ (fun _ ↦ rfl)

/-- Explicit canonical bent function on `2k` bits: `f(u, v) = u · v (mod 2)` has `Φ(f, f) = 1`. -/
@[expose]
def innerProdBent (k : ℕ) : BitString (2 * k) → Bool :=
  fun uv ↦
    let uv' : BitString (k + k) := uv ∘ Fin.cast (two_mul k).symm
    dotBool (uv' ∘ Fin.castAdd k) (uv' ∘ Fin.natAdd k)

theorem forrelation_innerProdBent (k : ℕ) :
    forrelation (innerProdBent k) (innerProdBent k) = 1 := by
  rw [forrelation_eq_forrelationReal, forrelationReal_eq_sum]; unfold innerProdBent
  let e : BitString k × BitString k ≃ BitString (2 * k) :=
    (splitBitStringEquiv k k).trans (Equiv.piCongrLeft (fun _ ↦ Bool) (finCongr (two_mul k).symm))
  rw [← e.sum_comp]
  simp_rw [← e.sum_comp, Fintype.sum_prod_type]
  have hcast : ∀ p : BitString k × BitString k,
      e p ∘ Fin.cast (two_mul k).symm = Fin.append p.1 p.2 := by
    intro p
    funext i
    simp [e, splitBitStringEquiv, Equiv.piCongrLeft, finCongr]
  have hdot_split : ∀ (a₁ a₂ b₁ b₂ : BitString k),
      dotSign ℝ (e (a₁, a₂)) (e (b₁, b₂)) = dotSign ℝ a₁ b₁ * dotSign ℝ a₂ b₂ := by
    intro a₁ a₂ b₁ b₂
    have hnat : dotNat (e (a₁, a₂)) (e (b₁, b₂)) = dotNat a₁ b₁ + dotNat a₂ b₂ := by
      rw [dotNat_eq_sum, dotNat_eq_sum, dotNat_eq_sum]
      rw [← (finCongr (two_mul k).symm).sum_comp]
      have hev : ∀ i : Fin (k + k),
          e (a₁, a₂) (finCongr (two_mul k).symm i) = Fin.append a₁ a₂ i := fun i ↦
        congrFun (hcast (a₁, a₂)) i
      have hev2 : ∀ i : Fin (k + k),
          e (b₁, b₂) (finCongr (two_mul k).symm i) = Fin.append b₁ b₂ i := fun i ↦
        congrFun (hcast (b₁, b₂)) i
      simp_rw [hev, hev2]
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ by rw [Fin.append_left, Fin.append_left]
      · refine Finset.sum_congr rfl fun j _ ↦ by rw [Fin.append_right, Fin.append_right]
    simp only [dotSign_eq_neg_one_pow, hnat, pow_add]
  have hleft : ∀ a₁ a₂ : BitString k,
      (e (a₁, a₂) ∘ Fin.cast (two_mul k).symm) ∘ Fin.castAdd k = a₁ := fun a₁ a₂ ↦ by
    rw [hcast]; exact funext fun i ↦ Fin.append_left a₁ a₂ i
  have hright : ∀ a₁ a₂ : BitString k,
      (e (a₁, a₂) ∘ Fin.cast (two_mul k).symm) ∘ Fin.natAdd k = a₂ := fun a₁ a₂ ↦ by
    rw [hcast]; exact funext fun j ↦ Fin.append_right a₁ a₂ j
  have hsum :
      ∑ x₁ : BitString k, ∑ x₂ : BitString k, ∑ y₁ : BitString k, ∑ y₂ : BitString k,
          dotSign ℝ (e (x₁, x₂)) (e (y₁, y₂)) *
            signVal (dotBool ((e (x₁, x₂) ∘ Fin.cast (two_mul k).symm) ∘ Fin.castAdd k)
              ((e (x₁, x₂) ∘ Fin.cast (two_mul k).symm) ∘ Fin.natAdd k)) *
            signVal (dotBool ((e (y₁, y₂) ∘ Fin.cast (two_mul k).symm) ∘ Fin.castAdd k)
              ((e (y₁, y₂) ∘ Fin.cast (two_mul k).symm) ∘ Fin.natAdd k)) =
        (2 : ℝ) ^ (3 * k) := by
    simp_rw [hdot_split, hleft, hright, signVal_dotBool]
    have hinner : ∀ x₁ x₂ y₁ : BitString k,
        ∑ y₂ : BitString k,
            dotSign ℝ x₁ y₁ * dotSign ℝ x₂ y₂ * dotSign ℝ x₁ x₂ * dotSign ℝ y₁ y₂ =
          if x₂ = y₁ then (2 : ℝ) ^ k * (dotSign ℝ x₁ y₁ * dotSign ℝ x₁ x₂) else 0 := by
      intro x₁ x₂ y₁
      have hfac :
          ∑ y₂ : BitString k,
              dotSign ℝ x₁ y₁ * dotSign ℝ x₂ y₂ * dotSign ℝ x₁ x₂ * dotSign ℝ y₁ y₂ =
            (dotSign ℝ x₁ y₁ * dotSign ℝ x₁ x₂) * ∑ y₂ : BitString k, dotSign ℝ (x₂ + y₁) y₂ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
        rw [dotSign_add_left]
        ring
      rw [hfac, sum_dotSign]
      by_cases h : x₂ = y₁
      · subst h
        have h0 : x₂ + x₂ = zeroBits k := by
          funext i; simp only [Pi.add_apply, zeroBits_apply]; cases x₂ i <;> rfl
        simp [h0, mul_comm]
      · have h0 : x₂ + y₁ ≠ zeroBits k := by
          intro heq
          apply h
          funext i
          have hi := congrFun heq i
          simp only [Pi.add_apply, zeroBits_apply] at hi
          cases hx : x₂ i <;> cases hy : y₁ i <;> simp_all
        simp [h, h0]
    simp_rw [hinner]
    have hinner2 : ∀ x₁ x₂ : BitString k,
        ∑ y₁ : BitString k,
            (if x₂ = y₁ then (2 : ℝ) ^ k * (dotSign ℝ x₁ y₁ * dotSign ℝ x₁ x₂) else 0) =
          (2 : ℝ) ^ k := by
      intro x₁ x₂
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hsq : dotSign ℝ x₁ x₂ * dotSign ℝ x₁ x₂ = 1 := by
        rw [← sq, dotSign_eq_neg_one_pow, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      rw [hsq, mul_one]
    simp_rw [hinner2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add, ← pow_add]
    ring
  rw [hsum]
  have hsqrt : Real.sqrt ((2 : ℝ) ^ (3 * (2 * k))) = (2 : ℝ) ^ (3 * k) := by
    rw [show 3 * (2 * k) = 3 * k * 2 by omega, pow_mul, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  exact inv_mul_cancel₀ (by positivity)

/-- For every `n : ℕ`, there exists a pair `(f₀, g₀)` with `Φ(f₀, g₀) ≥ 1 / √2` (namely `1` for
even `n` and `1 / √2` for odd `n`). -/
theorem exists_high_forrelation_pair (n : ℕ) :
    ∃ f₀ g₀ : BitString n → Bool, (Real.sqrt 2)⁻¹ ≤ forrelation f₀ g₀ := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, rfl⟩
  · have hn : n = 2 * k := by omega
    subst hn
    refine ⟨innerProdBent k, innerProdBent k, ?_⟩
    rw [forrelation_innerProdBent k]
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact inv_le_one_of_one_le₀ h1
  · refine ⟨padFun (innerProdBent k), padFun (innerProdBent k), ?_⟩
    rw [forrelation_padFun, forrelation_innerProdBent k, mul_one]

/-- Exact uniform second moment of 2-Forrelation: `𝔼_{(f,g) ~ U}[Φ(f, g)²] = 2⁻ⁿ`. -/
theorem expect_forrelation_sq_uniform (n : ℕ) :
    ((2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (2 ^ n))⁻¹ *
        ∑ f : BitString n → Bool, ∑ g : BitString n → Bool, forrelation f g ^ 2 =
      ((2 : ℝ) ^ n)⁻¹ := by
  have hsum_sign : ∀ u v : BitString n,
      ∑ h : BitString n → Bool, signVal (h u) * signVal (h v) =
        if u = v then (2 : ℝ) ^ (2 ^ n) else 0 := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      have h1 : ∀ h : BitString n → Bool, signVal (h u) * signVal (h u) = 1 :=
        fun h ↦ by cases h u <;> norm_num [signVal]
      simp_rw [h1]
      simp
    · simp only [huv, ↓reduceIte]
      have hchi : ∀ h : BitString n → Bool,
          signVal (h u) * signVal (h v) = chi ℝ ({u, v} : Finset (BitString n)) h := by
        intro h
        rw [chi, Finset.prod_pair huv, neg_one_pow_toNat_eq_signVal, neg_one_pow_toNat_eq_signVal]
      simp_rw [hchi]
      have hne : ({u, v} : Finset (BitString n)) ≠ ∅ := by simp
      have hfc := fourierCoeff_chi ({u, v} : Finset (BitString n)) ∅
      simp only [hne, ↓reduceIte] at hfc
      rw [fourierCoeff_empty, Fintype.expect_eq_sum_div_card] at hfc
      have hcard : (Fintype.card (BitString n → Bool) : ℝ) ≠ 0 := by positivity
      exact (div_eq_zero_iff.mp hfc).resolve_right hcard
  have hinner :
      ∑ f : BitString n → Bool, ∑ g : BitString n → Bool,
          (∑ x : BitString n, ∑ y : BitString n,
            dotSign ℝ x y * signVal (f x) * signVal (g y)) ^ 2 =
        (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (2 ^ n) := by
    have hexp : ∀ f g : BitString n → Bool,
        (∑ x : BitString n, ∑ y : BitString n,
            dotSign ℝ x y * signVal (f x) * signVal (g y)) ^ 2 =
          ∑ p : (BitString n × BitString n) × (BitString n × BitString n),
            (dotSign ℝ p.1.1 p.1.2 * dotSign ℝ p.2.1 p.2.2) *
              (signVal (f p.1.1) * signVal (f p.2.1)) *
              (signVal (g p.1.2) * signVal (g p.2.2)) := by
      intro f g
      simp only [Fintype.sum_prod_type]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ ↦ by ring
    simp_rw [hexp]
    calc ∑ f : BitString n → Bool, ∑ g : BitString n → Bool,
            ∑ p : (BitString n × BitString n) × (BitString n × BitString n),
              (dotSign ℝ p.1.1 p.1.2 * dotSign ℝ p.2.1 p.2.2) *
                (signVal (f p.1.1) * signVal (f p.2.1)) *
                (signVal (g p.1.2) * signVal (g p.2.2))
        = ∑ p : (BitString n × BitString n) × (BitString n × BitString n),
            (dotSign ℝ p.1.1 p.1.2 * dotSign ℝ p.2.1 p.2.2) *
              (∑ f : BitString n → Bool, signVal (f p.1.1) * signVal (f p.2.1)) *
              (∑ g : BitString n → Bool, signVal (g p.1.2) * signVal (g p.2.2)) := by
          rw [← Fintype.sum_prod_type', Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = ∑ x₁ : BitString n, ∑ y₁ : BitString n,
            (2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (2 ^ n) := by
          simp_rw [hsum_sign, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun y₁ _ ↦ ?_
          have h1 : ∀ x₂ : BitString n,
              ∑ y₂ : BitString n,
                  dotSign ℝ x₁ y₁ * dotSign ℝ x₂ y₂ *
                    (if x₁ = x₂ then (2 : ℝ) ^ (2 ^ n) else 0) *
                    (if y₁ = y₂ then (2 : ℝ) ^ (2 ^ n) else 0) =
                if x₁ = x₂ then
                  dotSign ℝ x₁ y₁ * dotSign ℝ x₂ y₁ * (2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (2 ^ n)
                else 0 := by
            intro x₂
            rw [Finset.sum_eq_single y₁]
            · simp only [↓reduceIte]; split_ifs <;> ring
            · intro y₂ _ hy2; simp [Ne.symm hy2]
            · intro h; exact absurd (Finset.mem_univ y₁) h
          simp_rw [h1]
          rw [Finset.sum_eq_single x₁]
          · have hsq : dotSign ℝ x₁ y₁ * dotSign ℝ x₁ y₁ = 1 := by
              rw [← sq, dotSign_eq_neg_one_pow, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
            simp only [↓reduceIte, hsq, one_mul]
          · intro x₂ _ hx2; simp [Ne.symm hx2]
          · intro h; exact absurd (Finset.mem_univ x₁) h
      _ = (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (2 ^ n) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [show 2 * n = n + n by omega, pow_add]
          ring
  have hphi_sq : ∀ f g : BitString n → Bool,
      forrelation f g ^ 2 =
        ((2 : ℝ) ^ (3 * n))⁻¹ *
          (∑ x : BitString n, ∑ y : BitString n,
            dotSign ℝ x y * signVal (f x) * signVal (g y)) ^ 2 := by
    intro f g
    rw [forrelation_eq_forrelationReal, forrelationReal_eq_sum]
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  simp_rw [hphi_sq, ← Finset.mul_sum, hinner]
  have h1 : (2 : ℝ) ^ (3 * n) = (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ n := by
    rw [← pow_add, show 2 * n + n = 3 * n by omega]
  rw [h1]
  have hpos1 : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
  have hpos2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hpos3 : (2 : ℝ) ^ (2 ^ n) ≠ 0 := by positivity
  field_simp

private lemma expect_affineShiftPair_fg {n : ℕ} (f₀ g₀ : BitString n → Bool)
    (x y : BitString n) :
    ((2 : ℝ) ^ (2 * n + 1))⁻¹ *
        ∑ a : BitString n, ∑ b : BitString n, ∑ s : Bool,
          signVal ((affineShiftPair f₀ g₀ a b s).1 x) *
            signVal ((affineShiftPair f₀ g₀ a b s).2 y) =
      dotSign ℝ x y * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * forrelation f₀ g₀ := by
  simp only [affineShiftPair, signVal_xor, signVal_dotBool]
  have hsum_s : ∀ a b : BitString n,
      ∑ s : Bool,
          signVal s * (dotSign ℝ b x * signVal (f₀ (x + a))) *
          (signVal s * (dotSign ℝ a y * dotSign ℝ a b * signVal (g₀ (y + b)))) =
        2 * (dotSign ℝ b x * dotSign ℝ a y * dotSign ℝ a b *
          signVal (f₀ (x + a)) * signVal (g₀ (y + b))) := by
    intro a b
    rw [Fintype.sum_bool]
    simp only [signVal, ↓reduceIte, Bool.false_eq_true]
    ring
  simp_rw [hsum_s]
  have hre :
      ∑ a : BitString n, ∑ b : BitString n,
          2 * (dotSign ℝ b x * dotSign ℝ a y * dotSign ℝ a b *
            signVal (f₀ (x + a)) * signVal (g₀ (y + b))) =
        2 * dotSign ℝ x y *
          ∑ x' : BitString n, ∑ y' : BitString n,
            dotSign ℝ x' y' * signVal (f₀ x') * signVal (g₀ y') := by
    rw [← (xorShiftEquiv x).symm.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [← (xorShiftEquiv y).symm.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    have hx' : x + (xorShiftEquiv x).symm x' = x' := by
      funext i; simp only [xorShiftEquiv, Equiv.coe_fn_symm_mk, Pi.add_apply]
      cases x i <;> cases x' i <;> rfl
    have hy' : y + (xorShiftEquiv y).symm y' = y' := by
      funext i; simp only [xorShiftEquiv, Equiv.coe_fn_symm_mk, Pi.add_apply]
      cases y i <;> cases y' i <;> rfl
    rw [hx', hy']
    have hphase :
        dotSign ℝ (y' + y) x * dotSign ℝ (x' + x) y * dotSign ℝ (x' + x) (y' + y) =
          dotSign ℝ x y * dotSign ℝ x' y' := by
      rw [dotSign_add_left, dotSign_add_left, dotSign_add_left, dotSign_add_right,
        dotSign_add_right, dotSign_comm ℝ y x, dotSign_comm ℝ y' x]
      have hsq : ∀ u v : BitString n, dotSign ℝ u v * dotSign ℝ u v = 1 := fun u v ↦ by
        rw [← sq, dotSign_eq_neg_one_pow, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      calc dotSign ℝ x y' * dotSign ℝ x y * (dotSign ℝ x' y * dotSign ℝ x y) *
            (dotSign ℝ x' y' * dotSign ℝ x' y * (dotSign ℝ x y' * dotSign ℝ x y))
          = (dotSign ℝ x y * dotSign ℝ x y) * (dotSign ℝ x y' * dotSign ℝ x y') *
            (dotSign ℝ x' y * dotSign ℝ x' y) * (dotSign ℝ x y * dotSign ℝ x' y') := by ring
        _ = dotSign ℝ x y * dotSign ℝ x' y' := by rw [hsq, hsq, hsq]; ring
    change 2 * (dotSign ℝ (y' + y) x * dotSign ℝ (x' + x) y * dotSign ℝ (x' + x) (y' + y) *
        signVal (f₀ x') * signVal (g₀ y')) = _
    rw [hphase]
    ring
  rw [hre]
  rw [forrelation_eq_forrelationReal, forrelationReal_eq_sum]
  have hsqrt : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ (3 * n)) = (2 : ℝ) ^ (2 * n) := by
    rw [← Real.sqrt_mul (by positivity), ← pow_add, show n + 3 * n = 2 * n * 2 by omega,
      pow_mul, Real.sqrt_sq (by positivity)]
  have hpow : (2 : ℝ) ^ (2 * n + 1) = 2 * (2 : ℝ) ^ (2 * n) := by rw [pow_succ, mul_comm]
  rw [hpow, ← hsqrt]
  have hne1 : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hne2 : Real.sqrt ((2 : ℝ) ^ (3 * n)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

private lemma expect_affineShiftPair_chi_two {n : ℕ} (f₀ g₀ : BitString n → Bool)
    (u v : BitString (n + 1)) (huv : u ≠ v) :
    ((2 : ℝ) ^ (2 * n + 1))⁻¹ *
        ∑ a : BitString n, ∑ b : BitString n, ∑ s : Bool,
          signVal (pairToOracle (affineShiftPair f₀ g₀ a b s).1
            (affineShiftPair f₀ g₀ a b s).2 u) *
          signVal (pairToOracle (affineShiftPair f₀ g₀ a b s).1
            (affineShiftPair f₀ g₀ a b s).2 v) =
      if u 0 ≠ v 0 then
        dotSign ℝ (Fin.tail u) (Fin.tail v) * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * forrelation f₀ g₀
      else 0 := by
  have hdiff_of_eq0 : u 0 = v 0 → Fin.tail u + Fin.tail v ≠ zeroBits n := by
    intro h0 hsum0
    apply huv
    funext i
    refine Fin.cases h0 (fun j ↦ ?_) i
    have hj := congrFun hsum0 j
    simp only [Pi.add_apply, zeroBits_apply] at hj
    cases hx : Fin.tail u j <;> cases hy : Fin.tail v j
    · simp only [Fin.tail] at hx hy; exact hx.trans hy.symm
    · simp [hx, hy] at hj
    · simp [hx, hy] at hj
    · simp only [Fin.tail] at hx hy; exact hx.trans hy.symm
  rcases hbu : u 0 with _ | _ <;> rcases hbv : v 0 with _ | _
  · have hdiff := hdiff_of_eq0 (hbu.trans hbv.symm)
    simp only [pairToOracle, hbu, hbv, ↓reduceIte, ne_eq, not_true_eq_false, affineShiftPair,
      signVal_xor, signVal_dotBool]
    rw [Finset.sum_eq_zero fun a _ ↦ ?_, mul_zero]
    have hfac :
        ∑ b : BitString n, ∑ s : Bool,
            signVal s * (dotSign ℝ b (Fin.tail u) * signVal (f₀ (Fin.tail u + a))) *
            (signVal s * (dotSign ℝ b (Fin.tail v) * signVal (f₀ (Fin.tail v + a)))) =
          (2 * signVal (f₀ (Fin.tail u + a)) * signVal (f₀ (Fin.tail v + a))) *
            ∑ b : BitString n, dotSign ℝ (Fin.tail u + Fin.tail v) b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Fintype.sum_bool, dotSign_add_left, dotSign_comm ℝ b (Fin.tail u),
        dotSign_comm ℝ b (Fin.tail v)]
      simp only [signVal, ↓reduceIte, Bool.false_eq_true]; ring
    rw [hfac, sum_dotSign]; simp [hdiff]
  · simp only [pairToOracle, hbu, hbv, ↓reduceIte, Bool.true_eq_false, ne_eq, Bool.false_eq_true,
      not_false_eq_true]
    exact expect_affineShiftPair_fg f₀ g₀ (Fin.tail u) (Fin.tail v)
  · simp only [pairToOracle, hbu, hbv, ↓reduceIte, Bool.true_eq_false, ne_eq, not_false_eq_true]
    have hcomm :
        ∑ a : BitString n, ∑ b : BitString n, ∑ s : Bool,
            signVal ((affineShiftPair f₀ g₀ a b s).2 (Fin.tail u)) *
              signVal ((affineShiftPair f₀ g₀ a b s).1 (Fin.tail v)) =
          ∑ a : BitString n, ∑ b : BitString n, ∑ s : Bool,
            signVal ((affineShiftPair f₀ g₀ a b s).1 (Fin.tail v)) *
              signVal ((affineShiftPair f₀ g₀ a b s).2 (Fin.tail u)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm, expect_affineShiftPair_fg f₀ g₀ (Fin.tail v) (Fin.tail u),
      dotSign_comm ℝ (Fin.tail v) (Fin.tail u)]
  · have hdiff := hdiff_of_eq0 (hbu.trans hbv.symm)
    simp only [pairToOracle, hbu, hbv, Bool.true_eq_false, ↓reduceIte, ne_eq, not_true_eq_false,
      affineShiftPair, signVal_xor, signVal_dotBool]
    rw [Finset.sum_comm, Finset.sum_eq_zero fun b _ ↦ ?_, mul_zero]
    have hfac :
        ∑ a : BitString n, ∑ s : Bool,
            signVal s * (dotSign ℝ a (Fin.tail u) * dotSign ℝ a b *
              signVal (g₀ (Fin.tail u + b))) *
            (signVal s * (dotSign ℝ a (Fin.tail v) * dotSign ℝ a b *
              signVal (g₀ (Fin.tail v + b)))) =
          (2 * signVal (g₀ (Fin.tail u + b)) * signVal (g₀ (Fin.tail v + b))) *
            ∑ a : BitString n, dotSign ℝ (Fin.tail u + Fin.tail v) a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hsqab : dotSign ℝ a b ^ 2 = 1 := by
        rw [dotSign_eq_neg_one_pow, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      rw [Fintype.sum_bool, dotSign_add_left, dotSign_comm ℝ a (Fin.tail u),
        dotSign_comm ℝ a (Fin.tail v)]
      simp only [signVal, ↓reduceIte, Bool.false_eq_true]
      linear_combination
        2 * (if g₀ (Fin.tail u + b) = true then (-1 : ℝ) else 1) *
          (if g₀ (Fin.tail v + b) = true then (-1 : ℝ) else 1) *
          dotSign ℝ (Fin.tail u) a * dotSign ℝ (Fin.tail v) a * hsqab
    rw [hfac, sum_dotSign]; simp [hdiff]

/-- **Corollary 1 (Lower bound)** (`cor:F-tight`, `fourier3.tex:86-89`): any single-query IQP
circuit on `(n + 1)` oracle qubits + `w` ancillas that distinguishes `Φ(f, g) ≥ α` (for any
`α ≤ 1 / √2`) from `|Φ(f, g)| ≤ β` with advantage `δ > 0` (acceptance probability `≥ c + δ`
on YES instances and `≤ c` on NO instances, with threshold `c ≥ 0`) must have acceptance set size
`|F| ≥ (δ² / 4) · 2^n` whenever `2^n ≥ 2 / (δ · β²)`. -/
theorem singleQueryIQP_acceptSet_lower_bound {n w : ℕ} (d : BitString (n + 1 + w) → ℂ)
    (hd : ∀ u, ‖d u‖ = 1) (F : Finset (BitString (n + 1 + w)))
    {α β c δ : ℝ} (hα : α ≤ (Real.sqrt 2)⁻¹) (hβ : 0 < β) (hc : 0 ≤ c) (hδ : 0 < δ)
    (hsize : 2 / (δ * β ^ 2) ≤ (2 : ℝ) ^ n)
    (hyes : ∀ f g : BitString n → Bool, α ≤ forrelation f g →
      c + δ ≤ singleQueryIQPProb d hd F (pairToOracle f g))
    (hno : ∀ f g : BitString n → Bool, |forrelation f g| ≤ β →
      singleQueryIQPProb d hd F (pairToOracle f g) ≤ c) :
    (δ ^ 2 / 4) * (2 : ℝ) ^ n ≤ (F.card : ℝ) := by
  let p := singleQueryIQPProb d hd F
  obtain ⟨hdeg, hL1, -, -⟩ := singleQueryIQPProb_fourier_bound d hd F
  obtain ⟨f₀, g₀, hphi0⟩ := exists_high_forrelation_pair n
  let ED : ℝ := ((2 : ℝ) ^ (2 * n + 1))⁻¹ *
    ∑ a : BitString n, ∑ b : BitString n, ∑ s : Bool,
      p (pairToOracle (affineShiftPair f₀ g₀ a b s).1 (affineShiftPair f₀ g₀ a b s).2)
  have hED_ge : c + δ ≤ ED := by
    have hsum : (2 : ℝ) ^ (2 * n + 1) * (c + δ) ≤
        ∑ a : BitString n, ∑ b : BitString n, ∑ s : Bool,
          p (pairToOracle (affineShiftPair f₀ g₀ a b s).1 (affineShiftPair f₀ g₀ a b s).2) := by
      have hcard :
          ∑ _a : BitString n, ∑ _b : BitString n, ∑ _s : Bool, (c + δ) =
            (2 : ℝ) ^ (2 * n + 1) * (c + δ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [show 2 * n + 1 = n + n + 1 by omega, pow_succ, pow_add]
        ring
      rw [← hcard]
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
      refine hyes _ _ ?_
      rw [forrelation_affineShiftPair]
      exact hα.trans hphi0
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * n + 1) := by positivity
    calc c + δ = ((2 : ℝ) ^ (2 * n + 1))⁻¹ * ((2 : ℝ) ^ (2 * n + 1) * (c + δ)) := by field_simp
      _ ≤ ED := mul_le_mul_of_nonneg_left hsum (by positivity)
  let EU : ℝ := fourierCoeff p ∅
  have hEU_eq : EU = ((2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (2 ^ n))⁻¹ *
      ∑ f : BitString n → Bool, ∑ g : BitString n → Bool, p (pairToOracle f g) := by
    rw [show EU = 𝔼 x, p x from fourierCoeff_empty p, Fintype.expect_eq_sum_div_card]
    let ePair : (BitString n → Bool) × (BitString n → Bool) ≃ (BitString (n + 1) → Bool) :=
      ⟨fun fg ↦ pairToOracle fg.1 fg.2,
       fun x ↦ (fun a ↦ x (Fin.cons false a), fun b ↦ x (Fin.cons true b)),
       fun ⟨f, g⟩ ↦ Prod.ext (funext fun a ↦ by simp [pairToOracle])
         (funext fun b ↦ by simp [pairToOracle]),
       fun x ↦ funext fun bx ↦ by
         cases h0 : bx 0
         · simp only [pairToOracle, h0, ↓reduceIte]
           congr 1; funext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; exact h0.symm
         · simp only [pairToOracle, h0, Bool.true_eq_false, ↓reduceIte]
           congr 1; funext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; exact h0.symm⟩
    rw [← ePair.sum_comp, Fintype.sum_prod_type]
    have hcard : (Fintype.card (BitString (n + 1) → Bool) : ℝ) =
        (2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (2 ^ n) := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat]
      rw [pow_succ, mul_two, pow_add]
    rw [hcard, div_eq_inv_mul]
    rfl
  have hp_le_one : ∀ x, p x ≤ 1 := fun x ↦ by
    have hsum1 : iqpAcceptProb (singleQueryPhase d x) (norm_singleQueryPhase hd x) Finset.univ =
        1 := by
      rw [iqpAcceptProb_eq_sum]
      have hsq : ‖iqpState (singleQueryPhase d x) (norm_singleQueryPhase hd x)‖ ^ 2 = 1 := by
        rw [norm_iqpState, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      exact hsq
    rw [← hsum1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun _ _ _ ↦ sq_nonneg _
  have hEU_le : EU ≤ c + (β ^ 2 * (2 : ℝ) ^ n)⁻¹ := by
    rw [hEU_eq]
    have hpt : ∀ f g : BitString n → Bool,
        p (pairToOracle f g) ≤ c + (forrelation f g ^ 2) / β ^ 2 := by
      intro f g
      by_cases hfg : |forrelation f g| ≤ β
      · have h1 := hno f g hfg
        have h2 : 0 ≤ forrelation f g ^ 2 / β ^ 2 := by positivity
        linarith
      · push Not at hfg
        have h1 : 1 ≤ forrelation f g ^ 2 / β ^ 2 := by
          rw [one_le_div (by positivity), ← sq_abs (forrelation f g)]
          nlinarith [abs_nonneg (forrelation f g)]
        have h2 := hp_le_one (pairToOracle f g)
        linarith
    calc ((2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (2 ^ n))⁻¹ *
            ∑ f : BitString n → Bool, ∑ g : BitString n → Bool, p (pairToOracle f g)
        ≤ ((2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (2 ^ n))⁻¹ *
            ∑ f : BitString n → Bool, ∑ g : BitString n → Bool,
              (c + forrelation f g ^ 2 / β ^ 2) := by
          gcongr with f _ g _
          exact hpt f g
      _ = c + (β ^ 2)⁻¹ *
            (((2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (2 ^ n))⁻¹ *
              ∑ f : BitString n → Bool, ∑ g : BitString n → Bool, forrelation f g ^ 2) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            div_eq_inv_mul, ← Finset.mul_sum]
          have hpos : (2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (2 ^ n) ≠ 0 := by positivity
          field_simp
      _ = c + (β ^ 2 * (2 : ℝ) ^ n)⁻¹ := by
          rw [expect_forrelation_sq_uniform n, mul_inv]
  have hdiff_le : ED - EU ≤ (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * Real.sqrt (F.card : ℝ) := by
    let idx (q : (BitString n × BitString n) × Bool) : BitString (n + 1) → Bool :=
      pairToOracle (affineShiftPair f₀ g₀ q.1.1 q.1.2 q.2).1
        (affineShiftPair f₀ g₀ q.1.1 q.1.2 q.2).2
    have hED_idx : ED = ((2 : ℝ) ^ (2 * n + 1))⁻¹ * ∑ q, p (idx q) := by
      simp only [ED, idx, Fintype.sum_prod_type]
    have hED_fourier :
        ED = ∑ S : Finset (BitString (n + 1)),
          fourierCoeff p S * (((2 : ℝ) ^ (2 * n + 1))⁻¹ * ∑ q, chi ℝ S (idx q)) := by
      rw [hED_idx]
      have hsub : ∀ q, p (idx q) = ∑ S : Finset (BitString (n + 1)),
          fourierCoeff p S * chi ℝ S (idx q) := fun q ↦ (sum_fourierCoeff_mul_chi p (idx q)).symm
      simp_rw [hsub]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← Finset.mul_sum]
      ring
    let L2 : Finset (Finset (BitString (n + 1))) := Finset.univ.filter fun S ↦ S.card = 2
    have hED_sub :
        ED - EU = ∑ S ∈ L2,
          fourierCoeff p S * (((2 : ℝ) ^ (2 * n + 1))⁻¹ * ∑ q, chi ℝ S (idx q)) := by
      rw [hED_fourier]
      have hempty :
          fourierCoeff p ∅ * (((2 : ℝ) ^ (2 * n + 1))⁻¹ * ∑ q, chi ℝ ∅ (idx q)) = EU := by
        simp only [chi_empty, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, EU]
        have hpow : (2 : ℝ) ^ n * (2 : ℝ) ^ n * 2 = (2 : ℝ) ^ (2 * n + 1) := by
          rw [show 2 * n + 1 = n + n + 1 by omega, pow_succ, pow_add]
        rw [hpow, inv_mul_cancel₀ (by positivity), mul_one]
      have hnotmem : (∅ : Finset (BitString (n + 1))) ∉ L2 := by simp [L2]
      have hsplit :
          ∑ S : Finset (BitString (n + 1)),
            fourierCoeff p S * (((2 : ℝ) ^ (2 * n + 1))⁻¹ * ∑ q, chi ℝ S (idx q)) =
          EU + ∑ S ∈ L2,
            fourierCoeff p S * (((2 : ℝ) ^ (2 * n + 1))⁻¹ * ∑ q, chi ℝ S (idx q)) := by
        rw [← hempty, ← Finset.sum_insert (f := fun S ↦
          fourierCoeff p S * (((2 : ℝ) ^ (2 * n + 1))⁻¹ * ∑ q, chi ℝ S (idx q))) hnotmem]
        refine (Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_).symm
        simp only [Finset.mem_insert, L2, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or] at hS
        have hSc : S.card = 1 ∨ 2 < S.card := by
          have hne : S.card ≠ 0 := fun h0 ↦ hS.1 (Finset.card_eq_zero.mp h0)
          omega
        rw [hdeg S hSc, zero_mul]
      linarith
    have hterm_bound : ∀ S ∈ L2,
        |fourierCoeff p S * (((2 : ℝ) ^ (2 * n + 1))⁻¹ * ∑ q, chi ℝ S (idx q))| ≤
          (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * |fourierCoeff p S| := by
      intro S hS
      have hcard : S.card = 2 := (Finset.mem_filter.mp hS).2
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      have hchi_pair : ∀ x : BitString (n + 1) → Bool,
          chi ℝ ({u, v} : Finset (BitString (n + 1))) x = signVal (x u) * signVal (x v) := by
        intro x
        rw [chi, Finset.prod_pair huv, neg_one_pow_toNat_eq_signVal, neg_one_pow_toNat_eq_signVal]
      simp_rw [hchi_pair]
      have hsum_eq :
          ((2 : ℝ) ^ (2 * n + 1))⁻¹ * ∑ q, signVal (idx q u) * signVal (idx q v) =
            if u 0 ≠ v 0 then
              dotSign ℝ (Fin.tail u) (Fin.tail v) * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
                forrelation f₀ g₀
            else 0 := by
        simp only [idx, Fintype.sum_prod_type]
        exact expect_affineShiftPair_chi_two f₀ g₀ u v huv
      rw [abs_mul, hsum_eq]
      split_ifs
      · rw [abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt ((2 : ℝ) ^ n))⁻¹)]
        have hds : |dotSign ℝ (Fin.tail u) (Fin.tail v)| = 1 := by simp [dotSign_eq_neg_one_pow]
        rw [hds, one_mul]
        have hphi_le : |forrelation f₀ g₀| ≤ 1 := abs_forrelation_le_one f₀ g₀
        calc |fourierCoeff p {u, v}| * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * |forrelation f₀ g₀|)
            ≤ |fourierCoeff p {u, v}| * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * 1) := by gcongr
          _ = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * |fourierCoeff p {u, v}| := by ring
      · simp only [abs_zero, mul_zero]
        positivity
    calc ED - EU
        ≤ |ED - EU| := le_abs_self _
      _ ≤ ∑ S ∈ L2,
            |fourierCoeff p S * (((2 : ℝ) ^ (2 * n + 1))⁻¹ * ∑ q, chi ℝ S (idx q))| := by
          rw [hED_sub]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ L2, (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * |fourierCoeff p S| :=
          Finset.sum_le_sum hterm_bound
      _ = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * fourierGrowth 2 p := by
          rw [← Finset.mul_sum, fourierGrowth_eq_sum]
      _ ≤ (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * fourierL1 p := by
          gcongr
          exact fourierGrowth_le_fourierL1 2 p
      _ ≤ (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * Real.sqrt (min F.card (2 ^ (n + 1))) := by gcongr
      _ ≤ (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * Real.sqrt (F.card : ℝ) := by
          gcongr
          exact_mod_cast Nat.min_le_left F.card (2 ^ (n + 1))
  have hinv_le : (β ^ 2 * (2 : ℝ) ^ n)⁻¹ ≤ δ / 2 := by
    have hpos1 : (0 : ℝ) < δ * β ^ 2 := by positivity
    have hpos2 : (0 : ℝ) < β ^ 2 * (2 : ℝ) ^ n := by positivity
    have h1 : 2 ≤ (2 : ℝ) ^ n * (δ * β ^ 2) := (div_le_iff₀ hpos1).mp hsize
    rw [inv_le_comm₀ hpos2 (by positivity : (0 : ℝ) < δ / 2)]
    have h2 : (δ / 2)⁻¹ = 2 / δ := by field_simp
    rw [h2, div_le_iff₀ hδ]
    linarith
  have hgap : δ / 2 ≤ (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * Real.sqrt (F.card : ℝ) := by linarith
  have hmul : (δ / 2) * Real.sqrt ((2 : ℝ) ^ n) ≤ Real.sqrt (F.card : ℝ) := by
    have hpos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr (by positivity)
    calc (δ / 2) * Real.sqrt ((2 : ℝ) ^ n)
        ≤ ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * Real.sqrt (F.card : ℝ)) * Real.sqrt ((2 : ℝ) ^ n) := by
          gcongr
      _ = Real.sqrt (F.card : ℝ) := by field_simp
  have hsq : ((δ / 2) * Real.sqrt ((2 : ℝ) ^ n)) ^ 2 ≤ Real.sqrt (F.card : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ δ / 2 by positivity) (Real.sqrt_nonneg ((2 : ℝ) ^ n))]
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  linarith

/-- **Corollary 1 (Tightness witness)** (`cor:F-tight`, `fourier3.tex:88-89`): both Section 3
single-query IQP acceptance sets `F_odd` and `F_even` on `n + 1` qubits have exact cardinality
`|F| = 2^n`. -/
theorem section3_acceptSet_card (n : ℕ) :
    (bentAcceptSet (Finset.univ.filter fun x : BitString n ↦
        hadamardTransformReal sigmaOdd x = 1)).card = 2 ^ n ∧
    (bentAcceptSet (Finset.univ.filter fun x : BitString n ↦
        hadamardTransformReal sigmaEven x = 1)).card = 2 ^ n :=
  ⟨card_bentAcceptSet _, card_bentAcceptSet _⟩

/-! ## Section 5.3: `d`-Query IQP Circuits (`thm:d-query-bound`) -/

/-- Single enlarged-register query phase `y^t_i(x)` (`fourier3.tex:96, 145`): returns `false`
(phase `+1`) when coordinate `i` is inactive (`none`) and `x j` when active on entry `j`. -/
@[expose]
def queryBit {n n' : ℕ} (m : BitString n' → Option (BitString n)) (x : BitString n → Bool)
    (i : BitString n') : Bool :=
  match m i with
  | none => false
  | some j => x j

/-- Reduced support `A_i ⊆ {0, 1}^n` of coordinates appearing an odd number of times across the `d`
queries at enlarged-register state `i` (`fourier3.tex:145-146`). -/
@[expose]
def querySupport {n n' d : ℕ} (wireMap : Fin d → BitString n' → Option (BitString n))
    (i : BitString n') : Finset (BitString n) :=
  Finset.univ.filter fun j ↦ Odd (Finset.univ.filter fun t : Fin d ↦ wireMap t i = some j).card

/-- Each reduced query support has size at most `d`: `|A_i| ≤ d` (`fourier3.tex:147`). -/
theorem card_querySupport_le {n n' d : ℕ} (wireMap : Fin d → BitString n' → Option (BitString n))
    (i : BitString n') :
    (querySupport wireMap i).card ≤ d := by
  let S (t : Fin d) : Finset (BitString n) :=
    match wireMap t i with | none => ∅ | some j => {j}
  have hsub : querySupport wireMap i ⊆ (Finset.univ : Finset (Fin d)).biUnion S := by
    intro j hj
    have hodd := (Finset.mem_filter.mp hj).2
    have hpos : 0 < (Finset.univ.filter fun t : Fin d ↦ wireMap t i = some j).card := by
      rcases hodd with ⟨k, hk⟩
      omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    have hwt : wireMap t i = some j := (Finset.mem_filter.mp ht).2
    refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ?_⟩
    simp [S, hwt]
  calc (querySupport wireMap i).card
      ≤ ((Finset.univ : Finset (Fin d)).biUnion S).card := Finset.card_le_card hsub
    _ ≤ ∑ t : Fin d, (S t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t : Fin d, 1 := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        simp only [S]
        cases wireMap t i <;> simp
    _ = d := by simp

/-- Composed enlarged-register oracle `z_i(x)` of `d` diagonal phase-oracle queries
(`fourier3.tex:123, 146`). -/
@[expose]
def composedOracle {n n' d : ℕ} (wireMap : Fin d → BitString n' → Option (BitString n))
    (x : BitString n → Bool) (i : BitString n') : Bool :=
  parityOn (querySupport wireMap i) x

/-- Pointwise composition identity `z_i(x) = ∏_{t=1}^d y^t_i(x) = χ_{A_i}(x)`
(`fourier3.tex:123, 145-146`). -/
theorem signVal_composedOracle {n n' d : ℕ}
    (wireMap : Fin d → BitString n' → Option (BitString n))
    (x : BitString n → Bool) (i : BitString n') :
    signVal (composedOracle wireMap x i) =
      ∏ t : Fin d, signVal (queryBit (wireMap t) x i) ∧
    signVal (composedOracle wireMap x i) = chi ℝ (querySupport wireMap i) x := by
  have hchi : signVal (composedOracle wireMap x i) = chi ℝ (querySupport wireMap i) x := by
    rw [composedOracle, chi_eq_neg_one_pow_parityOn]
    cases parityOn (querySupport wireMap i) x <;> simp [signVal]
  refine ⟨?_, hchi⟩
  rw [hchi, chi]
  have hprod :
      ∏ t : Fin d, signVal (queryBit (wireMap t) x i) =
        ∏ j : BitString n,
          signVal (x j) ^ (Finset.univ.filter fun t : Fin d ↦ wireMap t i = some j).card := by
    have hsplit :
        ∏ t : Fin d, signVal (queryBit (wireMap t) x i) =
          ∏ t ∈ Finset.univ.filter (fun t : Fin d ↦ (wireMap t i).isSome),
            signVal (queryBit (wireMap t) x i) := by
      refine (Finset.prod_subset (Finset.filter_subset _ _) fun t _ ht ↦ ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      cases hwt : wireMap t i with
      | none => simp [queryBit, hwt, signVal]
      | some j => simp [hwt] at ht
    rw [hsplit]
    have hfib :
        ∏ t ∈ Finset.univ.filter (fun t : Fin d ↦ (wireMap t i).isSome),
            signVal (queryBit (wireMap t) x i) =
          ∏ j : BitString n,
            ∏ t ∈ Finset.univ.filter (fun t : Fin d ↦ wireMap t i = some j),
              signVal (queryBit (wireMap t) x i) := by
      rw [← Finset.prod_biUnion]
      · refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        cases hwt : wireMap t i with
        | none => simp
        | some j => exact ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ rfl⟩
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        have h1 := (Finset.mem_filter.mp ht1).2
        have h2 := (Finset.mem_filter.mp ht2).2
        exact hne (Option.some.inj (h1.symm.trans h2))
    rw [hfib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    calc ∏ t ∈ Finset.univ.filter (fun t : Fin d ↦ wireMap t i = some j),
            signVal (queryBit (wireMap t) x i)
        = ∏ _t ∈ Finset.univ.filter (fun t : Fin d ↦ wireMap t i = some j), signVal (x j) := by
          refine Finset.prod_congr rfl fun t ht ↦ ?_
          have hwt := (Finset.mem_filter.mp ht).2
          simp [queryBit, hwt]
      _ = signVal (x j) ^ (Finset.univ.filter fun t : Fin d ↦ wireMap t i = some j).card := by
          rw [Finset.prod_const]
  rw [hprod]
  have hparity : ∀ j : BitString n,
      signVal (x j) ^ (Finset.univ.filter fun t : Fin d ↦ wireMap t i = some j).card =
        if j ∈ querySupport wireMap i then signVal (x j) else 1 := by
    intro j
    by_cases hj : j ∈ querySupport wireMap i
    · simp only [hj, ↓reduceIte]
      have hodd : Odd (Finset.univ.filter fun t : Fin d ↦ wireMap t i = some j).card :=
        (Finset.mem_filter.mp hj).2
      rcases hodd with ⟨k, hk⟩
      rw [hk, pow_succ, pow_mul]
      have hsq : signVal (x j) ^ 2 = 1 := by cases x j <;> norm_num [signVal]
      rw [hsq, one_pow, one_mul]
    · simp only [hj, ↓reduceIte]
      have heven : Even (Finset.univ.filter fun t : Fin d ↦ wireMap t i = some j).card := by
        rw [querySupport, Finset.mem_filter] at hj
        exact Nat.not_odd_iff_even.mp fun ho ↦ hj ⟨Finset.mem_univ j, ho⟩
      rcases heven with ⟨k, hk⟩
      rw [hk, ← two_mul, pow_mul]
      have hsq : signVal (x j) ^ 2 = 1 := by cases x j <;> norm_num [signVal]
      rw [hsq, one_pow]
  simp_rw [hparity]
  rw [Finset.prod_ite_mem, Finset.univ_inter]
  refine Finset.prod_congr rfl fun j _ ↦ neg_one_pow_toNat_eq_signVal (x j)

/-- Acceptance probability `r(x) = p(z(x))` of a `d`-query IQP circuit on an enlarged register of
`n'` qubits and `w` ancillas with acceptance set `F ⊆ {0, 1}^{n'+w}` (`fourier3.tex:123-141`). -/
@[expose]
noncomputable def dQueryIQPProb {n n' w d : ℕ} (dPhase : BitString (n' + w) → ℂ)
    (hd : ∀ u, ‖dPhase u‖ = 1) (F : Finset (BitString (n' + w)))
    (wireMap : Fin d → BitString n' → Option (BitString n))
    (x : BitString n → Bool) : ℝ :=
  singleQueryIQPProb dPhase hd F (composedOracle wireMap x)

/-- Direct multi-query diagonal phase `D · ∏_{t=1}^d O_{y^t(x)}` equals `singleQueryPhase` on
`composedOracle`, confirming `dQueryIQPProb` equals the exact `d`-query circuit probability
(`fourier3.tex:123`). -/
theorem dQueryIQPProb_eq_direct {n n' w d : ℕ} (dPhase : BitString (n' + w) → ℂ)
    (hd : ∀ u, ‖dPhase u‖ = 1) (F : Finset (BitString (n' + w)))
    (wireMap : Fin d → BitString n' → Option (BitString n)) (x : BitString n → Bool) :
    let directPhase : BitString (n' + w) → ℂ := fun u ↦
      dPhase u * ∏ t : Fin d, (signVal (queryBit (wireMap t) x (u ∘ Fin.castAdd w)) : ℂ)
    have hnorm : ∀ u, ‖directPhase u‖ = 1 := fun u ↦ by
      simp only [directPhase, norm_mul, hd u, one_mul, norm_prod, Complex.norm_real,
        Real.norm_eq_abs, abs_signVal, Finset.prod_const_one]
    dQueryIQPProb dPhase hd F wireMap x = iqpAcceptProb directPhase hnorm F := by
  intro directPhase hnorm
  have hEq : singleQueryPhase dPhase (composedOracle wireMap x) = directPhase := by
    funext u
    simp only [singleQueryPhase, directPhase]
    rw [(signVal_composedOracle wireMap x (u ∘ Fin.castAdd w)).1, Complex.ofReal_prod]
  unfold dQueryIQPProb singleQueryIQPProb
  have hcongr : ∀ {d₁ d₂ : BitString (n' + w) → ℂ} (h₁ : ∀ u, ‖d₁ u‖ = 1)
      (h₂ : ∀ u, ‖d₂ u‖ = 1), d₁ = d₂ → iqpAcceptProb d₁ h₁ F = iqpAcceptProb d₂ h₂ F := by
    intro d₁ d₂ h₁ h₂ heq
    subst heq
    rfl
  exact hcongr _ _ hEq

/-- **Theorem 5** (`thm:d-query-bound`, `fourier3.tex:138-154`): the acceptance probability `r` of
a `d`-query IQP circuit on an enlarged register of `n'` qubits and `w` ancillas with acceptance set
`F` has Fourier degree at most `2d`, satisfies `‖r̂‖₁ ≤ √(min |F| 2^{n'})`, and for every
restriction `ρ` satisfies `L_{1,ℓ}(r_{|ρ}) ≤ √(min |F| 2^{n'})` for all `ℓ` and
`L_{1,ℓ}(r_{|ρ}) = 0` for all `ℓ > 2d`. -/
theorem dQueryIQPProb_fourier_bound {n n' w d : ℕ} (dPhase : BitString (n' + w) → ℂ)
    (hd : ∀ u, ‖dPhase u‖ = 1) (F : Finset (BitString (n' + w)))
    (wireMap : Fin d → BitString n' → Option (BitString n)) :
    (∀ S : Finset (BitString n), 2 * d < S.card →
        fourierCoeff (dQueryIQPProb dPhase hd F wireMap) S = 0) ∧
    fourierL1 (dQueryIQPProb dPhase hd F wireMap) ≤ Real.sqrt (min F.card (2 ^ n')) ∧
    (∀ ρ : Restriction (BitString n), ∀ ℓ : ℕ,
        fourierGrowth ℓ (restrictFun (dQueryIQPProb dPhase hd F wireMap) ρ) ≤
          Real.sqrt (min F.card (2 ^ n'))) ∧
    (∀ ρ : Restriction (BitString n), ∀ ℓ : ℕ, 2 * d < ℓ →
        fourierGrowth ℓ (restrictFun (dQueryIQPProb dPhase hd F wireMap) ρ) = 0) := by
  let p := singleQueryIQPProb dPhase hd F
  let r := dQueryIQPProb dPhase hd F wireMap
  obtain ⟨hp_deg, hp_L1, -, -⟩ := singleQueryIQPProb_fourier_bound dPhase hd F
  let symmSet (T : Finset (BitString n')) : Finset (BitString n) :=
    Finset.univ.filter fun j ↦ Odd (T.filter fun i ↦ j ∈ querySupport wireMap i).card
  have hchi_comp : ∀ (T : Finset (BitString n')) (x : BitString n → Bool),
      chi ℝ T (composedOracle wireMap x) = chi ℝ (symmSet T) x := by
    intro T x
    induction T using Finset.induction_on with
    | empty =>
      have hempty : symmSet ∅ = ∅ := by ext j; simp [symmSet]
      rw [hempty, chi_empty, chi_empty]
    | @insert a T ha ih =>
      have hsymm_ins : symmSet (insert a T) = symmDiff (querySupport wireMap a) (symmSet T) := by
        ext j
        simp only [symmSet, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hja : j ∈ querySupport wireMap a
        · have hcard : ((insert a T).filter fun i ↦ j ∈ querySupport wireMap i).card =
              (T.filter fun i ↦ j ∈ querySupport wireMap i).card + 1 := by
            rw [Finset.filter_insert]
            simp only [hja, ↓reduceIte]
            rw [Finset.card_insert_of_notMem]
            intro hmem
            exact ha (Finset.mem_filter.mp hmem).1
          rw [hcard, Nat.odd_add_one]
          simp [hja, Nat.not_odd_iff_even]
        · have hcard : ((insert a T).filter fun i ↦ j ∈ querySupport wireMap i).card =
              (T.filter fun i ↦ j ∈ querySupport wireMap i).card := by
            rw [Finset.filter_insert]
            simp only [hja, ↓reduceIte]
          rw [hcard]
          simp [hja]
      have hsing : chi ℝ ({a} : Finset (BitString n')) (composedOracle wireMap x) =
          signVal (composedOracle wireMap x a) := by
        simp [chi, neg_one_pow_toNat_eq_signVal]
      rw [hsymm_ins, ← chi_mul_chi, ← ih, ← (signVal_composedOracle wireMap x a).2, ← hsing,
        ← chi_union (Finset.disjoint_singleton_left.mpr ha)]
      rfl
  have hcard_symm : ∀ T : Finset (BitString n'), (symmSet T).card ≤ T.card * d := by
    intro T
    have hsub : symmSet T ⊆ T.biUnion (querySupport wireMap) := by
      intro j hj
      have hodd := (Finset.mem_filter.mp hj).2
      have hpos : 0 < (T.filter fun i ↦ j ∈ querySupport wireMap i).card := by
        rcases hodd with ⟨k, hk⟩
        omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact Finset.mem_biUnion.mpr ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
    calc (symmSet T).card
        ≤ (T.biUnion (querySupport wireMap)).card := Finset.card_le_card hsub
      _ ≤ ∑ i ∈ T, (querySupport wireMap i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ T, d := Finset.sum_le_sum fun i _ ↦ card_querySupport_le wireMap i
      _ = T.card * d := by simp
  have hr_eq : r = fun x ↦ ∑ T : Finset (BitString n'), fourierCoeff p T * chi ℝ (symmSet T) x := by
    funext x
    change p (composedOracle wireMap x) = _
    rw [← sum_fourierCoeff_mul_chi p (composedOracle wireMap x)]
    refine Finset.sum_congr rfl fun T _ ↦ by rw [hchi_comp T x]
  have hr_coeff : ∀ S : Finset (BitString n),
      fourierCoeff r S =
        ∑ T : Finset (BitString n'), if symmSet T = S then fourierCoeff p T else 0 := by
    intro S
    rw [hr_eq, fourierCoeff_sum_mul]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [fourierCoeff_chi]
    split_ifs <;> ring
  have hr_deg : ∀ S : Finset (BitString n), 2 * d < S.card → fourierCoeff r S = 0 := by
    intro S hS
    rw [hr_coeff S]
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    split_ifs with hTS
    · have hTcard : 2 < T.card := by
        have hle := hcard_symm T
        rw [hTS] at hle
        by_contra hle2
        push Not at hle2
        have : T.card * d ≤ 2 * d := Nat.mul_le_mul_right d hle2
        omega
      exact hp_deg T (Or.inr hTcard)
    · rfl
  have hr_L1 : fourierL1 r ≤ Real.sqrt (min F.card (2 ^ n')) := by
    calc fourierL1 r
        = ∑ S : Finset (BitString n), |fourierCoeff r S| := rfl
      _ ≤ ∑ S : Finset (BitString n),
            ∑ T : Finset (BitString n'), if symmSet T = S then |fourierCoeff p T| else 0 := by
          refine Finset.sum_le_sum fun S _ ↦ ?_
          rw [hr_coeff S]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun T _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ T : Finset (BitString n'), |fourierCoeff p T| := by
          rw [Finset.sum_comm]
          simp
      _ = fourierL1 p := rfl
      _ ≤ Real.sqrt (min F.card (2 ^ n')) := hp_L1
  refine ⟨hr_deg, hr_L1, ?_, ?_⟩
  · intro ρ ℓ
    exact (fourierGrowth_restrictFun_le ℓ r ρ).trans hr_L1
  · intro ρ ℓ hℓ
    exact fourierGrowth_restrictFun_eq_zero_of_gt hr_deg ρ hℓ

/-- Worst-case `d`-parallel corollary (`fourier3.tex:156`): when the enlarged register has size
`n' ≤ n · d`, every restriction `ρ` and every level `ℓ` satisfy
`L_{1,ℓ}(r_{|ρ}) ≤ √(min |F| 2^{nd})`. -/
theorem dQueryIQPProb_fourier_bound_parallel {n n' w d : ℕ} (hn' : n' ≤ n * d)
    (dPhase : BitString (n' + w) → ℂ) (hd : ∀ u, ‖dPhase u‖ = 1)
    (F : Finset (BitString (n' + w))) (wireMap : Fin d → BitString n' → Option (BitString n))
    (ρ : Restriction (BitString n)) (ℓ : ℕ) :
    fourierGrowth ℓ (restrictFun (dQueryIQPProb dPhase hd F wireMap) ρ) ≤
      Real.sqrt (min F.card (2 ^ (n * d))) := by
  have h := (dQueryIQPProb_fourier_bound dPhase hd F wireMap).2.2.1 ρ ℓ
  refine h.trans (Real.sqrt_le_sqrt ?_)
  exact min_le_min_left (F.card : ℝ)
    (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn')

end Papers.arxiv_2604_15248
