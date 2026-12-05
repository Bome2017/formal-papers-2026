module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiheng Zhang, Jingwei Hu, "A Reduced-Order
   Model for the High-Field Vlasov-Poisson-Fokker-Planck System Based on a Micro-Macro
   Decomposition", arXiv:2610.25569v1, https://arxiv.org/abs/2610.25569. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevL2

/-!
# Affine Chebyshev Interpolation and Spectral Convergence of Field Maps

Formalization of the affine Chebyshev polynomial expansion ( in
Section 3.2, ) of Shiheng Zhang and Jingwei Hu, *A Reduced-Order Model
for the High-Field Vlasov--Poisson--Fokker--Planck System Based on a Micro--Macro Decomposition*
(`main_final.tex`, `arXiv:2610.25569v1`), together with
Bernstein-ellipse $O(\rho^{-K})$ spectral convergence bounds for general analytic maps and
Maxwellian Gaussian sums.

## Main declarations (`namespace Papers.arxiv_2610_25569`)

- **Affine rescaling and three-term recurrence (`eq:h_cheby_new`)**: `chebyshevScale`,
  `chebyshevScale_mem_Icc_iff`, `chebyshevScale_affineChebyshevZeroNode`,
  `chebyshevUnscale`, `chebyshevUnscale_mem_Icc`, `chebyshevRecurrenceEval`,
  `chebyshevRecurrenceEval_eq_eval_T`.
- **Affine Chebyshev interpolant and series (`eq:h_cheby_new`)**: `chebyshevFieldMapApprox`,
  `chebyshevFieldMapApprox_mem_degreeLE`, `eval_chebyshevFieldMapApprox_node`,
  `integral_eval_chebyshevFieldMapApprox_sq_le`, `chebyshevFieldMapCoeff`,
  `evalChebyshevFieldMapSeries`, `eval_chebyshevFieldMapApprox_eq_series`.
- **Bernstein-ellipse spectral convergence**: `bernsteinEllipseOn`,
  `mem_bernsteinEllipseOn_iff`, `abs_im_le_of_mem_bernsteinEllipseOn`,
  `eval_chebyshevFieldMapApprox_eq_chebyshevZeroProjector`,
  `abs_eval_chebyshevFieldMapApprox_sub_le_of_bernsteinEllipse`,
  `abs_eval_chebyshevFieldMapApprox_sub_le_of_gaussianSum`,
  `abs_eval_chebyshevFieldMapApprox_sub_le_of_derivGaussianSum`.
- **Concrete witness**: `chebyshevFieldMapApprox_exp_witness`.

## Source correspondence

Coverage of `main_final.tex`:
- Section 3.2 (, lines 230–237), : affine
  rescaling $s(E)$, three-term Chebyshev evaluation, degree-$K$ expansion coefficients and
  interpolant identity, and spectral convergence on Bernstein ellipses for the Gaussian and
  field-derivative Gaussian field-map forms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25569

open scoped BigOperators Polynomial

section AffineRescalingAndRecurrence

/-- Affine rescaling $s(E) = \frac{2E - (E_{\min} + E_{\max})}{E_{\max} - E_{\min}}$ mapping
$[E_{\min}, E_{\max}]$ onto $[-1, 1]$ (`eq:h_cheby_new`). -/
noncomputable def chebyshevScale (eMin eMax e : ℝ) : ℝ :=
  (2 * e - (eMin + eMax)) / (eMax - eMin)

/-- Unfolded definition of `chebyshevScale`. -/
theorem chebyshevScale_def (eMin eMax e : ℝ) :
    chebyshevScale eMin eMax e = (2 * e - (eMin + eMax)) / (eMax - eMin) := rfl

/-- Interval correspondence: $E \in [E_{\min}, E_{\max}]$ iff $s(E) \in [-1, 1]$. -/
theorem chebyshevScale_mem_Icc_iff {eMin eMax : ℝ} (he : eMin < eMax) (e : ℝ) :
    e ∈ Set.Icc eMin eMax ↔ chebyshevScale eMin eMax e ∈ Set.Icc (-1 : ℝ) 1 := by
  have hden : 0 < eMax - eMin := sub_pos.mpr he
  rw [chebyshevScale_def, Set.mem_Icc, Set.mem_Icc, le_div_iff₀ hden, div_le_iff₀ hden]
  constructor <;> intro h <;> constructor <;> linarith

/-- `chebyshevScale` maps `affineChebyshevZeroNode` back to `chebyshevZeroNode`. -/
@[simp, grind =]
theorem chebyshevScale_affineChebyshevZeroNode {eMin eMax : ℝ} (he : eMin < eMax) (K : ℕ)
    (j : Fin (K + 1)) :
    chebyshevScale eMin eMax (Polynomial.Chebyshev.affineChebyshevZeroNode eMin eMax K j) =
      Polynomial.Chebyshev.chebyshevZeroNode K j := by
  have hden : eMax - eMin ≠ 0 := (sub_pos.mpr he).ne'
  rw [chebyshevScale_def, Polynomial.Chebyshev.affineChebyshevZeroNode_def]
  field_simp [hden]; ring

/-- Inverse affine rescaling $s \mapsto \frac{(E_{\min} + E_{\max}) + (E_{\max} - E_{\min}) s}{2}$
from $[-1, 1]$ onto $[E_{\min}, E_{\max}]$. -/
noncomputable def chebyshevUnscale (eMin eMax s : ℝ) : ℝ :=
  ((eMin + eMax) + (eMax - eMin) * s) / 2

/-- Unfolded definition of `chebyshevUnscale`. -/
theorem chebyshevUnscale_def (eMin eMax s : ℝ) :
    chebyshevUnscale eMin eMax s = ((eMin + eMax) + (eMax - eMin) * s) / 2 := rfl

/-- Left-inverse identity for `chebyshevScale` on `chebyshevUnscale`. -/
@[simp, grind =]
theorem chebyshevScale_chebyshevUnscale {eMin eMax : ℝ} (he : eMin < eMax) (s : ℝ) :
    chebyshevScale eMin eMax (chebyshevUnscale eMin eMax s) = s := by
  have hden : eMax - eMin ≠ 0 := (sub_pos.mpr he).ne'
  rw [chebyshevScale_def, chebyshevUnscale_def]
  field_simp [hden]; ring

/-- Right-inverse identity for `chebyshevUnscale` on `chebyshevScale`. -/
@[simp, grind =]
theorem chebyshevUnscale_chebyshevScale {eMin eMax : ℝ} (he : eMin < eMax) (e : ℝ) :
    chebyshevUnscale eMin eMax (chebyshevScale eMin eMax e) = e := by
  have hden : eMax - eMin ≠ 0 := (sub_pos.mpr he).ne'
  rw [chebyshevUnscale_def, chebyshevScale_def]
  field_simp [hden]; ring

/-- `chebyshevUnscale` maps $[-1, 1]$ into $[E_{\min}, E_{\max}]$. -/
theorem chebyshevUnscale_mem_Icc {eMin eMax : ℝ} (he : eMin < eMax) {s : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    chebyshevUnscale eMin eMax s ∈ Set.Icc eMin eMax := by
  rw [chebyshevScale_mem_Icc_iff he, chebyshevScale_chebyshevUnscale he]
  exact hs

/-- `chebyshevUnscale` sends `chebyshevZeroNode` to `affineChebyshevZeroNode`. -/
@[simp, grind =]
theorem chebyshevUnscale_chebyshevZeroNode (eMin eMax : ℝ) (K : ℕ) (j : Fin (K + 1)) :
    chebyshevUnscale eMin eMax (Polynomial.Chebyshev.chebyshevZeroNode K j) =
      Polynomial.Chebyshev.affineChebyshevZeroNode eMin eMax K j := rfl

/-- Three-term Chebyshev evaluation recurrence $\mathcal{T}_0(s) = 1$, $\mathcal{T}_1(s) = s$,
$\mathcal{T}_{k+2}(s) = 2s\,\mathcal{T}_{k+1}(s) - \mathcal{T}_k(s)$ (`eq:h_cheby_new`). -/
def chebyshevRecurrenceEval (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => s
  | k + 2 => 2 * s * chebyshevRecurrenceEval s (k + 1) - chebyshevRecurrenceEval s k

@[simp, grind =]
theorem chebyshevRecurrenceEval_zero (s : ℝ) : chebyshevRecurrenceEval s 0 = 1 := rfl

@[simp, grind =]
theorem chebyshevRecurrenceEval_one (s : ℝ) : chebyshevRecurrenceEval s 1 = s := rfl

@[simp, grind =]
theorem chebyshevRecurrenceEval_add_two (s : ℝ) (k : ℕ) :
    chebyshevRecurrenceEval s (k + 2) =
      2 * s * chebyshevRecurrenceEval s (k + 1) - chebyshevRecurrenceEval s k := rfl

/-- Alignment between `chebyshevRecurrenceEval` and `Polynomial.Chebyshev.T`. -/
theorem chebyshevRecurrenceEval_eq_eval_T (s : ℝ) (k : ℕ) :
    chebyshevRecurrenceEval s k = (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval s := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [chebyshevRecurrenceEval_add_two, ih0, ih1]
    push_cast
    rw [Polynomial.Chebyshev.T_add_two]
    simp

end AffineRescalingAndRecurrence

section InterpolantAndSeries

/-- Degree-$K$ affine Chebyshev polynomial interpolant of `f : ℝ → ℝ` on `[eMin, eMax]`
(`eq:h_cheby_new`). -/
noncomputable def chebyshevFieldMapApprox (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (f : ℝ → ℝ) : ℝ[X] :=
  Polynomial.Chebyshev.affineChebyshevInterpolant eMin eMax he K
    (fun j : Fin (K + 1) ↦ f (Polynomial.Chebyshev.affineChebyshevZeroNode eMin eMax K j))

/-- Unfolded definition of `chebyshevFieldMapApprox`. -/
theorem chebyshevFieldMapApprox_def (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ) (f : ℝ → ℝ) :
    chebyshevFieldMapApprox eMin eMax he K f =
      Polynomial.Chebyshev.affineChebyshevInterpolant eMin eMax he K
        (fun j : Fin (K + 1) ↦
          f (Polynomial.Chebyshev.affineChebyshevZeroNode eMin eMax K j)) := rfl

private lemma natDegree_chebyshevFieldMapApprox_le (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (f : ℝ → ℝ) :
    (chebyshevFieldMapApprox eMin eMax he K f).natDegree ≤ K :=
  Polynomial.Chebyshev.natDegree_affineChebyshevInterpolant_le eMin eMax he K _

/-- Degree membership `chebyshevFieldMapApprox eMin eMax he K f ∈ Polynomial.degreeLE ℝ K`. -/
theorem chebyshevFieldMapApprox_mem_degreeLE (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (f : ℝ → ℝ) :
    chebyshevFieldMapApprox eMin eMax he K f ∈ Polynomial.degreeLE ℝ K :=
  Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_natDegree.trans
    (WithBot.coe_le_coe.mpr (natDegree_chebyshevFieldMapApprox_le eMin eMax he K f)))

/-- Exact nodal interpolation of `chebyshevFieldMapApprox` at the $(K + 1)$ affine
Chebyshev zero nodes. -/
@[simp, grind =]
theorem eval_chebyshevFieldMapApprox_node (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (f : ℝ → ℝ) (j : Fin (K + 1)) :
    (chebyshevFieldMapApprox eMin eMax he K f).eval
        (Polynomial.Chebyshev.affineChebyshevZeroNode eMin eMax K j) =
      f (Polynomial.Chebyshev.affineChebyshevZeroNode eMin eMax K j) :=
  Polynomial.Chebyshev.eval_affineChebyshevZeroNode eMin eMax he K _ j

/-- $L^2([E_{\min}, E_{\max}])$ stability inequality for `chebyshevFieldMapApprox`. -/
theorem integral_eval_chebyshevFieldMapApprox_sq_le (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (f : ℝ → ℝ) :
    ∫ e in eMin..eMax, ((chebyshevFieldMapApprox eMin eMax he K f).eval e) ^ 2 ≤
      (Real.pi * (eMax - eMin) / (2 * (K + 1 : ℝ))) *
        ∑ j : Fin (K + 1),
          (f (Polynomial.Chebyshev.affineChebyshevZeroNode eMin eMax K j)) ^ 2 :=
  Polynomial.Chebyshev.integral_eval_affineChebyshevInterpolant_sq_le eMin eMax he K _

/-- Discrete Chebyshev expansion coefficient $\hat{f}_k$ (`eq:h_cheby_new`). -/
noncomputable def chebyshevFieldMapCoeff (eMin eMax : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (k : Fin (K + 1)) : ℝ :=
  ((if k.val = 0 then (1 : ℝ) else 2) / (K + 1 : ℝ)) *
    ∑ j : Fin (K + 1),
      f (Polynomial.Chebyshev.affineChebyshevZeroNode eMin eMax K j) *
        chebyshevRecurrenceEval (Polynomial.Chebyshev.chebyshevZeroNode K j) k.val

/-- Unfolded definition of `chebyshevFieldMapCoeff`. -/
theorem chebyshevFieldMapCoeff_def (eMin eMax : ℝ) (K : ℕ) (f : ℝ → ℝ) (k : Fin (K + 1)) :
    chebyshevFieldMapCoeff eMin eMax K f k =
      ((if k.val = 0 then (1 : ℝ) else 2) / (K + 1 : ℝ)) *
        ∑ j : Fin (K + 1),
          f (Polynomial.Chebyshev.affineChebyshevZeroNode eMin eMax K j) *
            chebyshevRecurrenceEval (Polynomial.Chebyshev.chebyshevZeroNode K j) k.val := rfl

/-- Scaled Chebyshev series $\sum_{k=0}^K \hat{f}_k\,\mathcal{T}_k(s(E))$ (`eq:h_cheby_new`). -/
noncomputable def evalChebyshevFieldMapSeries (eMin eMax : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (e : ℝ) : ℝ :=
  ∑ k : Fin (K + 1),
    chebyshevFieldMapCoeff eMin eMax K f k *
      chebyshevRecurrenceEval (chebyshevScale eMin eMax e) k.val

/-- Unfolded definition of `evalChebyshevFieldMapSeries`. -/
theorem evalChebyshevFieldMapSeries_def (eMin eMax : ℝ) (K : ℕ) (f : ℝ → ℝ) (e : ℝ) :
    evalChebyshevFieldMapSeries eMin eMax K f e =
      ∑ k : Fin (K + 1), chebyshevFieldMapCoeff eMin eMax K f k *
        chebyshevRecurrenceEval (chebyshevScale eMin eMax e) k.val := rfl

private lemma sum_eval_T_chebyshevZeroNode_mul (K : ℕ) (m k : Fin (K + 1)) :
    ∑ j : Fin (K + 1),
        (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (Polynomial.Chebyshev.chebyshevZeroNode K j) *
          (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (Polynomial.Chebyshev.chebyshevZeroNode K j) =
      if m = k then (K + 1 : ℝ) / (if k.val = 0 then 1 else 2) else 0 := by
  have hprod : ∀ j : Fin (K + 1),
      2 * ((Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (Polynomial.Chebyshev.chebyshevZeroNode K j) *
          (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (Polynomial.Chebyshev.chebyshevZeroNode K j)) =
        (Polynomial.Chebyshev.T ℝ (((m.val + k.val : ℕ) : ℤ))).eval
            (Polynomial.Chebyshev.chebyshevZeroNode K j) +
          (Polynomial.Chebyshev.T ℝ (((m : ℤ) - (k : ℤ)).natAbs : ℤ)).eval
            (Polynomial.Chebyshev.chebyshevZeroNode K j) := fun j ↦ by
    have hT := congrArg (Polynomial.eval (Polynomial.Chebyshev.chebyshevZeroNode K j))
      (Polynomial.Chebyshev.T_mul_T ℝ (m : ℤ) (k : ℤ))
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add] at hT
    rw [mul_assoc] at hT
    rw [hT, Polynomial.Chebyshev.T_natAbs]; push_cast; rfl
  have hsum2 :
      2 * ∑ j : Fin (K + 1),
          (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (Polynomial.Chebyshev.chebyshevZeroNode K j) *
            (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval
              (Polynomial.Chebyshev.chebyshevZeroNode K j) =
        (if m.val + k.val = 0 then (K + 1 : ℝ) else 0) +
          (if ((m : ℤ) - (k : ℤ)).natAbs = 0 then (K + 1 : ℝ) else 0) := by
    rw [Finset.mul_sum]; simp_rw [hprod]
    rw [Finset.sum_add_distrib,
      Polynomial.Chebyshev.sum_eval_T_chebyshevZeroNode K (k := m.val + k.val) (by omega),
      Polynomial.Chebyshev.sum_eval_T_chebyshevZeroNode K
        (k := ((m : ℤ) - (k : ℤ)).natAbs) (by omega)]
  have hnat0 : ((m : ℤ) - (k : ℤ)).natAbs = 0 ↔ m = k := by
    rw [Int.natAbs_eq_zero, sub_eq_zero, Int.ofNat_inj, Fin.ext_iff]
  have hadd0 : m.val + k.val = 0 ↔ m = k ∧ k.val = 0 := by
    constructor
    · intro h; exact ⟨Fin.ext (by omega), by omega⟩
    · rintro ⟨rfl, hk0⟩; omega
  by_cases hmk : m = k
  · subst hmk
    have hsub : ((m : ℤ) - (m : ℤ)).natAbs = 0 := by simp
    simp only [↓reduceIte, hsub] at hsum2 ⊢
    by_cases hk0 : m.val = 0
    · simp only [↓reduceIte, hk0] at hsum2; simp only [hk0, ↓reduceIte, div_one]; linarith
    · have hadd : m.val + m.val ≠ 0 := by omega
      simp only [hadd, ↓reduceIte, hk0, zero_add] at hsum2 ⊢; linarith
  · have hadd : m.val + k.val ≠ 0 := fun h ↦ hmk (hadd0.mp h).1
    have hsub : ((m : ℤ) - (k : ℤ)).natAbs ≠ 0 := fun h ↦ hmk (hnat0.mp h)
    simp only [hadd, hsub, ↓reduceIte, hmk, add_zero] at hsum2 ⊢; linarith

private noncomputable def scaledInterpolantPoly (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (f : ℝ → ℝ) : ℝ[X] :=
  (chebyshevFieldMapApprox eMin eMax he K f).comp
    (Polynomial.C ((eMin + eMax) / 2) + Polynomial.C ((eMax - eMin) / 2) * Polynomial.X)

private lemma natDegree_scaledInterpolantPoly_le (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (f : ℝ → ℝ) :
    (scaledInterpolantPoly eMin eMax he K f).natDegree ≤ K := by
  let invScalePoly : ℝ[X] :=
    Polynomial.C ((eMin + eMax) / 2) + Polynomial.C ((eMax - eMin) / 2) * Polynomial.X
  have hinv_deg : invScalePoly.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1)
      ((Polynomial.natDegree_mul_le).trans
        (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])))
  exact (Polynomial.natDegree_comp_le).trans
    ((Nat.mul_le_mul (natDegree_chebyshevFieldMapApprox_le eMin eMax he K f) hinv_deg).trans_eq
      (mul_one K))

private lemma eval_scaledInterpolantPoly (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (f : ℝ → ℝ) (s : ℝ) :
    (scaledInterpolantPoly eMin eMax he K f).eval s =
      (chebyshevFieldMapApprox eMin eMax he K f).eval (chebyshevUnscale eMin eMax s) := by
  simp only [scaledInterpolantPoly, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, chebyshevUnscale_def]
  ring_nf

/-- Exact agreement between `chebyshevFieldMapApprox` and `evalChebyshevFieldMapSeries`
(`eq:h_cheby_new`). -/
theorem eval_chebyshevFieldMapApprox_eq_series (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (f : ℝ → ℝ) (e : ℝ) :
    (chebyshevFieldMapApprox eMin eMax he K f).eval e =
      evalChebyshevFieldMapSeries eMin eMax K f e := by
  let pScaled : ℝ[X] := scaledInterpolantPoly eMin eMax he K f
  have hpScaled_mem : pScaled ∈ Polynomial.degreeLE ℝ (K : WithBot ℕ) :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
      (natDegree_scaledInterpolantPoly_le eMin eMax he K f)))
  have hunit : ∀ i ≤ K, IsUnit ((Polynomial.Chebyshev.chebyshevTSequence ℝ) i).leadingCoeff := by
    intro i _; change IsUnit (Polynomial.Chebyshev.T ℝ i).leadingCoeff
    rw [Polynomial.Chebyshev.leadingCoeff_T]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  rw [← Polynomial.Sequence.span_degreeLE (Polynomial.Chebyshev.chebyshevTSequence ℝ) hunit,
    show Set.Iic K = ↑(Finset.range (K + 1)) by ext i; simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hpScaled_mem
  obtain ⟨d, hd_eq⟩ := hpScaled_mem
  have hp_expand : ∀ s : ℝ, pScaled.eval s =
      ∑ m : Fin (K + 1), d m * (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval s := fun s ↦ by
    rw [← hd_eq, Polynomial.eval_finsetSum, Fin.sum_univ_eq_sum_range
      (fun m ↦ d m * (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval s) (K + 1)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change (d m • Polynomial.Chebyshev.T ℝ m).eval s = _; simp
  have hf_node : ∀ j : Fin (K + 1),
      f (Polynomial.Chebyshev.affineChebyshevZeroNode eMin eMax K j) =
        ∑ m : Fin (K + 1), d m *
          (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval
            (Polynomial.Chebyshev.chebyshevZeroNode K j) := fun j ↦ by
    have h1 := eval_chebyshevFieldMapApprox_node eMin eMax he K f j
    have h2 : pScaled.eval (Polynomial.Chebyshev.chebyshevZeroNode K j) =
        (chebyshevFieldMapApprox eMin eMax he K f).eval
          (Polynomial.Chebyshev.affineChebyshevZeroNode eMin eMax K j) := by
      rw [eval_scaledInterpolantPoly, chebyshevUnscale_chebyshevZeroNode]
    rw [← h1, ← h2, hp_expand]
  have hcoeff_eq : ∀ k : Fin (K + 1), chebyshevFieldMapCoeff eMin eMax K f k = d k := fun k ↦ by
    rw [chebyshevFieldMapCoeff_def]
    simp_rw [hf_node, chebyshevRecurrenceEval_eq_eval_T, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hK_ne : (K + 1 : ℝ) ≠ 0 := by positivity
    have hif_ne : (if k.val = 0 then (1 : ℝ) else 2) ≠ 0 := by split_ifs <;> norm_num
    refine (Finset.sum_eq_single k ?_ ?_).trans ?_
    · intro m _ hm; simp_rw [mul_assoc]
      rw [← Finset.mul_sum, sum_eval_T_chebyshevZeroNode_mul]; simp [hm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
    · simp_rw [mul_assoc]; rw [← Finset.mul_sum, sum_eval_T_chebyshevZeroNode_mul]
      simp only [↓reduceIte]; field_simp [hK_ne, hif_ne]
  have hp_eq : (chebyshevFieldMapApprox eMin eMax he K f).eval e =
      pScaled.eval (chebyshevScale eMin eMax e) := by
    rw [eval_scaledInterpolantPoly, chebyshevUnscale_chebyshevScale he e]
  rw [hp_eq, hp_expand, evalChebyshevFieldMapSeries_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hcoeff_eq k, chebyshevRecurrenceEval_eq_eval_T]

end InterpolantAndSeries

section SpectralConvergence

/-- Affine-transplanted open Bernstein ellipse on $[e_{\min}, e_{\max}]$ with parameter $\rho$:
the complex preimage under $z \mapsto \frac{2z - (e_{\min} + e_{\max})}{e_{\max} - e_{\min}}$ of
`Complex.bernsteinEllipse ρ`. -/
noncomputable def bernsteinEllipseOn (eMin eMax ρ : ℝ) : Set ℂ :=
  {z : ℂ | ((2 * z - ((eMin + eMax : ℝ) : ℂ)) / ((eMax - eMin : ℝ) : ℂ)) ∈
    Complex.bernsteinEllipse ρ}

/-- Unfolded definition of `bernsteinEllipseOn`. -/
theorem bernsteinEllipseOn_def (eMin eMax ρ : ℝ) :
    bernsteinEllipseOn eMin eMax ρ =
      {z : ℂ | ((2 * z - ((eMin + eMax : ℝ) : ℂ)) / ((eMax - eMin : ℝ) : ℂ)) ∈
        Complex.bernsteinEllipse ρ} := rfl

/-- Rescaling characterization of membership in `bernsteinEllipseOn`. -/
theorem mem_bernsteinEllipseOn_iff {eMin eMax ρ : ℝ} (he : eMin < eMax) (w : ℂ) :
    (((eMin + eMax : ℝ) : ℂ) + ((eMax - eMin : ℝ) : ℂ) * w) / 2 ∈
        bernsteinEllipseOn eMin eMax ρ ↔
      w ∈ Complex.bernsteinEllipse ρ := by
  have hden : ((eMax - eMin : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr he).ne'
  rw [bernsteinEllipseOn_def, Set.mem_ofPred_eq]
  have heq : (2 * ((((eMin + eMax : ℝ) : ℂ) + ((eMax - eMin : ℝ) : ℂ) * w) / 2) -
      ((eMin + eMax : ℝ) : ℂ)) / ((eMax - eMin : ℝ) : ℂ) = w := by
    field_simp [hden]; ring
  rw [heq]

/-- Imaginary-part bound for points inside `bernsteinEllipseOn eMin eMax ρ` ($\rho > 1$):
$|\mathrm{Im}\,z| \le \frac{e_{\max} - e_{\min}}{2} b_\rho$. -/
theorem abs_im_le_of_mem_bernsteinEllipseOn {eMin eMax ρ : ℝ} (he : eMin < eMax) (hρ : 1 < ρ)
    {z : ℂ} (hz : z ∈ bernsteinEllipseOn eMin eMax ρ) :
    |z.im| ≤ ((eMax - eMin) / 2) * Complex.bernsteinSemiMinor ρ := by
  set d : ℝ := eMax - eMin
  have hd : 0 < d := sub_pos.mpr he
  set w : ℂ := (2 * z - ((eMin + eMax : ℝ) : ℂ)) / (d : ℂ)
  have hw_ell : w ∈ Complex.bernsteinEllipse ρ := hz
  rw [Complex.mem_bernsteinEllipse_iff hρ] at hw_ell
  have hb_pos : 0 < Complex.bernsteinSemiMinor ρ := Complex.bernsteinSemiMinor_pos hρ
  have hw_im_sq : (w.im / Complex.bernsteinSemiMinor ρ) ^ 2 < 1 := by
    nlinarith [sq_nonneg (w.re / Complex.bernsteinSemiMajor ρ)]
  have hw_abs : |w.im| ≤ Complex.bernsteinSemiMinor ρ := by
    have hsq : w.im ^ 2 < (Complex.bernsteinSemiMinor ρ) ^ 2 := by
      rw [div_pow, div_lt_one (sq_pos_of_pos hb_pos)] at hw_im_sq
      exact hw_im_sq
    rw [sq_lt_sq, abs_of_pos hb_pos] at hsq
    exact hsq.le
  have hw_im_eq : w.im = 2 * z.im / d := by
    dsimp only [w]
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero,
      Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
  rw [hw_im_eq, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hd] at hw_abs
  rw [div_le_iff₀ hd] at hw_abs
  linarith

/-- Identification between `chebyshevFieldMapApprox` on `[eMin, eMax]` and the canonical
`Polynomial.Chebyshev.chebyshevZeroProjector` on `[-1, 1]` for continuous functions. -/
theorem eval_chebyshevFieldMapApprox_eq_chebyshevZeroProjector (eMin eMax : ℝ) (he : eMin < eMax)
    (K : ℕ) (f : C(Set.Icc eMin eMax, ℝ)) (x : Set.Icc (-1 : ℝ) 1) :
    let g : ℝ → ℝ := fun e ↦ if h : e ∈ Set.Icc eMin eMax then f ⟨e, h⟩ else 0
    let fCirc : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
      ⟨fun y ↦ f ⟨chebyshevUnscale eMin eMax y.1, chebyshevUnscale_mem_Icc he y.2⟩,
        f.continuous.comp (Continuous.subtype_mk
          ((continuous_const.add (continuous_const.mul continuous_subtype_val)).div_const 2) _)⟩
    (chebyshevFieldMapApprox eMin eMax he K g).eval (chebyshevUnscale eMin eMax x.1) =
      Polynomial.Chebyshev.chebyshevZeroProjector K fCirc x := by
  intro g fCirc
  let pScaled : ℝ[X] := scaledInterpolantPoly eMin eMax he K g
  let nodes := Polynomial.Chebyshev.chebyshevZeroNode K
  let hmem := Polynomial.Chebyshev.chebyshevZeroNode_mem_Icc K
  let hinj := Polynomial.Chebyshev.injective_chebyshevZeroNode K
  have hdeg : pScaled.degree < (Finset.univ : Finset (Fin (K + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      (Nat.lt_succ_of_le (natDegree_scaledInterpolantPoly_le eMin eMax he K g)))
  have hnode : ∀ j : Fin (K + 1),
      pScaled.eval (nodes j) = fCirc ⟨nodes j, hmem j⟩ := fun j ↦ by
    rw [eval_scaledInterpolantPoly, chebyshevUnscale_chebyshevZeroNode,
      eval_chebyshevFieldMapApprox_node]
    have hmem_j : Polynomial.Chebyshev.affineChebyshevZeroNode eMin eMax K j ∈
        Set.Icc eMin eMax :=
      Polynomial.Chebyshev.affineChebyshevZeroNode_mem_Icc he.le K j
    dsimp only [g, fCirc, ContinuousMap.coe_mk, nodes]
    split_ifs
    simp only [chebyshevUnscale_chebyshevZeroNode]
  have hp_eq : pScaled =
      Lagrange.interpolate Finset.univ nodes (fun j ↦ fCirc ⟨nodes j, hmem j⟩) :=
    Lagrange.eq_interpolate_of_eval_eq _ hinj.injOn hdeg fun j _ ↦ hnode j
  rw [← eval_scaledInterpolantPoly]
  change pScaled.eval x.1 = _
  rw [hp_eq, Polynomial.Chebyshev.chebyshevZeroProjector_def, Lagrange.nodalProjector_def]
  rfl

/-- **Bernstein-ellipse $O(\rho^{-K})$ convergence rate for `chebyshevFieldMapApprox`**:
if $f : \mathbb{R} \to \mathbb{R}$ extends holomorphically to $F$ on
`bernsteinEllipseOn eMin eMax ρ` ($\rho > 1$) bounded by $M$, then for every $K \in \mathbb{N}$
and every $e \in [e_{\min}, e_{\max}]$,
$|(L_K^{\mathrm{Cheb}} f)(e) - f(e)| \le 4 M \rho^{-K} / (\rho - 1)$. -/
theorem abs_eval_chebyshevFieldMapApprox_sub_le_of_bernsteinEllipse
    {eMin eMax ρ M : ℝ} (he : eMin < eMax) (hρ : 1 < ρ) (f : ℝ → ℝ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (bernsteinEllipseOn eMin eMax ρ))
    (hF_ext : ∀ e ∈ Set.Icc eMin eMax, F (e : ℂ) = (f e : ℂ))
    (hF_bound : ∀ w ∈ bernsteinEllipseOn eMin eMax ρ, ‖F w‖ ≤ M)
    (K : ℕ) {e : ℝ} (he_mem : e ∈ Set.Icc eMin eMax) :
    |(chebyshevFieldMapApprox eMin eMax he K f).eval e - f e| ≤
      4 * M * ρ ^ (-(K : ℤ)) / (ρ - 1) := by
  let aff : ℂ → ℂ := fun w ↦ (((eMin + eMax : ℝ) : ℂ) + ((eMax - eMin : ℝ) : ℂ) * w) / 2
  let FScaled : ℂ → ℂ := F ∘ aff
  have haff_diff : Differentiable ℂ aff :=
    ((differentiable_const _).add ((differentiable_const _).mul differentiable_id)).div_const 2
  have hmaps : Set.MapsTo aff (Complex.bernsteinEllipse ρ) (bernsteinEllipseOn eMin eMax ρ) :=
    fun w hw ↦ (mem_bernsteinEllipseOn_iff he w).mpr hw
  have hFScaled_diff : DifferentiableOn ℂ FScaled (Complex.bernsteinEllipse ρ) :=
    hF_diff.comp haff_diff.differentiableOn hmaps
  have haff_real : ∀ s : ℝ, aff (s : ℂ) = (chebyshevUnscale eMin eMax s : ℂ) := fun s ↦ by
    dsimp only [aff, chebyshevUnscale_def]
    push_cast; ring
  have hf_cont : Continuous (fun y : Set.Icc (-1 : ℝ) 1 ↦ f (chebyshevUnscale eMin eMax y.1)) := by
    have hfun : (fun y : Set.Icc (-1 : ℝ) 1 ↦ f (chebyshevUnscale eMin eMax y.1)) =
        fun y : Set.Icc (-1 : ℝ) 1 ↦ (FScaled (y.1 : ℂ)).re := by
      funext y
      have hy_mem : chebyshevUnscale eMin eMax y.1 ∈ Set.Icc eMin eMax :=
        chebyshevUnscale_mem_Icc he y.2
      dsimp only [FScaled, Function.comp_apply]
      rw [haff_real, hF_ext _ hy_mem, Complex.ofReal_re]
    rw [hfun]
    have hsub : Set.range (fun y : Set.Icc (-1 : ℝ) 1 ↦ (y.1 : ℂ)) ⊆
        Complex.bernsteinEllipse ρ := by
      rintro _ ⟨y, rfl⟩
      exact Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨y.1, y.2, rfl⟩
    have hcont_c : Continuous (fun y : Set.Icc (-1 : ℝ) 1 ↦ FScaled (y.1 : ℂ)) :=
      hFScaled_diff.continuousOn.comp_continuous
        (Complex.continuous_ofReal.comp continuous_subtype_val)
        (fun y ↦ hsub ⟨y, rfl⟩)
    exact Complex.continuous_re.comp hcont_c
  let fCirc : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun y ↦ f (chebyshevUnscale eMin eMax y.1), hf_cont⟩
  have hFScaled_ext : ∀ y : Set.Icc (-1 : ℝ) 1, FScaled (y.1 : ℂ) = (fCirc y : ℂ) := fun y ↦ by
    dsimp only [FScaled, Function.comp_apply, fCirc, ContinuousMap.coe_mk]
    rw [haff_real]
    exact hF_ext _ (chebyshevUnscale_mem_Icc he y.2)
  have hFScaled_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖FScaled w‖ ≤ M :=
    fun w hw ↦ hF_bound (aff w) (hmaps hw)
  have hproj_bound := Polynomial.Chebyshev.norm_sub_chebyshevZeroProjector_le hρ fCirc
    hFScaled_diff hFScaled_ext hFScaled_bound K
  let x : Set.Icc (-1 : ℝ) 1 :=
    ⟨chebyshevScale eMin eMax e, (chebyshevScale_mem_Icc_iff he e).mp he_mem⟩
  have hunscale_x : chebyshevUnscale eMin eMax x.1 = e := chebyshevUnscale_chebyshevScale he e
  let gCont : C(Set.Icc eMin eMax, ℝ) :=
    ⟨fun y ↦ fCirc ⟨chebyshevScale eMin eMax y.1, (chebyshevScale_mem_Icc_iff he y.1).mp y.2⟩,
      fCirc.continuous.comp (Continuous.subtype_mk
        (((continuous_const.mul continuous_subtype_val).sub continuous_const).div_const _) _)⟩
  let gTrunc : ℝ → ℝ := fun u ↦ if h : u ∈ Set.Icc eMin eMax then gCont ⟨u, h⟩ else 0
  have hg_node : ∀ j : Fin (K + 1),
      f (Polynomial.Chebyshev.affineChebyshevZeroNode eMin eMax K j) =
        gTrunc (Polynomial.Chebyshev.affineChebyshevZeroNode eMin eMax K j) := fun j ↦ by
    have hmem_j := Polynomial.Chebyshev.affineChebyshevZeroNode_mem_Icc he.le K j
    dsimp only [gTrunc, gCont, ContinuousMap.coe_mk, fCirc]
    split_ifs
    simp only [chebyshevUnscale_chebyshevScale he]
  have happrox_eq :
      chebyshevFieldMapApprox eMin eMax he K f = chebyshevFieldMapApprox eMin eMax he K gTrunc := by
    rw [chebyshevFieldMapApprox_def, chebyshevFieldMapApprox_def]
    congr 1; funext j; exact hg_node j
  have hfCirc_eq :
      (⟨fun y ↦ gCont ⟨chebyshevUnscale eMin eMax y.1, chebyshevUnscale_mem_Icc he y.2⟩,
        gCont.continuous.comp (Continuous.subtype_mk
          ((continuous_const.add (continuous_const.mul continuous_subtype_val)).div_const 2) _)⟩ :
        C(Set.Icc (-1 : ℝ) 1, ℝ)) = fCirc := by
    ext y
    simp only [ContinuousMap.coe_mk, gCont, fCirc, chebyshevScale_chebyshevUnscale he]
  have hproj_eq :
      (chebyshevFieldMapApprox eMin eMax he K f).eval e =
        Polynomial.Chebyshev.chebyshevZeroProjector K fCirc x := by
    rw [happrox_eq, ← hunscale_x]
    have heval := eval_chebyshevFieldMapApprox_eq_chebyshevZeroProjector eMin eMax he K gCont x
    dsimp only at heval
    rwa [hfCirc_eq] at heval
  have hfx : f e = fCirc x := by
    dsimp only [fCirc, ContinuousMap.coe_mk]; rw [hunscale_x]
  rw [hproj_eq, hfx]
  have hpt : |(Polynomial.Chebyshev.chebyshevZeroProjector K fCirc x) - fCirc x| ≤
      ‖fCirc - Polynomial.Chebyshev.chebyshevZeroProjector K fCirc‖ := by
    rw [abs_sub_comm]
    simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
      ContinuousMap.norm_coe_le_norm (fCirc - Polynomial.Chebyshev.chebyshevZeroProjector K fCirc) x
  exact hpt.trans hproj_bound

private lemma norm_cexp_neg_sq_le {eMin eMax ρ : ℝ} (he : eMin < eMax) (hρ : 1 < ρ)
    (v : ℝ) {z : ℂ} (hz : z ∈ bernsteinEllipseOn eMin eMax ρ) :
    ‖Complex.exp (-(((v : ℂ) - z) ^ 2) / 2)‖ ≤
      Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8) := by
  have him : |z.im| ≤ ((eMax - eMin) / 2) * Complex.bernsteinSemiMinor ρ :=
    abs_im_le_of_mem_bernsteinEllipseOn he hρ hz
  have hre : (-(((v : ℂ) - z) ^ 2) / 2).re = (z.im ^ 2 - (v - z.re) ^ 2) / 2 := by
    have hsub : ((v : ℂ) - z).re = v - z.re ∧ ((v : ℂ) - z).im = -z.im := by
      simp [Complex.sub_re, Complex.sub_im]
    rw [show -(((v : ℂ) - z) ^ 2) / 2 = -((((v : ℂ) - z) ^ 2) / ((2 : ℝ) : ℂ)) by
        push_cast; ring,
      Complex.neg_re, Complex.div_ofReal_re, sq, Complex.mul_re, hsub.1, hsub.2]
    ring
  rw [Complex.norm_exp, hre]
  refine Real.exp_le_exp.mpr ?_
  have hsq : z.im ^ 2 ≤ (((eMax - eMin) / 2) * Complex.bernsteinSemiMinor ρ) ^ 2 := by
    rw [← sq_abs z.im]
    exact sq_le_sq' (by linarith [abs_nonneg z.im, him]) him
  have hsub_le : (z.im ^ 2 - (v - z.re) ^ 2) / 2 ≤ z.im ^ 2 / 2 := by
    linarith [sq_nonneg (v - z.re)]
  calc (z.im ^ 2 - (v - z.re) ^ 2) / 2
      ≤ z.im ^ 2 / 2 := hsub_le
    _ ≤ (((eMax - eMin) / 2) * Complex.bernsteinSemiMinor ρ) ^ 2 / 2 := by linarith
    _ = ((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8 := by ring

private lemma norm_sub_mul_cexp_neg_sq_le {eMin eMax ρ : ℝ} (he : eMin < eMax) (hρ : 1 < ρ)
    (v : ℝ) {z : ℂ} (hz : z ∈ bernsteinEllipseOn eMin eMax ρ) :
    ‖((v : ℂ) - z) * Complex.exp (-(((v : ℂ) - z) ^ 2) / 2)‖ ≤
      (1 + ((eMax - eMin) / 2) * Complex.bernsteinSemiMinor ρ) *
        Real.exp ((((eMax - eMin) / 2) * Complex.bernsteinSemiMinor ρ) ^ 2 / 2) := by
  let B : ℝ := ((eMax - eMin) / 2) * Complex.bernsteinSemiMinor ρ
  have hB : 0 ≤ B := mul_nonneg (div_nonneg (sub_pos.mpr he).le zero_le_two)
    (Complex.bernsteinSemiMinor_pos hρ).le
  have him : |z.im| ≤ B := abs_im_le_of_mem_bernsteinEllipseOn he hρ hz
  let t : ℝ := (v - z.re) ^ 2
  have ht : 0 ≤ t := sq_nonneg _
  have hnorm_vz : ‖(v : ℂ) - z‖ = Real.sqrt (t + z.im ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hr : ((v : ℂ) - z).re = v - z.re := by simp
    have hi : ((v : ℂ) - z).im = -z.im := by simp
    rw [hr, hi]; congr 1; dsimp only [t]; ring
  have hre : (-(((v : ℂ) - z) ^ 2) / 2).re = z.im ^ 2 / 2 + (-t / 2) := by
    have hr : ((v : ℂ) - z).re = v - z.re := by simp
    have hi : ((v : ℂ) - z).im = -z.im := by simp
    rw [show -(((v : ℂ) - z) ^ 2) / 2 = -((((v : ℂ) - z) ^ 2) / ((2 : ℝ) : ℂ)) by
        push_cast; ring,
      Complex.neg_re, Complex.div_ofReal_re, sq, Complex.mul_re, hr, hi]
    dsimp only [t]; ring
  have hsqrt_le : Real.sqrt (t + z.im ^ 2) ≤ Real.sqrt t + |z.im| := by
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _), ?_⟩
    rw [add_sq, Real.sq_sqrt ht, sq_abs]
    nlinarith [Real.sqrt_nonneg t, abs_nonneg z.im]
  have hsqrt_t_exp : Real.sqrt t * Real.exp (-t / 2) ≤ 1 := by
    have h1 : Real.sqrt t ≤ 1 + t / 2 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have h2 : 1 + t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
    rw [show -t / 2 = -(t / 2) by ring, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    exact h1.trans h2
  have him_exp : |z.im| * Real.exp (-t / 2) ≤ B := by
    have hexp1 : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact (mul_le_of_le_one_right (abs_nonneg _) hexp1).trans him
  have hexp_im : Real.exp (z.im ^ 2 / 2) ≤ Real.exp (B ^ 2 / 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : z.im ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs z.im]
      exact sq_le_sq' (by linarith [abs_nonneg z.im, him]) him
    linarith
  rw [norm_mul, Complex.norm_exp, hnorm_vz, hre, Real.exp_add]
  calc Real.sqrt (t + z.im ^ 2) * (Real.exp (z.im ^ 2 / 2) * Real.exp (-t / 2))
      = (Real.sqrt (t + z.im ^ 2) * Real.exp (-t / 2)) * Real.exp (z.im ^ 2 / 2) := by ring
    _ ≤ ((Real.sqrt t + |z.im|) * Real.exp (-t / 2)) * Real.exp (z.im ^ 2 / 2) := by
        gcongr
    _ = (Real.sqrt t * Real.exp (-t / 2) + |z.im| * Real.exp (-t / 2)) * Real.exp (z.im ^ 2 / 2) :=
        by ring
    _ ≤ (1 + B) * Real.exp (B ^ 2 / 2) := by gcongr

/-- **Bernstein-ellipse $O(\rho^{-K})$ convergence for finite Gaussian sums**: covers the discrete
and continuous field maps $H_0^\pm$, $H_{1,i}$, $H_{2,i}$, $h_{1,i}$, and $h_{2,i}$. -/
theorem abs_eval_chebyshevFieldMapApprox_sub_le_of_gaussianSum {ι : Type*} (s : Finset ι)
    (c₀ : ℝ) (w v : ι → ℝ) {eMin eMax ρ : ℝ} (he : eMin < eMax) (hρ : 1 < ρ)
    (K : ℕ) {e : ℝ} (he_mem : e ∈ Set.Icc eMin eMax) :
    let f : ℝ → ℝ := fun y ↦ c₀ * ∑ q ∈ s, w q * Real.exp (-((v q - y) ^ 2) / 2)
    let M : ℝ := |c₀| * (∑ q ∈ s, |w q|) *
      Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8)
    |(chebyshevFieldMapApprox eMin eMax he K f).eval e - f e| ≤
      4 * M * ρ ^ (-(K : ℤ)) / (ρ - 1) := by
  intro f M
  let F : ℂ → ℂ := fun z ↦ (c₀ : ℂ) * ∑ q ∈ s, (w q : ℂ) *
    Complex.exp (-(((v q : ℂ) - z) ^ 2) / 2)
  have hF_diff : DifferentiableOn ℂ F (bernsteinEllipseOn eMin eMax ρ) := by
    refine Differentiable.differentiableOn ?_
    refine Differentiable.const_mul (Differentiable.fun_sum fun q _ ↦ ?_) _
    exact ((Differentiable.cexp
      (((((differentiable_const _).sub differentiable_id).pow 2).neg).div_const 2))).const_mul _
  have hF_ext : ∀ y ∈ Set.Icc eMin eMax, F (y : ℂ) = (f y : ℂ) := fun y _ ↦ by
    dsimp only [F, f]
    push_cast
    rfl
  have hF_bound : ∀ z ∈ bernsteinEllipseOn eMin eMax ρ, ‖F z‖ ≤ M := fun z hz ↦ by
    dsimp only [F, M]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |c₀| * ‖∑ q ∈ s, (w q : ℂ) * Complex.exp (-(((v q : ℂ) - z) ^ 2) / 2)‖
        ≤ |c₀| * ∑ q ∈ s, ‖(w q : ℂ) * Complex.exp (-(((v q : ℂ) - z) ^ 2) / 2)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ |c₀| * ∑ q ∈ s, |w q| *
            Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ ?_) (abs_nonneg _)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_cexp_neg_sq_le he hρ (v q) hz) (abs_nonneg _)
      _ = |c₀| * (∑ q ∈ s, |w q|) *
            Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8) := by
          rw [← Finset.sum_mul, mul_assoc]
  exact abs_eval_chebyshevFieldMapApprox_sub_le_of_bernsteinEllipse
    he hρ f hF_diff hF_ext hF_bound K he_mem

/-- **Bernstein-ellipse $O(\rho^{-K})$ convergence for derivative Gaussian sums**: covers
$\partial_E H_{2,i}$ and $\partial_E h_{2,i}$. -/
theorem abs_eval_chebyshevFieldMapApprox_sub_le_of_derivGaussianSum {ι : Type*} (s : Finset ι)
    (c₀ : ℝ) (w v : ι → ℝ) {eMin eMax ρ : ℝ} (he : eMin < eMax) (hρ : 1 < ρ)
    (K : ℕ) {e : ℝ} (he_mem : e ∈ Set.Icc eMin eMax) :
    let f : ℝ → ℝ := fun y ↦ c₀ * ∑ q ∈ s, w q * (v q - y) * Real.exp (-((v q - y) ^ 2) / 2)
    let B : ℝ := ((eMax - eMin) / 2) * Complex.bernsteinSemiMinor ρ
    let M : ℝ := |c₀| * (∑ q ∈ s, |w q|) * (1 + B) * Real.exp (B ^ 2 / 2)
    |(chebyshevFieldMapApprox eMin eMax he K f).eval e - f e| ≤
      4 * M * ρ ^ (-(K : ℤ)) / (ρ - 1) := by
  intro f B M
  let F : ℂ → ℂ := fun z ↦ (c₀ : ℂ) * ∑ q ∈ s, (w q : ℂ) * ((v q : ℂ) - z) *
    Complex.exp (-(((v q : ℂ) - z) ^ 2) / 2)
  have hF_diff : DifferentiableOn ℂ F (bernsteinEllipseOn eMin eMax ρ) := by
    refine Differentiable.differentiableOn ?_
    refine Differentiable.const_mul (Differentiable.fun_sum fun q _ ↦ ?_) _
    exact (((differentiable_const _).sub differentiable_id).const_mul _).mul
      (Differentiable.cexp
        (((((differentiable_const _).sub differentiable_id).pow 2).neg).div_const 2))
  have hF_ext : ∀ y ∈ Set.Icc eMin eMax, F (y : ℂ) = (f y : ℂ) := fun y _ ↦ by
    dsimp only [F, f]
    push_cast
    rfl
  have hF_bound : ∀ z ∈ bernsteinEllipseOn eMin eMax ρ, ‖F z‖ ≤ M := fun z hz ↦ by
    dsimp only [F, M]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |c₀| * ‖∑ q ∈ s, (w q : ℂ) * ((v q : ℂ) - z) *
            Complex.exp (-(((v q : ℂ) - z) ^ 2) / 2)‖
        ≤ |c₀| * ∑ q ∈ s, ‖(w q : ℂ) * ((v q : ℂ) - z) *
            Complex.exp (-(((v q : ℂ) - z) ^ 2) / 2)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ |c₀| * ∑ q ∈ s, |w q| * ((1 + B) * Real.exp (B ^ 2 / 2)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ ?_) (abs_nonneg _)
          rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_sub_mul_cexp_neg_sq_le he hρ (v q) hz)
            (abs_nonneg _)
      _ = |c₀| * (∑ q ∈ s, |w q|) * (1 + B) * Real.exp (B ^ 2 / 2) := by
          rw [← Finset.sum_mul]; ring
  exact abs_eval_chebyshevFieldMapApprox_sub_le_of_bernsteinEllipse
    he hρ f hF_diff hF_ext hF_bound K he_mem

end SpectralConvergence

section Witnesses

/-- Concrete spectral-convergence witness on `[-1, 1]` at $\rho = 2$ for the Gaussian map
$f(e) = \exp(-(1/2 - e)^2 / 2)$: verifies degree-$6$ membership, nodal interpolation, series
equivalence, and $O(2^{-K})$ convergence with explicit bound $4 \exp(9 / 32) \cdot 2^{-K}$. -/
theorem chebyshevFieldMapApprox_exp_witness (K : ℕ) :
    let f : ℝ → ℝ := fun e ↦ Real.exp (-((1 / 2 - e) ^ 2) / 2)
    chebyshevFieldMapApprox (-1) 1 (by norm_num) 6 f ∈ Polynomial.degreeLE ℝ 6 ∧
      (∀ j : Fin 7,
        (chebyshevFieldMapApprox (-1) 1 (by norm_num) 6 f).eval
          (Polynomial.Chebyshev.affineChebyshevZeroNode (-1) 1 6 j) =
          f (Polynomial.Chebyshev.affineChebyshevZeroNode (-1) 1 6 j)) ∧
      (∀ e : ℝ,
        (chebyshevFieldMapApprox (-1) 1 (by norm_num) 6 f).eval e =
          evalChebyshevFieldMapSeries (-1) 1 6 f e) ∧
      (∀ e ∈ Set.Icc (-1 : ℝ) 1,
        |(chebyshevFieldMapApprox (-1) 1 (by norm_num) K f).eval e - f e| ≤
          4 * Real.exp (9 / 32) * (2 : ℝ) ^ (-(K : ℤ))) := by
  intro f
  refine ⟨chebyshevFieldMapApprox_mem_degreeLE (-1) 1 (by norm_num) 6 f,
    fun j ↦ eval_chebyshevFieldMapApprox_node (-1) 1 (by norm_num) 6 f j,
    fun e ↦ eval_chebyshevFieldMapApprox_eq_series (-1) 1 (by norm_num) 6 f e,
    fun e he_mem ↦ ?_⟩
  have hgauss := abs_eval_chebyshevFieldMapApprox_sub_le_of_gaussianSum
    (Finset.univ : Finset (Fin 1)) 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ))
    (by norm_num : (-1 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) K he_mem
  have hf_eq : (fun y : ℝ ↦ 1 * ∑ _q : Fin 1, (1 : ℝ) * Real.exp (-((1 / 2 - y) ^ 2) / 2)) = f :=
    funext fun y ↦ by simp [f]
  have hf_pt : (1 : ℝ) * ∑ _q : Fin 1, (1 : ℝ) * Real.exp (-((1 / 2 - e) ^ 2) / 2) = f e := by
    simp [f]
  have hsemi : Complex.bernsteinSemiMinor 2 = 3 / 4 := by
    rw [Complex.bernsteinSemiMinor_def]; norm_num
  have hbound_eq : 4 * (|(1 : ℝ)| * (∑ _q : Fin 1, |(1 : ℝ)|) *
        Real.exp (((1 - (-1)) * Complex.bernsteinSemiMinor 2) ^ 2 / 8)) *
        (2 : ℝ) ^ (-(K : ℤ)) / (2 - 1) =
      4 * Real.exp (9 / 32) * (2 : ℝ) ^ (-(K : ℤ)) := by
    rw [hsemi]; norm_num
  dsimp only at hgauss
  rwa [hf_eq, hf_pt, hbound_eq] at hgauss

end Witnesses

end Papers.arxiv_2610_25569
