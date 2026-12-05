module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runlong Yu, "Tail Criteria, No-Go Audits,
   and Apéry-Type Certificate Obstructions for the Irrationality of e+π", arXiv:2606.17303 (v1),
   https://arxiv.org/abs/2606.17303v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Cast.Basic
public import Papers.arxiv_2606_17303.Certificate
public import Papers.arxiv_2606_17303.FactorialTail

import PaperLib.Analysis.SpecialFunctions.MachinFormula
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Primitive Reduction, Continued-Fraction Shadows, and Degree-14 Certificate Audit

This module formalizes Section 7 and Appendices A–D of Runlong Yu, *"Tail Criteria, No-Go Audits,
and Apéry-Type Certificate Obstructions for the Irrationality of $e+\pi$"* (`arXiv:2606.17303v1`):

- **Primitive reduction** (`primitiveNum`, `primitiveDen`, `primitive_gcd_eq_one`,
  `aperyLinearForm_eq_gcd_mul_primitive`, `subLinearForm_eq_gcd_mul_primitive`): dividing a
  nonzero integer pair $(A, B)$ by $g = \gcd(A, B)$ isolates the coprime primitive linear form
  $A_0 \alpha - B_0$.
- **Continued-fraction shadows** (`IsConvergentOf`, `IsIntermediateConvergentOf`,
  `IsCFShadowFor`, `IsCFShadow`): a primitive form $A \alpha - B$ is a CF-shadow if $B / A$ is
  a convergent or an intermediate convergent (semiconvergent) of `GenContFract.of α`.
- **Rigorous interval certification for $e + \pi$** (`arctanTaylorPoly`,
  `arctanTaylorPoly_even_le`, `arctan_le_arctanTaylorPoly_odd`, `exp_one_bounds_seventeen`,
  `pi_bounds_machin`, `exp_add_pi_tight_bounds`, `exp_add_pi_gt_convergent8`,
  `exp_add_pi_lt_cylinder8`, `exp_add_pi_decimal_bounds`, `degree14_linearForm_bounds`):
  combining the $17$-th factorial tail bound for $e$ with Machin's formula
  $\pi = 16 \arctan(1/5) - 4 \arctan(1/239)$ and alternating Taylor polynomial bounds establishes
  $5.85987448204880 < e + \pi < 5.85987448204888$ and
  $\frac{159664}{27247} < e + \pi < \frac{219423}{37445}$.
- **Degree-14 candidate audit** (`convs_eight_eq_of_cylinder`, `degree14_primitive_reduction`,
  `isCFShadow_degree14_candidate`): unrolling the continued-fraction cylinder $[5; 1, 6, 7, 3, 21,
  2, 1, 2]$ certifies that the degree-$14$ candidate $(245223, 1436976) = 9 \cdot (27247, 159664)$
  reduces to the $8$-th convergent $159664 / 27247$ of $e + \pi$.

## Main declarations

- `Papers.arxiv_2606_17303.primitiveNum`
- `Papers.arxiv_2606_17303.primitiveDen`
- `Papers.arxiv_2606_17303.primitive_gcd_eq_one`
- `Papers.arxiv_2606_17303.aperyLinearForm_eq_gcd_mul_primitive`
- `Papers.arxiv_2606_17303.subLinearForm_eq_gcd_mul_primitive`
- `Papers.arxiv_2606_17303.IsConvergentOf`
- `Papers.arxiv_2606_17303.IsIntermediateConvergentOf`
- `Papers.arxiv_2606_17303.IsCFShadowFor`
- `Papers.arxiv_2606_17303.IsCFShadow`
- `Papers.arxiv_2606_17303.exp_add_pi_tight_bounds`
- `Papers.arxiv_2606_17303.exp_add_pi_gt_convergent8`
- `Papers.arxiv_2606_17303.exp_add_pi_lt_cylinder8`
- `Papers.arxiv_2606_17303.exp_add_pi_decimal_bounds`
- `Papers.arxiv_2606_17303.degree14_linearForm_bounds`
- `Papers.arxiv_2606_17303.convs_eight_eq_of_cylinder`
- `Papers.arxiv_2606_17303.degree14_primitive_reduction`
- `Papers.arxiv_2606_17303.isCFShadow_degree14_candidate`

## Source correspondence

- Section 7.1: `primitiveNum`, `primitiveDen`, `primitive_gcd_eq_one`,
  `aperyLinearForm_eq_gcd_mul_primitive`, `subLinearForm_eq_gcd_mul_primitive`
- Section 7.1, Definition 7.1 & Appendix A:
  `IsConvergentOf`, `IsIntermediateConvergentOf`, `IsCFShadowFor`, `IsCFShadow`
- Section 7.2 & Appendix D:
  `arctanTaylorPoly`, `arctanTaylorPoly_even_le`, `arctan_le_arctanTaylorPoly_odd`,
  `exp_one_bounds_seventeen`, `pi_bounds_machin`, `exp_add_pi_tight_bounds`,
  `exp_add_pi_gt_convergent8`, `exp_add_pi_lt_cylinder8`, `exp_add_pi_decimal_bounds`,
  `degree14_linearForm_bounds`, `convs_eight_eq_of_cylinder`, `degree14_primitive_reduction`,
  `isCFShadow_degree14_candidate`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_17303

section PrimitiveReduction

/-- Primitive numerator $A_0 = A / \gcd(A, B)$ of an integer pair $(A, B) \in \mathbb{Z}^2$. -/
def primitiveNum (A B : ℤ) : ℤ :=
  A / (Int.gcd A B : ℤ)

/-- Definitional equality for `primitiveNum`. -/
theorem primitiveNum_def (A B : ℤ) :
    primitiveNum A B = A / (Int.gcd A B : ℤ) :=
  rfl

/-- Primitive denominator $B_0 = B / \gcd(A, B)$ of an integer pair $(A, B) \in \mathbb{Z}^2$. -/
def primitiveDen (A B : ℤ) : ℤ :=
  B / (Int.gcd A B : ℤ)

/-- Definitional equality for `primitiveDen`. -/
theorem primitiveDen_def (A B : ℤ) :
    primitiveDen A B = B / (Int.gcd A B : ℤ) :=
  rfl

/-- When $(A, B) \ne (0, 0)$, the reduced pair $(A_0, B_0)$ is coprime: $\gcd(A_0, B_0) = 1$. -/
theorem primitive_gcd_eq_one {A B : ℤ} (h : A ≠ 0 ∨ B ≠ 0) :
    Int.gcd (primitiveNum A B) (primitiveDen A B) = 1 := by
  let g : ℕ := Int.gcd A B
  have hg_pos : 0 < g := Int.gcd_pos_iff.mpr h
  have hdvdA : (g : ℤ) ∣ A := Int.gcd_dvd_left A B
  have hdvdB : (g : ℤ) ∣ B := Int.gcd_dvd_right A B
  have hmulA : (g : ℤ) * primitiveNum A B = A := Int.mul_ediv_cancel' hdvdA
  have hmulB : (g : ℤ) * primitiveDen A B = B := Int.mul_ediv_cancel' hdvdB
  have habsA : g * (primitiveNum A B).natAbs = A.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hmulA
  have habsB : g * (primitiveDen A B).natAbs = B.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hmulB
  rw [Int.gcd_def]
  set d : ℕ := Nat.gcd (primitiveNum A B).natAbs (primitiveDen A B).natAbs
  have hdA : g * d ∣ A.natAbs := by
    rw [← habsA]
    exact Nat.mul_dvd_mul_left g (Nat.gcd_dvd_left _ _)
  have hdB : g * d ∣ B.natAbs := by
    rw [← habsB]
    exact Nat.mul_dvd_mul_left g (Nat.gcd_dvd_right _ _)
  have hdg : g * d ∣ g := by
    simpa [g, Int.gcd_def] using Nat.dvd_gcd hdA hdB
  have hd1 : d ∣ 1 := by
    have hmul1 : g * d ∣ g * 1 := by simpa using hdg
    exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hmul1
  exact Nat.eq_one_of_dvd_one hd1

/-- Factorization $A \alpha + B = \gcd(A, B) (A_0 \alpha + B_0)$. -/
theorem aperyLinearForm_eq_gcd_mul_primitive (α : ℝ) (A B : ℤ) :
    aperyLinearForm α A B =
      (Int.gcd A B : ℝ) * aperyLinearForm α (primitiveNum A B) (primitiveDen A B) := by
  have hA : ((Int.gcd A B : ℤ) * primitiveNum A B : ℝ) = (A : ℝ) := by
    exact_mod_cast Int.mul_ediv_cancel' (Int.gcd_dvd_left A B)
  have hB : ((Int.gcd A B : ℤ) * primitiveDen A B : ℝ) = (B : ℝ) := by
    exact_mod_cast Int.mul_ediv_cancel' (Int.gcd_dvd_right A B)
  simp only [aperyLinearForm_def, ← hA, ← hB, Int.cast_natCast]
  ring

/-- Factorization $A \alpha - B = \gcd(A, B) (A_0 \alpha - B_0)$ in the subtraction sign
convention of Section 7.1. -/
theorem subLinearForm_eq_gcd_mul_primitive (α : ℝ) (A B : ℤ) :
    (A : ℝ) * α - (B : ℝ) =
      (Int.gcd A B : ℝ) * ((primitiveNum A B : ℝ) * α - (primitiveDen A B : ℝ)) := by
  have h := aperyLinearForm_eq_gcd_mul_primitive α A (-B)
  have hgcd : Int.gcd A (-B) = Int.gcd A B := by
    simp only [Int.gcd_def, Int.natAbs_neg]
  have hden : primitiveDen A (-B) = -primitiveDen A B := by
    simp only [primitiveDen, hgcd]
    exact Int.neg_ediv_of_dvd (Int.gcd_dvd_right A B)
  have hnum : primitiveNum A (-B) = primitiveNum A B := by
    simp only [primitiveNum, hgcd]
  simp only [aperyLinearForm_def, hgcd, hnum, hden, Int.cast_neg] at h
  linarith

end PrimitiveReduction

section ContinuedFractionShadow

/-- A rational number $q \in \mathbb{Q}$ is a convergent of $\alpha \in \mathbb{R}$ if $q$
coincides with the $n$-th convergent `(GenContFract.of α).convs n` for some $n \in \mathbb{N}$. -/
def IsConvergentOf (α : ℝ) (q : ℚ) : Prop :=
  ∃ n : ℕ, (q : ℝ) = (GenContFract.of α).convs n

/-- Definitional equality for `IsConvergentOf`. -/
theorem isConvergentOf_def (α : ℝ) (q : ℚ) :
    IsConvergentOf α q = ∃ n : ℕ, (q : ℝ) = (GenContFract.of α).convs n :=
  rfl

/-- A rational number $q \in \mathbb{Q}$ is an intermediate convergent (semiconvergent) of
$\alpha \in \mathbb{R}$ if for some step $n \in \mathbb{N}$ with partial denominator $a_{n+1} = b$
and some integer $1 \le k < b$, $q = \frac{k p_n + p_{n-1}}{k q_n + q_{n-1}}$. -/
def IsIntermediateConvergentOf (α : ℝ) (q : ℚ) : Prop :=
  ∃ (n : ℕ) (b : ℝ) (k : ℕ),
    (GenContFract.of α).partDens.get? n = some b ∧
      1 ≤ k ∧ (k : ℝ) < b ∧
      (q : ℝ) =
        ((k : ℝ) * ((GenContFract.of α).contsAux (n + 1)).a +
            ((GenContFract.of α).contsAux n).a) /
          ((k : ℝ) * ((GenContFract.of α).contsAux (n + 1)).b +
            ((GenContFract.of α).contsAux n).b)

/-- Definitional equality for `IsIntermediateConvergentOf`. -/
theorem isIntermediateConvergentOf_def (α : ℝ) (q : ℚ) :
    IsIntermediateConvergentOf α q =
      ∃ (n : ℕ) (b : ℝ) (k : ℕ),
        (GenContFract.of α).partDens.get? n = some b ∧
          1 ≤ k ∧ (k : ℝ) < b ∧
          (q : ℝ) =
            ((k : ℝ) * ((GenContFract.of α).contsAux (n + 1)).a +
                ((GenContFract.of α).contsAux n).a) /
              ((k : ℝ) * ((GenContFract.of α).contsAux (n + 1)).b +
                ((GenContFract.of α).contsAux n).b) :=
  rfl

/-- An integer pair $(A, B) \in \mathbb{Z}^2$ with $(A, B) \ne (0, 0)$ and primitive numerator
$A_0 = A / \gcd(A, B) \ne 0$ is a continued-fraction shadow (CF-shadow) of $\alpha \in \mathbb{R}$
if $B_0 / A_0$ is either a convergent or an intermediate convergent of $\alpha$. -/
def IsCFShadowFor (α : ℝ) (A B : ℤ) : Prop :=
  (A ≠ 0 ∨ B ≠ 0) ∧ primitiveNum A B ≠ 0 ∧
    (IsConvergentOf α ((primitiveDen A B : ℚ) / (primitiveNum A B : ℚ)) ∨
      IsIntermediateConvergentOf α ((primitiveDen A B : ℚ) / (primitiveNum A B : ℚ)))

/-- Definitional equality for `IsCFShadowFor`. -/
theorem isCFShadowFor_def (α : ℝ) (A B : ℤ) :
    IsCFShadowFor α A B =
      ((A ≠ 0 ∨ B ≠ 0) ∧ primitiveNum A B ≠ 0 ∧
        (IsConvergentOf α ((primitiveDen A B : ℚ) / (primitiveNum A B : ℚ)) ∨
          IsIntermediateConvergentOf α ((primitiveDen A B : ℚ) / (primitiveNum A B : ℚ)))) :=
  rfl

/-- A candidate integer pair $(A, B) \in \mathbb{Z}^2$ is a CF-shadow for $e + \pi$ if its
primitive reduction $B_0 / A_0$ is a convergent or intermediate convergent of $e + \pi$. -/
def IsCFShadow (A B : ℤ) : Prop :=
  IsCFShadowFor (Real.exp 1 + Real.pi) A B

/-- Definitional equality for `IsCFShadow`. -/
theorem isCFShadow_def (A B : ℤ) :
    IsCFShadow A B = IsCFShadowFor (Real.exp 1 + Real.pi) A B :=
  rfl

end ContinuedFractionShadow

section IntervalBounds

/-- The $m$-term Taylor polynomial $\sum_{k=0}^{m-1} (-1)^k \frac{t^{2k+1}}{2k+1}$ of
$\arctan t$. -/
noncomputable def arctanTaylorPoly (m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (2 * k + 1 : ℝ)

private theorem geom_alt_sq_sum (m : ℕ) (t : ℝ) :
    (1 + t ^ 2) * ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * t ^ (2 * k) =
      1 - (-1 : ℝ) ^ m * t ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : t ^ (2 * (m + 1)) = t ^ (2 * m) * t ^ 2 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    rw [hpow, pow_succ]
    ring

private theorem hasDerivAt_arctan_sub_taylor (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.arctan s - arctanTaylorPoly m s)
      ((-1 : ℝ) ^ m * t ^ (2 * m) / (1 + t ^ 2)) t := by
  have hsum : HasDerivAt (arctanTaylorPoly m)
      (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * t ^ (2 * k)) t := by
    have hterm : ∀ k ∈ Finset.range m,
        HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) ^ k * s ^ (2 * k + 1) / (2 * k + 1 : ℝ))
          ((-1 : ℝ) ^ k * t ^ (2 * k)) t := by
      intro k _
      have hp := (hasDerivAt_pow (2 * k + 1) t).const_mul ((-1 : ℝ) ^ k)
      have hp' := hp.div_const (2 * (k : ℝ) + 1)
      have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      convert hp' using 1
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp [hne]
    convert HasDerivAt.sum hterm using 1
    ext s
    simp [arctanTaylorPoly]
  have hdiff := (Real.hasDerivAt_arctan t).sub hsum
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have halg : 1 / (1 + t ^ 2) - ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * t ^ (2 * k) =
      (-1 : ℝ) ^ m * t ^ (2 * m) / (1 + t ^ 2) := by
    field_simp [hden]
    have hg := geom_alt_sq_sum m t
    linarith
  convert hdiff using 1
  exact halg.symm

/-- Even-order Taylor polynomial lower bound: for all $r \in \mathbb{N}$ and $t \ge 0$,
$\sum_{k=0}^{2r-1} (-1)^k \frac{t^{2k+1}}{2k+1} \le \arctan t$. -/
theorem arctanTaylorPoly_even_le {r : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    arctanTaylorPoly (2 * r) t ≤ Real.arctan t := by
  let f : ℝ → ℝ := fun s ↦ Real.arctan s - arctanTaylorPoly (2 * r) s
  have hf_diff : Differentiable ℝ f :=
    fun s ↦ (hasDerivAt_arctan_sub_taylor (2 * r) s).differentiableAt
  have hmono : MonotoneOn f Set.univ := by
    refine monotoneOn_of_deriv_nonneg convex_univ hf_diff.continuous.continuousOn
      hf_diff.differentiableOn fun s _ ↦ ?_
    rw [(hasDerivAt_arctan_sub_taylor (2 * r) s).deriv, pow_mul, neg_one_sq, one_pow]
    have hnum : 0 ≤ (1 : ℝ) * s ^ (2 * (2 * r)) :=
      mul_nonneg zero_le_one ((even_two_mul (2 * r)).pow_nonneg s)
    exact div_nonneg hnum (by positivity)
  have h0 : f 0 ≤ f t := hmono (Set.mem_univ 0) (Set.mem_univ t) ht
  have hf0 : f 0 = 0 := by simp [f, arctanTaylorPoly]
  rw [hf0] at h0
  dsimp [f] at h0
  linarith

/-- Odd-order Taylor polynomial upper bound: for all $r \in \mathbb{N}$ and $t \ge 0$,
$\arctan t \le \sum_{k=0}^{2r} (-1)^k \frac{t^{2k+1}}{2k+1}$. -/
theorem arctan_le_arctanTaylorPoly_odd {r : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    Real.arctan t ≤ arctanTaylorPoly (2 * r + 1) t := by
  let f : ℝ → ℝ := fun s ↦ Real.arctan s - arctanTaylorPoly (2 * r + 1) s
  have hf_diff : Differentiable ℝ f :=
    fun s ↦ (hasDerivAt_arctan_sub_taylor (2 * r + 1) s).differentiableAt
  have hanti : AntitoneOn f Set.univ := by
    refine antitoneOn_of_deriv_nonpos convex_univ hf_diff.continuous.continuousOn
      hf_diff.differentiableOn fun s _ ↦ ?_
    rw [(hasDerivAt_arctan_sub_taylor (2 * r + 1) s).deriv, pow_succ, pow_mul, neg_one_sq,
      one_pow, one_mul]
    have hnum : -1 * s ^ (2 * (2 * r + 1)) ≤ 0 := by
      have hp : 0 ≤ s ^ (2 * (2 * r + 1)) := (even_two_mul (2 * r + 1)).pow_nonneg s
      linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  have h0 : f t ≤ f 0 := hanti (Set.mem_univ 0) (Set.mem_univ t) ht
  have hf0 : f 0 = 0 := by simp [f, arctanTaylorPoly]
  rw [hf0] at h0
  dsimp [f] at h0
  linarith

/-- Rigorous factorial-tail enclosure for $e$: $E_{17} < e < E_{17} + \frac{1}{17!}$. -/
theorem exp_one_bounds_seventeen :
    expPartialSum 17 < Real.exp 1 ∧
      Real.exp 1 < expPartialSum 17 + 1 / ((17 : ℕ).factorial : ℝ) := by
  have hpos := scaledExpTail_pos 17
  have hlt := scaledExpTail_lt_one (N := 17) (by omega)
  have hfac_pos : (0 : ℝ) < ((17 : ℕ).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 17)
  simp only [scaledExpTail_def, expTail_def] at hpos hlt
  constructor
  · have hdiff_pos : 0 < Real.exp 1 - expPartialSum 17 :=
      (mul_pos_iff_of_pos_left hfac_pos).mp hpos
    linarith
  · have hdiff_lt : Real.exp 1 - expPartialSum 17 < 1 / ((17 : ℕ).factorial : ℝ) := by
      rw [lt_div_iff₀ hfac_pos, mul_comm]
      exact hlt
    linarith

/-- Rigorous Machin-formula rational enclosure for $\pi$. -/
theorem pi_bounds_machin :
    16 * arctanTaylorPoly 10 (1 / 5) - 4 * arctanTaylorPoly 3 (1 / 239) ≤ Real.pi ∧
      Real.pi ≤ 16 * arctanTaylorPoly 11 (1 / 5) - 4 * arctanTaylorPoly 4 (1 / 239) := by
  have hmachin : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
    have hm := Real.isMachinRelation_machin.pi_eq_four_mul_sum
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_ofNat, Int.cast_neg, Int.cast_one, Nat.cast_ofNat] at hm
    linarith
  have h5_lo : arctanTaylorPoly 10 (1 / 5) ≤ Real.arctan (1 / 5) :=
    arctanTaylorPoly_even_le (r := 5) (t := 1 / 5) (by norm_num)
  have h5_hi : Real.arctan (1 / 5) ≤ arctanTaylorPoly 11 (1 / 5) :=
    arctan_le_arctanTaylorPoly_odd (r := 5) (t := 1 / 5) (by norm_num)
  have h239_lo : arctanTaylorPoly 4 (1 / 239) ≤ Real.arctan (1 / 239) :=
    arctanTaylorPoly_even_le (r := 2) (t := 1 / 239) (by norm_num)
  have h239_hi : Real.arctan (1 / 239) ≤ arctanTaylorPoly 3 (1 / 239) :=
    arctan_le_arctanTaylorPoly_odd (r := 1) (t := 1 / 239) (by norm_num)
  rw [hmachin]
  constructor <;> linarith

/-- High-precision rational enclosure
$5.859874482048830 < e + \pi < 5.859874482048860$ obtained from $E_{17}$ and Machin's formula. -/
theorem exp_add_pi_tight_bounds :
    (5859874482048830 : ℝ) / 10 ^ 15 < Real.exp 1 + Real.pi ∧
      Real.exp 1 + Real.pi < (5859874482048860 : ℝ) / 10 ^ 15 := by
  constructor
  · have he := exp_one_bounds_seventeen.1
    have hpi := pi_bounds_machin.1
    have hrat : (5859874482048830 : ℝ) / 10 ^ 15 <
        expPartialSum 17 +
          (16 * arctanTaylorPoly 10 (1 / 5) - 4 * arctanTaylorPoly 3 (1 / 239)) := by
      simp only [expPartialSum_def, arctanTaylorPoly, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.factorial]
    linarith
  · have he := exp_one_bounds_seventeen.2
    have hpi := pi_bounds_machin.2
    have hrat : expPartialSum 17 + 1 / ((17 : ℕ).factorial : ℝ) +
        (16 * arctanTaylorPoly 11 (1 / 5) - 4 * arctanTaylorPoly 4 (1 / 239)) <
        (5859874482048860 : ℝ) / 10 ^ 15 := by
      simp only [expPartialSum_def, arctanTaylorPoly, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.factorial]
    linarith

/-- Rigorous lower cylinder inequality $\frac{159664}{27247} < e + \pi$. -/
theorem exp_add_pi_gt_convergent8 :
    (159664 : ℝ) / 27247 < Real.exp 1 + Real.pi := by
  have h1 := exp_add_pi_tight_bounds.1
  norm_num at h1 ⊢
  linarith

/-- Rigorous upper cylinder inequality $e + \pi < \frac{219423}{37445}$. -/
theorem exp_add_pi_lt_cylinder8 :
    Real.exp 1 + Real.pi < (219423 : ℝ) / 37445 := by
  have h2 := exp_add_pi_tight_bounds.2
  norm_num at h2 ⊢
  linarith

/-- Decimal verification $5.8598744 < e + \pi < 5.8598745$ matching the paper's numerical value
$e + \pi = 5.8598744820\ldots$. -/
theorem exp_add_pi_decimal_bounds :
    (5.8598744 : ℝ) < Real.exp 1 + Real.pi ∧ Real.exp 1 + Real.pi < (5.8598745 : ℝ) := by
  obtain ⟨h1, h2⟩ := exp_add_pi_tight_bounds
  constructor <;> (norm_num at h1 h2 ⊢; linarith)

/-- Residual enclosure $1.1146 \times 10^{-4} < 245223(e + \pi) - 1436976 < 1.1147 \times 10^{-4}$
matching Section 7.2. -/
theorem degree14_linearForm_bounds :
    (1.1146e-4 : ℝ) < (245223 : ℝ) * (Real.exp 1 + Real.pi) - 1436976 ∧
      (245223 : ℝ) * (Real.exp 1 + Real.pi) - 1436976 < (1.1147e-4 : ℝ) := by
  obtain ⟨h1, h2⟩ := exp_add_pi_tight_bounds
  constructor
  · have hm : (245223 : ℝ) * ((5859874482048830 : ℝ) / 10 ^ 15) <
        (245223 : ℝ) * (Real.exp 1 + Real.pi) :=
      mul_lt_mul_of_pos_left h1 (by norm_num)
    norm_num at hm ⊢
    linarith
  · have hm : (245223 : ℝ) * (Real.exp 1 + Real.pi) <
        (245223 : ℝ) * ((5859874482048860 : ℝ) / 10 ^ 15) :=
      mul_lt_mul_of_pos_left h2 (by norm_num)
    norm_num at hm ⊢
    linarith

end IntervalBounds

section Degree14Certification

private lemma gauss_step_of_bounds {y : ℝ} {a : ℤ} (hlo : (a : ℝ) < y) (hhi : y < (a : ℝ) + 1) :
    ⌊y⌋ = a ∧ Int.fract y ≠ 0 ∧ (Int.fract y)⁻¹ = (y - (a : ℝ))⁻¹ := by
  have hfl : ⌊y⌋ = a := Int.floor_eq_iff.mpr ⟨hlo.le, hhi⟩
  have hfr : Int.fract y = y - (a : ℝ) := by simp [Int.fract, hfl]
  have hne : Int.fract y ≠ 0 := by
    rw [hfr]
    linarith
  exact ⟨hfl, hne, by rw [hfr]⟩

private lemma inv_sub_bounds {y L U : ℝ} {a : ℤ}
    (ha : (a : ℝ) < L) (hL : L < y) (hyU : y < U) :
    (U - (a : ℝ))⁻¹ < (y - (a : ℝ))⁻¹ ∧ (y - (a : ℝ))⁻¹ < (L - (a : ℝ))⁻¹ := by
  have h1 : 0 < L - (a : ℝ) := by linarith
  have h2 : 0 < y - (a : ℝ) := by linarith
  exact ⟨inv_strictAnti₀ h2 (by linarith), inv_strictAnti₀ h1 (by linarith)⟩

private lemma of_s_get?_one (v : ℝ) :
    (GenContFract.of v).s.get? 1 = (GenContFract.of (Int.fract v)⁻¹).s.head := by
  rw [GenContFract.of_s_succ v 0, Stream'.Seq.head]

private lemma of_s_get?_succ (v : ℝ) (n : ℕ) :
    (GenContFract.of v).s.get? (n + 1) = (GenContFract.of (Int.fract v)⁻¹).s.get? n :=
  GenContFract.of_s_succ v n

/-- Continued-fraction cylinder certification: any real number $x$ satisfying
$\frac{159664}{27247} < x < \frac{219423}{37445}$ has initial continued-fraction expansion
$[5; 1, 6, 7, 3, 21, 2, 1, 2]$ and $8$-th convergent $\frac{159664}{27247}$. -/
theorem convs_eight_eq_of_cylinder {x : ℝ}
    (hlo : (159664 : ℝ) / 27247 < x) (hhi : x < (219423 : ℝ) / 37445) :
    (GenContFract.of x).convs 8 = (159664 : ℝ) / 27247 := by
  obtain ⟨hf0, hne0, hinv0⟩ :=
    gauss_step_of_bounds (y := x) (a := 5) (by norm_num at hlo ⊢; linarith)
      (by norm_num at hhi ⊢; linarith)
  obtain ⟨hx1_lo, hx1_hi⟩ :=
    inv_sub_bounds (a := 5) (by norm_num) hlo hhi
  rw [← hinv0] at hx1_lo hx1_hi
  set x1 : ℝ := (Int.fract x)⁻¹
  obtain ⟨hf1, hne1, hinv1⟩ :=
    gauss_step_of_bounds (y := x1) (a := 1) (by norm_num at hx1_lo ⊢; linarith)
      (by norm_num at hx1_hi ⊢; linarith)
  obtain ⟨hx2_lo, hx2_hi⟩ :=
    inv_sub_bounds (a := 1) (by norm_num) hx1_lo hx1_hi
  rw [← hinv1] at hx2_lo hx2_hi
  set x2 : ℝ := (Int.fract x1)⁻¹
  obtain ⟨hf2, hne2, hinv2⟩ :=
    gauss_step_of_bounds (y := x2) (a := 6) (by norm_num at hx2_lo ⊢; linarith)
      (by norm_num at hx2_hi ⊢; linarith)
  obtain ⟨hx3_lo, hx3_hi⟩ :=
    inv_sub_bounds (a := 6) (by norm_num) hx2_lo hx2_hi
  rw [← hinv2] at hx3_lo hx3_hi
  set x3 : ℝ := (Int.fract x2)⁻¹
  obtain ⟨hf3, hne3, hinv3⟩ :=
    gauss_step_of_bounds (y := x3) (a := 7) (by norm_num at hx3_lo ⊢; linarith)
      (by norm_num at hx3_hi ⊢; linarith)
  obtain ⟨hx4_lo, hx4_hi⟩ :=
    inv_sub_bounds (a := 7) (by norm_num) hx3_lo hx3_hi
  rw [← hinv3] at hx4_lo hx4_hi
  set x4 : ℝ := (Int.fract x3)⁻¹
  obtain ⟨hf4, hne4, hinv4⟩ :=
    gauss_step_of_bounds (y := x4) (a := 3) (by norm_num at hx4_lo ⊢; linarith)
      (by norm_num at hx4_hi ⊢; linarith)
  obtain ⟨hx5_lo, hx5_hi⟩ :=
    inv_sub_bounds (a := 3) (by norm_num) hx4_lo hx4_hi
  rw [← hinv4] at hx5_lo hx5_hi
  set x5 : ℝ := (Int.fract x4)⁻¹
  obtain ⟨hf5, hne5, hinv5⟩ :=
    gauss_step_of_bounds (y := x5) (a := 21) (by norm_num at hx5_lo ⊢; linarith)
      (by norm_num at hx5_hi ⊢; linarith)
  obtain ⟨hx6_lo, hx6_hi⟩ :=
    inv_sub_bounds (a := 21) (by norm_num) hx5_lo hx5_hi
  rw [← hinv5] at hx6_lo hx6_hi
  set x6 : ℝ := (Int.fract x5)⁻¹
  obtain ⟨hf6, hne6, hinv6⟩ :=
    gauss_step_of_bounds (y := x6) (a := 2) (by norm_num at hx6_lo ⊢; linarith)
      (by norm_num at hx6_hi ⊢; linarith)
  obtain ⟨hx7_lo, hx7_hi⟩ :=
    inv_sub_bounds (a := 2) (by norm_num) hx6_lo hx6_hi
  rw [← hinv6] at hx7_lo hx7_hi
  set x7 : ℝ := (Int.fract x6)⁻¹
  obtain ⟨hf7, hne7, hinv7⟩ :=
    gauss_step_of_bounds (y := x7) (a := 1) (by norm_num at hx7_lo ⊢; linarith)
      (by norm_num at hx7_hi ⊢; linarith)
  obtain ⟨hx8_lo, hx8_hi⟩ :=
    inv_sub_bounds (a := 1) (by norm_num) hx7_lo hx7_hi
  rw [← hinv7] at hx8_lo hx8_hi
  set x8 : ℝ := (Int.fract x7)⁻¹
  obtain ⟨hf8, _, _⟩ :=
    gauss_step_of_bounds (y := x8) (a := 2) (by norm_num at hx8_lo ⊢; linarith)
      (by norm_num at hx8_hi ⊢; linarith)
  have hh : (GenContFract.of x).h = 5 := by
    rw [GenContFract.of_h_eq_floor, hf0]
    norm_num
  have hs0 : (GenContFract.of x).s.get? 0 = some ⟨1, 1⟩ := by
    rw [← Stream'.Seq.head, GenContFract.of_s_head hne0, hf1]
    norm_num
  have hs1 : (GenContFract.of x).s.get? 1 = some ⟨1, 6⟩ := by
    rw [of_s_get?_one x, GenContFract.of_s_head hne1, hf2]
    norm_num
  have hs2 : (GenContFract.of x).s.get? 2 = some ⟨1, 7⟩ := by
    rw [of_s_get?_succ x 1, of_s_get?_one x1, GenContFract.of_s_head hne2, hf3]
    norm_num
  have hs3 : (GenContFract.of x).s.get? 3 = some ⟨1, 3⟩ := by
    rw [of_s_get?_succ x 2, of_s_get?_succ x1 1, of_s_get?_one x2,
      GenContFract.of_s_head hne3, hf4]
    norm_num
  have hs4 : (GenContFract.of x).s.get? 4 = some ⟨1, 21⟩ := by
    rw [of_s_get?_succ x 3, of_s_get?_succ x1 2, of_s_get?_succ x2 1,
      of_s_get?_one x3, GenContFract.of_s_head hne4, hf5]
    norm_num
  have hs5 : (GenContFract.of x).s.get? 5 = some ⟨1, 2⟩ := by
    rw [of_s_get?_succ x 4, of_s_get?_succ x1 3, of_s_get?_succ x2 2,
      of_s_get?_succ x3 1, of_s_get?_one x4, GenContFract.of_s_head hne5, hf6]
    norm_num
  have hs6 : (GenContFract.of x).s.get? 6 = some ⟨1, 1⟩ := by
    rw [of_s_get?_succ x 5, of_s_get?_succ x1 4, of_s_get?_succ x2 3,
      of_s_get?_succ x3 2, of_s_get?_succ x4 1, of_s_get?_one x5,
      GenContFract.of_s_head hne6, hf7]
    norm_num
  have hs7 : (GenContFract.of x).s.get? 7 = some ⟨1, 2⟩ := by
    rw [of_s_get?_succ x 6, of_s_get?_succ x1 5, of_s_get?_succ x2 4,
      of_s_get?_succ x3 3, of_s_get?_succ x4 2, of_s_get?_succ x5 1,
      of_s_get?_one x6, GenContFract.of_s_head hne7, hf8]
    norm_num
  have hc0 : (GenContFract.of x).contsAux 0 = ⟨1, 0⟩ := GenContFract.zeroth_contAux_eq_one_zero
  have hc1 : (GenContFract.of x).contsAux 1 = ⟨5, 1⟩ := by
    rw [GenContFract.first_contAux_eq_h_one, hh]
  have hc2 : (GenContFract.of x).contsAux 2 = ⟨6, 1⟩ := by
    rw [GenContFract.contsAux_recurrence hs0 rfl rfl, hc0, hc1]
    congr 1 <;> norm_num
  have hc3 : (GenContFract.of x).contsAux 3 = ⟨41, 7⟩ := by
    rw [GenContFract.contsAux_recurrence hs1 rfl rfl, hc1, hc2]
    congr 1 <;> norm_num
  have hc4 : (GenContFract.of x).contsAux 4 = ⟨293, 50⟩ := by
    rw [GenContFract.contsAux_recurrence hs2 rfl rfl, hc2, hc3]
    congr 1 <;> norm_num
  have hc5 : (GenContFract.of x).contsAux 5 = ⟨920, 157⟩ := by
    rw [GenContFract.contsAux_recurrence hs3 rfl rfl, hc3, hc4]
    congr 1 <;> norm_num
  have hc6 : (GenContFract.of x).contsAux 6 = ⟨19613, 3347⟩ := by
    rw [GenContFract.contsAux_recurrence hs4 rfl rfl, hc4, hc5]
    congr 1 <;> norm_num
  have hc7 : (GenContFract.of x).contsAux 7 = ⟨40146, 6851⟩ := by
    rw [GenContFract.contsAux_recurrence hs5 rfl rfl, hc5, hc6]
    congr 1 <;> norm_num
  have hc8 : (GenContFract.of x).contsAux 8 = ⟨59759, 10198⟩ := by
    rw [GenContFract.contsAux_recurrence hs6 rfl rfl, hc6, hc7]
    congr 1 <;> norm_num
  have hc9 : (GenContFract.of x).contsAux 9 = ⟨159664, 27247⟩ := by
    rw [GenContFract.contsAux_recurrence hs7 rfl rfl, hc7, hc8]
    congr 1 <;> norm_num
  rw [GenContFract.conv_eq_num_div_den, GenContFract.num_eq_conts_a, GenContFract.den_eq_conts_b,
    GenContFract.nth_cont_eq_succ_nth_contAux, hc9]

/-- Arithmetic decomposition of the degree-$14$ kernel-lattice candidate:
$(245223, 1436976) = 9 \cdot (27247, 159664)$ with $\gcd(245223, 1436976) = 9$. -/
theorem degree14_primitive_reduction :
    primitiveNum 245223 1436976 = 27247 ∧
      primitiveDen 245223 1436976 = 159664 ∧
      Int.gcd 245223 1436976 = 9 ∧
      (245223 : ℝ) * (Real.exp 1 + Real.pi) - 1436976 =
        9 * ((27247 : ℝ) * (Real.exp 1 + Real.pi) - 159664) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  ring

/-- Rigorous CF-shadow certification of the degree-$14$ candidate $(245223, 1436976)$: after
primitive reduction to $(27247, 159664)$, the ratio $\frac{159664}{27247}$ is the $8$-th
convergent of $e + \pi$. -/
theorem isCFShadow_degree14_candidate : IsCFShadow 245223 1436976 := by
  refine ⟨Or.inl (by decide), by decide, Or.inl ⟨8, ?_⟩⟩
  have hnum : primitiveNum 245223 1436976 = 27247 := by decide
  have hden : primitiveDen 245223 1436976 = 159664 := by decide
  rw [hnum, hden]
  push_cast
  exact (convs_eight_eq_of_cylinder exp_add_pi_gt_convergent8 exp_add_pi_lt_cylinder8).symm

end Degree14Certification

end Papers.arxiv_2606_17303
