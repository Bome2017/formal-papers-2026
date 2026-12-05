module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Claudon, Alexis Lucas, Jean-Philip
   Piquemal, César Feniou, Julien Zylberman, "Logarithmic-depth quantum state preparation of
   polynomials", arXiv:2603.16527, https://arxiv.org/abs/2603.16527. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16527.GQSP
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Quantum Eigenvalue Transform (GQET) and Scaling Factor

This module formalizes Definitions 2–3 and Theorem `the:gqet` (`main.tex` lines 398–426) of
`arXiv:2603.16527` unconditionally under standard Lean axioms:

* `chebyshevBasis`, `chebyshevCoeff`, `signalProcessingPoly`: signal processing polynomial
  (Definition `def:signal_processing_polynomial`).
* `unitCircleSup`, `unitIntervalSup`, `scalingFactor`, `one_le_scalingFactor`,
  `unitCircle_bound_div_scalingFactor`: scaling factor `β` (Definition `def:scalingfac`).
* `walkOp`, `adjoint_Pi_comp_walkOp_pow_comp_Pi`, `thm_gqet_partialIsometry`, `thm_gqet`:
  qubitized walk operator and Generalized Quantum Eigenvalue Transform (Theorem `the:gqet`).
* `gqet_counterexample_non_isometry`, `gqet_counterexample_transpose_symmetric`,
  `gqet_counterexample_scaling_factor_le_one`: counterexample witnesses for the hypotheses noted in
  `README.md` `## Formalization Notes`.
-/

open Cslib.Quantum Polynomial

namespace Papers.arxiv_2603_16527

public section

/-! ### Signal Processing Polynomial and Scaling Factor (Definitions 2 & 3) -/

/-- Chebyshev-`T` basis of `ℂ[X]` from `Polynomial.Chebyshev.chebyshevTSequence`. -/
noncomputable def chebyshevBasis : Module.Basis ℕ ℂ ℂ[X] :=
  (Polynomial.Chebyshev.chebyshevTSequence (R := ℂ)).basis (fun i => by
    have hlc : ((Polynomial.Chebyshev.chebyshevTSequence (R := ℂ)) i).leadingCoeff =
        (2 : ℂ) ^ (i - 1) := by
      simp [Polynomial.Chebyshev.chebyshevTSequence]
    rw [hlc]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num)))

/-- `chebyshevBasis k = Polynomial.Chebyshev.T ℂ k`. -/
theorem chebyshevBasis_apply (k : ℕ) :
    chebyshevBasis k = Polynomial.Chebyshev.T ℂ k := by
  simp [chebyshevBasis, Polynomial.Sequence.basis_eq_self, Polynomial.Chebyshev.chebyshevTSequence]

/-- `k`-th Chebyshev expansion coefficient of `υ : ℂ[X]`. -/
noncomputable def chebyshevCoeff (υ : ℂ[X]) (k : ℕ) : ℂ :=
  chebyshevBasis.repr υ k

/-- Chebyshev coefficients vanish above `υ.natDegree`. -/
theorem chebyshevCoeff_eq_zero_of_gt (υ : ℂ[X]) {k : ℕ} (hk : υ.natDegree < k) :
    chebyshevCoeff υ k = 0 := by
  have hmem : υ ∈ Polynomial.degreeLE ℂ (υ.natDegree : WithBot ℕ) :=
    Polynomial.mem_degreeLE.mpr Polynomial.degree_le_natDegree
  have hspan := (Polynomial.Chebyshev.chebyshevTSequence (R := ℂ)).span_degreeLE
    (m := υ.natDegree) (fun i _ => by
      have hlc : ((Polynomial.Chebyshev.chebyshevTSequence (R := ℂ)) i).leadingCoeff =
          (2 : ℂ) ^ (i - 1) := by
        simp [Polynomial.Chebyshev.chebyshevTSequence]
      rw [hlc]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
  rw [← hspan] at hmem
  have hsupp : ∀ i ∈ (chebyshevBasis.repr υ).support, i ≤ υ.natDegree := by
    have hsub : Submodule.span ℂ ((Polynomial.Chebyshev.chebyshevTSequence (R := ℂ)) ''
        Set.Iic υ.natDegree) = Submodule.span ℂ (chebyshevBasis '' Set.Iic υ.natDegree) := by
      congr 1; ext p; simp [chebyshevBasis_apply, Polynomial.Chebyshev.chebyshevTSequence]
    rw [hsub] at hmem
    intro i hi
    have hle := (Module.Basis.mem_span_image chebyshevBasis).mp hmem
    exact hle hi
  by_contra hne
  have := hsupp k (Finsupp.mem_support_iff.mpr hne)
  omega

/-- Chebyshev expansion identity: `υ = ∑_{k=0}^d C (chebyshevCoeff υ k) * T_k` for
`d ≥ υ.natDegree`. -/
theorem eq_sum_chebyshevT {υ : ℂ[X]} {d : ℕ} (hd : υ.natDegree ≤ d) :
    υ = ∑ k ∈ Finset.range (d + 1), C (chebyshevCoeff υ k) * Polynomial.Chebyshev.T ℂ k := by
  have h := (chebyshevBasis.linearCombination_repr υ).symm
  rw [Finsupp.linearCombination_apply] at h
  conv_lhs => rw [h]
  have hsub : (chebyshevBasis.repr υ).support ⊆ Finset.range (d + 1) := by
    intro k hk
    rw [Finset.mem_range]
    by_contra hge
    have hgt : υ.natDegree < k := by omega
    exact Finsupp.mem_support_iff.mp hk (chebyshevCoeff_eq_zero_of_gt υ hgt)
  rw [Finsupp.sum, Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [chebyshevBasis_apply, Polynomial.smul_eq_C_mul]; rfl
  · intro k _ hk
    have h0 : chebyshevBasis.repr υ k = 0 := Finsupp.notMem_support_iff.mp hk
    simp [h0]

/-- **Definition `def:signal_processing_polynomial` (`main.tex` lines 398–401)**:
Given `υ(x) = ∑_{k=0}^d a_k T_k(x)`, its signal processing polynomial is
`Υ(z) = ∑_{k=0}^d a_k z^k`. -/
noncomputable def signalProcessingPoly (υ : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (υ.natDegree + 1), C (chebyshevCoeff υ k) * X ^ k

/-- `signalProcessingPoly υ` can be summed up to any `d ≥ υ.natDegree`. -/
theorem signalProcessingPoly_eq_sum {υ : ℂ[X]} {d : ℕ} (hd : υ.natDegree ≤ d) :
    signalProcessingPoly υ = ∑ k ∈ Finset.range (d + 1), C (chebyshevCoeff υ k) * X ^ k := by
  unfold signalProcessingPoly
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k hk hnot
  rw [Finset.mem_range] at hk hnot
  rw [chebyshevCoeff_eq_zero_of_gt υ (by omega), map_zero, zero_mul]

/-- `(signalProcessingPoly υ).natDegree ≤ υ.natDegree`. -/
theorem natDegree_signalProcessingPoly_le (υ : ℂ[X]) :
    (signalProcessingPoly υ).natDegree ≤ υ.natDegree := by
  unfold signalProcessingPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k hk => ?_⟩
  have hkd : k ≤ υ.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le k).trans hkd)

/-- `signalProcessingPoly` is linear in scalar multiplication. -/
theorem signalProcessingPoly_smul (c : ℂ) (υ : ℂ[X]) :
    signalProcessingPoly (c • υ) = c • signalProcessingPoly υ := by
  have hd : (c • υ).natDegree ≤ υ.natDegree := Polynomial.natDegree_smul_le c υ
  rw [signalProcessingPoly_eq_sum hd, signalProcessingPoly, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcoeff : chebyshevCoeff (c • υ) k = c * chebyshevCoeff υ k := by
    simp [chebyshevCoeff, map_smul]
  rw [hcoeff, map_mul, Polynomial.smul_eq_C_mul, mul_assoc]

/-- `signalProcessingPoly (C c) = C c`. -/
theorem signalProcessingPoly_C (c : ℂ) : signalProcessingPoly (C c) = C c := by
  have hdeg : (C c : ℂ[X]).natDegree = 0 := Polynomial.natDegree_C c
  rw [signalProcessingPoly, hdeg]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
  have h1 : C c = c • chebyshevBasis 0 := by
    rw [chebyshevBasis_apply, Nat.cast_zero, Polynomial.Chebyshev.T_zero,
      Polynomial.smul_eq_C_mul, mul_one]
  have hc0 : chebyshevCoeff (C c) 0 = c := by
    rw [chebyshevCoeff, h1, map_smul, Module.Basis.repr_self]
    simp
  rw [hc0]

/-- Key cosine identity: `υ(cos θ) = (Υ(e^{iθ}) + Υ(e^{-iθ})) / 2` for all `θ : ℝ`. -/
theorem eval_cos_eq_half_signalProcessingPoly (υ : ℂ[X]) (θ : ℝ) :
    υ.eval (Real.cos θ : ℂ) =
      ((signalProcessingPoly υ).eval (Complex.exp (Complex.I * θ)) +
        (signalProcessingPoly υ).eval (Complex.exp (Complex.I * (-θ : ℝ)))) / 2 := by
  have hυ := eq_sum_chebyshevT (le_refl υ.natDegree)
  conv_lhs => rw [hυ]
  have heval_sum : ∀ (f : ℕ → ℂ[X]) (z : ℂ),
      (∑ k ∈ Finset.range (υ.natDegree + 1), f k).eval z =
        ∑ k ∈ Finset.range (υ.natDegree + 1), (f k).eval z := fun f z => by
    change (Polynomial.evalRingHom z) (∑ k ∈ Finset.range (υ.natDegree + 1), f k) = _
    rw [map_sum]; rfl
  rw [heval_sum, signalProcessingPoly, heval_sum, heval_sum, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hT : (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (Real.cos θ : ℂ) = Complex.cos (k * θ) := by
    rw [Complex.ofReal_cos, Polynomial.Chebyshev.T_complex_cos]; simp
  rw [hT, Complex.cos]
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) ^ k =
      Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have h2 : Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) ^ k =
      Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h1, h2]
  ring

/-- Supremum of `|Υ(z)|` over the unit circle `|z| = 1`. -/
noncomputable def unitCircleSup (Υ : ℂ[X]) : ℝ :=
  sSup (Set.range fun θ : ℝ => ‖Υ.eval (Complex.exp (Complex.I * θ))‖)

/-- Supremum of `|υ(x)|` over `x ∈ [-1, 1]`. -/
noncomputable def unitIntervalSup (υ : ℂ[X]) : ℝ :=
  sSup (Set.range fun x : Set.Icc (-1 : ℝ) 1 => ‖υ.eval (x : ℂ)‖)

/-- **Definition `def:scalingfac` (`main.tex` lines 405–412) — Scaling factor `β`**:
`β(υ) = max_{|z|=1} |Υ(z)| / max_{x ∈ [-1, 1]} |υ(x)|`. -/
noncomputable def scalingFactor (υ : ℂ[X]) : ℝ :=
  unitCircleSup (signalProcessingPoly υ) / unitIntervalSup υ

/-- `Set.range (fun θ => ‖Υ(e^{iθ})‖)` is bounded above. -/
private theorem bddAbove_unitCircle (Υ : ℂ[X]) :
    BddAbove (Set.range fun θ : ℝ => ‖Υ.eval (Complex.exp (Complex.I * θ))‖) := by
  refine ⟨∑ k ∈ Finset.range (Υ.natDegree + 1), ‖Υ.coeff k‖, ?_⟩
  rintro _ ⟨θ, rfl⟩
  dsimp only
  rw [Polynomial.eval_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_pow, Complex.norm_exp_I_mul_ofReal, one_pow, mul_one]

/-- `Set.range (fun x : Icc (-1) 1 => ‖υ(x)‖)` is bounded above. -/
private theorem bddAbove_unitInterval (υ : ℂ[X]) :
    BddAbove (Set.range fun x : Set.Icc (-1 : ℝ) 1 => ‖υ.eval (x : ℂ)‖) := by
  refine ⟨∑ k ∈ Finset.range (υ.natDegree + 1), ‖υ.coeff k‖, ?_⟩
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  dsimp only
  rw [Polynomial.eval_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have habs : |x| ≤ 1 := abs_le.mpr hx
  have hpow : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) habs
  calc ‖υ.coeff k‖ * |x| ^ k ≤ ‖υ.coeff k‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = ‖υ.coeff k‖ := mul_one _

/-- For all `θ : ℝ`, `‖Υ(e^{iθ})‖ ≤ unitCircleSup Υ`. -/
theorem norm_eval_le_unitCircleSup (Υ : ℂ[X]) (θ : ℝ) :
    ‖Υ.eval (Complex.exp (Complex.I * θ))‖ ≤ unitCircleSup Υ :=
  le_csSup (bddAbove_unitCircle Υ) ⟨θ, rfl⟩

/-- For all `x ∈ [-1, 1]`, `‖υ(x)‖ ≤ unitIntervalSup υ`. -/
theorem norm_eval_le_unitIntervalSup (υ : ℂ[X]) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖υ.eval (x : ℂ)‖ ≤ unitIntervalSup υ :=
  le_csSup (bddAbove_unitInterval υ) ⟨⟨x, hx⟩, rfl⟩

/-- `unitIntervalSup υ ≤ unitCircleSup (signalProcessingPoly υ)`. -/
theorem unitIntervalSup_le_unitCircleSup (υ : ℂ[X]) :
    unitIntervalSup υ ≤ unitCircleSup (signalProcessingPoly υ) := by
  apply csSup_le (Set.range_nonempty_iff_nonempty.mpr ⟨⟨0, by norm_num⟩⟩)
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  dsimp only
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  rw [← hcos, eval_cos_eq_half_signalProcessingPoly]
  set Υ := signalProcessingPoly υ
  set a := Real.arccos x
  calc
    ‖(Υ.eval (Complex.exp (Complex.I * a)) + Υ.eval (Complex.exp (Complex.I * (-a : ℝ)))) / 2‖
      = ‖Υ.eval (Complex.exp (Complex.I * a)) +
          Υ.eval (Complex.exp (Complex.I * (-a : ℝ)))‖ / 2 := by
        rw [norm_div]; norm_num
    _ ≤ (‖Υ.eval (Complex.exp (Complex.I * a))‖ +
          ‖Υ.eval (Complex.exp (Complex.I * (-a : ℝ)))‖) / 2 := by
        linarith [norm_add_le (Υ.eval (Complex.exp (Complex.I * a)))
          (Υ.eval (Complex.exp (Complex.I * (-a : ℝ))))]
    _ ≤ (unitCircleSup Υ + unitCircleSup Υ) / 2 := by
        linarith [norm_eval_le_unitCircleSup Υ a, norm_eval_le_unitCircleSup Υ (-a)]
    _ = unitCircleSup Υ := by ring

/-- If `υ ≠ 0`, then `0 < unitIntervalSup υ`. -/
theorem unitIntervalSup_pos {υ : ℂ[X]} (hυ : υ ≠ 0) : 0 < unitIntervalSup υ := by
  have hex : ∃ x ∈ Set.Icc (-1 : ℝ) 1, υ.eval (x : ℂ) ≠ 0 := by
    by_contra hall
    push Not at hall
    let seq : ℕ → ℂ := fun m => (((1 : ℝ) / (m + 2 : ℕ) : ℝ) : ℂ)
    have hinf : Set.Infinite (Set.range seq) := by
      refine Set.infinite_range_of_injective fun m₁ m₂ h => ?_
      have hr : (1 : ℝ) / (m₁ + 2 : ℕ) = 1 / (m₂ + 2 : ℕ) := Complex.ofReal_injective h
      have h1 : ((m₁ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((m₂ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2] at hr
      have hnat : m₁ + 2 = m₂ + 2 := by exact_mod_cast hr.symm
      omega
    have hsub : Set.range seq ⊆ (υ.roots.toFinset : Set ℂ) := by
      rintro _ ⟨m, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hυ]
      change υ.eval (((1 : ℝ) / (m + 2 : ℕ) : ℝ) : ℂ) = 0
      have hmem : (1 : ℝ) / (m + 2 : ℕ) ∈ Set.Icc (-1 : ℝ) 1 := by
        constructor
        · have : (0 : ℝ) ≤ 1 / (m + 2 : ℕ) := by positivity
          linarith
        · rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ m + 2 by omega)
      exact hall _ hmem
    exact hinf ((υ.roots.toFinset.finite_toSet).subset hsub)
  rcases hex with ⟨x, hx, hne⟩
  exact lt_of_lt_of_le (norm_pos_iff.mpr hne) (norm_eval_le_unitIntervalSup υ hx)

/-- For every nonzero `υ : ℂ[X]`, its scaling factor satisfies `1 ≤ scalingFactor υ`. -/
theorem one_le_scalingFactor {υ : ℂ[X]} (hυ : υ ≠ 0) : 1 ≤ scalingFactor υ := by
  unfold scalingFactor
  rw [one_le_div (unitIntervalSup_pos hυ)]
  exact unitIntervalSup_le_unitCircleSup υ

/-- Dividing a polynomial `υ ≠ 0` bounded by `1` on `[-1, 1]` by its scaling factor
`β = scalingFactor υ` produces a polynomial whose signal processing polynomial is bounded by `1`
on the unit circle. -/
theorem unitCircle_bound_div_scalingFactor {υ : ℂ[X]} (hυ : υ ≠ 0)
    (hbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖υ.eval (x : ℂ)‖ ≤ 1) (θ : ℝ) :
    ‖(signalProcessingPoly (((scalingFactor υ : ℝ)⁻¹ : ℂ) • υ)).eval
        (Complex.exp (Complex.I * θ))‖ ≤ 1 := by
  have hβ_pos : 0 < scalingFactor υ := lt_of_lt_of_le zero_lt_one (one_le_scalingFactor hυ)
  have hI_pos : 0 < unitIntervalSup υ := unitIntervalSup_pos hυ
  have hI_le : unitIntervalSup υ ≤ 1 := by
    apply csSup_le (Set.range_nonempty_iff_nonempty.mpr ⟨⟨0, by norm_num⟩⟩)
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact hbound x hx
  rw [signalProcessingPoly_smul, Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ_pos]
  calc
    (scalingFactor υ)⁻¹ * ‖(signalProcessingPoly υ).eval (Complex.exp (Complex.I * θ))‖
      ≤ (scalingFactor υ)⁻¹ * unitCircleSup (signalProcessingPoly υ) := by
        exact mul_le_mul_of_nonneg_left
          (norm_eval_le_unitCircleSup (signalProcessingPoly υ) θ) (by positivity)
    _ = unitIntervalSup υ := by
        unfold scalingFactor
        have hC_pos : 0 < unitCircleSup (signalProcessingPoly υ) :=
          lt_of_lt_of_le hI_pos (unitIntervalSup_le_unitCircleSup υ)
        field_simp [ne_of_gt hI_pos, ne_of_gt hC_pos]
    _ ≤ 1 := hI_le

/-! ### Qubitized Walk Operator and Theorem `the:gqet` (`main.tex` lines 416–424) -/

/-- Qubitized walk operator `W = (2 Π Π† - I) U` associated to a SPUE `(U, Π)`. -/
noncomputable def walkOp {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (U : F →L[ℂ] F) (Pi : E →L[ℂ] F) : F →L[ℂ] F :=
  ((2 : ℂ) • (Pi ∘L ContinuousLinearMap.adjoint Pi) - 1) ∘L U

/-- Action of `walkOp U Pi` on a vector `v`. -/
theorem walkOp_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (U : F →L[ℂ] F) (Pi : E →L[ℂ] F) (v : F) :
    walkOp U Pi v = ((2 : ℂ) • (Pi ∘L ContinuousLinearMap.adjoint Pi) - 1) (U v) := by
  rfl

/-- Reflection `R_Π = 2 Π Π† - I` is Hermitian unitary whenever `Π` is a partial isometry. -/
theorem reflection_hermitian_unitary {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {Pi : E →L[ℂ] F} (hPi : Pi.IsPartialIsometry) :
    let R := (2 : ℂ) • (Pi ∘L ContinuousLinearMap.adjoint Pi) - 1
    ContinuousLinearMap.adjoint R = R ∧ R ∘L R = 1 := by
  intro R
  have hproj : IsStarProjection (Pi ∘L ContinuousLinearMap.adjoint Pi) :=
    hPi.isStarProjection_comp_adjoint
  have hidem : (Pi ∘L ContinuousLinearMap.adjoint Pi) ∘L (Pi ∘L ContinuousLinearMap.adjoint Pi) =
      Pi ∘L ContinuousLinearMap.adjoint Pi := hproj.isIdempotentElem
  have hsa : ContinuousLinearMap.adjoint (Pi ∘L ContinuousLinearMap.adjoint Pi) =
      Pi ∘L ContinuousLinearMap.adjoint Pi := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  constructor
  · dsimp only [R]
    rw [map_sub, map_smulₛₗ, hsa, ContinuousLinearMap.adjoint_one, map_ofNat]
  · dsimp only [R]
    set P := Pi ∘L ContinuousLinearMap.adjoint Pi
    calc
      ((2 : ℂ) • P - 1) ∘L ((2 : ℂ) • P - 1)
        = (4 : ℂ) • (P ∘L P) - (2 : ℂ) • P - (2 : ℂ) • P + 1 := by
          apply ContinuousLinearMap.ext; intro x
          simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, add_apply,
            map_sub, map_smul]
          change (2 : ℂ) • ((2 : ℂ) • P (P x) - P x) - ((2 : ℂ) • P x - x) =
            (4 : ℂ) • P (P x) - (2 : ℂ) • P x - (2 : ℂ) • P x + x
          rw [smul_sub, smul_smul]
          norm_num
          abel
      _ = (4 : ℂ) • P - (2 : ℂ) • P - (2 : ℂ) • P + 1 := by rw [hidem]
      _ = 1 := by
          apply ContinuousLinearMap.ext; intro x
          simp only [sub_apply, smul_apply, add_apply]
          change (4 : ℂ) • P x - (2 : ℂ) • P x - (2 : ℂ) • P x + x = x
          have h4 : (4 : ℂ) • P x = (2 : ℂ) • P x + (2 : ℂ) • P x := by
            rw [← add_smul]; norm_num
          rw [h4]; abel

/-- The walk operator `walkOp U Pi` of any SPUE `(U, Pi)` is unitary. -/
theorem walkOp_mem_unitary {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {U : F →L[ℂ] F} {Pi : E →L[ℂ] F} {A : E →L[ℂ] E} (hSPUE : IsSPUE U Pi A) :
    walkOp U Pi ∈ unitary (F →L[ℂ] F) := by
  have hR := reflection_hermitian_unitary hSPUE.1.2.1
  have hU_adj := hSPUE.2
  have hU_sq : U ∘L U = 1 := by
    have := (Unitary.mem_iff.mp hSPUE.1.1).1
    rwa [ContinuousLinearMap.star_eq_adjoint, hU_adj] at this
  set R := (2 : ℂ) • (Pi ∘L ContinuousLinearMap.adjoint Pi) - 1
  have hW_adj : ContinuousLinearMap.adjoint (walkOp U Pi) = U ∘L R := by
    dsimp only [walkOp]
    rw [ContinuousLinearMap.adjoint_comp, hU_adj, hR.1]
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, hW_adj]
  constructor
  · change (U ∘L R) ∘L (R ∘L U) = 1
    calc (U ∘L R) ∘L (R ∘L U) = U ∘L (R ∘L R) ∘L U := rfl
      _ = U ∘L U := by rw [hR.2]; rfl
      _ = 1 := hU_sq
  · change (R ∘L U) ∘L (U ∘L R) = 1
    calc (R ∘L U) ∘L (U ∘L R) = R ∘L (U ∘L U) ∘L R := rfl
      _ = R ∘L R := by rw [hU_sq]; rfl
      _ = 1 := hR.2

/-- Fundamental Chebyshev recurrence for the walk operator of any SPUE `(U, Pi)` of `A`:
`Pi† ∘L (walkOp U Pi)^k ∘L Pi = (Pi† ∘L Pi) ∘L T_k(A)` for all `k : ℕ`. -/
theorem adjoint_Pi_comp_walkOp_pow_comp_Pi {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {U : F →L[ℂ] F} {Pi : E →L[ℂ] F} {A : E →L[ℂ] E} (hSPUE : IsSPUE U Pi A) :
    ∀ k : ℕ, ContinuousLinearMap.adjoint Pi ∘L ((walkOp U Pi) ^ k) ∘L Pi =
      (ContinuousLinearMap.adjoint Pi ∘L Pi) ∘L
        Polynomial.aeval A (Polynomial.Chebyshev.T ℂ (k : ℤ)) := by
  have hPi : Pi.IsPartialIsometry := hSPUE.1.2.1
  have hU_adj : ContinuousLinearMap.adjoint U = U := hSPUE.2
  have hA : ContinuousLinearMap.adjoint Pi ∘L U ∘L Pi = A := hSPUE.1.2.2.2
  have hPi_adj_eq : ContinuousLinearMap.adjoint Pi ∘L Pi ∘L ContinuousLinearMap.adjoint Pi =
      ContinuousLinearMap.adjoint Pi := by
    simpa [ContinuousLinearMap.adjoint_adjoint] using hPi.adjoint.comp_adjoint_comp
  have hQ_A : (ContinuousLinearMap.adjoint Pi ∘L Pi) ∘L A = A := by
    rw [← hA]
    calc (ContinuousLinearMap.adjoint Pi ∘L Pi) ∘L (ContinuousLinearMap.adjoint Pi ∘L U ∘L Pi)
        = (ContinuousLinearMap.adjoint Pi ∘L Pi ∘L ContinuousLinearMap.adjoint Pi) ∘L
            U ∘L Pi := rfl
      _ = ContinuousLinearMap.adjoint Pi ∘L U ∘L Pi := by rw [hPi_adj_eq]
  have hA_Q : A ∘L (ContinuousLinearMap.adjoint Pi ∘L Pi) = A := by
    rw [← hA]
    calc (ContinuousLinearMap.adjoint Pi ∘L U ∘L Pi) ∘L (ContinuousLinearMap.adjoint Pi ∘L Pi)
        = ContinuousLinearMap.adjoint Pi ∘L U ∘L
            (Pi ∘L ContinuousLinearMap.adjoint Pi ∘L Pi) := rfl
      _ = ContinuousLinearMap.adjoint Pi ∘L U ∘L Pi := by rw [hPi.comp_adjoint_comp]
  set W := walkOp U Pi
  have hW_unit : W ∈ unitary (F →L[ℂ] F) := walkOp_mem_unitary hSPUE
  have hW_star : ContinuousLinearMap.adjoint W ∘L W = 1 := by
    have := (Unitary.mem_iff.mp hW_unit).1; rwa [ContinuousLinearMap.star_eq_adjoint] at this
  have hR := reflection_hermitian_unitary hPi
  set R := (2 : ℂ) • (Pi ∘L ContinuousLinearMap.adjoint Pi) - 1
  have hW_adj : ContinuousLinearMap.adjoint W = U ∘L R := by
    dsimp only [W, walkOp]; rw [ContinuousLinearMap.adjoint_comp, hU_adj, hR.1]
  have hPi_W : ContinuousLinearMap.adjoint Pi ∘L W = ContinuousLinearMap.adjoint Pi ∘L U := by
    apply ContinuousLinearMap.ext; intro x
    change ContinuousLinearMap.adjoint Pi
      ((2 : ℂ) • Pi (ContinuousLinearMap.adjoint Pi (U x)) - U x) = _
    rw [map_sub, map_smul]
    have h1 : ContinuousLinearMap.adjoint Pi (Pi (ContinuousLinearMap.adjoint Pi (U x))) =
        ContinuousLinearMap.adjoint Pi (U x) := by
      exact congrArg (fun T : F →L[ℂ] E => T (U x)) hPi_adj_eq
    rw [h1, two_smul, add_sub_cancel_right]; rfl
  have hPi_W_add_Wadj : ContinuousLinearMap.adjoint Pi ∘L (W + ContinuousLinearMap.adjoint W) =
      (2 : ℂ) • (A ∘L ContinuousLinearMap.adjoint Pi) := by
    apply ContinuousLinearMap.ext; intro x
    rw [ContinuousLinearMap.comp_apply, add_apply, map_add,
      ← ContinuousLinearMap.comp_apply, hPi_W, hW_adj]
    change ContinuousLinearMap.adjoint Pi (U x) +
        ContinuousLinearMap.adjoint Pi
          (U ((2 : ℂ) • Pi (ContinuousLinearMap.adjoint Pi x) - x)) =
      (2 : ℂ) • A (ContinuousLinearMap.adjoint Pi x)
    rw [map_sub, map_smul, map_sub, map_smul]
    have h1 : ContinuousLinearMap.adjoint Pi (U (Pi (ContinuousLinearMap.adjoint Pi x))) =
        A (ContinuousLinearMap.adjoint Pi x) := by
      rw [← hA]; rfl
    rw [h1]; abel
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      simp only [pow_zero, Nat.cast_zero, Polynomial.Chebyshev.T_zero, map_one]
      rfl
    | 1 =>
      simp only [pow_one, Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.aeval_X]
      change (ContinuousLinearMap.adjoint Pi ∘L W) ∘L Pi = _
      rw [hPi_W, hQ_A]; exact hA
    | m + 2 =>
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      have hT : Polynomial.Chebyshev.T ℂ ((m + 2 : ℕ) : ℤ) =
          2 * X * Polynomial.Chebyshev.T ℂ ((m + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.T ℂ (m : ℤ) := by
        simp [Nat.cast_add]
      rw [hT, map_sub, map_mul, map_mul, map_ofNat, Polynomial.aeval_X]
      have hstep : ContinuousLinearMap.adjoint Pi ∘L (W ^ (m + 2)) ∘L Pi =
          (2 : ℂ) • (A ∘L (ContinuousLinearMap.adjoint Pi ∘L (W ^ (m + 1)) ∘L Pi)) -
            ContinuousLinearMap.adjoint Pi ∘L (W ^ m) ∘L Pi := by
        have h1 : W ^ (m + 2) = W ∘L (W ^ (m + 1)) := by rw [pow_succ']; rfl
        have h2 : ContinuousLinearMap.adjoint W ∘L (W ^ (m + 1)) = W ^ m := by
          rw [pow_succ']; change (ContinuousLinearMap.adjoint W ∘L W) ∘L (W ^ m) = W ^ m
          rw [hW_star]; rfl
        apply ContinuousLinearMap.ext; intro x
        have hadd := congrArg (fun T : F →L[ℂ] E => T ((W ^ (m + 1)) (Pi x))) hPi_W_add_Wadj
        simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, map_add] at hadd
        have hcancel : ContinuousLinearMap.adjoint Pi
            (ContinuousLinearMap.adjoint W ((W ^ (m + 1)) (Pi x))) =
            ContinuousLinearMap.adjoint Pi ((W ^ m) (Pi x)) := by
          exact congrArg (ContinuousLinearMap.adjoint Pi)
            (congrArg (fun T : F →L[ℂ] F => T (Pi x)) h2)
        rw [hcancel] at hadd
        rw [h1]
        change ContinuousLinearMap.adjoint Pi (W ((W ^ (m + 1)) (Pi x))) =
          (2 : ℂ) • A (ContinuousLinearMap.adjoint Pi ((W ^ (m + 1)) (Pi x))) -
            ContinuousLinearMap.adjoint Pi ((W ^ m) (Pi x))
        exact eq_sub_of_add_eq hadd
      rw [hstep, hm1, hm0]
      apply ContinuousLinearMap.ext; intro x
      set y := Polynomial.aeval A (Polynomial.Chebyshev.T ℂ ((m + 1 : ℕ) : ℤ)) x
      have hAQx : A (ContinuousLinearMap.adjoint Pi (Pi y)) =
          ContinuousLinearMap.adjoint Pi (Pi (A y)) :=
        congrArg (fun T : E →L[ℂ] E => T y) (hA_Q.trans hQ_A.symm)
      have h2mul : ((2 : E →L[ℂ] E) * A *
          Polynomial.aeval A (Polynomial.Chebyshev.T ℂ ((m + 1 : ℕ) : ℤ))) x =
          (2 : ℂ) • A y := by
        have h2eq : (2 : E →L[ℂ] E) = (2 : ℂ) • (1 : E →L[ℂ] E) := by
          apply ContinuousLinearMap.ext; intro v; simp [two_smul]
        rw [h2eq, smul_mul_assoc, one_mul]
        change (2 : ℂ) • A y = (2 : ℂ) • A y
        rfl
      simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, map_sub]
      rw [hAQx, h2mul, map_smul, map_smul]

/-- Operator polynomial identity for GQET:
`Pi† ∘L Υ(W) ∘L Pi = (Pi† ∘L Pi) ∘L υ(A)` for any SPUE `(U, Pi)` of `A` and any `υ : ℂ[X]`. -/
theorem adjoint_Pi_comp_aeval_walkOp_comp_Pi {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {U : F →L[ℂ] F} {Pi : E →L[ℂ] F} {A : E →L[ℂ] E} (hSPUE : IsSPUE U Pi A)
    (υ : ℂ[X]) :
    ContinuousLinearMap.adjoint Pi ∘L
        Polynomial.aeval (walkOp U Pi) (signalProcessingPoly υ) ∘L Pi =
      (ContinuousLinearMap.adjoint Pi ∘L Pi) ∘L Polynomial.aeval A υ := by
  have hυ := eq_sum_chebyshevT (le_refl υ.natDegree)
  unfold signalProcessingPoly
  conv_rhs => rw [hυ]
  simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  apply ContinuousLinearMap.ext; intro x
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    map_sum, smul_apply, map_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := congrArg (fun T : E →L[ℂ] E => T x) (adjoint_Pi_comp_walkOp_pow_comp_Pi hSPUE k)
  change chebyshevCoeff υ k • (ContinuousLinearMap.adjoint Pi
      (((walkOp U Pi) ^ k) (Pi x))) =
    chebyshevCoeff υ k • (ContinuousLinearMap.adjoint Pi
      (Pi ((Polynomial.aeval A (Polynomial.Chebyshev.T ℂ (k : ℤ))) x)))
  exact congrArg (chebyshevCoeff υ k • ·) hk

/-- **Theorem `the:gqet` (general partial-isometry form)**:
For any SPUE `(U, Pi)` of `A` and any `υ : ℂ[X]` whose signal processing polynomial satisfies
`∀ θ, ‖Υ(e^{iθ})‖ ≤ 1`, the GQSP unitary `G` of `walkOp U Pi` and `Υ` yields a PUE
`(G, |0⟩ ⊗ Pi, |0⟩ ⊗ Pi)` of `(Pi† ∘L Pi) ∘L υ(A)`. -/
theorem thm_gqet_partialIsometry {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {U : F →L[ℂ] F} {Pi : E →L[ℂ] F} {A : E →L[ℂ] E} (hSPUE : IsSPUE U Pi A)
    (υ : ℂ[X])
    (hbound : ∀ θ : ℝ, ‖(signalProcessingPoly υ).eval (Complex.exp (Complex.I * θ))‖ ≤ 1) :
    ∃ R : Fin (υ.natDegree + 1) → Gate 1,
      IsPUE (gqspUnitary (walkOp U Pi) υ.natDegree R)
        (ancZeroIso F ∘L Pi) (ancZeroIso F ∘L Pi)
        ((ContinuousLinearMap.adjoint Pi ∘L Pi) ∘L Polynomial.aeval A υ) := by
  rcases thm_gqsp υ.natDegree (signalProcessingPoly υ) (natDegree_signalProcessingPoly_le υ)
    hbound (walkOp U Pi) (walkOp_mem_unitary hSPUE) with ⟨R, hG_unit, _, _, hG_eq⟩
  have hcomp_pi : (ancZeroIso F ∘L Pi).IsPartialIsometry := by
    rw [ContinuousLinearMap.isPartialIsometry_iff, ContinuousLinearMap.adjoint_comp]
    calc
      (ancZeroIso F ∘L Pi) ∘L (ContinuousLinearMap.adjoint Pi ∘L
          ContinuousLinearMap.adjoint (ancZeroIso F)) ∘L (ancZeroIso F ∘L Pi)
        = ancZeroIso F ∘L Pi ∘L ContinuousLinearMap.adjoint Pi ∘L
            (ContinuousLinearMap.adjoint (ancZeroIso F) ∘L ancZeroIso F) ∘L Pi := rfl
      _ = ancZeroIso F ∘L (Pi ∘L ContinuousLinearMap.adjoint Pi ∘L Pi) := by
          rw [adjoint_ancZeroIso_comp_self]; rfl
      _ = ancZeroIso F ∘L Pi := by rw [hSPUE.1.2.1.comp_adjoint_comp]
  refine ⟨R, hG_unit, hcomp_pi, hcomp_pi, ?_⟩
  rw [ContinuousLinearMap.adjoint_comp]
  calc
    (ContinuousLinearMap.adjoint Pi ∘L ContinuousLinearMap.adjoint (ancZeroIso F)) ∘L
        gqspUnitary (walkOp U Pi) υ.natDegree R ∘L (ancZeroIso F ∘L Pi)
      = ContinuousLinearMap.adjoint Pi ∘L
          (ContinuousLinearMap.adjoint (ancZeroIso F) ∘L
            gqspUnitary (walkOp U Pi) υ.natDegree R ∘L ancZeroIso F) ∘L Pi := rfl
    _ = ContinuousLinearMap.adjoint Pi ∘L
          Polynomial.aeval (walkOp U Pi) (signalProcessingPoly υ) ∘L Pi := by rw [hG_eq]
    _ = (ContinuousLinearMap.adjoint Pi ∘L Pi) ∘L Polynomial.aeval A υ :=
          adjoint_Pi_comp_aeval_walkOp_comp_Pi hSPUE υ

/-- **Theorem `the:gqet` (`main.tex` lines 416–424) — Generalized Quantum Eigenvalue Transform**:
For any isometric SPUE `(U, Pi)` of `A` (including every state-projected encoding `Pi = |φ⟩ ⊗ I`)
and any `υ : ℂ[X]` whose signal processing polynomial satisfies `max_{|z|=1} |Υ(z)| ≤ 1`,
`(gqspUnitary (walkOp U Pi) υ.natDegree R, |0⟩ ⊗ Pi, |0⟩ ⊗ Pi)` is a PUE of `υ(A)`. -/
theorem thm_gqet {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {U : F →L[ℂ] F} {Pi : E →L[ℂ] F} {A : E →L[ℂ] E} (hSPUE : IsIsoSPUE U Pi A)
    (υ : ℂ[X])
    (hbound : ∀ θ : ℝ, ‖(signalProcessingPoly υ).eval (Complex.exp (Complex.I * θ))‖ ≤ 1) :
    ∃ R : Fin (υ.natDegree + 1) → Gate 1,
      IsPUE (gqspUnitary (walkOp U Pi) υ.natDegree R)
        (ancZeroIso F ∘L Pi) (ancZeroIso F ∘L Pi) (Polynomial.aeval A υ) := by
  rcases thm_gqet_partialIsometry hSPUE.1 υ hbound with ⟨R, hPUE⟩
  rw [hSPUE.2] at hPUE
  have h1 : (1 : E →L[ℂ] E) ∘L Polynomial.aeval A υ = Polynomial.aeval A υ := rfl
  rw [h1] at hPUE
  exact ⟨R, hPUE⟩

/-! ### Source-Note Counterexamples for `main.tex` Appendix A (`## Formalization Notes`) -/

/-- Counterexample witness (`main.tex` lines 382–384, 416–424): when `Π` is a non-isometric
partial isometry (`Π = 0` on `ℂ`), `(U = 1, Π = 0)` satisfies `IsSPUE 1 0 0`, yet for `υ = 1` the
projected GQET operator is `0 ≠ 1 = υ(0)`. Thus Theorem `the:gqet` requires `Π` to be an isometry
(`Π† Π = I`), or yields `(Π† Π) υ(A)` in general. -/
theorem gqet_counterexample_non_isometry :
    let U : ℂ →L[ℂ] ℂ := 1
    let Pi : ℂ →L[ℂ] ℂ := 0
    IsSPUE U Pi 0 ∧
      ContinuousLinearMap.adjoint Pi ∘L
          Polynomial.aeval (walkOp U Pi) (signalProcessingPoly (1 : ℂ[X])) ∘L Pi ≠
        Polynomial.aeval (0 : ℂ →L[ℂ] ℂ) (1 : ℂ[X]) := by
  refine ⟨⟨⟨Submonoid.one_mem _, ?_, ?_, by simp⟩, ContinuousLinearMap.adjoint_one⟩, ?_⟩
  · rw [ContinuousLinearMap.isPartialIsometry_iff]; simp
  · rw [ContinuousLinearMap.isPartialIsometry_iff]; simp
  · intro heq
    have h1 := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) heq
    simp at h1

/-- Counterexample witness (`main.tex` lines 382–384, 416–424): if "symmetric" unitary is read as
transpose-symmetric (`Uᵀ = U`) rather than Hermitian (`U† = U`), then `U = i • 1` on `ℂ` is
transpose-symmetric and unitary with `Π = 1` an isometry and `A = Π† U Π = i • 1`, yet for
`υ = T_2 = 2 X^2 - 1` we have `Π† (walkOp U Π)^2 Π = -1 ≠ -3 = υ(A)`. -/
theorem gqet_counterexample_transpose_symmetric :
    let U : ℂ →L[ℂ] ℂ := Complex.I • (1 : ℂ →L[ℂ] ℂ)
    let Pi : ℂ →L[ℂ] ℂ := 1
    let A : ℂ →L[ℂ] ℂ := ContinuousLinearMap.adjoint Pi ∘L U ∘L Pi
    U ∈ unitary (ℂ →L[ℂ] ℂ) ∧
      ContinuousLinearMap.adjoint Pi ∘L Pi = 1 ∧
      ContinuousLinearMap.adjoint Pi ∘L ((walkOp U Pi) ^ 2) ∘L Pi ≠
        Polynomial.aeval A (Polynomial.Chebyshev.T ℂ 2) := by
  intro U Pi A
  have hU_unit : U ∈ unitary (ℂ →L[ℂ] ℂ) := by
    have hadj : ContinuousLinearMap.adjoint U = (-Complex.I) • (1 : ℂ →L[ℂ] ℂ) := by
      symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
      change inner ℂ ((-Complex.I) • x) y = inner ℂ x (Complex.I • y)
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply]
      simp
    rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, hadj]
    constructor <;> (apply ContinuousLinearMap.ext; intro x; simp [U, smul_smul])
  refine ⟨hU_unit, by dsimp only [Pi]; rw [ContinuousLinearMap.adjoint_one]; rfl, ?_⟩
  intro heq
  have h1 := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) heq
  have hwalk : walkOp U Pi = U := by
    apply ContinuousLinearMap.ext; intro x
    simp only [walkOp, Pi, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
      ContinuousLinearMap.adjoint_one]
    change (2 : ℂ) • (U x) - U x = U x
    rw [two_smul, add_sub_cancel_right]
  have hA_eq : A = U := by dsimp only [A, Pi]; rw [ContinuousLinearMap.adjoint_one]; rfl
  rw [hwalk, hA_eq, Polynomial.Chebyshev.T_two] at h1
  simp only [Pi, U, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.comp_apply,
    one_apply_eq_self, map_sub, map_mul, map_ofNat, map_pow, Polynomial.aeval_X,
    map_one, sub_apply] at h1
  have hU2 : ((Complex.I • (1 : ℂ →L[ℂ] ℂ)) ^ 2) (1 : ℂ) = -1 := by
    rw [pow_two]; change (Complex.I • (1 : ℂ →L[ℂ] ℂ)) ((Complex.I • (1 : ℂ →L[ℂ] ℂ)) 1) = -1
    simp
  have h2U2 : ((2 : ℂ →L[ℂ] ℂ) * (Complex.I • (1 : ℂ →L[ℂ] ℂ)) ^ 2) (1 : ℂ) = -2 := by
    have h2eq : (2 : ℂ →L[ℂ] ℂ) = (2 : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
      apply ContinuousLinearMap.ext; intro v; simp [two_smul]
    rw [h2eq, smul_mul_assoc, one_mul, smul_apply, hU2]
    norm_num
  rw [hU2, h2U2] at h1
  norm_num at h1

/-- Counterexample witness (`main.tex` line 420): the condition `scalingFactor υ ≤ 1` does NOT imply
`max_{|z|=1} |Υ(z)| ≤ 1`. For the constant polynomial `υ(x) = 2`, we have `scalingFactor (C 2) = 1`,
yet `‖(signalProcessingPoly (C 2)).eval (exp (I * 0))‖ = 2 > 1`. -/
theorem gqet_counterexample_scaling_factor_le_one :
    scalingFactor (C (2 : ℂ)) = 1 ∧
      1 < ‖(signalProcessingPoly (C (2 : ℂ))).eval (Complex.exp (Complex.I * (0 : ℝ)))‖ := by
  have hsig : signalProcessingPoly (C (2 : ℂ)) = C 2 := signalProcessingPoly_C 2
  have hC : unitCircleSup (C (2 : ℂ)) = 2 := by
    unfold unitCircleSup
    have hconst : (Set.range fun θ : ℝ => ‖(C (2 : ℂ)).eval (Complex.exp (Complex.I * θ))‖) =
        {2} := by
      ext y; simp
    rw [hconst, csSup_singleton]
  have hI : unitIntervalSup (C (2 : ℂ)) = 2 := by
    unfold unitIntervalSup
    have hconst : (Set.range fun x : Set.Icc (-1 : ℝ) 1 => ‖(C (2 : ℂ)).eval (x : ℂ)‖) = {2} := by
      ext y
      simp only [Polynomial.eval_C, Complex.norm_ofNat, Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, by norm_num⟩, h.symm⟩⟩
    rw [hconst, csSup_singleton]
  refine ⟨by rw [scalingFactor, hsig, hC, hI]; norm_num, ?_⟩
  rw [hsig, Polynomial.eval_C]; norm_num

end

end Papers.arxiv_2603_16527
