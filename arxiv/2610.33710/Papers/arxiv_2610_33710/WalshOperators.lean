module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuowei Liu, "Weak mixing and
   non-recurrence along finitely generated multiplicative semigroups of $\mathbb N$",
   arXiv:2610.33710, https://arxiv.org/abs/2610.33710. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Algebra.Field.GeomSum

/-!
# Walsh-Weighted Hilbert-Space Operators and Convergent Infinite Products

This module develops the separable real Hilbert space `HSpace = ℓ^2(Finset ℕ × Bool, ℝ)`, its
complex Walsh coordinate identification `coordComplex`, the trace-class diagonal Walsh covariance
operator `covWalshCLM = scaleWalshCLM ∘L scaleWalshCLM`, the commuting two-coordinate Walsh
operators `uStepCLM` and `mStepCLM` intertwined by `scaleWalshCLM`, subsequence extraction for
uniform approximation along an infinite set `Q ⊆ ℕ` containing `1`, and convergent infinite operator
products `finProdCLM` in `HSpace →L[ℝ] HSpace`, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_33710.HSpace`, `Papers.arxiv_2610_33710.coordComplex`,
  `Papers.arxiv_2610_33710.scaleWalshCLM`, `Papers.arxiv_2610_33710.covWalshCLM`:
  Walsh Hilbert space, complex coordinate map, and positive injective trace-class covariance.
- `Papers.arxiv_2610_33710.uStepCLM`, `Papers.arxiv_2610_33710.mStepCLM`,
  `Papers.arxiv_2610_33710.finProdCLM`, `Papers.arxiv_2610_33710.exists_tendsto_finProdCLM`:
  commuting unweighted/weighted Walsh step operators and convergent infinite products.
- `Papers.arxiv_2610_33710.exists_extracted_subsequence`:
  inductive extraction of rapidly decaying nonzero phases with summable weighted Walsh errors.

## Source correspondence

- `main2.tex`, `\label{lem:grivaux}` (operator-product setup).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_33710

open Filter Finset MeasureTheory InnerProductSpace ContinuousLinearMap Complex
open scoped ENNReal NNReal Topology RealInnerProductSpace lp ProbabilityTheory symmDiff
  ComplexConjugate

/-! ### 1. Dyadic Walsh weights and summability -/

/-- Dyadic bit weight `(2⁻¹) ^ (j + 1)` assigned to Walsh index `j : ℕ`. -/
noncomputable def ρWeight (j : ℕ) : ℝ :=
  ((2 : ℝ)⁻¹) ^ (j + 1)

lemma ρWeight_pos (j : ℕ) : 0 < ρWeight j := by
  dsimp [ρWeight]; positivity

private lemma ρWeight_ne_zero (j : ℕ) : ρWeight j ≠ 0 :=
  (ρWeight_pos j).ne'

lemma ρWeight_le_half (j : ℕ) : ρWeight j ≤ 2⁻¹ := by
  dsimp [ρWeight]
  rw [pow_succ']
  exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

private noncomputable def walshWeight (F : Finset ℕ) : ℝ :=
  ∏ j ∈ F, ρWeight j

private lemma walshWeight_empty : walshWeight ∅ = 1 := rfl

private lemma walshWeight_pos (F : Finset ℕ) : 0 < walshWeight F :=
  Finset.prod_pos fun j _ ↦ ρWeight_pos j

private lemma walshWeight_ne_zero (F : Finset ℕ) : walshWeight F ≠ 0 :=
  (walshWeight_pos F).ne'

private lemma walshWeight_le_one (F : Finset ℕ) : walshWeight F ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ ↦ (ρWeight_pos j).le)
    fun j _ ↦ (ρWeight_le_half j).trans (by norm_num)

private lemma symmDiff_singleton_involutive (F : Finset ℕ) (j : ℕ) :
    (F ∆ {j}) ∆ {j} = F := by
  rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]

private lemma walshWeight_symmDiff_singleton (F : Finset ℕ) (j : ℕ) :
    walshWeight (F ∆ {j}) = (if j ∈ F then (ρWeight j)⁻¹ else ρWeight j) * walshWeight F := by
  by_cases hj : j ∈ F
  · have hdel : F ∆ {j} = F.erase j := by
      ext l; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hlj : l = j
      · subst hlj; simp [hj]
      · simp [hlj]
    rw [ite_eq_left hj, hdel]
    have hmul : ρWeight j * walshWeight (F.erase j) = walshWeight F :=
      Finset.mul_prod_erase F ρWeight hj
    rw [← hmul, ← mul_assoc, inv_mul_cancel₀ (ρWeight_ne_zero j), one_mul]
  · have hins : F ∆ {j} = insert j F := by
      ext l; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hlj : l = j
      · subst hlj; simp [hj]
      · simp [hlj]
    rw [ite_eq_right hj, hins, walshWeight, Finset.prod_insert hj]
    rfl

private lemma sum_geometric_quarter_le_one (N : ℕ) :
    ∑ j ∈ Finset.range N, (ρWeight j) ^ 2 ≤ 1 := by
  have hterm (j : ℕ) : (ρWeight j) ^ 2 = (4 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ j := by
    dsimp [ρWeight]
    rw [← pow_mul, show (j + 1) * 2 = 2 * j + 2 by omega, pow_add, pow_mul]
    norm_num; ring
  have hgeom : Summable (fun j : ℕ ↦ ((4 : ℝ)⁻¹) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htsum : ∑ j ∈ Finset.range N, ((4 : ℝ)⁻¹) ^ j ≤ (1 - (4 : ℝ)⁻¹)⁻¹ :=
    (hgeom.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity).trans_eq
      (tsum_geometric_of_lt_one (by norm_num) (by norm_num))
  simp_rw [hterm, ← Finset.mul_sum]
  linarith

private lemma prod_one_add_sq_ρWeight_le (N : ℕ) :
    ∏ j ∈ Finset.range N, (1 + (ρWeight j) ^ 2) ≤ Real.exp 1 := by
  calc
    ∏ j ∈ Finset.range N, (1 + (ρWeight j) ^ 2)
        ≤ ∏ j ∈ Finset.range N, Real.exp ((ρWeight j) ^ 2) :=
          Finset.prod_le_prod₀ (fun j _ ↦ by positivity)
            fun j _ ↦ by linarith [Real.add_one_le_exp ((ρWeight j) ^ 2)]
    _ = Real.exp (∑ j ∈ Finset.range N, (ρWeight j) ^ 2) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (sum_geometric_quarter_le_one N)

private lemma sum_powerset_range_walshWeight_sq (N : ℕ) :
    ∑ F ∈ (Finset.range N).powerset, (walshWeight F) ^ 2 =
      ∏ j ∈ Finset.range N, (1 + (ρWeight j) ^ 2) := by
  induction N with
  | zero => simp [walshWeight]
  | succ N ih =>
    rw [Finset.range_add_one, Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have hins (F : Finset ℕ) (hF : F ∈ (Finset.range N).powerset) :
          (walshWeight (insert N F)) ^ 2 = (ρWeight N) ^ 2 * (walshWeight F) ^ 2 := by
        have hN : N ∉ F := fun hmem ↦
          Nat.lt_irrefl N (Finset.mem_range.mp (Finset.mem_powerset.mp hF hmem))
        rw [walshWeight, Finset.prod_insert hN, mul_pow]; rfl
      have hN_not_mem : N ∉ Finset.range N := by simp
      rw [Finset.sum_congr rfl hins, ← Finset.mul_sum, ih, Finset.prod_insert hN_not_mem]
      ring
    · intro F₁ hF₁ F₂ hF₂ heq
      have hN₁ : N ∉ F₁ := fun h ↦
        Nat.lt_irrefl N (Finset.mem_range.mp (Finset.mem_powerset.mp hF₁ h))
      have hN₂ : N ∉ F₂ := fun h ↦
        Nat.lt_irrefl N (Finset.mem_range.mp (Finset.mem_powerset.mp hF₂ h))
      have h1 := congrArg (fun S : Finset ℕ ↦ S.erase N) heq
      simpa [Finset.erase_insert hN₁, Finset.erase_insert hN₂] using h1
    · rw [Finset.disjoint_left]
      intro F hF₁ hF₂
      rw [Finset.mem_image] at hF₂
      rcases hF₂ with ⟨G, _, rfl⟩
      exact Nat.lt_irrefl N
        (Finset.mem_range.mp (Finset.mem_powerset.mp hF₁ (Finset.mem_insert_self N G)))

private lemma summable_walshWeight_sq_finset :
    Summable (fun F : Finset ℕ ↦ (walshWeight F) ^ 2) := by
  refine summable_of_sum_le (c := Real.exp 1) (fun F ↦ sq_nonneg _) fun G ↦ ?_
  let N : ℕ := G.sup fun F ↦ F.sup id + 1
  have hsub : G ⊆ (Finset.range N).powerset := by
    intro F hF
    rw [Finset.mem_powerset]
    intro j hj
    rw [Finset.mem_range]
    have h1 : j ≤ F.sup id := Finset.le_sup (f := id) hj
    have h2 : F.sup id + 1 ≤ N := Finset.le_sup (f := fun S : Finset ℕ ↦ S.sup id + 1) hF
    omega
  calc
    ∑ F ∈ G, (walshWeight F) ^ 2
        ≤ ∑ F ∈ (Finset.range N).powerset, (walshWeight F) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    _ = ∏ j ∈ Finset.range N, (1 + (ρWeight j) ^ 2) := sum_powerset_range_walshWeight_sq N
    _ ≤ Real.exp 1 := prod_one_add_sq_ρWeight_le N

/-- Real-coordinate index type `Finset ℕ × Bool` pairing each Walsh subset with real/imaginary
parts. -/
abbrev Idx : Type := Finset ℕ × Bool

private lemma summable_walshWeight_sq_idx :
    Summable (fun p : Idx ↦ (walshWeight p.1) ^ 2) := by
  have hprod : Summable (fun p : Finset ℕ × Bool ↦ (walshWeight p.1) ^ 2 * (1 : ℝ)) :=
    summable_walshWeight_sq_finset.mul_of_nonneg (hasSum_fintype (fun _ : Bool ↦ (1 : ℝ))).summable
      (fun _ ↦ sq_nonneg _) (fun _ ↦ zero_le_one)
  simpa using hprod

/-! ### 2. Subsequence extraction for uniform approximation -/

/-- Normalized angular phase `arg z / (2π) ∈ (-1/2, 1/2]` of a complex number `z`. -/
noncomputable def unitPhase (z : ℂ) : ℝ :=
  Complex.arg z / (2 * Real.pi)

lemma exp_two_pi_I_unitPhase {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (2 * Real.pi * Complex.I * (unitPhase z : ℂ)) = z := by
  have harg :
      (2 : ℂ) * Real.pi * Complex.I * (unitPhase z : ℂ) = (Complex.arg z : ℂ) * Complex.I := by
    dsimp [unitPhase]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_cast; positivity
    push_cast; field_simp [hpi]
  rw [harg]
  have h := Complex.norm_mul_exp_arg_mul_I z
  rwa [hz, Complex.ofReal_one, one_mul] at h

private lemma unitPhase_ne_zero_of_ne_one {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    unitPhase z ≠ 0 := by
  intro h0
  apply hne
  rw [← exp_two_pi_I_unitPhase hz, h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

private lemma tendsto_unitPhase_zero {lam : ℕ → ℂ} (htend : Tendsto lam atTop (𝓝 1)) :
    Tendsto (fun k ↦ unitPhase (lam k)) atTop (𝓝 0) := by
  have h1 : (1 : ℂ) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  have harg : Tendsto (fun k ↦ Complex.arg (lam k)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Complex.arg_one] using
      (Complex.continuousAt_arg h1).tendsto.comp htend
  simpa [unitPhase] using harg.div_const (2 * Real.pi)

private lemma bddAbove_image_norm_pow_sub_one (z : ℂ) (hz : ‖z‖ = 1) (Q : Set ℕ) :
    BddAbove ((fun r : ℕ ↦ ‖z ^ r - 1‖) '' Q) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨r, -, rfl⟩
  calc
    ‖z ^ r - 1‖ ≤ ‖z ^ r‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = ‖z‖ ^ r + 1 := by rw [norm_pow, norm_one]
    _ = 2 := by rw [hz, one_pow]; norm_num

/-- From a sequence of unit complex numbers `lam ≠ 1` whose powers approximate `1` uniformly on a
set `Q` containing `1`, extracts a subsequence `μSeq j = exp(2πi θ' j)` with nonzero geometrically
decaying phases `|θ' (j + 1)| ≤ |θ' j| / 4` and summable weighted errors on `Q`. -/
lemma exists_extracted_subsequence {Q : Set ℕ} (h1 : 1 ∈ Q)
    {lam : ℕ → ℂ} (hlam_norm : ∀ k, ‖lam k‖ = 1) (hlam_ne : ∀ k, lam k ≠ 1)
    (hunif : Tendsto (fun k : ℕ ↦ sSup ((fun r : ℕ ↦ ‖lam k ^ r - 1‖) '' Q)) atTop (𝓝 0))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (θ' : ℕ → ℝ) (μSeq : ℕ → ℂ),
      (∀ j, θ' j ≠ 0) ∧
      |θ' 0| ≤ (8 : ℝ)⁻¹ ∧
      (∀ j, |θ' (j + 1)| ≤ |θ' j| / 4) ∧
      (∀ j, μSeq j = Complex.exp (2 * Real.pi * Complex.I * (θ' j : ℂ))) ∧
      (∀ j, ‖μSeq j‖ = 1) ∧
      (∀ j, ∀ r ∈ Q, (ρWeight j)⁻¹ * ‖μSeq j ^ r - 1‖ ≤ ε₀ * ((2 : ℝ)⁻¹) ^ (j + 2)) ∧
      (∀ j, (ρWeight j)⁻¹ * ‖μSeq j - 1‖ ≤ ε₀ * ((2 : ℝ)⁻¹) ^ (j + 2)) := by
  have hlam_tendsto : Tendsto lam atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hunif
    simpa only [pow_one] using
      le_csSup (bddAbove_image_norm_pow_sub_one (lam k) (hlam_norm k) Q) ⟨1, h1, rfl⟩
  have hphase_tendsto : Tendsto (fun k ↦ |unitPhase (lam k)|) atTop (𝓝 0) := by
    simpa using (tendsto_unitPhase_zero hlam_tendsto).abs
  have hex_step : ∀ (j : ℕ) (η : ℝ), 0 < η →
      ∃ k : ℕ, |unitPhase (lam k)| ≤ η ∧
        sSup ((fun r : ℕ ↦ ‖lam k ^ r - 1‖) '' Q) ≤ ρWeight j * (ε₀ * ((2 : ℝ)⁻¹) ^ (j + 2)) := by
    intro j η hη
    have hbd_pos : 0 < ρWeight j * (ε₀ * ((2 : ℝ)⁻¹) ^ (j + 2)) :=
      mul_pos (ρWeight_pos j) (by positivity)
    obtain ⟨k, hk₁, hk₂⟩ :=
      ((hphase_tendsto.eventually (ge_mem_nhds hη)).and
        (hunif.eventually (ge_mem_nhds hbd_pos))).exists
    exact ⟨k, hk₁, hk₂⟩
  let k0 : ℕ := (hex_step 0 (8 : ℝ)⁻¹ (by norm_num)).choose
  have hk0_spec := (hex_step 0 (8 : ℝ)⁻¹ (by norm_num)).choose_spec
  let stepK : ℕ → ℕ → ℕ := fun j kprev ↦
    (hex_step (j + 1) (|unitPhase (lam kprev)| / 4)
      (div_pos (abs_pos.mpr (unitPhase_ne_zero_of_ne_one (hlam_norm kprev) (hlam_ne kprev)))
        (by norm_num))).choose
  let kSeq : ℕ → ℕ := fun j ↦ Nat.rec k0 stepK j
  have hkSeq_zero : kSeq 0 = k0 := rfl
  have hkSeq_succ (j : ℕ) : kSeq (j + 1) = stepK j (kSeq j) := rfl
  let θ' : ℕ → ℝ := fun j ↦ unitPhase (lam (kSeq j))
  let μSeq : ℕ → ℂ := fun j ↦ lam (kSeq j)
  have hsup_le : ∀ j, sSup ((fun r : ℕ ↦ ‖μSeq j ^ r - 1‖) '' Q) ≤
      ρWeight j * (ε₀ * ((2 : ℝ)⁻¹) ^ (j + 2)) := by
    intro j
    cases j with
    | zero => exact hk0_spec.2
    | succ j =>
      exact (hex_step (j + 1) (|unitPhase (lam (kSeq j))| / 4)
        (div_pos (abs_pos.mpr (unitPhase_ne_zero_of_ne_one (hlam_norm (kSeq j))
          (hlam_ne (kSeq j)))) (by norm_num))).choose_spec.2
  refine ⟨θ', μSeq,
    fun j ↦ unitPhase_ne_zero_of_ne_one (hlam_norm (kSeq j)) (hlam_ne (kSeq j)),
    hk0_spec.1,
    fun j ↦ (hex_step (j + 1) (|unitPhase (lam (kSeq j))| / 4)
      (div_pos (abs_pos.mpr (unitPhase_ne_zero_of_ne_one (hlam_norm (kSeq j))
        (hlam_ne (kSeq j)))) (by norm_num))).choose_spec.1,
    fun j ↦ (exp_two_pi_I_unitPhase (hlam_norm (kSeq j))).symm,
    fun j ↦ hlam_norm (kSeq j),
    fun j r hr ↦ ?_,
    fun j ↦ ?_⟩
  · have hr_le : ‖μSeq j ^ r - 1‖ ≤ ρWeight j * (ε₀ * ((2 : ℝ)⁻¹) ^ (j + 2)) :=
      (le_csSup (bddAbove_image_norm_pow_sub_one (μSeq j) (hlam_norm (kSeq j)) Q)
        ⟨r, hr, rfl⟩).trans (hsup_le j)
    calc
      (ρWeight j)⁻¹ * ‖μSeq j ^ r - 1‖
          ≤ (ρWeight j)⁻¹ * (ρWeight j * (ε₀ * ((2 : ℝ)⁻¹) ^ (j + 2))) :=
            mul_le_mul_of_nonneg_left hr_le (inv_nonneg.mpr (ρWeight_pos j).le)
      _ = ε₀ * ((2 : ℝ)⁻¹) ^ (j + 2) := by
            rw [← mul_assoc, inv_mul_cancel₀ (ρWeight_ne_zero j), one_mul]
  · have h1_le : ‖μSeq j - 1‖ ≤ ρWeight j * (ε₀ * ((2 : ℝ)⁻¹) ^ (j + 2)) := by
      simpa only [pow_one] using
        (le_csSup (bddAbove_image_norm_pow_sub_one (μSeq j) (hlam_norm (kSeq j)) Q)
          ⟨1, h1, rfl⟩).trans (hsup_le j)
    calc
      (ρWeight j)⁻¹ * ‖μSeq j - 1‖
          ≤ (ρWeight j)⁻¹ * (ρWeight j * (ε₀ * ((2 : ℝ)⁻¹) ^ (j + 2))) :=
            mul_le_mul_of_nonneg_left h1_le (inv_nonneg.mpr (ρWeight_pos j).le)
      _ = ε₀ * ((2 : ℝ)⁻¹) ^ (j + 2) := by
            rw [← mul_assoc, inv_mul_cancel₀ (ρWeight_ne_zero j), one_mul]

/-! ### 3. Complex coordinates and commuting weighted Walsh operators on `ℓ^2(Idx, ℝ)` -/

/-- Separable real Hilbert space `ℓ^2(Idx, ℝ)` underlying the Walsh Gaussian construction. -/
abbrev HSpace : Type := ℓ^2(Idx, ℝ)

/-- Canonical orthonormal Hilbert basis of `HSpace = ℓ^2(Idx, ℝ)` indexed by `Idx`. -/
noncomputable def stdBasis : HilbertBasis Idx ℝ HSpace :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ HSpace)

private lemma stdBasis_repr_apply (x : HSpace) (p : Idx) :
    stdBasis.repr x p = x p := rfl

lemma stdBasis_apply (p : Idx) :
    stdBasis p = lp.single 2 p (1 : ℝ) := by
  classical
  exact stdBasis.repr_self p

/-- Complex coordinate `x(F, false) + i · x(F, true)` associated to a Walsh subset
`F : Finset ℕ`. -/
noncomputable def coordComplex (x : Idx → ℝ) (F : Finset ℕ) : ℂ :=
  (x (F, false) : ℂ) + Complex.I * (x (F, true) : ℂ)

private noncomputable def uncoordReal (z : Finset ℕ → ℂ) (p : Idx) : ℝ :=
  if p.2 then (z p.1).im else (z p.1).re

private lemma coordComplex_uncoordReal (z : Finset ℕ → ℂ) (F : Finset ℕ) :
    coordComplex (uncoordReal z) F = z F := by
  simp [coordComplex, uncoordReal, mul_comm Complex.I, Complex.re_add_im]

private lemma uncoordReal_coordComplex (x : Idx → ℝ) (p : Idx) :
    uncoordReal (coordComplex x) p = x p := by
  rcases p with ⟨F, b⟩
  cases b <;> simp [coordComplex, uncoordReal]

private lemma norm_sq_coordComplex (x : Idx → ℝ) (F : Finset ℕ) :
    ‖coordComplex x F‖ ^ 2 = ‖x (F, false)‖ ^ 2 + ‖x (F, true)‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [coordComplex, Real.norm_eq_abs, sq]

private lemma uncoordReal_add (z₁ z₂ : Finset ℕ → ℂ) :
    uncoordReal (fun F ↦ z₁ F + z₂ F) = uncoordReal z₁ + uncoordReal z₂ := by
  ext ⟨F, b⟩; cases b <;> simp [uncoordReal]

private lemma uncoordReal_smul_real (c : ℝ) (z : Finset ℕ → ℂ) :
    uncoordReal (fun F ↦ (c : ℂ) * z F) = c • uncoordReal z := by
  ext ⟨F, b⟩; cases b <;> simp [uncoordReal]

private lemma summable_norm_sq_coordComplex (x : HSpace) :
    Summable (fun F : Finset ℕ ↦ ‖coordComplex x F‖ ^ 2) := by
  have hx : Summable (fun p : Idx ↦ ‖x p‖ ^ 2) := by
    simpa using (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hfalse : Summable (fun F : Finset ℕ ↦ ‖x (F, false)‖ ^ 2) :=
    hx.comp_injective fun F₁ F₂ h ↦ (Prod.mk.inj h).1
  have htrue : Summable (fun F : Finset ℕ ↦ ‖x (F, true)‖ ^ 2) :=
    hx.comp_injective fun F₁ F₂ h ↦ (Prod.mk.inj h).1
  exact (hfalse.add htrue).congr fun F ↦ (norm_sq_coordComplex x F).symm

private lemma tsum_norm_sq_eq_tsum_coordComplex (f : Idx → ℝ)
    (hf : Summable (fun F : Finset ℕ ↦ ‖coordComplex f F‖ ^ 2)) :
    Memℓp f 2 ∧ (∑' p : Idx, ‖f p‖ ^ 2) = ∑' F : Finset ℕ, ‖coordComplex f F‖ ^ 2 := by
  have hfalse : Summable (fun F : Finset ℕ ↦ ‖f (F, false)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun F ↦ by rw [norm_sq_coordComplex]; linarith [sq_nonneg ‖f (F, true)‖]) hf
  have htrue : Summable (fun F : Finset ℕ ↦ ‖f (F, true)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun F ↦ by rw [norm_sq_coordComplex]; linarith [sq_nonneg ‖f (F, false)‖]) hf
  have hsum_idx : Summable (fun p : Idx ↦ ‖f p‖ ^ 2) := by
    refine summable_of_sum_le
      (c := (∑' F, ‖f (F, false)‖ ^ 2) + ∑' F, ‖f (F, true)‖ ^ 2)
      (fun _ ↦ sq_nonneg _) fun s ↦ ?_
    let G : Finset (Finset ℕ) := s.image Prod.fst
    have hsub : s ⊆ G ×ˢ (Finset.univ : Finset Bool) := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ _⟩
    calc
      ∑ p ∈ s, ‖f p‖ ^ 2
          ≤ ∑ p ∈ G ×ˢ (Finset.univ : Finset Bool), ‖f p‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      _ = ∑ F ∈ G, (‖f (F, false)‖ ^ 2 + ‖f (F, true)‖ ^ 2) := by
            rw [Finset.sum_product]
            exact Finset.sum_congr rfl fun F _ ↦ by simp [add_comm]
      _ = (∑ F ∈ G, ‖f (F, false)‖ ^ 2) + ∑ F ∈ G, ‖f (F, true)‖ ^ 2 := Finset.sum_add_distrib
      _ ≤ (∑' F, ‖f (F, false)‖ ^ 2) + ∑' F, ‖f (F, true)‖ ^ 2 :=
            add_le_add (hfalse.sum_le_tsum G fun _ _ ↦ sq_nonneg _)
              (htrue.sum_le_tsum G fun _ _ ↦ sq_nonneg _)
  have hmem : Memℓp f 2 := by
    refine memℓp_gen ?_
    simpa using hsum_idx
  refine ⟨hmem, ?_⟩
  rw [hsum_idx.tsum_prod' fun F ↦ (hasSum_fintype _).summable]
  refine tsum_congr fun F ↦ ?_
  rw [tsum_fintype, norm_sq_coordComplex]
  simp [add_comm]

lemma norm_sq_hspace_eq_tsum_coordComplex (x : HSpace) :
    ‖x‖ ^ 2 = ∑' F : Finset ℕ, ‖coordComplex x F‖ ^ 2 := by
  have h1 : ‖x‖ ^ (2 : ℝ) = ∑' p : Idx, ‖x p‖ ^ (2 : ℝ) :=
    by simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  have h2 : ‖x‖ ^ 2 = ∑' p : Idx, ‖x p‖ ^ 2 := by
    norm_cast at h1
  exact h2.trans (tsum_norm_sq_eq_tsum_coordComplex x (summable_norm_sq_coordComplex x)).2

private noncomputable def mkComplexCLM (Φ : (Finset ℕ → ℂ) → (Finset ℕ → ℂ))
    (hadd : ∀ z₁ z₂ F, Φ (fun G ↦ z₁ G + z₂ G) F = Φ z₁ F + Φ z₂ F)
    (hsmul : ∀ (c : ℝ) z F, Φ (fun G ↦ (c : ℂ) * z G) F = (c : ℂ) * Φ z F)
    {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ x : HSpace, Summable (fun F ↦ ‖Φ (coordComplex x) F‖ ^ 2) ∧
      (∑' F, ‖Φ (coordComplex x) F‖ ^ 2) ≤ C ^ 2 * ∑' F, ‖coordComplex x F‖ ^ 2) :
    HSpace →L[ℝ] HSpace :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨uncoordReal (Φ (coordComplex x)),
        (tsum_norm_sq_eq_tsum_coordComplex (uncoordReal (Φ (coordComplex x)))
          (by simpa [coordComplex_uncoordReal] using (hbd x).1)).1⟩
      map_add' := fun x y ↦ by
        ext p
        change uncoordReal (Φ (coordComplex (x + y))) p =
          uncoordReal (Φ (coordComplex x)) p + uncoordReal (Φ (coordComplex y)) p
        have hxy : coordComplex (x + y) = fun G ↦ coordComplex x G + coordComplex y G := by
          ext G; simp [coordComplex]; ring
        rw [hxy, show Φ (fun G ↦ coordComplex x G + coordComplex y G) =
          fun F ↦ Φ (coordComplex x) F + Φ (coordComplex y) F from funext (hadd _ _),
          uncoordReal_add]; rfl
      map_smul' := fun c x ↦ by
        ext p
        change uncoordReal (Φ (coordComplex (c • x))) p =
          c * uncoordReal (Φ (coordComplex x)) p
        have hcx : coordComplex (c • x) = fun G ↦ (c : ℂ) * coordComplex x G := by
          ext G; simp [coordComplex]; ring
        rw [hcx, show Φ (fun G ↦ (c : ℂ) * coordComplex x G) =
          fun F ↦ (c : ℂ) * Φ (coordComplex x) F from funext (hsmul c _),
          uncoordReal_smul_real]; rfl }
    C
    fun x ↦ by
      let y : HSpace := ⟨uncoordReal (Φ (coordComplex x)),
        (tsum_norm_sq_eq_tsum_coordComplex (uncoordReal (Φ (coordComplex x)))
          (by simpa [coordComplex_uncoordReal] using (hbd x).1)).1⟩
      change ‖y‖ ≤ C * ‖x‖
      have hy_sq : ‖y‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
        rw [norm_sq_hspace_eq_tsum_coordComplex y, mul_pow,
          norm_sq_hspace_eq_tsum_coordComplex x]
        simpa [y, coordComplex_uncoordReal] using (hbd x).2
      nlinarith [norm_nonneg y, mul_nonneg hC (norm_nonneg x)]

private lemma coordComplex_mkComplexCLM (Φ : (Finset ℕ → ℂ) → (Finset ℕ → ℂ))
    (hadd : ∀ z₁ z₂ F, Φ (fun G ↦ z₁ G + z₂ G) F = Φ z₁ F + Φ z₂ F)
    (hsmul : ∀ (c : ℝ) z F, Φ (fun G ↦ (c : ℂ) * z G) F = (c : ℂ) * Φ z F)
    {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ x : HSpace, Summable (fun F ↦ ‖Φ (coordComplex x) F‖ ^ 2) ∧
      (∑' F, ‖Φ (coordComplex x) F‖ ^ 2) ≤ C ^ 2 * ∑' F, ‖coordComplex x F‖ ^ 2)
    (x : HSpace) (F : Finset ℕ) :
    coordComplex (mkComplexCLM Φ hadd hsmul hC hbd x) F = Φ (coordComplex x) F := by
  change coordComplex (uncoordReal (Φ (coordComplex x))) F = Φ (coordComplex x) F
  exact coordComplex_uncoordReal _ F

lemma ext_coordComplex {x y : HSpace}
    (h : ∀ F : Finset ℕ, coordComplex x F = coordComplex y F) : x = y := by
  ext p
  rw [← uncoordReal_coordComplex x p, ← uncoordReal_coordComplex y p, funext h]

private lemma ext_clm_coordComplex {A B : HSpace →L[ℝ] HSpace}
    (h : ∀ (x : HSpace) (F : Finset ℕ), coordComplex (A x) F = coordComplex (B x) F) :
    A = B := by
  ext x : 1
  exact ext_coordComplex (h x)

lemma inner_hspace_eq_tsum_re_coordComplex (x y : HSpace) :
    ⟪x, y⟫_ℝ = ∑' F : Finset ℕ, (coordComplex x F * conj (coordComplex y F)).re := by
  rw [lp.inner_eq_tsum]
  have hs : Summable (fun p : Idx ↦ ⟪x p, y p⟫_ℝ) := lp.summable_inner x y
  rw [hs.tsum_prod' fun F ↦ (hasSum_fintype _).summable]
  refine tsum_congr fun F ↦ ?_
  rw [tsum_fintype]
  simp [coordComplex, Complex.mul_re, RCLike.inner_apply, mul_comm, add_comm]

/-- Diagonal Hilbert-basis scaling operator multiplying coordinate `(F, b)` by `walshWeight F`. -/
noncomputable def scaleWalshCLM : HSpace →L[ℝ] HSpace :=
  ProbabilityTheory.hilbertBasisDiagCLM stdBasis (fun p ↦ walshWeight p.1)

/-- Positive injective trace-class diagonal covariance operator `scaleWalshCLM ∘L scaleWalshCLM`. -/
noncomputable def covWalshCLM : HSpace →L[ℝ] HSpace :=
  ProbabilityTheory.hilbertBasisDiagCLM stdBasis (fun p ↦ (walshWeight p.1) ^ 2)

private lemma memℓp_walshWeight_infty :
    Memℓp (fun p : Idx ↦ walshWeight p.1) ∞ := by
  rw [memℓp_infty_iff]
  refine ⟨1, ?_⟩
  rintro _ ⟨p, rfl⟩
  dsimp only
  rw [Real.norm_of_nonneg (walshWeight_pos p.1).le]
  exact walshWeight_le_one p.1

private lemma memℓp_walshWeight_sq_infty :
    Memℓp (fun p : Idx ↦ (walshWeight p.1) ^ 2) ∞ := by
  rw [memℓp_infty_iff]
  refine ⟨1, ?_⟩
  rintro _ ⟨p, rfl⟩
  dsimp only
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [walshWeight_pos p.1, walshWeight_le_one p.1]

private lemma scaleWalshCLM_apply (x : HSpace) (p : Idx) :
    scaleWalshCLM x p = walshWeight p.1 * x p := by
  simpa [scaleWalshCLM, stdBasis_repr_apply] using
    ProbabilityTheory.repr_hilbertBasisDiagCLM_apply stdBasis memℓp_walshWeight_infty x p

private lemma covWalshCLM_apply (x : HSpace) (p : Idx) :
    covWalshCLM x p = (walshWeight p.1) ^ 2 * x p := by
  simpa [covWalshCLM, stdBasis_repr_apply] using
    ProbabilityTheory.repr_hilbertBasisDiagCLM_apply stdBasis memℓp_walshWeight_sq_infty x p

private lemma coordComplex_scaleWalshCLM (x : HSpace) (F : Finset ℕ) :
    coordComplex (scaleWalshCLM x) F = (walshWeight F : ℂ) * coordComplex x F := by
  simp [coordComplex, scaleWalshCLM_apply]; ring

lemma covWalshCLM_eq_comp_scaleWalshCLM :
    covWalshCLM = scaleWalshCLM ∘L scaleWalshCLM := by
  ext x p
  simp [covWalshCLM_apply, scaleWalshCLM_apply, sq, mul_assoc]

lemma adjoint_scaleWalshCLM :
    ContinuousLinearMap.adjoint scaleWalshCLM = scaleWalshCLM :=
  (ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (ProbabilityTheory.isSelfAdjoint_hilbertBasisDiagCLM stdBasis _))

lemma isPositive_covWalshCLM : covWalshCLM.IsPositive :=
  ProbabilityTheory.isPositive_hilbertBasisDiagCLM stdBasis fun _ ↦ sq_nonneg _

lemma mem_traceClass_covWalshCLM :
    covWalshCLM ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge HSpace HSpace).finiteSubmodule :=
  ProbabilityTheory.hilbertBasisDiagCLM_mem_traceClass stdBasis <|
    summable_walshWeight_sq_idx.congr fun _ ↦ (abs_of_nonneg (sq_nonneg _)).symm

lemma ker_covWalshCLM_eq_bot :
    LinearMap.ker (covWalshCLM : HSpace →ₗ[ℝ] HSpace) = ⊥ :=
  (ProbabilityTheory.ker_hilbertBasisDiagCLM_eq_bot_iff stdBasis memℓp_walshWeight_sq_infty).mpr
    fun p ↦ pow_ne_zero 2 (walshWeight_ne_zero p.1)

/-- Real continuous linear operator on `HSpace` multiplying every complex coordinate by `ζ : ℂ`. -/
noncomputable def mulScalarCLM (ζ : ℂ) : HSpace →L[ℝ] HSpace :=
  mkComplexCLM (fun z F ↦ ζ * z F)
    (fun _ _ _ ↦ mul_add _ _ _)
    (fun c z F ↦ by ring)
    (norm_nonneg ζ)
    fun x ↦ by
      have hx := summable_norm_sq_coordComplex x
      have hcongr : (fun F ↦ ‖ζ * coordComplex x F‖ ^ 2) =
          fun F ↦ ‖ζ‖ ^ 2 * ‖coordComplex x F‖ ^ 2 := funext fun F ↦ by rw [norm_mul, mul_pow]
      rw [hcongr]
      exact ⟨hx.mul_left _, by rw [tsum_mul_left]⟩

lemma coordComplex_mulScalarCLM (ζ : ℂ) (x : HSpace) (F : Finset ℕ) :
    coordComplex (mulScalarCLM ζ x) F = ζ * coordComplex x F :=
  coordComplex_mkComplexCLM _ _ _ _ _ x F

lemma mulScalarCLM_comp (ζ₁ ζ₂ : ℂ) :
    mulScalarCLM ζ₁ ∘L mulScalarCLM ζ₂ = mulScalarCLM (ζ₁ * ζ₂) :=
  ext_clm_coordComplex fun x F ↦ by
    simp [coordComplex_mulScalarCLM, mul_assoc]

lemma mulScalarCLM_one :
    mulScalarCLM 1 = ContinuousLinearMap.id ℝ HSpace :=
  ext_clm_coordComplex fun x F ↦ by simp [coordComplex_mulScalarCLM]

private lemma mulScalarCLM_pow (ζ : ℂ) (r : ℕ) :
    (mulScalarCLM ζ) ^ r = mulScalarCLM (ζ ^ r) := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, ContinuousLinearMap.one_def, mulScalarCLM_one]
  | succ r ih => rw [pow_succ, pow_succ, ih, ← mulScalarCLM_comp]; rfl

private lemma adjoint_mulScalarCLM (ζ : ℂ) :
    ContinuousLinearMap.adjoint (mulScalarCLM ζ) = mulScalarCLM (conj ζ) := by
  ext x : 1
  refine ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_hspace_eq_tsum_re_coordComplex,
    inner_hspace_eq_tsum_re_coordComplex]
  refine tsum_congr fun F ↦ ?_
  rw [coordComplex_mulScalarCLM, coordComplex_mulScalarCLM, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  congr 1; ring

private noncomputable def symmDiffEquiv (j : ℕ) : Finset ℕ ≃ Finset ℕ where
  toFun F := F ∆ {j}
  invFun F := F ∆ {j}
  left_inv F := symmDiff_singleton_involutive F j
  right_inv F := symmDiff_singleton_involutive F j

private lemma summable_symmDiff_singleton (j : ℕ) {f : Finset ℕ → ℝ} (hf : Summable f) :
    Summable (fun F ↦ f (F ∆ {j})) :=
  hf.comp_injective (symmDiffEquiv j).injective

private lemma tsum_symmDiff_singleton (j : ℕ) (f : Finset ℕ → ℝ) :
    (∑' F, f (F ∆ {j})) = ∑' F, f F :=
  Equiv.tsum_eq (symmDiffEquiv j) f

private lemma weighted_two_term_tsum_bound (j : ℕ) {K A B : ℝ} (hK : 0 ≤ K)
    (hAB : A + B ≤ K) {z w : Finset ℕ → ℂ}
    (hz : Summable (fun F ↦ ‖z F‖ ^ 2))
    (hpt : ∀ F, ‖w F‖ ≤ A * ‖z F‖ + B * ‖z (F ∆ {j})‖)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Summable (fun F ↦ ‖w F‖ ^ 2) ∧
      (∑' F, ‖w F‖ ^ 2) ≤ K ^ 2 * ∑' F, ‖z F‖ ^ 2 := by
  have hz_symm : Summable (fun F ↦ ‖z (F ∆ {j})‖ ^ 2) := summable_symmDiff_singleton j hz
  let c₁ : ℝ := A ^ 2 + A * B
  let c₂ : ℝ := B ^ 2 + A * B
  have hpt_sq (F : Finset ℕ) :
      ‖w F‖ ^ 2 ≤ c₁ * ‖z F‖ ^ 2 + c₂ * ‖z (F ∆ {j})‖ ^ 2 := by
    have hrhs_nn : 0 ≤ A * ‖z F‖ + B * ‖z (F ∆ {j})‖ :=
      add_nonneg (mul_nonneg hA (norm_nonneg _)) (mul_nonneg hB (norm_nonneg _))
    have hsq := sq_le_sq' (by linarith [norm_nonneg (w F)]) (hpt F)
    dsimp [c₁, c₂]
    nlinarith [sq_nonneg (‖z F‖ - ‖z (F ∆ {j})‖), mul_nonneg hA hB]
  have hdom : Summable (fun F ↦ c₁ * ‖z F‖ ^ 2 + c₂ * ‖z (F ∆ {j})‖ ^ 2) :=
    (hz.mul_left c₁).add (hz_symm.mul_left c₂)
  have hw : Summable (fun F ↦ ‖w F‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt_sq hdom
  refine ⟨hw, ?_⟩
  have hc_le : c₁ + c₂ ≤ K ^ 2 := by
    have : c₁ + c₂ = (A + B) ^ 2 := by dsimp [c₁, c₂]; ring
    rw [this]
    nlinarith [add_nonneg hA hB]
  calc
    (∑' F, ‖w F‖ ^ 2)
        ≤ ∑' F, (c₁ * ‖z F‖ ^ 2 + c₂ * ‖z (F ∆ {j})‖ ^ 2) := hw.tsum_le_tsum hpt_sq hdom
    _ = c₁ * (∑' F, ‖z F‖ ^ 2) + c₂ * (∑' F, ‖z (F ∆ {j})‖ ^ 2) := by
          rw [Summable.tsum_add (hz.mul_left c₁) (hz_symm.mul_left c₂),
            tsum_mul_left, tsum_mul_left]
    _ = (c₁ + c₂) * ∑' F, ‖z F‖ ^ 2 := by
          rw [tsum_symmDiff_singleton j (fun F ↦ ‖z F‖ ^ 2)]; ring
    _ ≤ K ^ 2 * ∑' F, ‖z F‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hc_le (tsum_nonneg fun _ ↦ sq_nonneg _)

private noncomputable def uStepFun (j : ℕ) (u : ℂ) (z : Finset ℕ → ℂ) (F : Finset ℕ) : ℂ :=
  ((1 + u) / 2) * z F + ((1 - u) / 2) * z (F ∆ {j})

private noncomputable def walshRatio (j : ℕ) (F : Finset ℕ) : ℝ :=
  if j ∈ F then ρWeight j else (ρWeight j)⁻¹

private lemma walshRatio_nonneg (j : ℕ) (F : Finset ℕ) : 0 ≤ walshRatio j F := by
  dsimp [walshRatio]
  split_ifs
  · exact (ρWeight_pos j).le
  · exact inv_nonneg.mpr (ρWeight_pos j).le

private lemma walshRatio_le_inv (j : ℕ) (F : Finset ℕ) : walshRatio j F ≤ (ρWeight j)⁻¹ := by
  dsimp [walshRatio]
  split_ifs with hj
  · have hle1 : ρWeight j ≤ 1 := (ρWeight_le_half j).trans (by norm_num)
    exact hle1.trans ((one_le_inv₀ (ρWeight_pos j)).mpr hle1)
  · exact le_rfl

private lemma norm_complex_walshRatio_le (j : ℕ) (F : Finset ℕ) :
    ‖(walshRatio j F : ℂ)‖ ≤ (ρWeight j)⁻¹ := by
  rw [Complex.norm_real, Real.norm_of_nonneg (walshRatio_nonneg j F)]
  exact walshRatio_le_inv j F

private lemma walshRatio_mul_symmDiff (j : ℕ) (F : Finset ℕ) :
    walshRatio j F * walshRatio j (F ∆ {j}) = 1 := by
  dsimp [walshRatio]
  have hmem : j ∈ F ∆ {j} ↔ j ∉ F := by simp [Finset.mem_symmDiff]
  by_cases hj : j ∈ F
  · have hj' : j ∉ F ∆ {j} := hmem.not.mpr (not_not.mpr hj)
    rw [ite_eq_left hj, ite_eq_right hj', mul_inv_cancel₀ (ρWeight_ne_zero j)]
  · have hj' : j ∈ F ∆ {j} := hmem.mpr hj
    rw [ite_eq_right hj, ite_eq_left hj', inv_mul_cancel₀ (ρWeight_ne_zero j)]

private noncomputable def mStepFun (j : ℕ) (u : ℂ) (z : Finset ℕ → ℂ) (F : Finset ℕ) : ℂ :=
  ((1 + u) / 2) * z F + (walshRatio j F : ℂ) * ((1 - u) / 2) * z (F ∆ {j})

private lemma norm_uStepFun_bound (j : ℕ) (u : ℂ) (x : HSpace) :
    Summable (fun F ↦ ‖uStepFun j u (coordComplex x) F‖ ^ 2) ∧
      (∑' F, ‖uStepFun j u (coordComplex x) F‖ ^ 2) ≤
        (‖(1 + u) / 2‖ + ‖(1 - u) / 2‖) ^ 2 * ∑' F, ‖coordComplex x F‖ ^ 2 :=
  weighted_two_term_tsum_bound j (add_nonneg (norm_nonneg _) (norm_nonneg _)) le_rfl
    (summable_norm_sq_coordComplex x)
    (fun F ↦ by
      dsimp [uStepFun]
      exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul]))
    (norm_nonneg _) (norm_nonneg _)

/-- Unweighted two-coordinate Walsh operator mixing complex coordinates `F` and `F ∆ {j}` with
parameter `u : ℂ`. -/
noncomputable def uStepCLM (j : ℕ) (u : ℂ) : HSpace →L[ℝ] HSpace :=
  mkComplexCLM (uStepFun j u)
    (fun z₁ z₂ F ↦ by dsimp [uStepFun]; ring)
    (fun c z F ↦ by dsimp [uStepFun]; ring)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (norm_uStepFun_bound j u)

private lemma coordComplex_uStepCLM (j : ℕ) (u : ℂ) (x : HSpace) (F : Finset ℕ) :
    coordComplex (uStepCLM j u x) F = uStepFun j u (coordComplex x) F :=
  coordComplex_mkComplexCLM _ _ _ _ _ x F

private lemma norm_mStepFun_bound (j : ℕ) (u : ℂ) (x : HSpace) :
    Summable (fun F ↦ ‖mStepFun j u (coordComplex x) F‖ ^ 2) ∧
      (∑' F, ‖mStepFun j u (coordComplex x) F‖ ^ 2) ≤
        (‖(1 + u) / 2‖ + (ρWeight j)⁻¹ * ‖(1 - u) / 2‖) ^ 2 * ∑' F, ‖coordComplex x F‖ ^ 2 :=
  weighted_two_term_tsum_bound j
    (add_nonneg (norm_nonneg ((1 + u) / 2))
      (mul_nonneg (inv_nonneg.mpr (ρWeight_pos j).le) (norm_nonneg ((1 - u) / 2))))
    le_rfl (summable_norm_sq_coordComplex x)
    (fun F ↦ by
      dsimp [mStepFun]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul]
      exact add_le_add_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (norm_complex_walshRatio_le j F)
            (norm_nonneg ((1 - u) / 2)))
          (norm_nonneg (coordComplex x (F ∆ {j})))) _)
    (norm_nonneg ((1 + u) / 2))
    (mul_nonneg (inv_nonneg.mpr (ρWeight_pos j).le) (norm_nonneg ((1 - u) / 2)))

/-- Weighted two-coordinate Walsh operator intertwined with `uStepCLM j u` by `scaleWalshCLM`. -/
noncomputable def mStepCLM (j : ℕ) (u : ℂ) : HSpace →L[ℝ] HSpace :=
  mkComplexCLM (mStepFun j u)
    (fun z₁ z₂ F ↦ by dsimp [mStepFun]; ring)
    (fun c z F ↦ by dsimp [mStepFun]; ring)
    (add_nonneg (norm_nonneg ((1 + u) / 2))
      (mul_nonneg (inv_nonneg.mpr (ρWeight_pos j).le) (norm_nonneg ((1 - u) / 2))))
    (norm_mStepFun_bound j u)

private lemma coordComplex_mStepCLM (j : ℕ) (u : ℂ) (x : HSpace) (F : Finset ℕ) :
    coordComplex (mStepCLM j u x) F = mStepFun j u (coordComplex x) F :=
  coordComplex_mkComplexCLM _ _ _ _ _ x F

private lemma mStepCLM_intertwine_scaleWalshCLM (j : ℕ) (u : ℂ) :
    mStepCLM j u ∘L scaleWalshCLM = scaleWalshCLM ∘L uStepCLM j u := by
  refine ext_clm_coordComplex fun x F ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, coordComplex_mStepCLM, coordComplex_scaleWalshCLM,
    coordComplex_uStepCLM, mStepFun, uStepFun]
  have hw : (walshRatio j F : ℂ) * (walshWeight (F ∆ {j}) : ℂ) = (walshWeight F : ℂ) := by
    norm_cast
    rw [walshWeight_symmDiff_singleton F j, walshRatio]
    by_cases hj : j ∈ F
    · rw [ite_eq_left hj, ite_eq_left hj, ← mul_assoc, mul_inv_cancel₀ (ρWeight_ne_zero j), one_mul]
    · rw [ite_eq_right hj, ite_eq_right hj, ← mul_assoc, inv_mul_cancel₀ (ρWeight_ne_zero j),
        one_mul]
  linear_combination ((1 - u) / 2) * coordComplex x (F ∆ {j}) * hw

lemma uStepCLM_one (j : ℕ) :
    uStepCLM j 1 = ContinuousLinearMap.id ℝ HSpace :=
  ext_clm_coordComplex fun x F ↦ by simp [coordComplex_uStepCLM, uStepFun]

lemma mStepCLM_one (j : ℕ) :
    mStepCLM j 1 = ContinuousLinearMap.id ℝ HSpace :=
  ext_clm_coordComplex fun x F ↦ by simp [coordComplex_mStepCLM, mStepFun]

private lemma uStepCLM_comp_same (j : ℕ) (u₁ u₂ : ℂ) :
    uStepCLM j u₁ ∘L uStepCLM j u₂ = uStepCLM j (u₁ * u₂) :=
  ext_clm_coordComplex fun x F ↦ by
    simp only [ContinuousLinearMap.comp_apply, coordComplex_uStepCLM, uStepFun,
      symmDiff_singleton_involutive]
    ring

private lemma symmDiff_singleton_comm_right (F : Finset ℕ) (j₁ j₂ : ℕ) :
    (F ∆ {j₁}) ∆ {j₂} = (F ∆ {j₂}) ∆ {j₁} := by
  rw [symmDiff_assoc, @symmDiff_comm (Finset ℕ) _ ({j₁} : Finset ℕ) {j₂}, ← symmDiff_assoc]

private lemma uStepCLM_comm (j₁ j₂ : ℕ) (u₁ u₂ : ℂ) :
    uStepCLM j₁ u₁ ∘L uStepCLM j₂ u₂ = uStepCLM j₂ u₂ ∘L uStepCLM j₁ u₁ := by
  by_cases h12 : j₁ = j₂
  · subst h12; rw [uStepCLM_comp_same, uStepCLM_comp_same, mul_comm]
  · refine ext_clm_coordComplex fun x F ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, coordComplex_uStepCLM, uStepFun,
      symmDiff_singleton_comm_right F j₁ j₂]
    ring

private lemma mStepCLM_comp_same (j : ℕ) (u₁ u₂ : ℂ) :
    mStepCLM j u₁ ∘L mStepCLM j u₂ = mStepCLM j (u₁ * u₂) := by
  refine ext_clm_coordComplex fun x F ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, coordComplex_mStepCLM, mStepFun,
    symmDiff_singleton_involutive]
  have hprod : (walshRatio j F : ℂ) * (walshRatio j (F ∆ {j}) : ℂ) = 1 := by
    exact_mod_cast walshRatio_mul_symmDiff j F
  linear_combination ((1 - u₁) / 2) * ((1 - u₂) / 2) * coordComplex x F * hprod

private lemma walshRatio_symmDiff_of_ne {j₁ j₂ : ℕ} (h12 : j₁ ≠ j₂) (F : Finset ℕ) :
    walshRatio j₁ (F ∆ {j₂}) = walshRatio j₁ F := by
  have hm : j₁ ∈ F ∆ {j₂} ↔ j₁ ∈ F := by simp [Finset.mem_symmDiff, h12]
  dsimp [walshRatio]; simp [hm]

private lemma mStepCLM_comm (j₁ j₂ : ℕ) (u₁ u₂ : ℂ) :
    mStepCLM j₁ u₁ ∘L mStepCLM j₂ u₂ = mStepCLM j₂ u₂ ∘L mStepCLM j₁ u₁ := by
  by_cases h12 : j₁ = j₂
  · subst h12; rw [mStepCLM_comp_same, mStepCLM_comp_same, mul_comm]
  · refine ext_clm_coordComplex fun x F ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, coordComplex_mStepCLM, mStepFun,
      walshRatio_symmDiff_of_ne h12, walshRatio_symmDiff_of_ne (Ne.symm h12),
      symmDiff_singleton_comm_right F j₁ j₂]
    ring

private lemma mStepCLM_comm_mulScalarCLM (j : ℕ) (u ζ : ℂ) :
    mStepCLM j u ∘L mulScalarCLM ζ = mulScalarCLM ζ ∘L mStepCLM j u :=
  ext_clm_coordComplex fun x F ↦ by
    simp only [ContinuousLinearMap.comp_apply, coordComplex_mStepCLM, coordComplex_mulScalarCLM,
      mStepFun]; ring

private lemma uStepCLM_comm_mulScalarCLM (j : ℕ) (u ζ : ℂ) :
    uStepCLM j u ∘L mulScalarCLM ζ = mulScalarCLM ζ ∘L uStepCLM j u :=
  ext_clm_coordComplex fun x F ↦ by
    simp only [ContinuousLinearMap.comp_apply, coordComplex_uStepCLM, coordComplex_mulScalarCLM,
      uStepFun]; ring

lemma scaleWalshCLM_comm_mulScalarCLM (ζ : ℂ) :
    scaleWalshCLM ∘L mulScalarCLM ζ = mulScalarCLM ζ ∘L scaleWalshCLM :=
  ext_clm_coordComplex fun x F ↦ by
    simp only [ContinuousLinearMap.comp_apply, coordComplex_scaleWalshCLM,
      coordComplex_mulScalarCLM]; ring

lemma norm_uStepCLM_sub_id_le (j : ℕ) (u : ℂ) :
    ‖uStepCLM j u - ContinuousLinearMap.id ℝ HSpace‖ ≤ ‖u - 1‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let y := (uStepCLM j u - ContinuousLinearMap.id ℝ HSpace) x
  have hy_pt (F : Finset ℕ) :
      ‖coordComplex y F‖ ≤
        (‖u - 1‖ / 2) * ‖coordComplex x F‖ + (‖u - 1‖ / 2) * ‖coordComplex x (F ∆ {j})‖ := by
    have hcoord : coordComplex y F =
        ((u - 1) / 2) * coordComplex x F + ((1 - u) / 2) * coordComplex x (F ∆ {j}) := by
      change coordComplex (uStepCLM j u x - x) F = _
      have hsub : coordComplex (uStepCLM j u x - x) F =
          coordComplex (uStepCLM j u x) F - coordComplex x F := by simp [coordComplex]; ring
      rw [hsub, coordComplex_uStepCLM, uStepFun]; ring
    rw [hcoord]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_div, norm_div, RCLike.norm_ofNat, norm_sub_rev 1 u]
  have hy_bd := weighted_two_term_tsum_bound j (norm_nonneg (u - 1)) (by linarith)
    (summable_norm_sq_coordComplex x) hy_pt (by positivity) (by positivity)
  have hy_sq : ‖y‖ ^ 2 ≤ (‖u - 1‖ * ‖x‖) ^ 2 := by
    rw [norm_sq_hspace_eq_tsum_coordComplex y, mul_pow, norm_sq_hspace_eq_tsum_coordComplex x]
    exact hy_bd.2
  nlinarith [norm_nonneg y, mul_nonneg (norm_nonneg (u - 1)) (norm_nonneg x)]

lemma norm_mStepCLM_sub_id_le (j : ℕ) (u : ℂ) :
    ‖mStepCLM j u - ContinuousLinearMap.id ℝ HSpace‖ ≤ (ρWeight j)⁻¹ * ‖u - 1‖ := by
  have hC_nn : 0 ≤ (ρWeight j)⁻¹ * ‖u - 1‖ :=
    mul_nonneg (inv_nonneg.mpr (ρWeight_pos j).le) (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun x ↦ ?_
  let y := (mStepCLM j u - ContinuousLinearMap.id ℝ HSpace) x
  have h1_le_inv : 1 ≤ (ρWeight j)⁻¹ :=
    (one_le_inv₀ (ρWeight_pos j)).mpr ((ρWeight_le_half j).trans (by norm_num))
  have hy_pt (F : Finset ℕ) :
      ‖coordComplex y F‖ ≤
        ((ρWeight j)⁻¹ * ‖u - 1‖ / 2) * ‖coordComplex x F‖ +
          ((ρWeight j)⁻¹ * ‖u - 1‖ / 2) * ‖coordComplex x (F ∆ {j})‖ := by
    have hcoord : coordComplex y F =
        ((u - 1) / 2) * coordComplex x F +
          (walshRatio j F : ℂ) * ((1 - u) / 2) * coordComplex x (F ∆ {j}) := by
      change coordComplex (mStepCLM j u x - x) F = _
      have hsub : coordComplex (mStepCLM j u x - x) F =
          coordComplex (mStepCLM j u x) F - coordComplex x F := by simp [coordComplex]; ring
      rw [hsub, coordComplex_mStepCLM, mStepFun]; ring
    rw [hcoord]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_div, RCLike.norm_ofNat, norm_sub_rev 1 u]
    have h1 : (‖u - 1‖ / 2) * ‖coordComplex x F‖ ≤
        ((ρWeight j)⁻¹ * ‖u - 1‖ / 2) * ‖coordComplex x F‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      nlinarith [norm_nonneg (u - 1)]
    have h2 : ‖(walshRatio j F : ℂ)‖ * (‖u - 1‖ / 2) * ‖coordComplex x (F ∆ {j})‖ ≤
        ((ρWeight j)⁻¹ * ‖u - 1‖ / 2) * ‖coordComplex x (F ∆ {j})‖ := by
      have hmul : ‖(walshRatio j F : ℂ)‖ * (‖u - 1‖ / 2) ≤ (ρWeight j)⁻¹ * ‖u - 1‖ / 2 := by
        calc
          ‖(walshRatio j F : ℂ)‖ * (‖u - 1‖ / 2)
              ≤ (ρWeight j)⁻¹ * (‖u - 1‖ / 2) :=
                mul_le_mul_of_nonneg_right (norm_complex_walshRatio_le j F)
                  (div_nonneg (norm_nonneg (u - 1)) zero_le_two)
          _ = (ρWeight j)⁻¹ * ‖u - 1‖ / 2 := (mul_div_assoc _ _ _).symm
      exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
    exact add_le_add h1 h2
  have hy_bd := weighted_two_term_tsum_bound j hC_nn (by linarith)
    (summable_norm_sq_coordComplex x) hy_pt (div_nonneg hC_nn zero_le_two)
    (div_nonneg hC_nn zero_le_two)
  have hy_sq : ‖y‖ ^ 2 ≤ (((ρWeight j)⁻¹ * ‖u - 1‖) * ‖x‖) ^ 2 := by
    rw [norm_sq_hspace_eq_tsum_coordComplex y, mul_pow, norm_sq_hspace_eq_tsum_coordComplex x]
    exact hy_bd.2
  nlinarith [norm_nonneg y, mul_nonneg hC_nn (norm_nonneg x)]

private lemma adjoint_uStepCLM (j : ℕ) (u : ℂ) :
    ContinuousLinearMap.adjoint (uStepCLM j u) = uStepCLM j (conj u) := by
  ext x : 1
  refine ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_hspace_eq_tsum_re_coordComplex,
    inner_hspace_eq_tsum_re_coordComplex]
  let f1 : Finset ℕ → ℝ := fun F ↦
    ((((1 + u) / 2) * coordComplex y F) * conj (coordComplex x F)).re
  let f2 : Finset ℕ → ℝ := fun F ↦
    ((((1 - u) / 2) * coordComplex y (F ∆ {j})) * conj (coordComplex x F)).re
  let g1 : Finset ℕ → ℝ := fun F ↦
    (coordComplex y F * conj (((1 + conj u) / 2) * coordComplex x F)).re
  let g2 : Finset ℕ → ℝ := fun F ↦
    (coordComplex y F * conj (((1 - conj u) / 2) * coordComplex x (F ∆ {j}))).re
  have hbound_pair (c : ℂ) (v w : Finset ℕ → ℂ)
      (hv : Summable (fun F ↦ ‖v F‖ ^ 2)) (hw : Summable (fun F ↦ ‖w F‖ ^ 2)) :
      Summable (fun F ↦ ((c * v F) * conj (w F)).re) := by
    refine .of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun F ↦ ?_) ((hv.add hw).mul_left (‖c‖ / 2))
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖v F‖ - ‖w F‖), norm_nonneg c]
  have hy := summable_norm_sq_coordComplex y
  have hx := summable_norm_sq_coordComplex x
  have hy_symm := summable_symmDiff_singleton j hy
  have hx_symm := summable_symmDiff_singleton j hx
  have hf1 : Summable f1 := hbound_pair _ _ _ hy hx
  have hf2 : Summable f2 := hbound_pair _ _ _ hy_symm hx
  have hg1 : Summable g1 := by
    refine (hbound_pair ((1 + u) / 2) (coordComplex y) (coordComplex x) hy hx).congr fun F ↦ ?_
    dsimp [g1]; congr 1
    simp only [map_mul, map_div₀, map_add, map_one, RCLike.conj_conj, Complex.conj_ofNat]
    ring
  have hg2 : Summable g2 := by
    refine (hbound_pair ((1 - u) / 2) (coordComplex y) (fun F ↦ coordComplex x (F ∆ {j}))
      hy hx_symm).congr fun F ↦ ?_
    dsimp [g2]; congr 1
    simp only [map_mul, map_div₀, map_sub, map_one, RCLike.conj_conj, Complex.conj_ofNat]
    ring
  have lhs_eq : (∑' F, (coordComplex (uStepCLM j u y) F * conj (coordComplex x F)).re) =
      (∑' F, f1 F) + ∑' F, f2 F := by
    rw [← Summable.tsum_add hf1 hf2]
    refine tsum_congr fun F ↦ ?_
    simp only [coordComplex_uStepCLM, uStepFun, add_mul, Complex.add_re, f1, f2]
  have rhs_eq : (∑' F, (coordComplex y F * conj (coordComplex (uStepCLM j (conj u) x) F)).re) =
      (∑' F, g1 F) + ∑' F, g2 F := by
    rw [← Summable.tsum_add hg1 hg2]
    refine tsum_congr fun F ↦ ?_
    simp only [coordComplex_uStepCLM, uStepFun, map_add, mul_add, Complex.add_re, g1, g2]
  rw [lhs_eq, rhs_eq]
  congr 1
  · refine tsum_congr fun F ↦ ?_
    dsimp [f1, g1]; congr 1
    simp only [map_mul, map_div₀, map_add, map_one, RCLike.conj_conj, Complex.conj_ofNat]
    ring
  · rw [← tsum_symmDiff_singleton j g2]
    refine tsum_congr fun F ↦ ?_
    dsimp [f2, g2]
    rw [symmDiff_singleton_involutive]
    congr 1
    simp only [map_mul, map_div₀, map_sub, map_one, RCLike.conj_conj, Complex.conj_ofNat]
    ring

private lemma uStepCLM_comp_adjoint_of_norm_eq_one (j : ℕ) {u : ℂ} (hu : ‖u‖ = 1) :
    uStepCLM j u ∘L ContinuousLinearMap.adjoint (uStepCLM j u) =
      ContinuousLinearMap.id ℝ HSpace := by
  have hu_conj : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
  rw [adjoint_uStepCLM, uStepCLM_comp_same, hu_conj, uStepCLM_one]

lemma adjoint_comp_uStepCLM_of_norm_eq_one (j : ℕ) {u : ℂ} (hu : ‖u‖ = 1) :
    ContinuousLinearMap.adjoint (uStepCLM j u) ∘L uStepCLM j u =
      ContinuousLinearMap.id ℝ HSpace := by
  have hconj_u : conj u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
  rw [adjoint_uStepCLM, uStepCLM_comp_same, hconj_u, uStepCLM_one]

/-! ### 4. Convergent infinite products in the Banach algebra `HSpace →L[ℝ] HSpace` -/

/-- Ordered finite operator product `A 0 ∘L A 1 ∘L ⋯ ∘L A (N - 1)` in `HSpace →L[ℝ] HSpace`. -/
noncomputable def finProdCLM (A : ℕ → HSpace →L[ℝ] HSpace) (N : ℕ) : HSpace →L[ℝ] HSpace :=
  Nat.rec (ContinuousLinearMap.id ℝ HSpace) (fun n acc ↦ acc ∘L A n) N

lemma finProdCLM_zero (A : ℕ → HSpace →L[ℝ] HSpace) :
    finProdCLM A 0 = ContinuousLinearMap.id ℝ HSpace := by rfl

lemma finProdCLM_succ (A : ℕ → HSpace →L[ℝ] HSpace) (N : ℕ) :
    finProdCLM A (N + 1) = finProdCLM A N ∘L A N := by rfl

lemma norm_id_hspace_le_one :
    ‖ContinuousLinearMap.id ℝ HSpace‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp

private lemma norm_finProdCLM_le (A : ℕ → HSpace →L[ℝ] HSpace) (N : ℕ) :
    ‖finProdCLM A N‖ ≤ ∏ j ∈ Finset.range N, (1 + ‖A j - ContinuousLinearMap.id ℝ HSpace‖) := by
  induction N with
  | zero =>
    simp only [finProdCLM_zero, Finset.range_zero, Finset.prod_empty]
    exact norm_id_hspace_le_one
  | succ N ih =>
    rw [finProdCLM_succ, Finset.prod_range_succ]
    have hA_le : ‖A N‖ ≤ 1 + ‖A N - ContinuousLinearMap.id ℝ HSpace‖ := by
      have htri := norm_add_le (ContinuousLinearMap.id ℝ HSpace)
        (A N - ContinuousLinearMap.id ℝ HSpace)
      rw [add_sub_cancel] at htri
      exact htri.trans (add_le_add_left norm_id_hspace_le_one _)
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.range N, (1 + ‖A j - ContinuousLinearMap.id ℝ HSpace‖) :=
      Finset.prod_nonneg fun j _ ↦ add_nonneg zero_le_one (norm_nonneg _)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ih hA_le (norm_nonneg _) hprod_nn)

private lemma prod_one_add_le_exp_tsum {A : ℕ → HSpace →L[ℝ] HSpace} {c : ℕ → ℝ}
    (hc_sum : Summable c) (hbd : ∀ j, ‖A j - ContinuousLinearMap.id ℝ HSpace‖ ≤ c j) (N : ℕ) :
    ∏ j ∈ Finset.range N, (1 + ‖A j - ContinuousLinearMap.id ℝ HSpace‖) ≤
      Real.exp (∑' j, c j) := by
  have hc_nn (j : ℕ) : 0 ≤ c j := (norm_nonneg _).trans (hbd j)
  calc
    ∏ j ∈ Finset.range N, (1 + ‖A j - ContinuousLinearMap.id ℝ HSpace‖)
        ≤ ∏ j ∈ Finset.range N, Real.exp (c j) := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ add_nonneg zero_le_one (norm_nonneg _))
            fun j _ ↦ ?_
          have h1 : 1 + ‖A j - ContinuousLinearMap.id ℝ HSpace‖ ≤ c j + 1 := by linarith [hbd j]
          exact h1.trans (Real.add_one_le_exp (c j))
    _ = Real.exp (∑ j ∈ Finset.range N, c j) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑' j, c j) :=
          Real.exp_le_exp.mpr (hc_sum.sum_le_tsum (Finset.range N) fun j _ ↦ hc_nn j)

private lemma norm_finProdCLM_le_exp {A : ℕ → HSpace →L[ℝ] HSpace} {c : ℕ → ℝ}
    (hc_sum : Summable c) (hbd : ∀ j, ‖A j - ContinuousLinearMap.id ℝ HSpace‖ ≤ c j) (N : ℕ) :
    ‖finProdCLM A N‖ ≤ Real.exp (∑' j, c j) :=
  (norm_finProdCLM_le A N).trans (prod_one_add_le_exp_tsum hc_sum hbd N)

private lemma norm_finProdCLM_sub_id_le (A : ℕ → HSpace →L[ℝ] HSpace) (N : ℕ) :
    ‖finProdCLM A N - ContinuousLinearMap.id ℝ HSpace‖ ≤
      (∏ j ∈ Finset.range N, (1 + ‖A j - ContinuousLinearMap.id ℝ HSpace‖)) - 1 := by
  induction N with
  | zero => simp [finProdCLM_zero]
  | succ N ih =>
    let d := ‖A N - ContinuousLinearMap.id ℝ HSpace‖
    let P := ∏ j ∈ Finset.range N, (1 + ‖A j - ContinuousLinearMap.id ℝ HSpace‖)
    have hsplit : finProdCLM A (N + 1) - ContinuousLinearMap.id ℝ HSpace =
        (finProdCLM A N - ContinuousLinearMap.id ℝ HSpace) +
          finProdCLM A N ∘L (A N - ContinuousLinearMap.id ℝ HSpace) := by
      rw [finProdCLM_succ, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
      abel
    rw [hsplit, Finset.prod_range_succ]
    refine (norm_add_le _ _).trans ?_
    have hcomp : ‖finProdCLM A N ∘L (A N - ContinuousLinearMap.id ℝ HSpace)‖ ≤ P * d :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_finProdCLM_le A N) (norm_nonneg _))
    have : (P - 1) + P * d = P * (1 + d) - 1 := by ring
    linarith

private lemma norm_finProdCLM_Ico_diff_le {A : ℕ → HSpace →L[ℝ] HSpace} {c : ℕ → ℝ}
    (hc_sum : Summable c) (hbd : ∀ j, ‖A j - ContinuousLinearMap.id ℝ HSpace‖ ≤ c j)
    {M N : ℕ} (hMN : M ≤ N) :
    ‖finProdCLM A N - finProdCLM A M‖ ≤ Real.exp (∑' j, c j) * ∑ j ∈ Finset.Ico M N, c j := by
  induction N, hMN using Nat.le_induction with
  | base =>
    simp only [sub_self, norm_zero, Finset.Ico_self, Finset.sum_empty, mul_zero, le_refl]
  | succ k hMk ih =>
    have hsplit : finProdCLM A (k + 1) - finProdCLM A M =
        (finProdCLM A k - finProdCLM A M) +
          finProdCLM A k ∘L (A k - ContinuousLinearMap.id ℝ HSpace) := by
      rw [finProdCLM_succ, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
      abel
    rw [hsplit, Finset.sum_Ico_succ_top hMk, mul_add]
    refine (norm_add_le _ _).trans (add_le_add ih ?_)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (norm_finProdCLM_le_exp hc_sum hbd k) (hbd k) (norm_nonneg _)
        (Real.exp_pos _).le)

/-- Operator-norm convergence of `finProdCLM A` whenever `‖A j - id‖` is bounded by a summable
sequence `c`, together with the quantitative bound `‖L - id‖ ≤ exp(∑' j, c j) - 1`. -/
lemma exists_tendsto_finProdCLM {A : ℕ → HSpace →L[ℝ] HSpace} {c : ℕ → ℝ}
    (hc_sum : Summable c) (hbd : ∀ j, ‖A j - ContinuousLinearMap.id ℝ HSpace‖ ≤ c j) :
    ∃ L : HSpace →L[ℝ] HSpace,
      Tendsto (finProdCLM A) atTop (𝓝 L) ∧
      ‖L - ContinuousLinearMap.id ℝ HSpace‖ ≤ Real.exp (∑' j, c j) - 1 := by
  have hc_nn (j : ℕ) : 0 ≤ c j := (norm_nonneg _).trans (hbd j)
  have h_cauchy : CauchySeq (finProdCLM A) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    let E : ℝ := Real.exp (∑' j, c j)
    have hE_pos : 0 < E := Real.exp_pos _
    obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.mp hc_sum (ε / E) (div_pos hε hE_pos)
    let M₀ : ℕ := s₀.sup id + 1
    refine ⟨M₀, fun N hN ↦ ?_⟩
    have hdisj : Disjoint (Finset.Ico M₀ N) s₀ := by
      rw [Finset.disjoint_left]
      intro j hj hs
      have h1 : M₀ ≤ j := (Finset.mem_Ico.mp hj).1
      have h2 : j ≤ s₀.sup id := Finset.le_sup (f := id) hs
      omega
    have hsum_lt : ∑ j ∈ Finset.Ico M₀ N, c j < ε / E := by
      simpa [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ hc_nn j)] using
        hs₀ (Finset.Ico M₀ N) hdisj
    rw [dist_eq_norm]
    exact (norm_finProdCLM_Ico_diff_le hc_sum hbd hN).trans_lt
      ((mul_lt_mul_of_pos_left hsum_lt hE_pos).trans_eq (mul_div_cancel₀ ε hE_pos.ne'))
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete h_cauchy
  refine ⟨L, hL, ?_⟩
  have h_each (N : ℕ) :
      ‖finProdCLM A N - ContinuousLinearMap.id ℝ HSpace‖ ≤ Real.exp (∑' j, c j) - 1 := by
    have h1 := norm_finProdCLM_sub_id_le A N
    have h2 := prod_one_add_le_exp_tsum hc_sum hbd N
    linarith
  exact le_of_tendsto ((hL.sub tendsto_const_nhds).norm) (Eventually.of_forall h_each)

/-! ### 5. Spectral Cesàro decay of unitary Walsh products and Gaussian weak mixing -/

/-- Element of `HSpace` supported on the single Walsh index `F₀` with complex coordinate `c`. -/
noncomputable def singleComplexVec (F₀ : Finset ℕ) (c : ℂ) : HSpace :=
  ⟨uncoordReal (fun F ↦ if F = F₀ then c else 0),
    (tsum_norm_sq_eq_tsum_coordComplex _ <|
      summable_of_ne_finset_zero (s := {F₀}) fun F hF ↦ by
        have hne : F ≠ F₀ := by simpa using hF
        simp [coordComplex_uncoordReal, ite_eq_right hne]).1⟩

lemma coordComplex_singleComplexVec (F₀ : Finset ℕ) (c : ℂ) (F : Finset ℕ) :
    coordComplex (singleComplexVec F₀ c) F = if F = F₀ then c else 0 := by
  dsimp [singleComplexVec]
  exact coordComplex_uncoordReal _ F

lemma single_eq_singleComplexVec (p : Idx) (a : ℝ) :
    (lp.single 2 p a : HSpace) =
      singleComplexVec p.1 (if p.2 then Complex.I * (a : ℂ) else (a : ℂ)) := by
  refine ext_coordComplex fun F ↦ ?_
  rw [coordComplex_singleComplexVec]
  rcases p with ⟨F₀, b⟩
  by_cases hF : F = F₀
  · subst hF
    cases b <;> simp [coordComplex]
  · cases b <;> simp [coordComplex, hF]

private lemma finProdCLM_uStep_comm_step (w : ℕ → ℂ) (N j : ℕ) (u : ℂ) :
    finProdCLM (fun k ↦ uStepCLM k (w k)) N ∘L uStepCLM j u =
      uStepCLM j u ∘L finProdCLM (fun k ↦ uStepCLM k (w k)) N := by
  induction N with
  | zero => simp [finProdCLM_zero]
  | succ N ih =>
    rw [finProdCLM_succ, ContinuousLinearMap.comp_assoc, uStepCLM_comm N j (w N) u,
      ← ContinuousLinearMap.comp_assoc, ih, ContinuousLinearMap.comp_assoc]

private lemma finProdCLM_mStep_comm_step (w : ℕ → ℂ) (N j : ℕ) (u : ℂ) :
    finProdCLM (fun k ↦ mStepCLM k (w k)) N ∘L mStepCLM j u =
      mStepCLM j u ∘L finProdCLM (fun k ↦ mStepCLM k (w k)) N := by
  induction N with
  | zero => simp [finProdCLM_zero]
  | succ N ih =>
    rw [finProdCLM_succ, ContinuousLinearMap.comp_assoc, mStepCLM_comm N j (w N) u,
      ← ContinuousLinearMap.comp_assoc, ih, ContinuousLinearMap.comp_assoc]

lemma finProdCLM_mStep_comm_mulScalar (w : ℕ → ℂ) (N : ℕ) (ζ : ℂ) :
    finProdCLM (fun k ↦ mStepCLM k (w k)) N ∘L mulScalarCLM ζ =
      mulScalarCLM ζ ∘L finProdCLM (fun k ↦ mStepCLM k (w k)) N := by
  induction N with
  | zero => simp [finProdCLM_zero]
  | succ N ih =>
    rw [finProdCLM_succ, ContinuousLinearMap.comp_assoc, mStepCLM_comm_mulScalarCLM N (w N) ζ,
      ← ContinuousLinearMap.comp_assoc, ih, ContinuousLinearMap.comp_assoc]

lemma finProdCLM_uStep_comm_mulScalar (w : ℕ → ℂ) (N : ℕ) (ζ : ℂ) :
    finProdCLM (fun k ↦ uStepCLM k (w k)) N ∘L mulScalarCLM ζ =
      mulScalarCLM ζ ∘L finProdCLM (fun k ↦ uStepCLM k (w k)) N := by
  induction N with
  | zero => simp [finProdCLM_zero]
  | succ N ih =>
    rw [finProdCLM_succ, ContinuousLinearMap.comp_assoc, uStepCLM_comm_mulScalarCLM N (w N) ζ,
      ← ContinuousLinearMap.comp_assoc, ih, ContinuousLinearMap.comp_assoc]

lemma finProdCLM_mStep_mul (w₁ w₂ : ℕ → ℂ) (N : ℕ) :
    finProdCLM (fun k ↦ mStepCLM k (w₁ k)) N ∘L finProdCLM (fun k ↦ mStepCLM k (w₂ k)) N =
      finProdCLM (fun k ↦ mStepCLM k (w₁ k * w₂ k)) N := by
  induction N with
  | zero => simp [finProdCLM_zero]
  | succ N ih =>
    rw [finProdCLM_succ, finProdCLM_succ, finProdCLM_succ, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (mStepCLM N (w₁ N)),
      ← finProdCLM_mStep_comm_step w₂ N N (w₁ N), ContinuousLinearMap.comp_assoc,
      mStepCLM_comp_same, ← ContinuousLinearMap.comp_assoc, ih]

lemma finProdCLM_uStep_mul (w₁ w₂ : ℕ → ℂ) (N : ℕ) :
    finProdCLM (fun k ↦ uStepCLM k (w₁ k)) N ∘L finProdCLM (fun k ↦ uStepCLM k (w₂ k)) N =
      finProdCLM (fun k ↦ uStepCLM k (w₁ k * w₂ k)) N := by
  induction N with
  | zero => simp [finProdCLM_zero]
  | succ N ih =>
    rw [finProdCLM_succ, finProdCLM_succ, finProdCLM_succ, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (uStepCLM N (w₁ N)),
      ← finProdCLM_uStep_comm_step w₂ N N (w₁ N), ContinuousLinearMap.comp_assoc,
      uStepCLM_comp_same, ← ContinuousLinearMap.comp_assoc, ih]

lemma finProdCLM_mStep_intertwine (w : ℕ → ℂ) (N : ℕ) :
    finProdCLM (fun k ↦ mStepCLM k (w k)) N ∘L scaleWalshCLM =
      scaleWalshCLM ∘L finProdCLM (fun k ↦ uStepCLM k (w k)) N := by
  induction N with
  | zero => simp [finProdCLM_zero]
  | succ N ih =>
    rw [finProdCLM_succ, finProdCLM_succ, ContinuousLinearMap.comp_assoc,
      mStepCLM_intertwine_scaleWalshCLM, ← ContinuousLinearMap.comp_assoc, ih,
      ContinuousLinearMap.comp_assoc]

lemma coordComplex_finProd_uStep_eq_prod (w : ℕ → ℂ) (F₀ : Finset ℕ) (c : ℂ) :
    ∀ (N : ℕ) (F : Finset ℕ),
      coordComplex (finProdCLM (fun j ↦ uStepCLM j (w j)) N (singleComplexVec F₀ c)) F =
        if F ∆ F₀ ⊆ Finset.range N then
          c * ∏ j ∈ Finset.range N,
            ((1 + w j * (if j ∈ F ∆ F₀ then -1 else 1)) / 2)
        else 0 := by
  intro N
  induction N with
  | zero =>
    intro F
    rw [finProdCLM_zero, ContinuousLinearMap.id_apply, coordComplex_singleComplexVec]
    have hiff : F ∆ F₀ ⊆ Finset.range 0 ↔ F = F₀ := by
      rw [Finset.range_zero, Finset.subset_empty]
      refine ⟨fun h ↦ symmDiff_eq_bot.mp h, fun h ↦ ?_⟩
      subst h; ext x; simp
    by_cases hF : F = F₀
    · subst hF
      rw [ite_eq_left rfl, ite_eq_left (hiff.mpr rfl)]
      simp
    · rw [ite_eq_right hF, ite_eq_right (mt hiff.mp hF)]
  | succ N ih =>
    intro F
    have hcomm : finProdCLM (fun j ↦ uStepCLM j (w j)) (N + 1) =
        uStepCLM N (w N) ∘L finProdCLM (fun j ↦ uStepCLM j (w j)) N :=
      finProdCLM_uStep_comm_step w N N (w N)
    rw [hcomm, ContinuousLinearMap.comp_apply, coordComplex_uStepCLM, uStepFun, ih F,
      ih (F ∆ {N})]
    have hN_symm_mem : N ∈ (F ∆ {N}) ∆ F₀ ↔ N ∉ F ∆ F₀ := by
      rw [symmDiff_right_comm, Finset.mem_symmDiff, Finset.mem_singleton]
      tauto
    have hlt_iff (j : ℕ) (hj : j < N) : j ∈ (F ∆ {N}) ∆ F₀ ↔ j ∈ F ∆ F₀ := by
      have hjN : j ≠ N := hj.ne
      rw [symmDiff_right_comm, Finset.mem_symmDiff, Finset.mem_singleton]
      simp [hjN]
    by_cases hsub_succ : F ∆ F₀ ⊆ Finset.range (N + 1)
    · rw [ite_eq_left hsub_succ, Finset.prod_range_succ]
      by_cases hN_mem : N ∈ F ∆ F₀
      · have hsub1 : ¬ F ∆ F₀ ⊆ Finset.range N := fun h ↦
          Nat.lt_irrefl N (Finset.mem_range.mp (h hN_mem))
        have hsub2 : (F ∆ {N}) ∆ F₀ ⊆ Finset.range N := by
          intro j hj
          have hj_ne_N : j ≠ N := fun heq ↦ by
            rw [heq] at hj
            exact hN_symm_mem.mp hj hN_mem
          have hj_in : j ∈ F ∆ F₀ := by
            rw [symmDiff_right_comm, Finset.mem_symmDiff, Finset.mem_singleton] at hj
            rcases hj with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact h1
            · exact absurd h2 hj_ne_N
          have hj_lt : j < N + 1 := Finset.mem_range.mp (hsub_succ hj_in)
          exact Finset.mem_range.mpr (by omega)
        rw [ite_eq_right hsub1, ite_eq_left hsub2, ite_eq_left hN_mem]
        have hprod_eq :
            ∏ j ∈ Finset.range N, ((1 + w j * (if j ∈ (F ∆ {N}) ∆ F₀ then -1 else 1)) / 2) =
              ∏ j ∈ Finset.range N, ((1 + w j * (if j ∈ F ∆ F₀ then -1 else 1)) / 2) :=
          Finset.prod_congr rfl fun j hj ↦ by
            simp only [hlt_iff j (Finset.mem_range.mp hj)]
        rw [hprod_eq]
        ring
      · have hsub1 : F ∆ F₀ ⊆ Finset.range N := by
          intro j hj
          have hj_ne_N : j ≠ N := fun heq ↦ hN_mem (heq ▸ hj)
          have hj_lt : j < N + 1 := Finset.mem_range.mp (hsub_succ hj)
          exact Finset.mem_range.mpr (by omega)
        have hsub2 : ¬ (F ∆ {N}) ∆ F₀ ⊆ Finset.range N := fun h ↦
          Nat.lt_irrefl N (Finset.mem_range.mp (h (hN_symm_mem.mpr hN_mem)))
        rw [ite_eq_left hsub1, ite_eq_right hsub2, ite_eq_right hN_mem]
        ring
    · have hsub1 : ¬ F ∆ F₀ ⊆ Finset.range N :=
        fun h ↦ hsub_succ (h.trans (Finset.range_mono (Nat.le_succ N)))
      have hsub2 : ¬ (F ∆ {N}) ∆ F₀ ⊆ Finset.range N := by
        intro h
        apply hsub_succ
        intro j hj
        by_cases hjN : j = N
        · rw [hjN]; exact Finset.mem_range.mpr (Nat.lt_succ_self N)
        · have hj' : j ∈ (F ∆ {N}) ∆ F₀ := by
            rw [symmDiff_right_comm, Finset.mem_symmDiff, Finset.mem_singleton]
            exact Or.inl ⟨hj, hjN⟩
          exact Finset.range_mono (Nat.le_succ N) (h hj')
      rw [ite_eq_right hsub_succ, ite_eq_right hsub1, ite_eq_right hsub2]
      ring


lemma coordComplex_sub (x y : HSpace) (F : Finset ℕ) :
    coordComplex ((x - y : HSpace) : Idx → ℝ) F = coordComplex x F - coordComplex y F := by
  simp [coordComplex]; ring

end Papers.arxiv_2610_33710
