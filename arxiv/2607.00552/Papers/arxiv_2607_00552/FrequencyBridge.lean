module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Birgit Hillebrecht, "L2-L2-gain bounds for
   quadratic output systems", arXiv:2607.00552v2, https://arxiv.org/abs/2607.00552v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.ODE.Observability
public import Papers.arxiv_2607_00552.Defs

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Hurwitz Exponential Decay, Resolvent Laplace Transform, and Plancherel Bridge

This module establishes the analytical foundation shared by Sections 2–7 of Birgit Hillebrecht,
*"$\mathcal{L}_2$-$\mathcal{L}_2$-gain bounds for quadratic output systems"* (`arXiv:2607.00552v2`):

* Hurwitz matrix stability implies transpose stability, invertibility of $s I - A$ on the closed
  right half-plane $\mathrm{Re} s \ge 0$ (and hence on $i\mathbb{R}$), and exponential decay
  of $\mathrm{e}^{t A}$ on $[0, \infty)$.
* Coordinatewise Plancherel and Parseval identities for causal $L_2([0, \infty), \mathbb{R}^d)$
  signals via `MeasureTheory.Lp.bochnerPlancherelEquiv`, together with the explicit Laplace-axis
  integral $\int_0^\infty \mathrm{e}^{-i\omega t} f(t)\,\mathrm{d}t$ for $L_1 \cap L_2$ signals.
* Laplace transform identity
  $\int_0^\infty \mathrm{e}^{-i\omega t} \mathrm{e}^{t A}\,\mathrm{d}t = (i\omega I - A)^{-1}$
  for Hurwitz $A$ and the Parseval identity for $t \mapsto C \mathrm{e}^{t A} B$.
-/

public section

open MeasureTheory Matrix Filter Topology
open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2607_00552

private lemma continuous_sum_finset {α ι E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : α ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have hrew : (fun x : α ↦ ∑ i ∈ insert a t, f i x) =
        fun x : α ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew, integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_sum_finset t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma hasDerivAt_exp_smul_entry {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (i j : n) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • A) i j)
      ((A * NormedSpace.exp (t • A)) i j) t := by
  have hd := Matrix.hasDerivAt_exp_smul_mulVec A (Pi.single j (1 : ℝ)) t
  have hcomp :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hd
  simpa [Function.comp_def, Matrix.mulVec_single] using hcomp

/-! ### 1. Hurwitz Stability: Transpose, Resolvent Invertibility, and Matrix Exponential Decay -/

/-- The transpose of a Hurwitz-stable real matrix is Hurwitz-stable. -/
theorem isHurwitzStable_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    Aᵀ.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff] at hA ⊢
  intro z hz
  rw [Matrix.charpoly_transpose] at hz
  exact hA z hz

/-- For a Hurwitz-stable matrix $A \in \mathbb{R}^{n \times n}$ and any $s \in \mathbb{C}$ with
$\mathrm{Re} s \ge 0$, the matrix $s I - A$ is invertible (has nonzero determinant). -/
theorem det_sub_ne_zero_of_isHurwitzStable {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {s : ℂ} (hs : 0 ≤ s.re) :
    (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have heig : (A.map (algebraMap ℝ ℂ)) *ᵥ v = s • v := by
    have h1 : s • v - (A.map Complex.ofReal) *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hmv
    exact (sub_eq_zero.mp h1).symm
  have hlt : s.re < 0 := (Matrix.isHurwitzStable_iff_forall_eigenvector A).mp hA s v hv heig
  linarith

/-- For Hurwitz $A$ and $\mathrm{Re} s \ge 0$, `resolventMat A s` is a left inverse to
$s I - A$. -/
theorem resolventMat_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {s : ℂ} (hs : 0 ≤ s.re) :
    resolventMat A s * (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal) = 1 := by
  rw [resolventMat_def]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_sub_ne_zero_of_isHurwitzStable hA hs))

/-- For Hurwitz $A$ and $\mathrm{Re} s \ge 0$, `resolventMat A s` is a right inverse to
$s I - A$. -/
theorem self_mul_resolventMat {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {s : ℂ} (hs : 0 ≤ s.re) :
    (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal) * resolventMat A s = 1 := by
  rw [resolventMat_def]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_sub_ne_zero_of_isHurwitzStable hA hs))

/-- Transpose of the resolvent matrix equals the resolvent of the transposed matrix:
$((s I - A)^{-1})^T = (s I - A^T)^{-1}$. -/
theorem resolventMat_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (s : ℂ) :
    (resolventMat A s)ᵀ = resolventMat Aᵀ s := by
  rw [resolventMat_def, resolventMat_def, Matrix.transpose_nonsing_inv]
  congr 1
  ext i j
  simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, eq_comm]

/-- Complex conjugation of `resolventMat A s` equals `resolventMat A (star s)`. -/
theorem resolventMat_map_conj {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (s : ℂ) :
    (resolventMat A s).map (starRingEnd ℂ) = resolventMat A (starRingEnd ℂ s) := by
  rw [resolventMat_def, resolventMat_def, Matrix.map_nonsing_inv]
  congr 1
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    map_sub, smul_eq_mul, mul_ite, mul_one, mul_zero, Complex.conj_ofReal]
  split_ifs <;> simp

/-- Conjugate transpose of `resolventMat A (iω)` equals `resolventMat Aᵀ (-iω)`. -/
theorem resolventMat_conjTranspose_imag {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (ω : ℝ) :
    (resolventMat A (Complex.I * (ω : ℂ)))ᴴ = resolventMat Aᵀ (-(Complex.I * (ω : ℂ))) := by
  rw [Matrix.conjTranspose, Matrix.transpose_map]
  change ((resolventMat A (Complex.I * (ω : ℂ))).map (starRingEnd ℂ))ᵀ = _
  rw [resolventMat_map_conj, resolventMat_transpose]
  congr 1
  simp

/-- Conjugate transpose of `stateTransferMat A B (iω)` equals
`B^T (-(iω)I - A^T)^{-1}` (`(stateTransferMat A B (-iω))ᵀ`). -/
theorem stateTransferMat_conjTranspose_imag {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (ω : ℝ) :
    (stateTransferMat A B (Complex.I * (ω : ℂ)))ᴴ =
      (stateTransferMat A B (-(Complex.I * (ω : ℂ))))ᵀ := by
  rw [stateTransferMat_def, stateTransferMat_def, Matrix.conjTranspose_mul,
    Matrix.transpose_mul, resolventMat_conjTranspose_imag, resolventMat_transpose]
  congr 1
  ext i j
  simp

/-- Entrywise and Frobenius exponential decay of $\mathrm{e}^{t A}$ for a Hurwitz-stable matrix
$A \in \mathbb{R}^{n \times n}$ on $t \ge 0$. -/
theorem exists_exp_decay_frobNorm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
      frobNorm (NormedSpace.exp (t • A)) ≤ K * Real.exp (-α * t) := by
  obtain ⟨K₀, α, hK₀, hα, hdecay⟩ := hA.exists_exp_decay
  refine ⟨K₀ * ((Fintype.card n : ℝ) + 1), α, by positivity, hα, fun t ht ↦ ?_⟩
  have hcol : ∀ j : n, ∀ i : n, ‖NormedSpace.exp (t • A) i j‖ ≤ K₀ * Real.exp (-α * t) := by
    intro j i
    let e : ℝ → n → ℝ := fun s ↦ NormedSpace.exp (s • A) *ᵥ Pi.single j (1 : ℝ)
    have he : ∀ s, HasDerivAt e (A *ᵥ e s) s := by
      intro s
      have hd := Matrix.hasDerivAt_exp_smul_mulVec A (Pi.single j (1 : ℝ)) s
      convert hd using 1
      rw [Matrix.mulVec_mulVec]
    have hle := hdecay t ht e he
    have he0 : ‖e 0‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      simp only [e, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, Pi.single_apply,
        Real.norm_eq_abs]
      split_ifs <;> norm_num
    have hcomp : ‖e t i‖ ≤ ‖e t‖ := norm_le_pi_norm (e t) i
    have het : e t i = NormedSpace.exp (t • A) i j := by
      simp [e, Matrix.mulVec_single]
    rw [← het]
    calc ‖e t i‖
        ≤ ‖e t‖ := hcomp
      _ ≤ K₀ * Real.exp (-α * t) * ‖e 0‖ := hle
      _ ≤ K₀ * Real.exp (-α * t) * 1 :=
          mul_le_mul_of_nonneg_left he0 (by positivity)
      _ = K₀ * Real.exp (-α * t) := mul_one _
  have hsq : frobNormSq (NormedSpace.exp (t • A)) ≤
      (K₀ * ((Fintype.card n : ℝ) + 1) * Real.exp (-α * t)) ^ 2 := by
    rw [frobNormSq_def]
    calc ∑ i : n, ∑ j : n, ‖NormedSpace.exp (t • A) i j‖ ^ 2
        ≤ ∑ _i : n, ∑ _j : n, (K₀ * Real.exp (-α * t)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hcol j i) 2
      _ = ((Fintype.card n : ℝ) ^ 2) * (K₀ * Real.exp (-α * t)) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((Fintype.card n : ℝ) + 1) ^ 2 * (K₀ * Real.exp (-α * t)) ^ 2 := by
          gcongr; linarith
      _ = (K₀ * ((Fintype.card n : ℝ) + 1) * Real.exp (-α * t)) ^ 2 := by ring
  rw [frobNorm_def]
  calc Real.sqrt (frobNormSq (NormedSpace.exp (t • A)))
      ≤ Real.sqrt ((K₀ * ((Fintype.card n : ℝ) + 1) * Real.exp (-α * t)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = K₀ * ((Fintype.card n : ℝ) + 1) * Real.exp (-α * t) :=
        Real.sqrt_sq (by positivity)

/-- Entrywise exponential bound for `NormedSpace.exp (t • A)` when $A$ is Hurwitz. -/
theorem exists_exp_decay_entry {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ∀ i j : n,
      ‖NormedSpace.exp (t • A) i j‖ ≤ K * Real.exp (-α * t) := by
  obtain ⟨K, α, hK, hα, hF⟩ := exists_exp_decay_frobNorm hA
  refine ⟨K, α, hK, hα, fun t ht i j ↦ ?_⟩
  have h1 : ‖NormedSpace.exp (t • A) i j‖ ^ 2 ≤ frobNormSq (NormedSpace.exp (t • A)) := by
    rw [frobNormSq_def]
    have hrow : ‖NormedSpace.exp (t • A) i j‖ ^ 2 ≤ ∑ k : n, ‖NormedSpace.exp (t • A) i k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k : n ↦ ‖NormedSpace.exp (t • A) i k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hall : (∑ k : n, ‖NormedSpace.exp (t • A) i k‖ ^ 2) ≤
        ∑ l : n, ∑ k : n, ‖NormedSpace.exp (t • A) l k‖ ^ 2 :=
      Finset.single_le_sum (f := fun l : n ↦ ∑ k : n, ‖NormedSpace.exp (t • A) l k‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact hrow.trans hall
  have h2 : ‖NormedSpace.exp (t • A) i j‖ ≤ frobNorm (NormedSpace.exp (t • A)) := by
    rw [frobNorm_def, ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt h1
  exact h2.trans (hF t ht)

/-- Submultiplicativity of `frobNorm` under matrix multiplication:
$\|X Y\|_F \le \|X\|_F \|Y\|_F$. -/
theorem frobNorm_mul_le {a b c 𝕜 : Type*} [Fintype a] [Fintype b] [Fintype c]
    [NormedDivisionRing 𝕜] (X : Matrix a b 𝕜) (Y : Matrix b c 𝕜) :
    frobNorm (X * Y) ≤ frobNorm X * frobNorm Y := by
  rw [frobNorm_def, frobNorm_def, frobNorm_def, ← Real.sqrt_mul (frobNormSq_nonneg X)]
  apply Real.sqrt_le_sqrt
  rw [frobNormSq_def, frobNormSq_def, frobNormSq_def]
  calc ∑ i : a, ∑ j : c, ‖(X * Y) i j‖ ^ 2
      ≤ ∑ i : a, ∑ j : c, (∑ k : b, ‖X i k‖ ^ 2) * (∑ k : b, ‖Y k j‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        simpa [Matrix.mul_apply, dotProduct, vecNormSq_def] using
          sq_norm_dotProduct_le_vecNormSq_mul_vecNormSq (X i) (fun k ↦ Y k j)
    _ = (∑ i : a, ∑ k : b, ‖X i k‖ ^ 2) * (∑ j : c, ∑ k : b, ‖Y k j‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ i : a, ∑ k : b, ‖X i k‖ ^ 2) * (∑ k : b, ∑ j : c, ‖Y k j‖ ^ 2) := by
        congr 1; exact Finset.sum_comm

/-- Exponential decay of `frobNorm (C * exp (t • A) * B)` for Hurwitz $A$. -/
theorem exists_exp_decay_frobNorm_mul {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (C : Matrix p n ℝ) (B : Matrix n m ℝ) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
      frobNorm (C * NormedSpace.exp (t • A) * B) ≤ K * Real.exp (-α * t) := by
  obtain ⟨K₀, α, hK₀, hα, hF⟩ := exists_exp_decay_frobNorm hA
  have hCB : 0 ≤ frobNorm C * frobNorm B := mul_nonneg (frobNorm_nonneg C) (frobNorm_nonneg B)
  have hKpos : 0 < (frobNorm C * frobNorm B + 1) * K₀ := mul_pos (by linarith) hK₀
  refine ⟨(frobNorm C * frobNorm B + 1) * K₀, α, hKpos, hα, fun t ht ↦ ?_⟩
  calc frobNorm (C * NormedSpace.exp (t • A) * B)
      ≤ frobNorm (C * NormedSpace.exp (t • A)) * frobNorm B := frobNorm_mul_le _ _
    _ ≤ (frobNorm C * frobNorm (NormedSpace.exp (t • A))) * frobNorm B :=
        mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg B)
    _ = (frobNorm C * frobNorm B) * frobNorm (NormedSpace.exp (t • A)) := by ring
    _ ≤ (frobNorm C * frobNorm B + 1) * (K₀ * Real.exp (-α * t)) :=
        mul_le_mul (by linarith) (hF t ht) (frobNorm_nonneg _) (by linarith)
    _ = (frobNorm C * frobNorm B + 1) * K₀ * Real.exp (-α * t) := by ring

/-- Entrywise continuity of `t ↦ NormedSpace.exp (t • A) i j`. -/
theorem continuous_exp_smul_entry {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (i j : n) :
    Continuous (fun t : ℝ ↦ NormedSpace.exp (t • A) i j) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_entry A i j t).continuousAt

/-- Entrywise continuity of `t ↦ (C * NormedSpace.exp (t • A) * B) i j`. -/
theorem continuous_exp_smul_mul_entry {n m p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (B : Matrix n m ℝ) (i : p) (j : m) :
    Continuous (fun t : ℝ ↦ (C * NormedSpace.exp (t • A) * B) i j) := by
  have hrew : (fun t : ℝ ↦ (C * NormedSpace.exp (t • A) * B) i j) =
      fun t : ℝ ↦ ∑ b : n, (∑ a : n, C i a * NormedSpace.exp (t • A) a b) * B b j := by
    ext t
    simp [Matrix.mul_apply]
  rw [hrew]
  exact continuous_sum_finset Finset.univ fun b _ ↦
    (continuous_sum_finset Finset.univ fun a _ ↦
      continuous_const.mul (continuous_exp_smul_entry A a b)).mul continuous_const

/-- Integrability of `t ↦ exp (-α * t)` on `[0, ∞)` for `α > 0`. -/
theorem integrableOn_exp_neg_mul_Ici {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t)) (Set.Ici 0) volume := by
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0
  rwa [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]

/-- Integrability of `t ↦ (C * exp (t • A) * B) i j` on `[0, ∞)` for Hurwitz $A$. -/
theorem integrableOn_exp_smul_mul_entry {n m p : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (C : Matrix p n ℝ) (B : Matrix n m ℝ) (i : p) (j : m) :
    IntegrableOn (fun t : ℝ ↦ (C * NormedSpace.exp (t • A) * B) i j) (Set.Ici 0) volume := by
  obtain ⟨K, α, _, hα, hE⟩ := exists_exp_decay_entry hA
  let M : ℝ := (∑ b : n, ∑ a : n, ‖C i a‖ * ‖B b j‖) * K
  refine Integrable.mono' ((integrableOn_exp_neg_mul_Ici hα).const_mul M)
    (continuous_exp_smul_mul_entry A C B i j).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  simp only [Matrix.mul_apply]
  calc ‖∑ b : n, (∑ a : n, C i a * NormedSpace.exp (t • A) a b) * B b j‖
      ≤ ∑ b : n, ‖(∑ a : n, C i a * NormedSpace.exp (t • A) a b) * B b j‖ :=
        norm_sum_le _ _
    _ ≤ ∑ b : n, (∑ a : n, ‖C i a‖ * (K * Real.exp (-α * t))) * ‖B b j‖ := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖∑ a : n, C i a * NormedSpace.exp (t • A) a b‖
            ≤ ∑ a : n, ‖C i a * NormedSpace.exp (t • A) a b‖ := norm_sum_le _ _
          _ ≤ ∑ a : n, ‖C i a‖ * (K * Real.exp (-α * t)) :=
              Finset.sum_le_sum fun a _ ↦ by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left (hE t ht a b) (norm_nonneg _)
    _ = M * Real.exp (-α * t) := by
        simp only [M, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-! ### 2. Scalar and Vector Plancherel / Parseval Bridge on `iℝ` -/

/-- Scalar Laplace-axis Fourier transform
$\int_{-\infty}^\infty \mathrm{e}^{-i\omega t} f(t)\,\mathrm{d}t$ of a complex function
`f : ℝ → ℂ`. -/
noncomputable def scalarFourierAxis (f : ℝ → ℂ) (ω : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) * f t

/-- Definitional expansion of `scalarFourierAxis`. -/
theorem scalarFourierAxis_def (f : ℝ → ℂ) (ω : ℝ) :
    scalarFourierAxis f ω = ∫ t : ℝ, Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) * f t := by
  rfl

/-- `scalarFourierAxis f ω` equals $\sqrt{2\pi} \cdot \mathrm{bochnerFourier}\;f\;\omega$. -/
theorem scalarFourierAxis_eq_sqrt_two_pi_mul_bochnerFourier (f : ℝ → ℂ) (ω : ℝ) :
    scalarFourierAxis f ω =
      (Real.sqrt (2 * Real.pi) : ℂ) * MeasureTheory.bochnerFourier f ω := by
  rw [scalarFourierAxis_def, MeasureTheory.bochnerFourier_apply]
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsqrt : Real.sqrt (2 * Real.pi) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add h2pi]
    norm_num
  have hmul_c : (Real.sqrt (2 * Real.pi) : ℂ) * (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) = 1 :=
    by exact_mod_cast hsqrt
  have hint : ∫ x : ℝ, Complex.exp (-(inner ℝ x ω : ℂ) * Complex.I) • f x =
      ∫ t : ℝ, Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) * f t := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2
    push_cast
    ring
  rw [hfin, hint, Complex.real_smul, ← mul_assoc, hmul_c, one_mul]

/-- Scalar Plancherel norm identity for `f ∈ L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`:
$\int_{-\infty}^\infty |\mathcal{F}[f](i\omega)|^2\,\mathrm{d}\omega =
2\pi \int_{-\infty}^\infty |f(t)|^2\,\mathrm{d}t$. -/
theorem integral_norm_sq_scalarFourierAxis {f : ℝ → ℂ} (hf : Integrable f volume)
    (hf₂ : MemLp f 2 volume) :
    ∫ ω : ℝ, ‖scalarFourierAxis f ω‖ ^ 2 = (2 * Real.pi) * ∫ t : ℝ, ‖f t‖ ^ 2 := by
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  have hrew : (fun ω : ℝ ↦ ‖scalarFourierAxis f ω‖ ^ 2) =
      fun ω : ℝ ↦ (2 * Real.pi) * ‖MeasureTheory.bochnerFourier f ω‖ ^ 2 := by
    ext ω
    rw [scalarFourierAxis_eq_sqrt_two_pi_mul_bochnerFourier, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt h2pi]
  rw [hrew, integral_const_mul, hf.integral_norm_sq_bochnerFourier_eq hf₂]

/-- Scalar Parseval inner-product identity for `f, g ∈ L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`:
$\int_{-\infty}^\infty \overline{\mathcal{F}[f](i\omega)} \mathcal{F}[g](i\omega)\,\mathrm{d}\omega$
equals $2\pi \int_{-\infty}^\infty \overline{f(t)} g(t)\,\mathrm{d}t$. -/
theorem integral_conj_mul_scalarFourierAxis {f g : ℝ → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    ∫ ω : ℝ, starRingEnd ℂ (scalarFourierAxis f ω) * scalarFourierAxis g ω =
      ((2 * Real.pi : ℝ) : ℂ) * ∫ t : ℝ, starRingEnd ℂ (f t) * g t := by
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  have hinner := hf.integral_inner_bochnerFourier_eq hf₂ hg hg₂
  have hrew : (fun ω : ℝ ↦ starRingEnd ℂ (scalarFourierAxis f ω) * scalarFourierAxis g ω) =
      fun ω : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ) *
        inner ℂ (MeasureTheory.bochnerFourier f ω) (MeasureTheory.bochnerFourier g ω) := by
    ext ω
    rw [scalarFourierAxis_eq_sqrt_two_pi_mul_bochnerFourier,
      scalarFourierAxis_eq_sqrt_two_pi_mul_bochnerFourier, map_mul, Complex.conj_ofReal,
      RCLike.inner_apply']
    have hsq : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt h2pi
    calc (Real.sqrt (2 * Real.pi) : ℂ) * starRingEnd ℂ (MeasureTheory.bochnerFourier f ω) *
          ((Real.sqrt (2 * Real.pi) : ℂ) * MeasureTheory.bochnerFourier g ω)
        = ((Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ)) *
          (starRingEnd ℂ (MeasureTheory.bochnerFourier f ω) *
            MeasureTheory.bochnerFourier g ω) := by
            ring
      _ = ((2 * Real.pi : ℝ) : ℂ) *
          (starRingEnd ℂ (MeasureTheory.bochnerFourier f ω) *
            MeasureTheory.bochnerFourier g ω) := by
            rw [hsq]
  rw [hrew, integral_const_mul, hinner]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply']

/-- Unilateral Laplace transform on the imaginary axis
$\mathcal{L}[f](s) = \int_0^\infty \mathrm{e}^{-s t} f(t)\,\mathrm{d}t$ for a real vector-valued
signal `f : ℝ → d → ℝ`. -/
noncomputable def laplaceAxis {d : Type*} (f : ℝ → d → ℝ) (s : ℂ) : d → ℂ :=
  fun i ↦ ∫ t in Set.Ici (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (f t i : ℂ)

/-- Definitional expansion of `laplaceAxis`. -/
theorem laplaceAxis_def {d : Type*} (f : ℝ → d → ℝ) (s : ℂ) :
    laplaceAxis f s = fun i ↦ ∫ t in Set.Ici (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (f t i : ℂ) := by
  rfl

/-- Evaluation of `laplaceAxis f s` at coordinate `i`. -/
@[simp]
theorem laplaceAxis_apply {d : Type*} (f : ℝ → d → ℝ) (s : ℂ) (i : d) :
    laplaceAxis f s i = ∫ t in Set.Ici (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (f t i : ℂ) := by
  rfl

/-- For a causal signal (`∀ t < 0, f t = 0`), `laplaceAxis f (iω) i` equals
`scalarFourierAxis (fun t ↦ (f t i : ℂ)) ω`. -/
theorem laplaceAxis_eq_scalarFourierAxis_of_causal {d : Type*} {f : ℝ → d → ℝ}
    (hcausal : ∀ t < 0, f t = 0) (ω : ℝ) (i : d) :
    laplaceAxis f (Complex.I * (ω : ℂ)) i = scalarFourierAxis (fun t ↦ (f t i : ℂ)) ω := by
  rw [laplaceAxis_apply, scalarFourierAxis_def, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : 0 ≤ t
  · simp [Set.indicator_of_mem (Set.mem_Ici.mpr ht)]
  · have hlt : t < 0 := lt_of_not_ge ht
    simp [Set.indicator_of_notMem (show t ∉ Set.Ici (0 : ℝ) from ht), hcausal t hlt]

/-- Each coordinate of a `MemTimeL2` signal belongs to `L²(ℝ, ℂ)`. -/
theorem MemTimeL2.memLp_coord {d : Type*} [Fintype d] {f : ℝ → d → ℝ} (hf : MemTimeL2 f) (i : d) :
    MemLp (fun t : ℝ ↦ (f t i : ℂ)) 2 volume := by
  have hcausal := hf.causal
  have hmeas := hf.aestronglyMeasurable
  have hint := hf.integrableOn
  have hmeas_i : AEStronglyMeasurable (fun t : ℝ ↦ (f t i : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((continuous_apply i).comp_aestronglyMeasurable hmeas)
  rw [memLp_two_iff_integrable_sq_norm hmeas_i]
  have hint_full : Integrable (fun t : ℝ ↦ vecNormSq (f t)) volume := by
    rw [← integrable_indicator_iff measurableSet_Ici] at hint
    refine hint.congr (.of_forall fun t ↦ ?_)
    by_cases ht : 0 ≤ t
    · simp [Set.indicator_of_mem (Set.mem_Ici.mpr ht)]
    · simp [Set.indicator_of_notMem (show t ∉ Set.Ici (0 : ℝ) from ht), hcausal t (lt_of_not_ge ht)]
  refine hint_full.mono' (hmeas_i.norm.pow 2) (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, vecNormSq_def]
  exact Finset.single_le_sum (f := fun k : d ↦ ‖f t k‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Coordinatewise $L_2$-Fourier transform of a `MemTimeL2` signal `f : ℝ → d → ℝ`, scaled by
$\sqrt{2\pi}$ so that it extends `laplaceAxis f (iω)` from $L_1 \cap L_2$ to all of $L_2$. -/
noncomputable def causalL2Fourier {d : Type*} [Fintype d] (f : ℝ → d → ℝ)
    (hf : MemTimeL2 f) (s : ℂ) : d → ℂ :=
  fun i ↦ (Real.sqrt (2 * Real.pi) : ℂ) *
    (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ ((hf.memLp_coord i).toLp _)) s.im

/-- Definitional expansion of `causalL2Fourier`. -/
theorem causalL2Fourier_def {d : Type*} [Fintype d] (f : ℝ → d → ℝ)
    (hf : MemTimeL2 f) (s : ℂ) :
    causalL2Fourier f hf s = fun i ↦ (Real.sqrt (2 * Real.pi) : ℂ) *
      (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ ((hf.memLp_coord i).toLp _)) s.im := by
  rfl

/-- On $L_1 \cap L_2$, `causalL2Fourier f hf (iω)` agrees almost everywhere with
`laplaceAxis f (iω)`. -/
theorem causalL2Fourier_ae_eq_laplaceAxis {d : Type*} [Fintype d] {f : ℝ → d → ℝ}
    (hf : MemTimeL2 f) (hint : ∀ i : d, IntegrableOn (fun t : ℝ ↦ f t i) (Set.Ici 0) volume) :
    ∀ᵐ ω : ℝ, causalL2Fourier f hf (Complex.I * (ω : ℂ)) =
      laplaceAxis f (Complex.I * (ω : ℂ)) := by
  have hae : ∀ i : d, ∀ᵐ ω : ℝ,
      causalL2Fourier f hf (Complex.I * (ω : ℂ)) i = laplaceAxis f (Complex.I * (ω : ℂ)) i := by
    intro i
    have hint_c : Integrable (fun t : ℝ ↦ (f t i : ℂ)) volume := by
      have h1 : IntegrableOn (fun t : ℝ ↦ (f t i : ℂ)) (Set.Ici 0) volume :=
        Complex.ofRealCLM.integrable_comp (hint i)
      rw [← integrable_indicator_iff measurableSet_Ici] at h1
      refine h1.congr (.of_forall fun t ↦ ?_)
      by_cases ht : 0 ≤ t
      · simp [Set.indicator_of_mem (Set.mem_Ici.mpr ht)]
      · simp [Set.indicator_of_notMem (show t ∉ Set.Ici (0 : ℝ) from ht),
          hf.causal t (lt_of_not_ge ht)]
    have hcoe := hint_c.coeFn_bochnerPlancherelEquiv_toLp (hf.memLp_coord i)
    filter_upwards [hcoe] with ω hω
    rw [causalL2Fourier_def, laplaceAxis_eq_scalarFourierAxis_of_causal hf.causal,
      scalarFourierAxis_eq_sqrt_two_pi_mul_bochnerFourier]
    have him : (Complex.I * (ω : ℂ)).im = ω := by simp
    simp only [him]
    rw [hω]
  filter_upwards [ae_all_iff.mpr hae] with ω hω
  exact funext hω

/-- **Parseval / Plancherel theorem for `MemTimeL2` signals**:
$\|f\|_{L_2([0,\infty), \mathbb{R}^d)}^2 =
  \frac{1}{2\pi} \|F\|_{L_2(i\mathbb{R}, \mathbb{C}^d)}^2$. -/
theorem timeL2NormSq_eq_inv_two_pi_mul_freqL2NormSq {d : Type*} [Fintype d]
    {f : ℝ → d → ℝ} (hf : MemTimeL2 f) :
    timeL2NormSq f = (2 * Real.pi)⁻¹ * freqL2NormSq (causalL2Fourier f hf) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcoord : ∀ i : d,
      ∫ ω : ℝ, ‖causalL2Fourier f hf (Complex.I * (ω : ℂ)) i‖ ^ 2 =
        (2 * Real.pi) * ∫ t in Set.Ici (0 : ℝ), ‖f t i‖ ^ 2 := by
    intro i
    let g := MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ ((hf.memLp_coord i).toLp _)
    have hnorm_sq_eq : ∀ h : Lp (α := ℝ) ℂ 2 volume, ‖h‖ ^ 2 = ∫ x : ℝ, ‖h x‖ ^ 2 := by
      intro h
      have hre : ‖h‖ ^ 2 = RCLike.re (inner ℂ h h) := (inner_self_eq_norm_sq (𝕜 := ℂ) h).symm
      rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner h h)]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (h x)
    have h1 : ∫ ω : ℝ, ‖causalL2Fourier f hf (Complex.I * (ω : ℂ)) i‖ ^ 2 =
        (2 * Real.pi) * ∫ ω : ℝ, ‖g ω‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      have him : (Complex.I * (ω : ℂ)).im = ω := by simp
      simp only [causalL2Fourier_def, him, g, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt h2pi.le]
    have h2 : ∫ ω : ℝ, ‖g ω‖ ^ 2 = ∫ t : ℝ, ‖(f t i : ℂ)‖ ^ 2 := by
      rw [← hnorm_sq_eq g, MeasureTheory.Lp.norm_bochnerPlancherelEquiv, hnorm_sq_eq]
      exact integral_congr_ae ((hf.memLp_coord i).coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht])
    have h3 : ∫ t : ℝ, ‖(f t i : ℂ)‖ ^ 2 = ∫ t in Set.Ici (0 : ℝ), ‖f t i‖ ^ 2 := by
      rw [← integral_indicator measurableSet_Ici]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      by_cases ht : 0 ≤ t
      · simp [Set.indicator_of_mem (Set.mem_Ici.mpr ht)]
      · simp [Set.indicator_of_notMem (show t ∉ Set.Ici (0 : ℝ) from ht),
          hf.causal t (lt_of_not_ge ht)]
    rw [h1, h2, h3]
  have hint_freq : ∀ i : d,
      Integrable (fun ω : ℝ ↦ ‖causalL2Fourier f hf (Complex.I * (ω : ℂ)) i‖ ^ 2) volume := by
    intro i
    let g := MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ ((hf.memLp_coord i).toLp _)
    have hg : Integrable (fun ω : ℝ ↦ ‖g ω‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (MeasureTheory.Lp.aestronglyMeasurable g)).mp
        (MeasureTheory.Lp.memLp g)
    refine (hg.const_mul (2 * Real.pi)).congr (.of_forall fun ω ↦ ?_)
    have him : (Complex.I * (ω : ℂ)).im = ω := by simp
    simp only [causalL2Fourier_def, him, g, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt h2pi.le]
  have hint_time : ∀ i : d, IntegrableOn (fun t : ℝ ↦ ‖f t i‖ ^ 2) (Set.Ici 0) volume := by
    intro i
    have hmeas_i : AEStronglyMeasurable (fun t : ℝ ↦ (f t i : ℂ)) volume :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((continuous_apply i).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    have h := ((memLp_two_iff_integrable_sq_norm hmeas_i).mp (hf.memLp_coord i)).integrableOn
      (s := Set.Ici 0)
    refine h.congr (.of_forall fun t ↦ ?_)
    simp
  have hfreq : freqL2NormSq (causalL2Fourier f hf) = (2 * Real.pi) * timeL2NormSq f := by
    rw [freqL2NormSq_def, timeL2NormSq_def]
    simp_rw [vecNormSq_def]
    rw [integral_sum_finset Finset.univ (fun i _ ↦ hint_freq i),
      integral_sum_finset Finset.univ (fun i _ ↦ hint_time i), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hcoord i
  rw [hfreq, inv_mul_cancel_left₀ h2pi.ne']

/-- Parseval identity using `laplaceAxis` directly when `f` is also integrable on `[0, ∞)`. -/
theorem timeL2NormSq_eq_inv_two_pi_mul_freqL2NormSq_laplaceAxis {d : Type*} [Fintype d]
    {f : ℝ → d → ℝ} (hf : MemTimeL2 f)
    (hint : ∀ i : d, IntegrableOn (fun t : ℝ ↦ f t i) (Set.Ici 0) volume) :
    timeL2NormSq f = (2 * Real.pi)⁻¹ * freqL2NormSq (laplaceAxis f) := by
  rw [timeL2NormSq_eq_inv_two_pi_mul_freqL2NormSq hf]
  congr 1
  rw [freqL2NormSq_def, freqL2NormSq_def]
  exact integral_congr_ae
    ((causalL2Fourier_ae_eq_laplaceAxis hf hint).mono fun ω hω ↦ by dsimp only; rw [hω])

/-! ### 3. Laplace Transform of $\mathrm{e}^{t A}$ and Parseval for $C \mathrm{e}^{t A} B$ -/

/-- **Laplace transform of the matrix exponential** for Hurwitz $A$ on the imaginary axis:
$\int_0^\infty \mathrm{e}^{-i\omega t} \mathrm{e}^{t A}\,\mathrm{d}t = (i\omega I - A)^{-1}$. -/
theorem integral_exp_neg_imag_mul_exp_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (ω : ℝ) :
    (Matrix.of fun i j ↦ ∫ t in Set.Ici (0 : ℝ),
      Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) *
        ((NormedSpace.exp (t • A) i j : ℝ) : ℂ)) =
      resolventMat A (Complex.I * (ω : ℂ)) := by
  set s : ℂ := Complex.I * (ω : ℂ)
  set Imat : Matrix n n ℂ :=
    Matrix.of fun i j ↦ ∫ t in Set.Ici (0 : ℝ),
      Complex.exp (-s * (t : ℂ)) * ((NormedSpace.exp (t • A) i j : ℝ) : ℂ)
  have hsre : 0 ≤ s.re := by simp [s]
  have hint_ij : ∀ i j : n,
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
        ((NormedSpace.exp (t • A) i j : ℝ) : ℂ)) (Set.Ici 0) volume := by
    intro i j
    obtain ⟨K, α, _, hα, hE⟩ := exists_exp_decay_entry hA
    refine Integrable.mono' ((integrableOn_exp_neg_mul_Ici hα).const_mul K) ?_ ?_
    · have hc1 : Continuous (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hc2 : Continuous (fun t : ℝ ↦ ((NormedSpace.exp (t • A) i j : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_exp_smul_entry A i j)
      exact (hc1.mul hc2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [norm_mul, Complex.norm_exp, Complex.norm_real]
      have hre : (-s * (t : ℂ)).re = 0 := by simp [s]
      rw [hre, Real.exp_zero, one_mul]
      exact hE t ht i j
  have hmul : (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal) * Imat = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Imat, Matrix.of_apply]
    have hsum : ∑ k : n, ((if i = k then s else 0) - (A i k : ℂ)) *
        (∫ t in Set.Ici (0 : ℝ), Complex.exp (-s * (t : ℂ)) *
          ((NormedSpace.exp (t • A) k j : ℝ) : ℂ)) =
        ∫ t in Set.Ici (0 : ℝ), ∑ k : n, ((if i = k then s else 0) - (A i k : ℂ)) *
          (Complex.exp (-s * (t : ℂ)) * ((NormedSpace.exp (t • A) k j : ℝ) : ℂ)) := by
      simp_rw [← integral_const_mul]
      rw [← integral_sum_finset Finset.univ (fun k _ ↦ (hint_ij k j).const_mul _)]
    rw [hsum]
    let F : ℝ → ℂ := fun t ↦ -(Complex.exp (-s * (t : ℂ)) *
      ((NormedSpace.exp (t • A) i j : ℝ) : ℂ))
    have hderiv : ∀ t : ℝ, HasDerivAt F
        (∑ k : n, ((if i = k then s else 0) - (A i k : ℂ)) *
          (Complex.exp (-s * (t : ℂ)) * ((NormedSpace.exp (t • A) k j : ℝ) : ℂ))) t := by
      intro t
      have h1 : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)))
          ((-s) * Complex.exp (-s * (t : ℂ))) t := by
        have hlin : HasDerivAt (fun τ : ℝ ↦ -s * (τ : ℂ)) (-s) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
        simpa [mul_comm] using hlin.cexp
      have h2_real := hasDerivAt_exp_smul_entry A i j t
      have h2 : HasDerivAt (fun τ : ℝ ↦ ((NormedSpace.exp (τ • A) i j : ℝ) : ℂ))
          (((A * NormedSpace.exp (t • A)) i j : ℝ) : ℂ) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h2_real
      have hprod := (h1.mul h2).neg
      convert hprod using 1
      simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      have hsplit : ∑ k : n, ((if i = k then s else 0) - (A i k : ℂ)) *
          (Complex.exp (-s * (t : ℂ)) * ((NormedSpace.exp (t • A) k j : ℝ) : ℂ)) =
          s * (Complex.exp (-s * (t : ℂ)) * ((NormedSpace.exp (t • A) i j : ℝ) : ℂ)) -
          Complex.exp (-s * (t : ℂ)) *
            ∑ k : n, (A i k : ℂ) * ((NormedSpace.exp (t • A) k j : ℝ) : ℂ) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        congr 1
        · simp [ite_mul]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsplit]
      ring
    have hF0 : F 0 = -(if i = j then (1 : ℂ) else 0) := by
      simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, zero_smul,
        NormedSpace.exp_zero, Matrix.one_apply]
      split_ifs <;> simp
    have hFtend : Tendsto F atTop (𝓝 0) := by
      obtain ⟨K, α, _, hα, hE⟩ := exists_exp_decay_entry hA
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-α * t)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        simp only [F, norm_neg, norm_mul, Complex.norm_exp, Complex.norm_real]
        have hre : (-s * (t : ℂ)).re = 0 := by simp [s]
        rw [hre, Real.exp_zero, one_mul]
        exact hE t ht i j
      · have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
        simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul K
    have hint_der : IntegrableOn (fun t : ℝ ↦ ∑ k : n, ((if i = k then s else 0) - (A i k : ℂ)) *
        (Complex.exp (-s * (t : ℂ)) * ((NormedSpace.exp (t • A) k j : ℝ) : ℂ)))
        (Set.Ioi 0) volume := by
      have hIci : IntegrableOn (fun t : ℝ ↦ ∑ k : n, ((if i = k then s else 0) - (A i k : ℂ)) *
          (Complex.exp (-s * (t : ℂ)) * ((NormedSpace.exp (t • A) k j : ℝ) : ℂ)))
          (Set.Ici 0) volume :=
        integrable_sum_finset Finset.univ fun k _ ↦ (hint_ij k j).const_mul _
      rwa [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici]
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hderiv t) hint_der hFtend
    rw [hftc, hF0, zero_sub, neg_neg]
  calc Imat = 1 * Imat := (Matrix.one_mul _).symm
    _ = (resolventMat A s * (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal)) * Imat := by
        rw [resolventMat_mul_self hA hsre]
    _ = resolventMat A s * ((s • (1 : Matrix n n ℂ) - A.map Complex.ofReal) * Imat) :=
        Matrix.mul_assoc _ _ _
    _ = resolventMat A s := by rw [hmul, Matrix.mul_one]

/-- Entrywise Laplace transform of `t ↦ C * exp (t • A) * B` on `iℝ` equals
`C (iω I - A)^{-1} B`. -/
theorem laplaceAxis_exp_smul_mul_entry {n m p : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (C : Matrix p n ℝ) (B : Matrix n m ℝ) (ω : ℝ) (i : p) (j : m) :
    (∫ t in Set.Ici (0 : ℝ), Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) *
      (((C * NormedSpace.exp (t • A) * B) i j : ℝ) : ℂ)) =
      (C.map Complex.ofReal * stateTransferMat A B (Complex.I * (ω : ℂ))) i j := by
  have hres := integral_exp_neg_imag_mul_exp_smul hA ω
  have hentry : ∀ a b : n,
      (∫ t in Set.Ici (0 : ℝ), Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) *
        ((NormedSpace.exp (t • A) a b : ℝ) : ℂ)) =
      resolventMat A (Complex.I * (ω : ℂ)) a b := fun a b ↦ by
    have h := congr_fun (congr_fun hres a) b
    simpa [Matrix.of_apply] using h
  have hint_ab : ∀ a b : n,
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) *
        ((NormedSpace.exp (t • A) a b : ℝ) : ℂ)) (Set.Ici 0) volume := by
    intro a b
    obtain ⟨K, α, _, hα, hE⟩ := exists_exp_decay_entry hA
    refine Integrable.mono' ((integrableOn_exp_neg_mul_Ici hα).const_mul K) ?_ ?_
    · exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp (continuous_exp_smul_entry A a b))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [norm_mul, Complex.norm_exp, Complex.norm_real]
      have hre : (-(Complex.I * (ω : ℂ)) * (t : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero, one_mul]
      exact hE t ht a b
  have hexpand : ∀ t : ℝ, Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) *
      (((C * NormedSpace.exp (t • A) * B) i j : ℝ) : ℂ) =
      ∑ a : n, ∑ b : n, ((C i a : ℂ) * (B b j : ℂ)) *
        (Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) *
          ((NormedSpace.exp (t • A) a b : ℝ) : ℂ)) := by
    intro t
    simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  simp_rw [hexpand]
  rw [integral_sum_finset Finset.univ
    (fun a _ ↦ integrable_sum_finset Finset.univ fun b _ ↦ (hint_ab a b).const_mul _)]
  have hstep : ∀ a : n, (∫ t in Set.Ici (0 : ℝ), ∑ b : n, ((C i a : ℂ) * (B b j : ℂ)) *
      (Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) *
        ((NormedSpace.exp (t • A) a b : ℝ) : ℂ))) =
      ∑ b : n, ((C i a : ℂ) * (B b j : ℂ)) * resolventMat A (Complex.I * (ω : ℂ)) a b := by
    intro a
    rw [integral_sum_finset Finset.univ (fun b _ ↦ (hint_ab a b).const_mul _)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, hentry a b]
  simp_rw [hstep, stateTransferMat_def, Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Parseval identity for matrix-exponential impulse responses** (`Hil26.tex:364`):
for Hurwitz $A$, $C \in \mathbb{R}^{p \times n}$, $B \in \mathbb{R}^{n \times m}$,
$$\int_0^\infty \|C \mathrm{e}^{t A} B\|_F^2\,\mathrm{d}t =
  \frac{1}{2\pi} \int_{-\infty}^\infty \|C (i\omega I - A)^{-1} B\|_F^2\,\mathrm{d}\omega.$$ -/
theorem parseval_exp_smul_mul {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (C : Matrix p n ℝ) (B : Matrix n m ℝ) :
    (∫ t in Set.Ici (0 : ℝ), frobNormSq (C * NormedSpace.exp (t • A) * B)) =
      (2 * Real.pi)⁻¹ * freqLFNormSq (fun s ↦ C.map Complex.ofReal * stateTransferMat A B s) := by
  let f : ℝ → (p × m) → ℝ := fun t ij ↦
    if 0 ≤ t then (C * NormedSpace.exp (t • A) * B) ij.1 ij.2 else 0
  have hf_causal : ∀ t < 0, f t = 0 := by
    intro t ht; ext ij; simp [f, not_le.mpr ht]
  have hf_meas : AEStronglyMeasurable f volume := by
    have hcont : Continuous (fun t : ℝ ↦ fun ij : p × m ↦
        (C * NormedSpace.exp (t • A) * B) ij.1 ij.2) :=
      continuous_pi fun ij ↦ continuous_exp_smul_mul_entry A C B ij.1 ij.2
    exact (hcont.aestronglyMeasurable.indicator (measurableSet_Ici (a := (0 : ℝ)))).congr
      (.of_forall fun t ↦ by
        by_cases ht : 0 ≤ t
        · ext ij
          simp [f, ht]
        · ext ij
          simp [f, ht])
  have hf_int_sq : IntegrableOn (fun t : ℝ ↦ vecNormSq (f t)) (Set.Ici 0) volume := by
    obtain ⟨K, α, _, hα, hF⟩ := exists_exp_decay_frobNorm_mul hA C B
    have hcont_sq : Continuous (fun t : ℝ ↦ frobNormSq (C * NormedSpace.exp (t • A) * B)) := by
      simp only [frobNormSq_def]
      exact continuous_sum_finset Finset.univ fun i _ ↦ continuous_sum_finset Finset.univ fun j _ ↦
        (continuous_exp_smul_mul_entry A C B i j).norm.pow 2
    have hmeas_sq : AEStronglyMeasurable (fun t : ℝ ↦ vecNormSq (f t))
        (volume.restrict (Set.Ici 0)) := by
      refine hcont_sq.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have h0 : 0 ≤ t := Set.mem_Ici.mp ht
      simp [vecNormSq_def, frobNormSq_def, Fintype.sum_prod_type, f, h0]
    refine Integrable.mono' ((integrableOn_exp_neg_mul_Ici (show 0 < 2 * α by positivity)).const_mul
      (K ^ 2)) hmeas_sq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have h0 : 0 ≤ t := Set.mem_Ici.mp ht
    rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
    have hveq : vecNormSq (f t) = frobNormSq (C * NormedSpace.exp (t • A) * B) := by
      simp [vecNormSq_def, frobNormSq_def, Fintype.sum_prod_type, f, h0]
    rw [hveq, ← sq_frobNorm]
    calc frobNorm (C * NormedSpace.exp (t • A) * B) ^ 2
        ≤ (K * Real.exp (-α * t)) ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg _) (hF t h0) 2
      _ = K ^ 2 * Real.exp (-(2 * α) * t) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hf_mem : MemTimeL2 f := memTimeL2_iff.mpr ⟨hf_causal, hf_meas, hf_int_sq⟩
  have hf_int : ∀ ij : p × m, IntegrableOn (fun t : ℝ ↦ f t ij) (Set.Ici 0) volume := by
    intro ij
    refine (integrableOn_exp_smul_mul_entry hA C B ij.1 ij.2).congr_fun ?_ measurableSet_Ici
    intro t ht
    simp [f, Set.mem_Ici.mp ht]
  have hparseval := timeL2NormSq_eq_inv_two_pi_mul_freqL2NormSq_laplaceAxis hf_mem hf_int
  have hLHS : timeL2NormSq f =
      ∫ t in Set.Ici (0 : ℝ), frobNormSq (C * NormedSpace.exp (t • A) * B) := by
    rw [timeL2NormSq_def]
    refine setIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_
    simp [vecNormSq_def, frobNormSq_def, Fintype.sum_prod_type, f, Set.mem_Ici.mp ht]
  have hRHS : freqL2NormSq (laplaceAxis f) =
      freqLFNormSq (fun s ↦ C.map Complex.ofReal * stateTransferMat A B s) := by
    rw [freqL2NormSq_def, freqLFNormSq_def]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [vecNormSq_def, frobNormSq_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    rw [laplaceAxis_apply, ← laplaceAxis_exp_smul_mul_entry hA C B ω i j]
    refine setIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_
    simp [f, Set.mem_Ici.mp ht]
  rw [← hLHS, ← hRHS]
  exact hparseval

end Papers.arxiv_2607_00552
