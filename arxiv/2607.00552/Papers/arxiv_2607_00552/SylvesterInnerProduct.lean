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

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Papers.arxiv_2607_00552.FrequencyBridge

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Anti-Diagonal Inner Product and Sylvester-Equation Formulation

Formalizes Section 3 (`Hil26.tex:217-319`) and Appendix A (`Hil26.tex:509-526`) of Birgit
Hillebrecht, *"$\mathcal{L}_2$-$\mathcal{L}_2$-gain bounds for quadratic output systems"*
(`arXiv:2607.00552v2`), under standard Lean axioms:

* Hurwitz real and complex-shift Sylvester/Lyapunov equations (`sylvesterSol`, `shiftSylvesterSol`)
  and frequency-domain Parseval resolvent integrals.
* Proposition 1 & Appendix A (`lem:partial-fraction-decomposition`, `app:partial-fraction`,
  `Hil26.tex:260-265, 509-526`): Kronecker invertibility (`det_kroneckerSum_sub_imag_ne_zero`) and
  partial-fraction decomposition (`kronecker_resolventMat_eq_partialFraction`).
* Definition 1 (`def:innerprod`, `\eqref{eq:inner_prod_zz}`, `\eqref{eq:inner_prod}`,
  `Hil26.tex:221-229`) and Remark 2 (`\eqref{eq:norm2}`, `Hil26.tex:231-237`):
  `innerProdZ`, `antiDiagInnerProd`, `shiftedAntiDiagLFNormSq`, `antiDiagInnerProd_self_eq`, and
  `sSup_shiftedAntiDiagLFNormSq_eq_sum_sSup`.
* Theorem 2 (`thm:lyap_formulation`, `\eqref{eq:lyapM}`, `\eqref{eq:lyapBBAux}`,
  `Hil26.tex:241-256`): `antiDiagInnerProd_eq_sylvester_trace` and its $\omega = 0$ real
  specialization `antiDiagInnerProd_zero_eq_sylvester_trace`.
* Remark 3 (`Hil26.tex:310-315`): `shiftedAntiDiagLFNormSq_sub_eq` and `antiDiagLFNormSq_sub_eq`.
-/

public section

open MeasureTheory Matrix Filter Topology
open Complex (I ofReal)
open NormedSpace (exp)
open scoped Kronecker Matrix InnerProductSpace

namespace Papers.arxiv_2607_00552

private lemma map_ofReal_mul {a b c : Type*} [Fintype b] (X : Matrix a b ℝ) (Y : Matrix b c ℝ) :
    (X * Y).map ofReal = X.map ofReal * Y.map ofReal := by ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_add {a b : Type*} (X Y : Matrix a b ℝ) :
    (X + Y).map ofReal = X.map ofReal + Y.map ofReal := by ext i j; simp

private lemma integral_sum_re_eq_sum_re_integral {p : Type*} [Fintype p] {f : p → ℝ → ℂ}
    (hf : ∀ i, Integrable (f i) volume) :
    (∫ ω : ℝ, ∑ i : p, (f i ω).re) = ∑ i : p, (∫ ω : ℝ, f i ω).re := by
  have hre : ∀ i, Integrable (fun ω ↦ (f i ω).re) volume := fun i ↦ (hf i).re
  rw [integral_finsetSum Finset.univ fun i _ ↦ hre i]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have hc := Complex.reCLM.integral_comp_comm (hf i)
    change (∫ ω : ℝ, (f i ω).re) = (∫ ω : ℝ, f i ω).re at hc; exact hc

private lemma memLp_conj {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    MemLp (fun ω : ℝ ↦ starRingEnd ℂ (f ω)) 2 volume :=
  (Complex.conjCLE.toContinuousLinearMap.comp_memLp (hf.toLp f)).ae_eq
    (hf.coeFn_toLp.mono fun _ hω ↦ by simp [hω])

private lemma integrable_conj_mul_of_memLp {f g : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun ω : ℝ ↦ starRingEnd ℂ (f ω) * g ω) volume :=
  (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
    (by filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2; simp [h1, h2, mul_comm])

private lemma integrable_mul_of_memLp {f g : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) : Integrable (fun ω ↦ f ω * g ω) volume := by
  simpa using integrable_conj_mul_of_memLp (memLp_conj hf) hg

private lemma double_sum_const_mul {α ι₁ ι₂ 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] [Fintype ι₁] [Fintype ι₂] (c : ι₁ → ι₂ → 𝕜) {f : ι₁ → ι₂ → α → 𝕜}
    (hf : ∀ a b, Integrable (f a b) μ) :
    Integrable (fun x ↦ ∑ b : ι₂, ∑ a : ι₁, c a b * f a b x) μ ∧
    (∫ x, ∑ b : ι₂, ∑ a : ι₁, c a b * f a b x ∂μ) =
      ∑ b : ι₂, ∑ a : ι₁, c a b * ∫ x, f a b x ∂μ := by
  have hi a b := (hf a b).const_mul (c a b)
  refine ⟨integrable_finsetSum .univ fun b _ ↦ integrable_finsetSum .univ fun a _ ↦ hi a b, ?_⟩
  rw [integral_finsetSum .univ fun b _ ↦ integrable_finsetSum .univ fun a _ ↦ hi a b]
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [integral_finsetSum .univ fun a _ ↦ hi a b]
    exact Finset.sum_congr rfl fun a _ ↦ integral_const_mul _ _

private lemma mul_cmat_mul_int {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {f : ℝ → Matrix n₁ n₁ ℂ} {g : ℝ → Matrix n₂ n₂ ℂ}
    (hf : ∀ i a, MemLp (fun ω ↦ f ω i a) 2 volume) (hg : ∀ b j, MemLp (fun ω ↦ g ω b j) 2 volume)
    (C : Matrix n₁ n₂ ℂ) (i : n₁) (j : n₂) :
    Integrable (fun ω : ℝ ↦ (f ω * C * g ω) i j) volume ∧
    (∫ ω : ℝ, (f ω * C * g ω) i j) =
      ∑ b : n₂, ∑ a : n₁, C a b * ∫ ω : ℝ, f ω i a * g ω b j := by
  simp_rw [show ∀ ω, (f ω * C * g ω) i j =
      ∑ b : n₂, ∑ a : n₁, C a b * (f ω i a * g ω b j) from fun ω ↦ by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact double_sum_const_mul C fun a b ↦ integrable_mul_of_memLp (hf i a) (hg b j)

private lemma mul_map_mul_int {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {f : ℝ → Matrix n₁ n₁ ℂ} {g : ℝ → Matrix n₂ n₂ ℂ}
    (hf : ∀ i a, MemLp (fun ω ↦ f ω i a) 2 volume) (hg : ∀ b j, MemLp (fun ω ↦ g ω b j) 2 volume)
    (C : Matrix n₁ n₂ ℝ) (i : n₁) (j : n₂) :
    Integrable (fun ω : ℝ ↦ (f ω * C.map ofReal * g ω) i j) volume ∧
    (∫ ω : ℝ, (f ω * C.map ofReal * g ω) i j) =
      ∑ b : n₂, ∑ a : n₁, (C a b : ℂ) * ∫ ω : ℝ, f ω i a * g ω b j :=
  mul_cmat_mul_int hf hg (C.map ofReal) i j

section SylvesterAndParseval
variable {n n₁ n₂ : Type*} [Fintype n] [DecidableEq n] [Fintype n₁] [DecidableEq n₁]
  [Fintype n₂] [DecidableEq n₂]

private noncomputable def resBlockC {m : Type*} (A : Matrix n n ℝ) (L : Matrix m n ℂ)
    (R : Matrix n m ℂ) (s : ℂ) : Matrix m m ℂ := L * resolventMat A s * R

private noncomputable def causalExp (A : Matrix n n ℝ) (i j : n) (t : ℝ) : ℂ :=
  if 0 ≤ t then ((exp (t • A) i j : ℝ) : ℂ) else 0

private lemma hasDerivAt_exp_smul_entry (A : Matrix n n ℝ) (i j : n) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ exp (τ • A) i j) ((A * exp (t • A)) i j) t := by
  have hd := Matrix.hasDerivAt_exp_smul_mulVec A (Pi.single j (1 : ℝ)) t
  have hcomp :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hd
  simpa [Function.comp_def, Matrix.mulVec_single] using hcomp

private lemma hasDerivAt_exp_mul_mul_exp_entry (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (C : Matrix n₁ n₂ ℝ) (i : n₁) (j : n₂) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (exp (τ • A₁) * C * exp (τ • A₂)) i j)
      (((A₁ * exp (t • A₁) * C * exp (t • A₂)) +
        (exp (t • A₁) * C * exp (t • A₂) * A₂)) i j) t := by
  rw [show (fun τ : ℝ ↦ (exp (τ • A₁) * C * exp (τ • A₂)) i j) =
      fun τ ↦ ∑ b : n₂, ∑ a : n₁, (exp (τ • A₁) i a * C a b) * exp (τ • A₂) b j from
    funext fun _ ↦ by simp only [Matrix.mul_apply, Finset.sum_mul]]
  convert HasDerivAt.fun_sum (u := Finset.univ) fun b _ ↦ HasDerivAt.fun_sum (u := Finset.univ)
    fun a _ ↦ ((hasDerivAt_exp_smul_entry A₁ i a t).mul_const (C a b)).mul
      (hasDerivAt_exp_smul_entry A₂ b j t) using 1
  rw [((Commute.refl A₂).smul_right t).exp_right.eq, Matrix.mul_assoc (exp (t • A₁) * C)]
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib, Finset.sum_mul]

private lemma exp_mul_exp_decay {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    (hA₁ : A₁.IsHurwitzStable) (hA₂ : A₂.IsHurwitzStable) (i a : n₁) (b j : n₂) :
    IntegrableOn (fun t : ℝ ↦ exp (t • A₁) i a * exp (t • A₂) b j) (Set.Ici 0) volume ∧
    Tendsto (fun t : ℝ ↦ exp (t • A₁) i a * exp (t • A₂) b j) atTop (𝓝 0) := by
  obtain ⟨K₁, α₁, _, hα₁, hE₁⟩ := exists_exp_decay_entry hA₁
  obtain ⟨K₂, α₂, _, hα₂, hE₂⟩ := exists_exp_decay_entry hA₂
  have hle : ∀ t, 0 ≤ t → ‖exp (t • A₁) i a * exp (t • A₂) b j‖ ≤
      (K₁ * K₂) * Real.exp (-(α₁ + α₂) * t) := fun t ht ↦ by
    rw [norm_mul, show -(α₁ + α₂) * t = (-α₁ * t) + (-α₂ * t) by ring, Real.exp_add]
    exact (mul_le_mul (hE₁ t ht i a) (hE₂ t ht b j) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  refine ⟨Integrable.mono' ((integrableOn_exp_neg_mul_Ici (add_pos hα₁ hα₂)).const_mul (K₁ * K₂))
      ((continuous_exp_smul_entry A₁ i a).mul (continuous_exp_smul_entry A₂ b j)
        ).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht using hle t ht),
    squeeze_zero_norm' (a := fun t : ℝ ↦ (K₁ * K₂) * Real.exp (-(α₁ + α₂) * t))
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hle t ht)
      (by simpa [mul_zero] using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (neg_lt_zero.mpr (add_pos hα₁ hα₂)))).const_mul (K₁ * K₂))⟩

private lemma exp_mul_mul_exp_entry_eq (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (C : Matrix n₁ n₂ ℝ) (i : n₁) (j : n₂) (t : ℝ) :
    (exp (t • A₁) * C * exp (t • A₂)) i j =
      ∑ b : n₂, ∑ a : n₁, C a b * (exp (t • A₁) i a * exp (t • A₂) b j) := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma exp_mul_mul_exp_decay {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    (hA₁ : A₁.IsHurwitzStable) (hA₂ : A₂.IsHurwitzStable) (C : Matrix n₁ n₂ ℝ) (i : n₁) (j : n₂) :
    IntegrableOn (fun t : ℝ ↦ (exp (t • A₁) * C * exp (t • A₂)) i j) (Set.Ici 0) volume ∧
    Tendsto (fun t : ℝ ↦ (exp (t • A₁) * C * exp (t • A₂)) i j) atTop (𝓝 0) := by
  simp_rw [exp_mul_mul_exp_entry_eq]
  refine ⟨(double_sum_const_mul C fun a b ↦ (exp_mul_exp_decay hA₁ hA₂ i a b j).1).1, ?_⟩
  simpa only [Finset.sum_const_zero] using (tendsto_finsetSum .univ fun b _ ↦
    tendsto_finsetSum .univ fun a _ ↦ by
      simpa [mul_zero] using (exp_mul_exp_decay hA₁ hA₂ i a b j).2.const_mul (C a b) :
    Tendsto (fun t : ℝ ↦ ∑ b : n₂, ∑ a : n₁, C a b * (exp (t • A₁) i a * exp (t • A₂) b j))
      atTop (𝓝 (∑ _b : n₂, ∑ _a : n₁, (0 : ℝ))))


/-! ### 1. Hurwitz Real and Complex-Shift Sylvester Equations -/

/-- Integral solution $X = -\int_0^\infty \mathrm{e}^{t A_1} C \mathrm{e}^{t A_2}\,\mathrm{d}t$
to $A_1 X + X A_2 = C$ (`Hil26.tex:252`). -/
noncomputable def sylvesterSol (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (C : Matrix n₁ n₂ ℝ) : Matrix n₁ n₂ ℝ :=
  Matrix.of fun i j ↦ -(∫ t in Set.Ici (0 : ℝ), (exp (t • A₁) * C * exp (t • A₂)) i j)

/-- Definitional expansion of `sylvesterSol`. -/
theorem sylvesterSol_def (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (C : Matrix n₁ n₂ ℝ) :
    sylvesterSol A₁ A₂ C = Matrix.of fun i j ↦
      -(∫ t in Set.Ici (0 : ℝ), (exp (t • A₁) * C * exp (t • A₂)) i j) := by rfl

/-- `sylvesterSol A₁ A₂ C` solves $A_1 X + X A_2 = C$ for Hurwitz $A_1, A_2$. -/
theorem mul_sylvesterSol_add_sylvesterSol_mul {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    (hA₁ : A₁.IsHurwitzStable) (hA₂ : A₂.IsHurwitzStable) (C : Matrix n₁ n₂ ℝ) :
    A₁ * sylvesterSol A₁ A₂ C + sylvesterSol A₁ A₂ C * A₂ = C := by
  ext i j; let E (t : ℝ) := exp (t • A₁) * C * exp (t • A₂)
  have hi a b := (exp_mul_mul_exp_decay hA₁ hA₂ C a b).1
  have hi1 : IntegrableOn (fun t ↦ (A₁ * E t) i j) (Set.Ici 0) volume := by
    simp_rw [Matrix.mul_apply]; exact integrable_finsetSum .univ fun k _ ↦ (hi k j).const_mul _
  have hi2 : IntegrableOn (fun t ↦ (E t * A₂) i j) (Set.Ici 0) volume := by
    simp_rw [Matrix.mul_apply]; exact integrable_finsetSum .univ fun k _ ↦ (hi i k).mul_const _
  rw [Matrix.add_apply,
    show (A₁ * sylvesterSol A₁ A₂ C) i j = -(∫ t in Set.Ici (0 : ℝ), (A₁ * E t) i j) by
      rw [Matrix.mul_apply,
        integral_congr_ae (.of_forall fun t ↦ (Matrix.mul_apply : (A₁ * E t) i j = _)),
        integral_finsetSum .univ fun k _ ↦ (hi k j).const_mul _]
      simp [sylvesterSol_def, integral_const_mul, Finset.sum_neg_distrib],
    show (sylvesterSol A₁ A₂ C * A₂) i j = -(∫ t in Set.Ici (0 : ℝ), (E t * A₂) i j) by
      rw [Matrix.mul_apply,
        integral_congr_ae (.of_forall fun t ↦ (Matrix.mul_apply : (E t * A₂) i j = _)),
        integral_finsetSum .univ fun k _ ↦ (hi i k).mul_const _]
      simp [sylvesterSol_def, integral_mul_const, Finset.sum_neg_distrib],
    ← neg_add, ← integral_add hi1 hi2, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ by
      have hd := hasDerivAt_exp_mul_mul_exp_entry A₁ A₂ C i j t
      rwa [show A₁ * exp (t • A₁) * C * exp (t • A₂) + exp (t • A₁) * C * exp (t • A₂) * A₂ =
        A₁ * E t + E t * A₂ by simp only [E, Matrix.mul_assoc]] at hd)
    (by have h := hi1.add hi2; rwa [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici])
    (exp_mul_mul_exp_decay hA₁ hA₂ C i j).2
  change -(∫ t in Set.Ioi (0 : ℝ), (A₁ * E t + E t * A₂) i j) = C i j
  rw [hftc]; simp [NormedSpace.exp_zero]

/-- Uniqueness of solutions to the Hurwitz Sylvester equation $A_1 X + X A_2 = C$. -/
theorem eq_sylvesterSol_of_sylvester {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    (hA₁ : A₁.IsHurwitzStable) (hA₂ : A₂.IsHurwitzStable)
    {C X : Matrix n₁ n₂ ℝ} (hX : A₁ * X + X * A₂ = C) : X = sylvesterSol A₁ A₂ C := by
  set D := X - sylvesterSol A₁ A₂ C
  have hD : A₁ * D + D * A₂ = 0 := by
    simp only [D, Matrix.mul_sub, Matrix.sub_mul]
    rw [sub_add_sub_comm, hX, mul_sylvesterSol_add_sylvesterSol_mul hA₁ hA₂ C, sub_self]
  refine sub_eq_zero.mp (Matrix.ext fun i j ↦ ?_)
  let g (t : ℝ) := (exp (t • A₁) * D * exp (t • A₂)) i j
  have hg t : HasDerivAt g 0 t := by
    have h := hasDerivAt_exp_mul_mul_exp_entry A₁ A₂ D i j t
    rw [show A₁ * exp (t • A₁) * D * exp (t • A₂) + exp (t • A₁) * D * exp (t • A₂) * A₂ = 0 by
      rw [((Commute.refl A₁).smul_right t).exp_right.eq, Matrix.mul_assoc (exp (t • A₁) * D),
        ← ((Commute.refl A₂).smul_right t).exp_right.eq,
        show exp (t • A₁) * A₁ * D * exp (t • A₂) + exp (t • A₁) * D * (A₂ * exp (t • A₂)) =
          exp (t • A₁) * (A₁ * D + D * A₂) * exp (t • A₂) by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc],
        hD, Matrix.mul_zero, Matrix.zero_mul]] at h; simpa [g] using h
  simpa [D, g, NormedSpace.exp_zero] using tendsto_nhds_unique
    ((tendsto_const_nhds (x := g 0) (f := (atTop : Filter ℝ))).congr fun t ↦
      (is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0).symm)
    (exp_mul_mul_exp_decay hA₁ hA₂ D i j).2

/-- If $A$ is Hurwitz and $M$ is symmetric, then `sylvesterSol Aᵀ A M` is symmetric. -/
theorem sylvesterSol_isSymm {A M : Matrix n n ℝ} (hA : A.IsHurwitzStable) (hM : M.IsSymm) :
    (sylvesterSol Aᵀ A M).IsSymm :=
  eq_sylvesterSol_of_sylvester (isHurwitzStable_transpose hA) hA (by
    simpa [Matrix.transpose_add, Matrix.transpose_mul, hM.eq, add_comm] using congr_arg transpose
      (mul_sylvesterSol_add_sylvesterSol_mul (isHurwitzStable_transpose hA) hA M))

/-- If $A$ is Hurwitz and $M$ is symmetric, then `sylvesterSol A Aᵀ M` is symmetric. -/
theorem sylvesterSol_isSymm_right {A M : Matrix n n ℝ} (hA : A.IsHurwitzStable) (hM : M.IsSymm) :
    (sylvesterSol A Aᵀ M).IsSymm := by
  simpa using sylvesterSol_isSymm (isHurwitzStable_transpose hA) hM

private lemma isSymm_of_lyap {A M Y : Matrix n n ℝ} (hA : A.IsHurwitzStable) (hM : M.IsSymm)
    (hY : Aᵀ * Y + Y * A = M) : Y.IsSymm :=
  eq_sylvesterSol_of_sylvester (isHurwitzStable_transpose hA) hA hY ▸ sylvesterSol_isSymm hA hM

/-- Integral solution
$Y = -\int_0^\infty \mathrm{e}^{-i\omega t} \mathrm{e}^{t A^T} M \mathrm{e}^{t A}\,\mathrm{d}t$
to the complex-shift Sylvester equation $(A^T - i\omega I) Y + Y A = M$ (`\eqref{eq:lyapM}`,
`Hil26.tex:249`). -/
noncomputable def shiftSylvesterSol (A : Matrix n n ℝ) (ω : ℝ) (M : Matrix n n ℂ) :
    Matrix n n ℂ :=
  Matrix.of fun i j ↦ -(∫ t in Set.Ici (0 : ℝ),
    Complex.exp (-(I * ((ω * t : ℝ) : ℂ))) *
      ((exp (t • Aᵀ)).map ofReal * M * (exp (t • A)).map ofReal) i j)

/-- Definitional expansion of `shiftSylvesterSol`. -/
theorem shiftSylvesterSol_def (A : Matrix n n ℝ) (ω : ℝ) (M : Matrix n n ℂ) :
    shiftSylvesterSol A ω M = Matrix.of fun i j ↦ -(∫ t in Set.Ici (0 : ℝ),
      Complex.exp (-(I * ((ω * t : ℝ) : ℂ))) *
        ((exp (t • Aᵀ)).map ofReal * M * (exp (t • A)).map ofReal) i j) := by rfl

private lemma shift_exp_entry_eq (A : Matrix n n ℝ) (ω : ℝ) (M : Matrix n n ℂ)
    (i j : n) (t : ℝ) :
    Complex.exp (-(I * ((ω * t : ℝ) : ℂ))) *
        ((exp (t • Aᵀ)).map ofReal * M * (exp (t • A)).map ofReal) i j =
      ∑ b : n, ∑ a : n, M a b * (Complex.exp (-(I * ((ω * t : ℝ) : ℂ))) *
        ((exp (t • Aᵀ) i a * exp (t • A) b j : ℝ) : ℂ)) := by
  simp only [Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma shift_exp_decay {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (ω : ℝ)
    (M : Matrix n n ℂ) (i j : n) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(I * ((ω * t : ℝ) : ℂ))) *
        ((exp (t • Aᵀ)).map ofReal * M * (exp (t • A)).map ofReal) i j) (Set.Ici 0) volume ∧
    Tendsto (fun t : ℝ ↦ Complex.exp (-(I * ((ω * t : ℝ) : ℂ))) *
        ((exp (t • Aᵀ)).map ofReal * M * (exp (t • A)).map ofReal) i j) atTop (𝓝 0) := by
  have he_norm : ∀ t : ℝ, ‖Complex.exp (-(I * ((ω * t : ℝ) : ℂ)))‖ = 1 := fun t ↦ by
    rw [Complex.norm_exp]; simp
  have hterm a b :
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(I * ((ω * t : ℝ) : ℂ))) *
          ((exp (t • Aᵀ) i a * exp (t • A) b j : ℝ) : ℂ)) (Set.Ici 0) volume ∧
      Tendsto (fun t : ℝ ↦ Complex.exp (-(I * ((ω * t : ℝ) : ℂ))) *
          ((exp (t • Aᵀ) i a * exp (t • A) b j : ℝ) : ℂ)) atTop (𝓝 0) := by
    have hd := exp_mul_exp_decay (isHurwitzStable_transpose hA) hA i a b j
    have hcont : Continuous fun t : ℝ ↦ Complex.exp (-(I * ((ω * t : ℝ) : ℂ))) *
        ((exp (t • Aᵀ) i a * exp (t • A) b j : ℝ) : ℂ) := by
      refine Continuous.mul (Complex.continuous_exp.comp (Continuous.neg ?_))
        (Complex.continuous_ofReal.comp ?_)
      · exact continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
      · exact (continuous_exp_smul_entry Aᵀ i a).mul (continuous_exp_smul_entry A b j)
    have hbd t : ‖Complex.exp (-(I * ((ω * t : ℝ) : ℂ))) *
        ((exp (t • Aᵀ) i a * exp (t • A) b j : ℝ) : ℂ)‖ ≤ ‖exp (t • Aᵀ) i a * exp (t • A) b j‖ := by
      rw [norm_mul, he_norm t, one_mul, Complex.norm_real]
    exact ⟨Integrable.mono' hd.1.norm hcont.aestronglyMeasurable (.of_forall hbd),
      squeeze_zero_norm' (a := fun t ↦ ‖exp (t • Aᵀ) i a * exp (t • A) b j‖)
        (.of_forall hbd) (by simpa using hd.2.norm)⟩
  simp_rw [shift_exp_entry_eq]
  refine ⟨(double_sum_const_mul M fun a b ↦ (hterm a b).1).1, ?_⟩
  simpa only [Finset.sum_const_zero] using (tendsto_finsetSum .univ fun b _ ↦
    tendsto_finsetSum .univ fun a _ ↦ by
      simpa [mul_zero] using (hterm a b).2.const_mul (M a b) :
    Tendsto (fun t : ℝ ↦ ∑ b : n, ∑ a : n, M a b * (Complex.exp (-(I * ((ω * t : ℝ) : ℂ))) *
      ((exp (t • Aᵀ) i a * exp (t • A) b j : ℝ) : ℂ))) atTop (𝓝 (∑ _b : n, ∑ _a : n, 0)))

private lemma hasDerivAt_shift_exp_entry (A : Matrix n n ℝ) (ω : ℝ) (M : Matrix n n ℂ)
    (i j : n) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (-(I * ((ω * τ : ℝ) : ℂ))) *
        ((exp (τ • Aᵀ)).map ofReal * M * (exp (τ • A)).map ofReal) i j)
      ((((A.map ofReal)ᵀ - (I * (ω : ℂ)) • 1) *
          (Complex.exp (-(I * ((ω * t : ℝ) : ℂ))) •
            ((exp (t • Aᵀ)).map ofReal * M * (exp (t • A)).map ofReal)) +
        (Complex.exp (-(I * ((ω * t : ℝ) : ℂ))) •
            ((exp (t • Aᵀ)).map ofReal * M * (exp (t • A)).map ofReal)) *
          A.map ofReal) i j) t := by
  let E (τ : ℝ) : Matrix n n ℂ := (exp (τ • Aᵀ)).map ofReal * M * (exp (τ • A)).map ofReal
  let eω (τ : ℝ) : ℂ := Complex.exp (-(I * ((ω * τ : ℝ) : ℂ)))
  have he : HasDerivAt eω (-(I * (ω : ℂ)) * eω t) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -(I * (ω : ℂ)) * (τ : ℂ)) (-(I * (ω : ℂ))) t := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-(I * (ω : ℂ)))
    rw [show eω = fun τ : ℝ ↦ Complex.exp (-(I * (ω : ℂ)) * (τ : ℂ)) from
        funext fun τ ↦ by simp [eω, Complex.ofReal_mul, mul_assoc],
      show -(I * (ω : ℂ)) * Complex.exp (-(I * (ω : ℂ)) * (t : ℂ)) =
        Complex.exp (-(I * (ω : ℂ)) * (t : ℂ)) * -(I * (ω : ℂ)) from mul_comm _ _]
    exact hlin.cexp
  have hE : HasDerivAt (fun τ : ℝ ↦ E τ i j)
      (((A.map ofReal)ᵀ * E t + E t * A.map ofReal) i j) t := by
    rw [show (fun τ : ℝ ↦ E τ i j) = fun τ ↦ ∑ b : n, ∑ a : n,
        M a b * (((exp (τ • Aᵀ) i a : ℝ) : ℂ) * ((exp (τ • A) b j : ℝ) : ℂ)) from
      funext fun _ ↦ by
        simp only [E, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    convert HasDerivAt.fun_sum (u := Finset.univ) fun b _ ↦ HasDerivAt.fun_sum (u := Finset.univ)
      fun a _ ↦ (((hasDerivAt_exp_smul_entry Aᵀ i a t).ofReal_comp.mul
        (hasDerivAt_exp_smul_entry A b j t).ofReal_comp).const_mul (M a b)) using 1
    rw [((Commute.refl A).smul_right t).exp_right.eq, ← Matrix.transpose_map]
    simp only [E, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1 <;>
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  convert he.mul hE using 1
  simp only [E, eω, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]; ring

/-- `shiftSylvesterSol A ω M` solves $(A^T - i\omega I) Y + Y A = M$ for Hurwitz $A$
(`\eqref{eq:lyapM}`, `Hil26.tex:249`). -/
theorem mul_shiftSylvesterSol_add_shiftSylvesterSol_mul {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (ω : ℝ) (M : Matrix n n ℂ) :
    ((A.map ofReal)ᵀ - (I * (ω : ℂ)) • 1) * shiftSylvesterSol A ω M +
      shiftSylvesterSol A ω M * A.map ofReal = M := by
  ext i j
  let E (t : ℝ) : Matrix n n ℂ := Complex.exp (-(I * ((ω * t : ℝ) : ℂ))) •
    ((exp (t • Aᵀ)).map ofReal * M * (exp (t • A)).map ofReal)
  have hi a b := (shift_exp_decay hA ω M a b).1
  have hi' a b : IntegrableOn (fun t ↦ E t a b) (Set.Ici 0) volume := by
    simpa only [E, Matrix.smul_apply, smul_eq_mul] using hi a b
  have hi1 : IntegrableOn
      (fun t ↦ (((A.map ofReal)ᵀ - (I * (ω : ℂ)) • 1) * E t) i j) (Set.Ici 0) volume := by
    simp_rw [Matrix.mul_apply]; exact integrable_finsetSum .univ fun k _ ↦ (hi' k j).const_mul _
  have hi2 : IntegrableOn (fun t ↦ (E t * A.map ofReal) i j) (Set.Ici 0) volume := by
    simp_rw [Matrix.mul_apply]; exact integrable_finsetSum .univ fun k _ ↦ (hi' i k).mul_const _
  rw [Matrix.add_apply,
    show (((A.map ofReal)ᵀ - (I * (ω : ℂ)) • 1) * shiftSylvesterSol A ω M) i j =
        -(∫ t in Set.Ici (0 : ℝ), (((A.map ofReal)ᵀ - (I * (ω : ℂ)) • 1) * E t) i j) by
      rw [Matrix.mul_apply,
        integral_congr_ae (.of_forall fun t ↦ (Matrix.mul_apply :
          (((A.map ofReal)ᵀ - (I * (ω : ℂ)) • 1) * E t) i j = _)),
        integral_finsetSum .univ fun k _ ↦ (hi' k j).const_mul _]
      simp [shiftSylvesterSol_def, E, Matrix.smul_apply, smul_eq_mul, integral_const_mul,
        Finset.sum_neg_distrib],
    show (shiftSylvesterSol A ω M * A.map ofReal) i j =
        -(∫ t in Set.Ici (0 : ℝ), (E t * A.map ofReal) i j) by
      rw [Matrix.mul_apply,
        integral_congr_ae (.of_forall fun t ↦ (Matrix.mul_apply : (E t * A.map ofReal) i j = _)),
        integral_finsetSum .univ fun k _ ↦ (hi' i k).mul_const _]
      simp [shiftSylvesterSol_def, E, Matrix.smul_apply, smul_eq_mul, integral_mul_const,
        Finset.sum_neg_distrib],
    ← neg_add, ← integral_add hi1 hi2, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hasDerivAt_shift_exp_entry A ω M i j t)
    (by have h := hi1.add hi2; rwa [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici])
    (shift_exp_decay hA ω M i j).2
  change -(∫ t in Set.Ioi (0 : ℝ),
    ((((A.map ofReal)ᵀ - (I * (ω : ℂ)) • 1) * E t + E t * A.map ofReal) i j)) = M i j
  rw [hftc]; simp [NormedSpace.exp_zero]

/-- Uniqueness of solutions to $(A^T - i\omega I) Y + Y A = M$ for Hurwitz $A$. -/
theorem eq_shiftSylvesterSol_of_sylvester {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (ω : ℝ) {M Y : Matrix n n ℂ}
    (hY : ((A.map ofReal)ᵀ - (I * (ω : ℂ)) • 1) * Y + Y * A.map ofReal = M) :
    Y = shiftSylvesterSol A ω M := by
  set D := Y - shiftSylvesterSol A ω M
  have hD : ((A.map ofReal)ᵀ - (I * (ω : ℂ)) • 1) * D + D * A.map ofReal = 0 := by
    dsimp only [D]
    rw [Matrix.mul_sub ((A.map ofReal)ᵀ - (I * (ω : ℂ)) • 1) Y,
      Matrix.sub_mul Y (shiftSylvesterSol A ω M) (A.map ofReal), sub_add_sub_comm, hY,
      mul_shiftSylvesterSol_add_shiftSylvesterSol_mul hA ω M, sub_self]
  refine sub_eq_zero.mp (Matrix.ext fun i j ↦ ?_)
  let g (t : ℝ) : ℂ := Complex.exp (-(I * ((ω * t : ℝ) : ℂ))) *
    ((exp (t • Aᵀ)).map ofReal * D * (exp (t • A)).map ofReal) i j
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    have h := hasDerivAt_shift_exp_entry A ω D i j t
    have hcommL : (A.map ofReal)ᵀ * (exp (t • Aᵀ)).map ofReal =
        (exp (t • Aᵀ)).map ofReal * (A.map ofReal)ᵀ := by
      rw [← Matrix.transpose_map, ← map_ofReal_mul, ← map_ofReal_mul,
        ((Commute.refl Aᵀ).smul_right t).exp_right.eq]
    have hcommR : (exp (t • A)).map ofReal * A.map ofReal =
        A.map ofReal * (exp (t • A)).map ofReal := by
      rw [← map_ofReal_mul, ← map_ofReal_mul, ((Commute.refl A).smul_right t).exp_right.eq]
    rw [show (((A.map ofReal)ᵀ - (I * (ω : ℂ)) • 1) *
          (Complex.exp (-(I * ((ω * t : ℝ) : ℂ))) •
            ((exp (t • Aᵀ)).map ofReal * D * (exp (t • A)).map ofReal)) +
        (Complex.exp (-(I * ((ω * t : ℝ) : ℂ))) •
            ((exp (t • Aᵀ)).map ofReal * D * (exp (t • A)).map ofReal)) * A.map ofReal) = 0 by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, show
        ((A.map ofReal)ᵀ - (I * (ω : ℂ)) • 1) *
            ((exp (t • Aᵀ)).map ofReal * D * (exp (t • A)).map ofReal) +
          ((exp (t • Aᵀ)).map ofReal * D * (exp (t • A)).map ofReal) * A.map ofReal =
        (exp (t • Aᵀ)).map ofReal *
            (((A.map ofReal)ᵀ - (I * (ω : ℂ)) • 1) * D + D * A.map ofReal) *
            (exp (t • A)).map ofReal by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (A.map ofReal)ᵀ ((exp (t • Aᵀ)).map ofReal), hcommL, hcommR]
        simp only [Matrix.mul_assoc],
        hD, Matrix.mul_zero, Matrix.zero_mul, smul_zero]] at h
    simpa [g] using h
  simpa [D, g, NormedSpace.exp_zero] using tendsto_nhds_unique
    ((tendsto_const_nhds (x := g 0) (f := (atTop : Filter ℝ))).congr fun t ↦
      (is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
        (fun s ↦ (hg s).deriv) t 0).symm)
    (shift_exp_decay hA ω D i j).2

/-- Symmetry of the solution to $(A^T - i\omega I) Y + Y A = M$ when $A$ is Hurwitz and $M$ is
symmetric (`Hil26.tex:303-307`). -/
theorem isSymm_transpose_of_shiftSylvester {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (ω : ℝ) {M Y : Matrix n n ℂ} (hM : Mᵀ = M)
    (hY : ((A.map ofReal)ᵀ - (I * (ω : ℂ)) • 1) * Y + Y * A.map ofReal = M) : Yᵀ = Y := by
  have hYT : ((A.map ofReal)ᵀ - (I * (ω : ℂ)) • 1) * Yᵀ + Yᵀ * A.map ofReal = M := by
    have ht := congr_arg transpose hY
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one, hM] at ht
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul] at ht ⊢
    rw [← ht]; abel
  exact (eq_shiftSylvesterSol_of_sylvester hA ω hYT).trans
    (eq_shiftSylvesterSol_of_sylvester hA ω hY).symm

/-- At $\omega = 0$ and real $M_0$, `shiftSylvesterSol` reduces to `sylvesterSol Aᵀ A M₀`. -/
theorem shiftSylvesterSol_zero_map (A : Matrix n n ℝ) (M₀ : Matrix n n ℝ) :
    shiftSylvesterSol A 0 (M₀.map ofReal) = (sylvesterSol Aᵀ A M₀).map ofReal := by
  ext i j
  simp only [shiftSylvesterSol_def, sylvesterSol_def, Matrix.of_apply, Matrix.map_apply,
    zero_mul, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul,
    Complex.ofReal_neg]
  congr 1
  refine (setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_).trans integral_ofReal
  simp only [← map_ofReal_mul, Matrix.map_apply]
  rfl

/-! ### 2. Frequency-Domain Parseval Integrals for Hurwitz Resolvents -/

private lemma causalExp_props {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (i j : n) :
    Integrable (causalExp A i j) volume ∧ MemLp (causalExp A i j) 2 volume ∧
      ∀ ω : ℝ, scalarFourierAxis (causalExp A i j) ω = resolventMat A (I * (ω : ℂ)) i j := by
  obtain ⟨K, α, _, hα, hE⟩ := exists_exp_decay_entry hA
  have hcont : Continuous fun t : ℝ ↦ ((exp (t • A) i j : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_exp_smul_entry A i j)
  have hint : Integrable (causalExp A i j) volume :=
    ((integrable_indicator_iff measurableSet_Ici).mpr (Integrable.mono'
      ((integrableOn_exp_neg_mul_Ici hα).const_mul K) hcont.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
          simpa [Complex.norm_real] using hE t ht i j))).congr
      (.of_forall fun t ↦ by by_cases ht : 0 ≤ t <;> simp [causalExp, ht])
  refine ⟨hint, (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr
    (((integrable_indicator_iff measurableSet_Ici).mpr (Integrable.mono'
      ((integrableOn_exp_neg_mul_Ici (show 0 < 2 * α by positivity)).const_mul (K ^ 2))
      (hcont.norm.pow 2).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        dsimp only [Pi.pow_apply]; rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real,
          show K ^ 2 * Real.exp (-(2 * α) * t) = (K * Real.exp (-α * t)) ^ 2 by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring]
        exact pow_le_pow_left₀ (norm_nonneg _) (hE t ht i j) 2))).congr
      (.of_forall fun t ↦ by by_cases ht : 0 ≤ t <;> simp [causalExp, ht])), fun ω ↦ by
    have hres := congr_fun (congr_fun (integral_exp_neg_imag_mul_exp_smul hA ω) i) j
    simp only [Matrix.of_apply] at hres
    rw [scalarFourierAxis_def, ← hres, ← integral_indicator measurableSet_Ici]
    exact integral_congr_ae (.of_forall fun t ↦ by by_cases ht : 0 ≤ t <;> simp [causalExp, ht])⟩

/-- Every entry of `ω ↦ resolventMat A (iω)` belongs to $L^2(\mathbb{R}, \mathbb{C})$. -/
theorem memLp_resolventMat_entry {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (i j : n) :
    MemLp (fun ω : ℝ ↦ resolventMat A (I * (ω : ℂ)) i j) 2 volume := by
  obtain ⟨hint, hmem2, hfour⟩ := causalExp_props hA i j
  refine ((MeasureTheory.Lp.memLp (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
      (hmem2.toLp _))).const_mul (Real.sqrt (2 * Real.pi) : ℂ)).ae_eq ?_
  filter_upwards [hint.coeFn_bochnerPlancherelEquiv_toLp hmem2] with ω hω
  rw [← hfour ω, scalarFourierAxis_eq_sqrt_two_pi_mul_bochnerFourier, ← hω]

/-- Every entry of `ω ↦ resolventMat A (-iω)` belongs to $L^2(\mathbb{R}, \mathbb{C})$. -/
theorem memLp_resolventMat_neg_entry {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (i j : n) :
    MemLp (fun ω : ℝ ↦ resolventMat A (-(I * (ω : ℂ))) i j) 2 volume :=
  (memLp_conj (memLp_resolventMat_entry hA i j)).ae_eq (.of_forall fun ω ↦ by
    simpa using congr_fun (congr_fun (resolventMat_map_conj A (I * (ω : ℂ))) i) j)

private lemma memLp_resolventMat_shift_entry {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (Ω : ℝ) (i j : n) :
    MemLp (fun τ : ℝ ↦ resolventMat A (I * ((τ - Ω : ℝ) : ℂ)) i j) 2 volume :=
  (memLp_resolventMat_entry hA i j).comp_measurePreserving (measurePreserving_sub_right volume Ω)

private lemma memLp_resolventMat_neg_shift_entry {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (Ω : ℝ) (i j : n) :
    MemLp (fun τ : ℝ ↦ resolventMat A (-(I * ((τ - Ω : ℝ) : ℂ))) i j) 2 volume :=
  (memLp_resolventMat_neg_entry hA i j).comp_measurePreserving
    (measurePreserving_sub_right volume Ω)

/-- **Frequency-domain Parseval integral for Hurwitz resolvents**:
$\int_{-\infty}^\infty (i\omega I - A_1)^{-1} C (-i\omega I - A_2)^{-1}\,\mathrm{d}\omega
  = -2\pi \cdot \mathrm{sylvesterSol}(A_1, A_2, C)$. -/
theorem integral_resolventMat_mul_mul_resolventMat_neg {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    (hA₁ : A₁.IsHurwitzStable) (hA₂ : A₂.IsHurwitzStable) (C : Matrix n₁ n₂ ℝ) :
    (Matrix.of fun i j ↦ ∫ ω : ℝ, (resolventMat A₁ (I * (ω : ℂ)) * C.map ofReal *
        resolventMat A₂ (-(I * (ω : ℂ)))) i j) =
      ((-2 * Real.pi : ℝ) : ℂ) • (sylvesterSol A₁ A₂ C).map ofReal := by
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, sylvesterSol_def]
  rw [(mul_map_mul_int (memLp_resolventMat_entry hA₁) (memLp_resolventMat_neg_entry hA₂) C i j).2]
  have hentry a b : (∫ ω : ℝ, resolventMat A₁ (I * (ω : ℂ)) i a *
        resolventMat A₂ (-(I * (ω : ℂ))) b j) = ((2 * Real.pi : ℝ) : ℂ) * ((∫ t in Set.Ici (0 : ℝ),
        exp (t • A₁) i a * exp (t • A₂) b j : ℝ) : ℂ) := by
    obtain ⟨h1i, h1l, h1f⟩ := causalExp_props hA₁ i a
    obtain ⟨h2i, h2l, h2f⟩ := causalExp_props hA₂ b j
    rw [show (∫ ω : ℝ, resolventMat A₁ (I * (ω : ℂ)) i a * resolventMat A₂ (-(I * (ω : ℂ))) b j) =
        ∫ ω, starRingEnd ℂ (scalarFourierAxis (causalExp A₂ b j) ω) *
          scalarFourierAxis (causalExp A₁ i a) ω from integral_congr_ae (.of_forall fun ω ↦ by
        have hc := congr_fun (congr_fun (resolventMat_map_conj A₂ (I * (ω : ℂ))) b) j
        simp only [Matrix.map_apply, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul] at hc
        dsimp only; rw [h1f ω, h2f ω, ← hc, mul_comm]),
      integral_conj_mul_scalarFourierAxis h2i h2l h1i h1l]
    have hco := (Complex.ofRealCLM.integral_comp_comm (exp_mul_exp_decay hA₁ hA₂ i a b j).1).symm
    change ((∫ t in Set.Ici (0 : ℝ), exp (t • A₁) i a * exp (t • A₂) b j : ℝ) : ℂ) =
      ∫ t in Set.Ici (0 : ℝ), ((exp (t • A₁) i a * exp (t • A₂) b j : ℝ) : ℂ) at hco
    congr 1; rw [hco, ← integral_indicator measurableSet_Ici]
    exact integral_congr_ae (.of_forall fun t ↦ by by_cases ht : 0 ≤
      t <;> simp [causalExp, ht, mul_comm])
  simp_rw [hentry, exp_mul_mul_exp_entry_eq,
    (double_sum_const_mul C fun a b ↦ (exp_mul_exp_decay hA₁ hA₂ i a b j).1).2,
    Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by push_cast; ring

private lemma integral_resolventMat_shift_mul_resolventMat_eq_zero {A₁ : Matrix n₁ n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} (hA₁ : A₁.IsHurwitzStable) (hA₂ : A₂.IsHurwitzStable)
    (Ω₁ Ω₂ : ℝ) (C : Matrix n₁ n₂ ℂ) (i : n₁) (j : n₂) :
    (∫ τ : ℝ, (resolventMat A₁ (I * ((τ - Ω₁ : ℝ) : ℂ)) * C *
      resolventMat A₂ (I * ((τ - Ω₂ : ℝ) : ℂ))) i j) = 0 := by
  rw [(mul_cmat_mul_int (memLp_resolventMat_shift_entry hA₁ Ω₁)
    (memLp_resolventMat_shift_entry hA₂ Ω₂) C i j).2]
  refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
  suffices h : (∫ τ : ℝ, resolventMat A₁ (I * ((τ - Ω₁ : ℝ) : ℂ)) i a *
      resolventMat A₂ (I * ((τ - Ω₂ : ℝ) : ℂ)) b j) = 0 by rw [h, mul_zero]
  rw [← integral_add_right_eq_self (fun τ : ℝ ↦ resolventMat A₁ (I * ((τ - Ω₁ : ℝ) : ℂ)) i a *
    resolventMat A₂ (I * ((τ - Ω₂ : ℝ) : ℂ)) b j) Ω₁]
  simp only [add_sub_cancel_right, show ∀ τ : ℝ, τ + Ω₁ - Ω₂ = τ - (Ω₂ - Ω₁) by intro τ; ring]
  set Ω : ℝ := Ω₂ - Ω₁
  obtain ⟨h1i, h1l, h1f⟩ := causalExp_props hA₁ i a
  obtain ⟨h2i, h2l, h2f⟩ := causalExp_props hA₂ b j
  let h₂ (t : ℝ) : ℂ := if t < 0 then Complex.exp (I * ((Ω * t : ℝ) : ℂ)) *
    causalExp A₂ b j (-t) else 0
  have hae_norm : ∀ t : ℝ, ‖h₂ t‖ ≤ ‖causalExp A₂ b j (-t)‖ := fun t ↦ by
    by_cases hlt : t < 0
    · simp only [h₂, hlt, ↓reduceIte, norm_mul, Complex.norm_exp]
      have hre : (I * ((Ω * t : ℝ) : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero, one_mul]
    · simp [h₂, hlt]
  have hh2_meas : AEStronglyMeasurable h₂ volume := by
    have hcont : Continuous fun t : ℝ ↦ Complex.exp (I * ((Ω * t : ℝ) : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
    rw [show h₂ = Set.indicator (Set.Iio 0) (fun t ↦
        Complex.exp (I * ((Ω * t : ℝ) : ℂ)) * causalExp A₂ b j (-t)) by
      ext t; by_cases ht : t < 0 <;> simp [h₂, ht, Set.indicator_of_mem, Set.indicator_of_notMem]]
    exact (hcont.aestronglyMeasurable.mul (h2i.comp_neg).aestronglyMeasurable).indicator
      measurableSet_Iio
  have hh2_int : Integrable h₂ volume := h2i.comp_neg.norm.mono' hh2_meas (.of_forall hae_norm)
  have hh2_l2 : MemLp h₂ 2 volume :=
    MemLp.mono' (h2l.comp_measurePreserving (Measure.measurePreserving_neg volume)).norm
      hh2_meas (.of_forall hae_norm)
  have hh₂ τ : starRingEnd ℂ (scalarFourierAxis h₂ τ) =
      resolventMat A₂ (I * ((τ - Ω : ℝ) : ℂ)) b j := by
    have hs : scalarFourierAxis h₂ τ =
        ∫ u : ℝ, Complex.exp (I * ((τ - Ω : ℝ) : ℂ) * (u : ℂ)) * causalExp A₂ b j u := by
      rw [scalarFourierAxis_def, ← MeasureTheory.integral_neg_eq_self _ volume]
      refine integral_congr_ae (Filter.Eventually.mono
        (show ∀ᵐ u : ℝ, u ≠ 0 by rw [ae_iff]; simp) fun u hu ↦ ?_)
      dsimp only
      by_cases hu_pos : 0 < u
      · have hneg : -u < 0 := neg_lt_zero.mpr hu_pos
        simp only [h₂, hneg, ↓reduceIte, neg_neg, Complex.ofReal_neg, Complex.ofReal_mul]
        rw [← mul_assoc]; congr 1; rw [← Complex.exp_add]; congr 1
        simp only [Complex.ofReal_sub]; ring
      · have hnot : ¬ (-u < 0) := not_lt.mpr (by linarith)
        simp [h₂, hnot, causalExp, not_le.mpr (lt_of_le_of_ne (le_of_not_gt hu_pos) hu)]
    rw [hs, ← integral_conj, ← h2f (τ - Ω), scalarFourierAxis_def]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only; rw [map_mul, ← Complex.exp_conj]; congr 1
    · congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    · by_cases hu : 0 ≤ u <;> simp [causalExp, hu]
  rw [show (∫ τ : ℝ, resolventMat A₁ (I * (τ : ℂ)) i a *
          resolventMat A₂ (I * ((τ - Ω : ℝ) : ℂ)) b j) =
        ∫ τ, starRingEnd ℂ (scalarFourierAxis h₂ τ) * scalarFourierAxis (causalExp A₁ i a) τ from
      integral_congr_ae (.of_forall fun τ ↦ by dsimp only; rw [h1f τ, hh₂ τ, mul_comm]),
    integral_conj_mul_scalarFourierAxis hh2_int hh2_l2 h1i h1l,
    integral_congr_ae (.of_forall fun t : ℝ ↦
      show starRingEnd ℂ (h₂ t) * causalExp A₁ i a t = 0 by
        by_cases ht : 0 ≤ t <;> simp [h₂, causalExp, ht, not_lt.mpr]),
    integral_zero, mul_zero]

/-- Same-sign resolvent integral on $i\mathbb{R}$ vanishes for Hurwitz $A_1, A_2$. -/
theorem integral_resolventMat_mul_mul_resolventMat_eq_zero {A₁ : Matrix n₁ n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} (hA₁ : A₁.IsHurwitzStable) (hA₂ : A₂.IsHurwitzStable)
    (C : Matrix n₁ n₂ ℝ) (i : n₁) (j : n₂) :
    (∫ ω : ℝ, (resolventMat A₁ (I * (ω : ℂ)) * C.map ofReal *
      resolventMat A₂ (I * (ω : ℂ))) i j) = 0 := by
  simpa using integral_resolventMat_shift_mul_resolventMat_eq_zero hA₁ hA₂ 0 0 (C.map ofReal) i j

/-- Same-sign negative resolvent integral on $i\mathbb{R}$ vanishes for Hurwitz $A_1, A_2$. -/
theorem integral_resolventMat_neg_mul_mul_resolventMat_neg_eq_zero {A₁ : Matrix n₁ n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} (hA₁ : A₁.IsHurwitzStable) (hA₂ : A₂.IsHurwitzStable)
    (C : Matrix n₁ n₂ ℝ) (i : n₁) (j : n₂) :
    (∫ ω : ℝ, (resolventMat A₁ (-(I * (ω : ℂ))) * C.map ofReal *
      resolventMat A₂ (-(I * (ω : ℂ)))) i j) = 0 := by
  have h := integral_resolventMat_mul_mul_resolventMat_eq_zero hA₁ hA₂ C i j
  rw [← MeasureTheory.integral_neg_eq_self _ volume] at h
  simpa [Complex.ofReal_neg, mul_neg] using h

private lemma integral_resolventMat_neg_shift_mul_resolventMat_neg_eq_zero {A₁ : Matrix n₁ n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} (hA₁ : A₁.IsHurwitzStable) (hA₂ : A₂.IsHurwitzStable)
    (Ω₁ Ω₂ : ℝ) (C : Matrix n₁ n₂ ℂ) (i : n₁) (j : n₂) :
    (∫ τ : ℝ, (resolventMat A₁ (-(I * ((τ - Ω₁ : ℝ) : ℂ))) * C *
      resolventMat A₂ (-(I * ((τ - Ω₂ : ℝ) : ℂ)))) i j) = 0 := by
  have h := integral_resolventMat_shift_mul_resolventMat_eq_zero hA₁ hA₂ (-Ω₁) (-Ω₂) C i j
  rw [← MeasureTheory.integral_neg_eq_self _ volume] at h
  have h1 : ∀ τ : ℝ, I * ((-τ - -Ω₁ : ℝ) : ℂ) = -(I * ((τ - Ω₁ : ℝ) : ℂ)) := fun τ ↦ by
    push_cast; ring
  have h2 : ∀ τ : ℝ, I * ((-τ - -Ω₂ : ℝ) : ℂ) = -(I * ((τ - Ω₂ : ℝ) : ℂ)) := fun τ ↦ by
    push_cast; ring
  simpa only [h1, h2] using h


/-! ### 3. Proposition 1 & Appendix A: Kronecker Partial-Fraction Decomposition -/

/-- For Hurwitz $A$, $A \otimes I + I \otimes A$ is invertible over $\mathbb{R}$. -/
theorem det_kroneckerSum_ne_zero_of_isHurwitzStable_real {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) : (Matrix.kroneckerSum A A).det ≠ 0 := by
  intro hdet; obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hsylv : A * vtf v + vtf v * Aᵀ = 0 := Matrix.vec_inj.mp (by
    rw [Matrix.vec_add_mul_transpose_eq_kroneckerSum_mulVec, vec_vtf, hmv, Matrix.vec_zero])
  exact hv <| by rw [← vec_vtf v, eq_sylvesterSol_of_sylvester hA (isHurwitzStable_transpose hA)
    hsylv, show sylvesterSol A Aᵀ 0 = 0 by ext i j; simp [sylvesterSol_def], Matrix.vec_zero]

/-- For Hurwitz $A$, $A \otimes I + I \otimes A$ is invertible over $\mathbb{C}$. -/
theorem det_kroneckerSum_ne_zero_of_isHurwitzStable {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    (Matrix.kroneckerSum (A.map ofReal) (A.map ofReal)).det ≠ 0 := by
  rw [show Matrix.kroneckerSum (A.map ofReal) (A.map ofReal) =
      Complex.ofRealHom.mapMatrix (Matrix.kroneckerSum A A) by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerSum_apply]; split_ifs <;> simp,
    ← Complex.ofRealHom.map_det]
  exact Complex.ofReal_ne_zero.mpr (det_kroneckerSum_ne_zero_of_isHurwitzStable_real hA)

/-- **Proposition 1 (`lem:partial-fraction-decomposition`, Appendix A, `Hil26.tex:260-265,
509-526`)**: for Hurwitz $A$ and any $\omega \in \mathbb{R}$,
$I \otimes (A^T - i\omega I) + A^T \otimes I$ is invertible over $\mathbb{C}$. -/
theorem det_kroneckerSum_sub_imag_ne_zero {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (ω : ℝ) :
    ((1 : Matrix n n ℂ) ⊗ₖ (Aᵀ.map ofReal - (I * (ω : ℂ)) • 1) +
      Aᵀ.map ofReal ⊗ₖ (1 : Matrix n n ℂ)).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hK : ((1 : Matrix n n ℂ) ⊗ₖ (Aᵀ.map ofReal - (I * (ω : ℂ)) • 1) +
      Aᵀ.map ofReal ⊗ₖ (1 : Matrix n n ℂ)) =
      Matrix.kroneckerSum (Aᵀ.map ofReal) ((A.map ofReal)ᵀ - (I * (ω : ℂ)) • 1) := by
    rw [Matrix.kroneckerSum_def, add_comm, Matrix.transpose_map]
  rw [hK] at hmv
  have hsylv : ((A.map ofReal)ᵀ - (I * (ω : ℂ)) • 1) * vtf v + vtf v * A.map ofReal = 0 :=
    Matrix.vec_inj.mp (by
      have hT : (Aᵀ.map ofReal)ᵀ = A.map ofReal := by
        rw [← Matrix.transpose_map, Matrix.transpose_transpose]
      have hvec := Matrix.vec_add_mul_transpose_eq_kroneckerSum_mulVec
        ((A.map ofReal)ᵀ - (I * (ω : ℂ)) • 1) (Aᵀ.map ofReal) (vtf v)
      rw [hT] at hvec
      rw [hvec, vec_vtf, hmv, Matrix.vec_zero])
  exact hv <| by
    rw [← vec_vtf v, eq_shiftSylvesterSol_of_sylvester hA ω hsylv,
      show shiftSylvesterSol A ω 0 = 0 by ext i j; simp [shiftSylvesterSol_def], Matrix.vec_zero]

/-- Determinant-hypothesis helper for Proposition 1 (`lem:partial-fraction-decomposition`). -/
theorem kronecker_resolventMat_eq_partialFraction_of_det {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (ω : ℝ) {s : ℂ}
    (hs₁ : (s • (1 : Matrix n n ℂ) - Aᵀ.map ofReal).det ≠ 0)
    (hs₂ : ((I * (ω : ℂ) - s) • (1 : Matrix n n ℂ) - Aᵀ.map ofReal).det ≠ 0) :
    IsUnit ((1 : Matrix n n ℂ) ⊗ₖ (Aᵀ.map ofReal - (I * (ω : ℂ)) • 1) +
        Aᵀ.map ofReal ⊗ₖ (1 : Matrix n n ℂ)) ∧
    resolventMat Aᵀ s ⊗ₖ resolventMat Aᵀ (I * (ω : ℂ) - s) =
      (-(resolventMat Aᵀ s ⊗ₖ (1 : Matrix n n ℂ)) -
          ((1 : Matrix n n ℂ) ⊗ₖ resolventMat Aᵀ (I * (ω : ℂ) - s))) *
        ((1 : Matrix n n ℂ) ⊗ₖ (Aᵀ.map ofReal - (I * (ω : ℂ)) • 1) +
          Aᵀ.map ofReal ⊗ₖ (1 : Matrix n n ℂ))⁻¹ := by
  have hKdet := det_kroneckerSum_sub_imag_ne_zero hA ω
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hKdet), ?_⟩
  set AcT := Aᵀ.map ofReal
  set R₁ := resolventMat Aᵀ s
  set R₂ := resolventMat Aᵀ (I * (ω : ℂ) - s)
  set K := (1 : Matrix n n ℂ) ⊗ₖ (AcT - (I * (ω : ℂ)) • 1) + AcT ⊗ₖ (1 : Matrix n n ℂ)
  have hRA z (hz : (z • (1 : Matrix n n ℂ) - AcT).det ≠ 0) :
      resolventMat Aᵀ z * AcT = z • resolventMat Aᵀ z - 1 := by
    have h1 : z • resolventMat Aᵀ z - resolventMat Aᵀ z * AcT = 1 := by
      simpa [resolventMat_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] using
        Matrix.nonsing_inv_mul (z • (1 : Matrix n n ℂ) - AcT) (isUnit_iff_ne_zero.mpr hz)
    rw [sub_eq_iff_eq_add] at h1; rw [h1]; abel
  have hprod : (R₁ ⊗ₖ R₂) * K =
      -(R₁ ⊗ₖ (1 : Matrix n n ℂ)) - ((1 : Matrix n n ℂ) ⊗ₖ R₂) := by
    rw [show K = (1 : Matrix n n ℂ) ⊗ₖ (AcT - (I * (ω : ℂ)) • 1) +
        AcT ⊗ₖ (1 : Matrix n n ℂ) from rfl, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hRA s hs₁, hRA (I * (ω : ℂ) - s) hs₂]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.kronecker_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  rw [← hprod, Matrix.mul_assoc, Matrix.mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hKdet),
    Matrix.mul_one]

/-- **Proposition 1 & Appendix A (`lem:partial-fraction-decomposition`, `app:partial-fraction`,
`Hil26.tex:260-265, 509-526`)**: Kronecker partial-fraction decomposition of
$(s I - A^T)^{-1} \otimes ((i\omega - s) I - A^T)^{-1}$ for Hurwitz $A$ and
$s \notin \sigma(A) \cup \sigma(-A + i\omega I)$. -/
theorem kronecker_resolventMat_eq_partialFraction {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (ω : ℝ) {s : ℂ}
    (hs₁ : s ∉ spectrum ℂ (A.map ofReal))
    (hs₂ : s ∉ spectrum ℂ (-A.map ofReal + (I * (ω : ℂ)) • 1)) :
    IsUnit ((1 : Matrix n n ℂ) ⊗ₖ (Aᵀ.map ofReal - (I * (ω : ℂ)) • 1) +
        Aᵀ.map ofReal ⊗ₖ (1 : Matrix n n ℂ)) ∧
    resolventMat Aᵀ s ⊗ₖ resolventMat Aᵀ (I * (ω : ℂ) - s) =
      (-(resolventMat Aᵀ s ⊗ₖ (1 : Matrix n n ℂ)) -
          ((1 : Matrix n n ℂ) ⊗ₖ resolventMat Aᵀ (I * (ω : ℂ) - s))) *
        ((1 : Matrix n n ℂ) ⊗ₖ (Aᵀ.map ofReal - (I * (ω : ℂ)) • 1) +
          Aᵀ.map ofReal ⊗ₖ (1 : Matrix n n ℂ))⁻¹ := by
  have hu₁ : IsUnit (s • (1 : Matrix n n ℂ) - A.map ofReal) := by
    simpa [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] using hs₁
  have hu₂ : IsUnit ((I * (ω : ℂ) - s) • (1 : Matrix n n ℂ) - A.map ofReal) := by
    have h2 : IsUnit (s • (1 : Matrix n n ℂ) - (-A.map ofReal + (I * (ω : ℂ)) • 1)) := by
      simpa [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] using hs₂
    have heq : (I * (ω : ℂ) - s) • (1 : Matrix n n ℂ) - A.map ofReal =
        -(s • (1 : Matrix n n ℂ) - (-A.map ofReal + (I * (ω : ℂ)) • 1)) := by
      ext i j; simp [Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> ring
    rw [heq]; exact h2.neg
  have hdet_tr : ∀ z : ℂ, IsUnit (z • (1 : Matrix n n ℂ) - A.map ofReal) →
      (z • (1 : Matrix n n ℂ) - Aᵀ.map ofReal).det ≠ 0 := fun z hz ↦ by
    have hd : (z • (1 : Matrix n n ℂ) - A.map ofReal).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp hz).ne_zero
    rwa [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_map]
  exact kronecker_resolventMat_eq_partialFraction_of_det hA ω (hdet_tr s hu₁)
    (hdet_tr (I * (ω : ℂ) - s) hu₂)

end SylvesterAndParseval

/-! ### 4. Definition 1 and Remark 2 -/

section ShiftedNorm

/-- Shifted anti-diagonal squared frequency-domain Frobenius norm (`\eqref{eq:norm2}`,
`Hil26.tex:231-237`):
$$\|\widetilde{G}\|_\omega^2 = \int_{-\infty}^\infty \sum_{i=1}^p
  \|\widetilde{G}_i(i\tau, i\omega_i - i\tau)\|_2^2\,\mathrm{d}\tau.$$ -/
noncomputable def shiftedAntiDiagLFNormSq {p q : Type*} [Fintype p] [Fintype q]
    (Gtilde : ℂ → ℂ → Matrix p q ℂ) (ω : p → ℝ) : ℝ :=
  ∫ τ : ℝ, ∑ i : p, vecNormSq (Gtilde (I * (τ : ℂ)) (I * (ω i : ℂ) - I * (τ : ℂ)) i)

/-- Definitional expansion of `shiftedAntiDiagLFNormSq`. -/
theorem shiftedAntiDiagLFNormSq_def {p q : Type*} [Fintype p] [Fintype q]
    (Gtilde : ℂ → ℂ → Matrix p q ℂ) (ω : p → ℝ) :
    shiftedAntiDiagLFNormSq Gtilde ω =
      ∫ τ : ℝ, ∑ i : p, vecNormSq (Gtilde (I * (τ : ℂ)) (I * (ω i : ℂ) - I * (τ : ℂ)) i) := by
  rfl

/-- Nonnegativity of `shiftedAntiDiagLFNormSq`. -/
@[simp]
theorem shiftedAntiDiagLFNormSq_nonneg {p q : Type*} [Fintype p] [Fintype q]
    (Gtilde : ℂ → ℂ → Matrix p q ℂ) (ω : p → ℝ) :
    0 ≤ shiftedAntiDiagLFNormSq Gtilde ω :=
  integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg _

/-- At $\omega = 0$, `shiftedAntiDiagLFNormSq` recovers `antiDiagLFNormSq`. -/
theorem shiftedAntiDiagLFNormSq_zero {p q : Type*} [Fintype p] [Fintype q]
    (Gtilde : ℂ → ℂ → Matrix p q ℂ) :
    shiftedAntiDiagLFNormSq Gtilde 0 = antiDiagLFNormSq Gtilde := by
  rw [shiftedAntiDiagLFNormSq_def, antiDiagLFNormSq_def]
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_sub]
  rw [← frobNormSq_eq_sum_vecNormSq_row]

end ShiftedNorm

section InnerProd
variable {n n₁ n₂ m p : Type*} [Fintype n] [DecidableEq n] [Fintype n₁] [DecidableEq n₁]
  [Fintype n₂] [DecidableEq n₂]

/-- Auxiliary column matrix
$Z_{k,i}(\omega, s) = [B_k^T \otimes B_k^T][(sI - A_k^T)^{-1} \otimes
((i\omega_i - s)I - A_k^T)^{-1}] \mathcal{M}_k^T \mathbf{e}_i$ (`\eqref{eq:inner_prod}`,
`Hil26.tex:226`). -/
noncomputable def innerProdZ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Mvec : Matrix p (n × n) ℝ) (ω : p → ℝ) (i : p) (s : ℂ) :
    Matrix (m × m) (Fin 1) ℂ :=
  ((B.map ofReal)ᵀ ⊗ₖ (B.map ofReal)ᵀ) *
    (resolventMat Aᵀ s ⊗ₖ resolventMat Aᵀ (I * (ω i : ℂ) - s)) *
    Matrix.of fun jk (_ : Fin 1) ↦ (Mvec i jk : ℂ)

/-- Definitional expansion of `innerProdZ`. -/
theorem innerProdZ_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Mvec : Matrix p (n × n) ℝ) (ω : p → ℝ) (i : p) (s : ℂ) :
    innerProdZ A B Mvec ω i s =
      ((B.map ofReal)ᵀ ⊗ₖ (B.map ofReal)ᵀ) *
        (resolventMat Aᵀ s ⊗ₖ resolventMat Aᵀ (I * (ω i : ℂ) - s)) *
        Matrix.of fun jk (_ : Fin 1) ↦ (Mvec i jk : ℂ) := by rfl

/-- Evaluating `innerProdZ` at column `0` recovers `bivarTransferQuad` at `(s, iω_i - s)`. -/
theorem innerProdZ_apply_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Mvec : Matrix p (n × n) ℝ) (ω : p → ℝ) (i : p) (s : ℂ) (jk : m × m) :
    innerProdZ A B Mvec ω i s jk 0 =
      bivarTransferQuad A B Mvec s (I * (ω i : ℂ) - s) i jk := by
  simp only [innerProdZ_def, bivarTransferQuad_def, stateTransferMat_def, Matrix.mul_kronecker_mul,
    Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply, ← resolventMat_transpose]
  refine Finset.sum_congr rfl fun cd _ ↦ ?_
  rw [mul_comm _ (Mvec i cd : ℂ)]
  congr 1; congr 1; exact funext fun _ ↦ mul_comm _ _

/-- **Definition 1 (`def:innerprod`, `\eqref{eq:inner_prod_zz}`, `\eqref{eq:inner_prod}`,
`Hil26.tex:221-229`)**: $\omega$-parametrized semi-inner product on bivariate transfer functions:
$$\langle \widetilde{G}_1, \widetilde{G}_2 \rangle_\omega =
  \int_{-\infty}^\infty \sum_{i=1}^p
    \mathrm{tr}\!\left(Z_{1,i}(\omega, i\tau)\, Z_{2,i}^H(\omega, i\tau)\right)\,\mathrm{d}\tau.$$
-/
noncomputable def antiDiagInnerProd [Fintype m] [Fintype p]
    (A₁ : Matrix n₁ n₁ ℝ) (B₁ : Matrix n₁ m ℝ) (Mvec₁ : Matrix p (n₁ × n₁) ℝ)
    (A₂ : Matrix n₂ n₂ ℝ) (B₂ : Matrix n₂ m ℝ) (Mvec₂ : Matrix p (n₂ × n₂) ℝ)
    (ω : p → ℝ) : ℂ :=
  ∫ τ : ℝ, ∑ i : p,
    (innerProdZ A₁ B₁ Mvec₁ ω i (I * (τ : ℂ)) *
      (innerProdZ A₂ B₂ Mvec₂ ω i (I * (τ : ℂ)))ᴴ).trace

/-- Definitional expansion of `antiDiagInnerProd`. -/
theorem antiDiagInnerProd_def [Fintype m] [Fintype p]
    (A₁ : Matrix n₁ n₁ ℝ) (B₁ : Matrix n₁ m ℝ) (Mvec₁ : Matrix p (n₁ × n₁) ℝ)
    (A₂ : Matrix n₂ n₂ ℝ) (B₂ : Matrix n₂ m ℝ) (Mvec₂ : Matrix p (n₂ × n₂) ℝ)
    (ω : p → ℝ) :
    antiDiagInnerProd A₁ B₁ Mvec₁ A₂ B₂ Mvec₂ ω =
      ∫ τ : ℝ, ∑ i : p,
        (innerProdZ A₁ B₁ Mvec₁ ω i (I * (τ : ℂ)) *
          (innerProdZ A₂ B₂ Mvec₂ ω i (I * (τ : ℂ)))ᴴ).trace := by rfl

/-- Coordinatewise `bivarTransferQuad` representation of `antiDiagInnerProd`. -/
theorem antiDiagInnerProd_eq_integral_sum_bivarTransferQuad [Fintype m] [Fintype p]
    (A₁ : Matrix n₁ n₁ ℝ) (B₁ : Matrix n₁ m ℝ) (Mvec₁ : Matrix p (n₁ × n₁) ℝ)
    (A₂ : Matrix n₂ n₂ ℝ) (B₂ : Matrix n₂ m ℝ) (Mvec₂ : Matrix p (n₂ × n₂) ℝ)
    (ω : p → ℝ) :
    antiDiagInnerProd A₁ B₁ Mvec₁ A₂ B₂ Mvec₂ ω =
      ∫ τ : ℝ, ∑ i : p, ∑ jk : m × m,
        bivarTransferQuad A₁ B₁ Mvec₁ (I * (τ : ℂ)) (I * (ω i : ℂ) - I * (τ : ℂ)) i jk *
          starRingEnd ℂ
            (bivarTransferQuad A₂ B₂ Mvec₂ (I * (τ : ℂ)) (I * (ω i : ℂ) - I * (τ : ℂ)) i jk) := by
  rw [antiDiagInnerProd_def]
  refine integral_congr_ae (.of_forall fun τ ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Matrix.trace]
  exact Finset.sum_congr rfl fun jk _ ↦ by
    rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero,
      Matrix.conjTranspose_apply, Complex.star_def, innerProdZ_apply_zero, innerProdZ_apply_zero]

/-- **Remark 2 (`\eqref{eq:norm2}`, `Hil26.tex:231-237`)**: `antiDiagInnerProd` induces
`shiftedAntiDiagLFNormSq`. -/
theorem antiDiagInnerProd_self_eq [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ) (ω : p → ℝ) :
    antiDiagInnerProd A B Mvec A B Mvec ω =
      (shiftedAntiDiagLFNormSq (bivarTransferQuad A B Mvec) ω : ℂ) := by
  rw [antiDiagInnerProd_eq_integral_sum_bivarTransferQuad, shiftedAntiDiagLFNormSq_def]
  refine (integral_congr_ae (.of_forall fun τ ↦ ?_)).trans (integral_ofReal (𝕜 := ℂ))
  simp only [vecNormSq_def, Complex.coe_algebraMap, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun jk _ ↦ ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- At $\omega = 0$, `antiDiagInnerProd` of a system with itself equals `antiDiagLFNormSq`. -/
theorem antiDiagInnerProd_self_zero_eq_antiDiagLFNormSq [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ) :
    antiDiagInnerProd A B Mvec A B Mvec 0 =
      (antiDiagLFNormSq (bivarTransferQuad A B Mvec) : ℂ) := by
  rw [antiDiagInnerProd_self_eq, shiftedAntiDiagLFNormSq_zero]

/-- Conjugate symmetry of `antiDiagInnerProd`. -/
theorem antiDiagInnerProd_conj_symm [Fintype m] [Fintype p]
    (A₁ : Matrix n₁ n₁ ℝ) (B₁ : Matrix n₁ m ℝ) (Mvec₁ : Matrix p (n₁ × n₁) ℝ)
    (A₂ : Matrix n₂ n₂ ℝ) (B₂ : Matrix n₂ m ℝ) (Mvec₂ : Matrix p (n₂ × n₂) ℝ)
    (ω : p → ℝ) :
    starRingEnd ℂ (antiDiagInnerProd A₁ B₁ Mvec₁ A₂ B₂ Mvec₂ ω) =
      antiDiagInnerProd A₂ B₂ Mvec₂ A₁ B₁ Mvec₁ ω := by
  rw [antiDiagInnerProd_eq_integral_sum_bivarTransferQuad,
    antiDiagInnerProd_eq_integral_sum_bivarTransferQuad, ← integral_conj]
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun jk _ ↦ mul_comm _ _

end InnerProd

/-! ### 5. Row Decomposition, Supremum Identification, Remark 3, and Theorem 2 -/

section TheoremTwoAndRemarks
variable {n n₁ n₂ m p : Type*} [Fintype n] [DecidableEq n] [Fintype n₁] [DecidableEq n₁]
  [Fintype n₂] [DecidableEq n₂]

private lemma bivarTransferQuad_row_eq_neg_add_vec_shift {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ)
    (Y : Matrix n n ℂ) (ω : ℝ) (i : p)
    (hY : ((A.map ofReal)ᵀ - (I * (ω : ℂ)) • 1) * Y + Y * A.map ofReal =
      (vtf (Mvec i)).map ofReal) (τ : ℝ) :
    bivarTransferQuad A B Mvec (I * (τ : ℂ)) (I * (ω : ℂ) - I * (τ : ℂ)) i =
      (-(resBlockC A ((B.map ofReal)ᵀ * Y) (B.map ofReal) (I * (τ : ℂ)) +
        resBlockC Aᵀ (B.map ofReal)ᵀ (Y * B.map ofReal) (-(I * ((τ - ω : ℝ) : ℂ))))).vec := by
  set s := I * (τ : ℂ); set Bc := B.map ofReal
  set K := (1 : Matrix n n ℂ) ⊗ₖ (Aᵀ.map ofReal - (I * (ω : ℂ)) • 1) +
    Aᵀ.map ofReal ⊗ₖ (1 : Matrix n n ℂ)
  have hKs : K = Matrix.kroneckerSum (Aᵀ.map ofReal) ((A.map ofReal)ᵀ - (I * (ω : ℂ)) • 1) := by
    rw [Matrix.kroneckerSum_def, add_comm]; simp only [K, Matrix.transpose_map]
  have hYvec : K *ᵥ Y.vec = ((vtf (Mvec i)).map ofReal).vec := by
    have hT : (Aᵀ.map ofReal)ᵀ = A.map ofReal := by
      rw [← Matrix.transpose_map, Matrix.transpose_transpose]
    rw [hKs, ← Matrix.vec_add_mul_transpose_eq_kroneckerSum_mulVec, hT, hY]
  have hKinv : K⁻¹ *ᵥ ((vtf (Mvec i)).map ofReal).vec = Y.vec := by
    rw [← hYvec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul K (isUnit_iff_ne_zero.mpr (det_kroneckerSum_sub_imag_ne_zero hA ω)),
      Matrix.one_mulVec]
  have hdet_tr : ∀ z : ℂ, 0 ≤ z.re → (z • (1 : Matrix n n ℂ) - Aᵀ.map ofReal).det ≠ 0 :=
    fun z hz ↦ by
      have hd := det_sub_ne_zero_of_isHurwitzStable hA hz
      rwa [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.transpose_map]
  have hpf := (kronecker_resolventMat_eq_partialFraction_of_det hA ω
    (hdet_tr s (by simp [s])) (hdet_tr (I * (ω : ℂ) - s) (by simp [s]))).2
  ext jk
  rw [← innerProdZ_apply_zero A B Mvec (fun _ ↦ ω) i s jk, innerProdZ_def]
  have hMcol : (Matrix.of fun ab (_ : Fin 1) ↦ (Mvec i ab : ℂ)) =
      Matrix.of fun ab (_ : Fin 1) ↦ ((vtf (Mvec i)).map ofReal).vec ab := by
    ext ab _; simp [Matrix.vec, vtf_apply]
  have hmul_col : ∀ (P : Matrix (m × m) (n × n) ℂ) (v : n × n → ℂ),
      (P * Matrix.of fun ab (_ : Fin 1) ↦ v ab) jk 0 = (P *ᵥ v) jk := fun P v ↦ by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hinv_col : K⁻¹ * (Matrix.of fun ab (_ : Fin 1) ↦ ((vtf (Mvec i)).map ofReal).vec ab) =
      Matrix.of fun ab (_ : Fin 1) ↦ Y.vec ab := by
    ext ab _
    change (K⁻¹ *ᵥ ((vtf (Mvec i)).map ofReal).vec) ab = Y.vec ab
    exact congr_fun hKinv ab
  rw [hMcol, hpf, Matrix.mul_assoc (Bcᵀ ⊗ₖ Bcᵀ), Matrix.mul_assoc _ K⁻¹, hinv_col,
    ← Matrix.mul_assoc (Bcᵀ ⊗ₖ Bcᵀ), hmul_col, Matrix.mul_sub, Matrix.mul_neg,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec,
    Matrix.transpose_mul, resolventMat_transpose]
  have hs'eq : I * (ω : ℂ) - s = -(I * ((τ - ω : ℝ) : ℂ)) := by simp only [s]; push_cast; ring
  simp only [Pi.sub_apply, Pi.neg_apply, Matrix.vec, Matrix.neg_apply, Matrix.add_apply,
    resBlockC, hs'eq, Matrix.transpose_transpose, Matrix.mul_assoc]; ring

private lemma memLp_bivarTransferQuad_shift_entry {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ) (Ω : ℝ) (i : p) (jk : m × m) :
    MemLp (fun τ : ℝ ↦ bivarTransferQuad A B Mvec (I * (τ : ℂ))
      (I * (Ω : ℂ) - I * (τ : ℂ)) i jk) 2 volume := by
  let Y := shiftSylvesterSol A Ω ((vtf (Mvec i)).map ofReal)
  have hY := mul_shiftSylvesterSol_add_shiftSylvesterSol_mul hA Ω ((vtf (Mvec i)).map ofReal)
  let L₁ : Matrix m n ℂ := (B.map ofReal)ᵀ * Y
  let R₁ : Matrix n m ℂ := B.map ofReal
  let L₂ : Matrix m n ℂ := (B.map ofReal)ᵀ
  let R₂ : Matrix n m ℂ := Y * B.map ofReal
  rw [show (fun τ : ℝ ↦ bivarTransferQuad A B Mvec (I * (τ : ℂ))
        (I * (Ω : ℂ) - I * (τ : ℂ)) i jk) =
      fun τ : ℝ ↦ -((∑ b : n, ∑ a : n, (L₁ jk.2 a * R₁ b jk.1) *
          resolventMat A (I * (τ : ℂ)) a b) +
        (∑ b : n, ∑ a : n, (L₂ jk.2 a * R₂ b jk.1) *
          resolventMat Aᵀ (-(I * ((τ - Ω : ℝ) : ℂ))) a b)) from funext fun τ ↦ by
    rw [congr_fun (bivarTransferQuad_row_eq_neg_add_vec_shift hA B Mvec Y Ω i hY τ) jk]
    change (-(resBlockC A L₁ R₁ (I * (τ : ℂ)) +
      resBlockC Aᵀ L₂ R₂ (-(I * ((τ - Ω : ℝ) : ℂ))))).vec jk = _
    simp only [resBlockC, Matrix.vec, Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply,
      Finset.sum_mul]
    congr 1; congr 1 <;>
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact ((memLp_finsetSum Finset.univ fun b _ ↦ memLp_finsetSum Finset.univ fun a _ ↦
      (memLp_resolventMat_entry hA a b).const_mul _).add
    (memLp_finsetSum Finset.univ fun b _ ↦ memLp_finsetSum Finset.univ fun a _ ↦
      (memLp_resolventMat_neg_shift_entry (isHurwitzStable_transpose hA) Ω a b).const_mul _)).neg

private lemma integrable_vecNormSq_bivarTransferQuad_shift [Fintype m] {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (Mvec : Matrix p (n × n) ℝ)
    (Ω : ℝ) (i : p) :
    Integrable (fun τ : ℝ ↦ vecNormSq (bivarTransferQuad A B Mvec (I * (τ : ℂ))
      (I * (Ω : ℂ) - I * (τ : ℂ)) i)) volume := by
  simp_rw [vecNormSq_def]
  exact integrable_finsetSum Finset.univ fun jk _ ↦
    let h := memLp_bivarTransferQuad_shift_entry hA B Mvec Ω i jk
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

private lemma exists_bound_frobNorm_stateTransferMat_imag [Fintype m] {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : ℝ, frobNorm (stateTransferMat A B (I * (ω : ℂ))) ≤ C := by
  obtain ⟨K, α, hK, hα, hE⟩ := exists_exp_decay_entry hA
  set M : ℝ := ∫ t in Set.Ici (0 : ℝ), K * Real.exp (-α * t)
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ by positivity
  refine ⟨(Fintype.card n : ℝ) * M * frobNorm (B.map ofReal),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM) (frobNorm_nonneg _), fun ω ↦ ?_⟩
  have hentry : ∀ i j : n, ‖resolventMat A (I * (ω : ℂ)) i j‖ ≤ M := fun i j ↦ by
    rw [show resolventMat A (I * (ω : ℂ)) i j =
        ∫ t in Set.Ici (0 : ℝ), Complex.exp (-(I * (ω : ℂ)) * (t : ℂ)) *
          ((exp (t • A) i j : ℝ) : ℂ) by
      simpa [Matrix.of_apply] using
        (congr_fun (congr_fun (integral_exp_neg_imag_mul_exp_smul hA ω) i) j).symm]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hcont : Continuous fun t : ℝ ↦ ‖Complex.exp (-(I * (ω : ℂ)) * (t : ℂ)) *
        ((exp (t • A) i j : ℝ) : ℂ)‖ :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp (continuous_exp_smul_entry A i j))).norm
    have hbd : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ici 0),
        ‖Complex.exp (-(I * (ω : ℂ)) * (t : ℂ)) * ((exp (t • A) i j : ℝ) : ℂ)‖ ≤
          K * Real.exp (-α * t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [norm_mul, Complex.norm_exp, Complex.norm_real]
      have hre : (-(I * (ω : ℂ)) * (t : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero, one_mul]; exact hE t ht i j
    exact integral_mono_ae (Integrable.mono' ((integrableOn_exp_neg_mul_Ici hα).const_mul K)
        hcont.aestronglyMeasurable
        (hbd.mono fun t ht ↦ by rwa [Real.norm_of_nonneg (norm_nonneg _)]))
      ((integrableOn_exp_neg_mul_Ici hα).const_mul K) hbd
  have hres : frobNorm (resolventMat A (I * (ω : ℂ))) ≤ (Fintype.card n : ℝ) * M := by
    rw [frobNorm_def, ← Real.sqrt_sq (show 0 ≤ (Fintype.card n : ℝ) * M by positivity)]
    apply Real.sqrt_le_sqrt; rw [frobNormSq_def]
    calc ∑ i : n, ∑ j : n, ‖resolventMat A (I * (ω : ℂ)) i j‖ ^ 2
        ≤ ∑ _i : n, ∑ _j : n, M ^ 2 := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
      _ = ((Fintype.card n : ℝ) * M) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [stateTransferMat_def]
  exact (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hres (frobNorm_nonneg _))

private lemma integrable_frobNormSq_stateTransferMat_imag [Fintype m] {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    Integrable (fun τ : ℝ ↦ frobNormSq (stateTransferMat A B (I * (τ : ℂ)))) volume := by
  simp_rw [frobNormSq_def]
  refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have hmem : MemLp (fun τ : ℝ ↦ stateTransferMat A B (I * (τ : ℂ)) i j) 2 volume := by
    rw [show (fun τ : ℝ ↦ stateTransferMat A B (I * (τ : ℂ)) i j) =
        fun τ : ℝ ↦ ∑ k : n, (B k j : ℂ) * resolventMat A (I * (τ : ℂ)) i k from funext fun τ ↦ by
      simp only [stateTransferMat_def, Matrix.mul_apply, Matrix.map_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    exact memLp_finsetSum Finset.univ fun k _ ↦ (memLp_resolventMat_entry hA i k).const_mul _
  exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem

private lemma vecNormSq_bivarTransferQuad_le [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Mvec : Matrix p (n × n) ℝ) (s₁ s₂ : ℂ) (i : p) :
    vecNormSq (bivarTransferQuad A B Mvec s₁ s₂ i) ≤
      frobNormSq (stateTransferMat A B s₂) * frobNormSq (vtf (Mvec i)) *
        frobNormSq (stateTransferMat A B s₁) := by
  rw [bivarTransferQuad_row_eq_vec, ← frobNormSq_eq_vecNormSq_vec, ← sq_frobNorm]
  have h1 := frobNorm_mul_le
    ((stateTransferMat A B s₂)ᵀ * (vtf (Mvec i)).map ofReal) (stateTransferMat A B s₁)
  have h2 := frobNorm_mul_le (stateTransferMat A B s₂)ᵀ ((vtf (Mvec i)).map ofReal)
  rw [show frobNorm (stateTransferMat A B s₂)ᵀ = frobNorm (stateTransferMat A B s₂) by
      rw [frobNorm_def, frobNorm_def, frobNormSq_transpose],
    show frobNorm ((vtf (Mvec i)).map ofReal) = frobNorm (vtf (Mvec i)) by
      rw [frobNorm_def, frobNorm_def]; congr 1; simp [frobNormSq_def]] at h2
  have hle := h1.trans (mul_le_mul_of_nonneg_right h2 (frobNorm_nonneg _))
  simpa only [mul_pow, sq_frobNorm] using pow_le_pow_left₀ (frobNorm_nonneg _) hle 2

private lemma bddAbove_range_integral_vecNormSq_bivarTransferQuad_shift [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    (Mvec : Matrix p (n × n) ℝ) (i : p) :
    BddAbove (Set.range fun Ω : ℝ ↦ ∫ τ : ℝ, vecNormSq (bivarTransferQuad A B Mvec
      (I * (τ : ℂ)) (I * (Ω : ℂ) - I * (τ : ℂ)) i)) := by
  obtain ⟨CG, _, hCG⟩ := exists_bound_frobNorm_stateTransferMat_imag hA B
  have hG_int := integrable_frobNormSq_stateTransferMat_imag hA B
  refine ⟨CG ^ 2 * frobNormSq (vtf (Mvec i)) *
    ∫ τ : ℝ, frobNormSq (stateTransferMat A B (I * (τ : ℂ))), ?_⟩
  rintro _ ⟨Ω, rfl⟩
  rw [← integral_const_mul]
  refine integral_mono (integrable_vecNormSq_bivarTransferQuad_shift hA B Mvec Ω i)
    (hG_int.const_mul _) fun τ ↦ ?_
  have hs2 : I * (Ω : ℂ) - I * (τ : ℂ) = I * ((Ω - τ : ℝ) : ℂ) := by push_cast; ring
  have hCG2 : frobNormSq (stateTransferMat A B (I * (Ω : ℂ) - I * (τ : ℂ))) ≤ CG ^ 2 := by
    rw [hs2, ← sq_frobNorm]; exact pow_le_pow_left₀ (frobNorm_nonneg _) (hCG (Ω - τ)) 2
  exact (vecNormSq_bivarTransferQuad_le A B Mvec _ _ i).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCG2 (frobNormSq_nonneg _)) (frobNormSq_nonneg _))

/-- **Remark 2 (`Hil26.tex:231-237`)**: supremum over $\omega \in \mathbb{R}^p$ of the
$\omega$-seminorm squared equals the sum of componentwise suprema over $\Omega \in \mathbb{R}$ from
Theorem 1 (`thm:central`, `Hil26.tex:121`). -/
theorem sSup_shiftedAntiDiagLFNormSq_eq_sum_sSup [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    (Mvec : Matrix p (n × n) ℝ) :
    sSup (Set.range fun ω : p → ℝ ↦
        shiftedAntiDiagLFNormSq (bivarTransferQuad A B Mvec) ω) =
      ∑ i : p, sSup (Set.range fun Ω : ℝ ↦ ∫ τ : ℝ,
        vecNormSq (bivarTransferQuad A B Mvec (I * (τ : ℂ))
          (I * (Ω : ℂ) - I * (τ : ℂ)) i)) := by
  by_cases hp : IsEmpty p
  · have hzero : ∀ ω : p → ℝ, shiftedAntiDiagLFNormSq (bivarTransferQuad A B Mvec) ω = 0 :=
      fun ω ↦ by rw [shiftedAntiDiagLFNormSq_def]; simp only [Fintype.sum_empty, integral_zero]
    have hrange : (Set.range fun ω : p → ℝ ↦
        shiftedAntiDiagLFNormSq (bivarTransferQuad A B Mvec) ω) = {0} := by
      ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨ω, hω⟩ ↦ hω ▸ hzero ω, fun h ↦ ⟨fun _ ↦ 0, h.symm ▸ hzero _⟩⟩
    rw [hrange, csSup_singleton, Finset.sum_eq_zero fun i _ ↦ (hp.false i).elim]
  · rw [not_isEmpty_iff] at hp
    let F : p → ℝ → ℝ := fun i Ω ↦ ∫ τ : ℝ,
      vecNormSq (bivarTransferQuad A B Mvec (I * (τ : ℂ)) (I * (Ω : ℂ) - I * (τ : ℂ)) i)
    have hsplit : ∀ ω : p → ℝ,
        shiftedAntiDiagLFNormSq (bivarTransferQuad A B Mvec) ω = ∑ i : p, F i (ω i) := fun ω ↦ by
      rw [shiftedAntiDiagLFNormSq_def]
      exact integral_finsetSum Finset.univ fun i _ ↦
        integrable_vecNormSq_bivarTransferQuad_shift hA B Mvec (ω i) i
    simp_rw [hsplit]
    have hbdd_i : ∀ i : p, BddAbove (Set.range (F i)) :=
      bddAbove_range_integral_vecNormSq_bivarTransferQuad_shift hA B Mvec
    have hbdd_all : BddAbove (Set.range fun ω : p → ℝ ↦ ∑ i : p, F i (ω i)) := by
      choose U hU using fun i : p ↦ hbdd_i i
      exact ⟨∑ i : p, U i, by rintro _ ⟨ω, rfl⟩; exact Finset.sum_le_sum fun i _ ↦ hU i ⟨ω i, rfl⟩⟩
    refine le_antisymm
      (csSup_le ⟨_, ⟨fun _ ↦ 0, rfl⟩⟩ (by
        rintro _ ⟨ω, rfl⟩; exact Finset.sum_le_sum fun i _ ↦ le_csSup (hbdd_i i) ⟨ω i, rfl⟩)) ?_
    by_contra hlt; push Not at hlt
    set L := sSup (Set.range fun ω : p → ℝ ↦ ∑ i : p, F i (ω i))
    set S := ∑ i : p, sSup (Set.range (F i))
    have hcard : (0 : ℝ) < (Fintype.card p : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    set ε : ℝ := (S - L) / (Fintype.card p : ℝ)
    have hε : 0 < ε := div_pos (sub_pos.mpr hlt) hcard
    have hpick : ∀ i : p, ∃ Ω : ℝ, sSup (Set.range (F i)) - ε < F i Ω := fun i ↦ by
      obtain ⟨r, ⟨Ω, rfl⟩, hr⟩ :=
        exists_lt_of_lt_csSup ⟨F i 0, Set.mem_range_self 0⟩ (sub_lt_self _ hε)
      exact ⟨Ω, hr⟩
    choose ω hω using hpick
    have hsum_lt : S - (Fintype.card p : ℝ) * ε < ∑ i : p, F i (ω i) := by
      simpa [S, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ hω i)
    have hle_L : ∑ i : p, F i (ω i) ≤ L := le_csSup hbdd_all ⟨ω, rfl⟩
    have hSL : S - (Fintype.card p : ℝ) * ε = L := by
      simp only [ε]; field_simp [hcard.ne']; ring
    linarith

/-- **Remark 3 (`Hil26.tex:310-315`)**: expansion of the $\omega$-parametrized squared
anti-diagonal $L_F$ error norm. -/
theorem shiftedAntiDiagLFNormSq_sub_eq [Fintype m] [Fintype p]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    (hA₁ : A₁.IsHurwitzStable) (hA₂ : A₂.IsHurwitzStable)
    (B₁ : Matrix n₁ m ℝ) (Mvec₁ : Matrix p (n₁ × n₁) ℝ)
    (B₂ : Matrix n₂ m ℝ) (Mvec₂ : Matrix p (n₂ × n₂) ℝ) (ω : p → ℝ) :
    shiftedAntiDiagLFNormSq (fun s₁ s₂ ↦
        bivarTransferQuad A₁ B₁ Mvec₁ s₁ s₂ - bivarTransferQuad A₂ B₂ Mvec₂ s₁ s₂) ω =
      shiftedAntiDiagLFNormSq (bivarTransferQuad A₁ B₁ Mvec₁) ω +
        shiftedAntiDiagLFNormSq (bivarTransferQuad A₂ B₂ Mvec₂) ω -
        2 * (antiDiagInnerProd A₁ B₁ Mvec₁ A₂ B₂ Mvec₂ ω).re := by
  let G₁' (τ : ℝ) (i : p) :=
    bivarTransferQuad A₁ B₁ Mvec₁ (I * (τ : ℂ)) (I * (ω i : ℂ) - I * (τ : ℂ)) i
  let G₂' (τ : ℝ) (i : p) :=
    bivarTransferQuad A₂ B₂ Mvec₂ (I * (τ : ℂ)) (I * (ω i : ℂ) - I * (τ : ℂ)) i
  have hi1 : Integrable (fun τ : ℝ ↦ ∑ i : p, vecNormSq (G₁' τ i)) volume :=
    integrable_finsetSum .univ fun i _ ↦
      integrable_vecNormSq_bivarTransferQuad_shift hA₁ B₁ Mvec₁ (ω i) i
  have hi2 : Integrable (fun τ : ℝ ↦ ∑ i : p, vecNormSq (G₂' τ i)) volume :=
    integrable_finsetSum .univ fun i _ ↦
      integrable_vecNormSq_bivarTransferQuad_shift hA₂ B₂ Mvec₂ (ω i) i
  have hiC_c : Integrable (fun τ : ℝ ↦ ∑ i : p, ∑ jk : m × m,
      G₁' τ i jk * starRingEnd ℂ (G₂' τ i jk)) volume :=
    integrable_finsetSum .univ fun i _ ↦ integrable_finsetSum .univ fun jk _ ↦
      (integrable_conj_mul_of_memLp (memLp_bivarTransferQuad_shift_entry hA₂ B₂ Mvec₂ (ω i) i jk)
        (memLp_bivarTransferQuad_shift_entry hA₁ B₁ Mvec₁ (ω i) i jk)).congr
        (.of_forall fun τ ↦ by dsimp only; ring)
  have hre_ip : (antiDiagInnerProd A₁ B₁ Mvec₁ A₂ B₂ Mvec₂ ω).re =
      ∫ τ : ℝ, (∑ i : p, ∑ jk : m × m, G₁' τ i jk * starRingEnd ℂ (G₂' τ i jk)).re := by
    rw [antiDiagInnerProd_eq_integral_sum_bivarTransferQuad]
    exact (Complex.reCLM.integral_comp_comm hiC_c).symm
  rw [shiftedAntiDiagLFNormSq_def, shiftedAntiDiagLFNormSq_def, shiftedAntiDiagLFNormSq_def,
    hre_ip]
  have hpt : ∀ τ : ℝ, (∑ i : p, vecNormSq ((bivarTransferQuad A₁ B₁ Mvec₁ (I * (τ : ℂ))
        (I * (ω i : ℂ) - I * (τ : ℂ)) -
        bivarTransferQuad A₂ B₂ Mvec₂ (I * (τ : ℂ)) (I * (ω i : ℂ) - I * (τ : ℂ))) i)) =
      (∑ i : p, vecNormSq (G₁' τ i)) + (∑ i : p, vecNormSq (G₂' τ i)) -
        2 * (∑ i : p, ∑ jk : m × m, G₁' τ i jk * starRingEnd ℂ (G₂' τ i jk)).re := fun τ ↦ by
    simp only [vecNormSq_def, Matrix.sub_apply, Complex.re_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun jk _ ↦ by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hi12 : Integrable (fun τ : ℝ ↦
      (∑ i : p, vecNormSq (G₁' τ i)) + (∑ i : p, vecNormSq (G₂' τ i))) volume := hi1.add hi2
  have hi2C : Integrable (fun τ : ℝ ↦
      2 * (∑ i : p, ∑ jk : m × m, G₁' τ i jk * starRingEnd ℂ (G₂' τ i jk)).re) volume :=
    hiC_c.re.const_mul 2
  change (∫ τ : ℝ, ∑ i : p, vecNormSq ((bivarTransferQuad A₁ B₁ Mvec₁ (I * (τ : ℂ))
      (I * (ω i : ℂ) - I * (τ : ℂ)) -
      bivarTransferQuad A₂ B₂ Mvec₂ (I * (τ : ℂ)) (I * (ω i : ℂ) - I * (τ : ℂ))) i)) = _
  simp_rw [hpt]
  rw [integral_sub hi12 hi2C, integral_add hi1 hi2, integral_const_mul]

/-- Specialization of Remark 3 (`Hil26.tex:310-315`) at $\omega = 0$. -/
theorem antiDiagLFNormSq_sub_eq [Fintype m] [Fintype p]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    (hA₁ : A₁.IsHurwitzStable) (hA₂ : A₂.IsHurwitzStable)
    (B₁ : Matrix n₁ m ℝ) (Mvec₁ : Matrix p (n₁ × n₁) ℝ)
    (B₂ : Matrix n₂ m ℝ) (Mvec₂ : Matrix p (n₂ × n₂) ℝ) :
    antiDiagLFNormSq (fun s₁ s₂ ↦
        bivarTransferQuad A₁ B₁ Mvec₁ s₁ s₂ - bivarTransferQuad A₂ B₂ Mvec₂ s₁ s₂) =
      antiDiagLFNormSq (bivarTransferQuad A₁ B₁ Mvec₁) +
        antiDiagLFNormSq (bivarTransferQuad A₂ B₂ Mvec₂) -
        2 * (antiDiagInnerProd A₁ B₁ Mvec₁ A₂ B₂ Mvec₂ 0).re := by
  rw [← shiftedAntiDiagLFNormSq_zero, ← shiftedAntiDiagLFNormSq_zero,
    ← shiftedAntiDiagLFNormSq_zero]
  exact shiftedAntiDiagLFNormSq_sub_eq hA₁ hA₂ B₁ Mvec₁ B₂ Mvec₂ 0

private lemma trace_resBlockC_mul [Fintype m] {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    {s₁ s₂ : ℝ → ℂ} (h₁ : ∀ a c, MemLp (fun τ ↦ resolventMat A₁ (s₁ τ) a c) 2 volume)
    (h₂ : ∀ d b, MemLp (fun τ ↦ resolventMat A₂ (s₂ τ) d b) 2 volume)
    (L₁ : Matrix m n₁ ℂ) (R₁ : Matrix n₁ m ℂ) (L₂ : Matrix m n₂ ℂ) (R₂ : Matrix n₂ m ℂ) :
    Integrable (fun τ : ℝ ↦ (resBlockC A₁ L₁ R₁ (s₁ τ) * resBlockC A₂ L₂ R₂ (s₂ τ)).trace)
      volume ∧
    (∫ τ : ℝ, (resBlockC A₁ L₁ R₁ (s₁ τ) * resBlockC A₂ L₂ R₂ (s₂ τ)).trace) =
      ∑ b : n₂, ∑ a : n₁, (R₂ * L₁) b a * ∫ τ : ℝ,
        (resolventMat A₁ (s₁ τ) * (R₁ * L₂) * resolventMat A₂ (s₂ τ)) a b := by
  simp_rw [show ∀ τ, (resBlockC A₁ L₁ R₁ (s₁ τ) * resBlockC A₂ L₂ R₂ (s₂ τ)).trace =
      ∑ b : n₂, ∑ a : n₁, (R₂ * L₁) b a *
        (resolventMat A₁ (s₁ τ) * (R₁ * L₂) * resolventMat A₂ (s₂ τ)) a b from fun τ ↦ by
    rw [show (resBlockC A₁ L₁ R₁ (s₁ τ) * resBlockC A₂ L₂ R₂ (s₂ τ)).trace =
        ((R₂ * L₁) * (resolventMat A₁ (s₁ τ) * (R₁ * L₂) * resolventMat A₂ (s₂ τ))).trace by
      rw [show resBlockC A₁ L₁ R₁ (s₁ τ) * resBlockC A₂ L₂ R₂ (s₂ τ) = (L₁ *
          resolventMat A₁ (s₁ τ) * (R₁ * L₂) * resolventMat A₂ (s₂ τ)) * R₂ by
        simp only [resBlockC, Matrix.mul_assoc], Matrix.trace_mul_comm]
      congr 1; simp only [Matrix.mul_assoc], Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]]
  exact double_sum_const_mul (fun a b ↦ (R₂ * L₁) b a) fun a b ↦
    (mul_cmat_mul_int h₁ h₂ (R₁ * L₂) a b).1

private lemma integral_trace_resBlockC_pos_neg [Fintype m] {A₁ : Matrix n₁ n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} (hA₁ : A₁.IsHurwitzStable) (hA₂ : A₂.IsHurwitzStable)
    (L₁ : Matrix m n₁ ℂ) (R₁ : Matrix n₁ m ℂ) (L₂ : Matrix m n₂ ℂ) (R₂ : Matrix n₂ m ℂ)
    {C : Matrix n₁ n₂ ℝ} (hC : R₁ * L₂ = C.map ofReal) :
    (∫ τ : ℝ, (resBlockC A₁ L₁ R₁ (I * (τ : ℂ)) * resBlockC A₂ L₂ R₂ (-(I * (τ : ℂ)))).trace) =
      ((-2 * Real.pi : ℝ) : ℂ) * (L₁ * (sylvesterSol A₁ A₂ C).map ofReal * R₂).trace := by
  rw [(trace_resBlockC_mul (memLp_resolventMat_entry hA₁)
      (memLp_resolventMat_neg_entry hA₂) L₁ R₁ L₂ R₂).2,
    show (L₁ * (sylvesterSol A₁ A₂ C).map ofReal * R₂).trace =
      ∑ b : n₂, ∑ a : n₁, (R₂ * L₁) b a * (sylvesterSol A₁ A₂ C a b : ℂ) by
      rw [Matrix.trace_mul_cycle, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply], Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hab := congr_fun (congr_fun (integral_resolventMat_mul_mul_resolventMat_neg hA₁ hA₂ C) a) b
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hab
  rw [hC, hab]; ring

private lemma integral_trace_resBlockC_pos_pos_shift [Fintype m] {A₁ : Matrix n₁ n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} (hA₁ : A₁.IsHurwitzStable) (hA₂ : A₂.IsHurwitzStable)
    (Ω₁ Ω₂ : ℝ) (L₁ : Matrix m n₁ ℂ) (R₁ : Matrix n₁ m ℂ) (L₂ : Matrix m n₂ ℂ) (R₂ : Matrix n₂ m ℂ)
      :
    (∫ τ : ℝ, (resBlockC A₁ L₁ R₁ (I * ((τ - Ω₁ : ℝ) : ℂ)) *
      resBlockC A₂ L₂ R₂ (I * ((τ - Ω₂ : ℝ) : ℂ))).trace) = 0 := by
  rw [(trace_resBlockC_mul (memLp_resolventMat_shift_entry hA₁ Ω₁)
    (memLp_resolventMat_shift_entry hA₂ Ω₂) L₁ R₁ L₂ R₂).2]
  exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a _ ↦ by
    rw [integral_resolventMat_shift_mul_resolventMat_eq_zero hA₁ hA₂ Ω₁ Ω₂ (R₁ * L₂) a b, mul_zero]

private lemma integral_trace_resBlockC_neg_neg_shift [Fintype m] {A₁ : Matrix n₁ n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} (hA₁ : A₁.IsHurwitzStable) (hA₂ : A₂.IsHurwitzStable)
    (Ω₁ Ω₂ : ℝ) (L₁ : Matrix m n₁ ℂ) (R₁ : Matrix n₁ m ℂ) (L₂ : Matrix m n₂ ℂ) (R₂ : Matrix n₂ m ℂ)
      :
    (∫ τ : ℝ, (resBlockC A₁ L₁ R₁ (-(I * ((τ - Ω₁ : ℝ) : ℂ))) *
      resBlockC A₂ L₂ R₂ (-(I * ((τ - Ω₂ : ℝ) : ℂ)))).trace) = 0 := by
  rw [(trace_resBlockC_mul (memLp_resolventMat_neg_shift_entry hA₁ Ω₁)
    (memLp_resolventMat_neg_shift_entry hA₂ Ω₂) L₁ R₁ L₂ R₂).2]
  exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a _ ↦ by
    rw [integral_resolventMat_neg_shift_mul_resolventMat_neg_eq_zero hA₁ hA₂ Ω₁ Ω₂ (R₁ * L₂) a b,
      mul_zero]

private lemma resolventMat_conjTranspose_imag_shift {A : Matrix n n ℝ} (Ω τ : ℝ) :
    (resolventMat A (-(I * ((τ - Ω : ℝ) : ℂ))))ᴴ = resolventMat Aᵀ (I * ((τ - Ω : ℝ) : ℂ)) := by
  rw [Matrix.conjTranspose, Matrix.transpose_map]
  change ((resolventMat A (-(I * ((τ - Ω : ℝ) : ℂ)))).map (starRingEnd ℂ))ᵀ = _
  rw [resolventMat_map_conj, resolventMat_transpose]; congr 1; simp

/-- **Theorem 2 (`thm:lyap_formulation`, `\eqref{eq:lyapM}`, `\eqref{eq:lyapBBAux}`,
`Hil26.tex:241-256`)**: evaluation of the $\omega$-parametrized semi-inner product via shifted
complex Sylvester equations for $\lyapM_{k,i,\omega}$ and the real cross-Sylvester equation for
$\widehat{Q}$:
$$\langle \widetilde{G}_1, \widetilde{G}_2 \rangle_\omega =
  -4\pi \sum_{i=1}^p \mathrm{tr}\!\left(B_1^T Y_{1,i,\omega} \widehat{Q}
    Y_{2,i,\omega}^H B_2\right).$$ -/
theorem antiDiagInnerProd_eq_sylvester_trace [Fintype m] [Fintype p]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    (hA₁ : A₁.IsHurwitzStable) (hA₂ : A₂.IsHurwitzStable)
    (B₁ : Matrix n₁ m ℝ) (Mvec₁ : Matrix p (n₁ × n₁) ℝ)
    (B₂ : Matrix n₂ m ℝ) (Mvec₂ : Matrix p (n₂ × n₂) ℝ) (ω : p → ℝ)
    (hM₁ : ∀ i : p, (vtf (Mvec₁ i)).IsSymm) (hM₂ : ∀ i : p, (vtf (Mvec₂ i)).IsSymm)
    {Y₁ : p → Matrix n₁ n₁ ℂ} {Y₂ : p → Matrix n₂ n₂ ℂ} {Qhat : Matrix n₁ n₂ ℝ}
    (hY₁ : ∀ i : p, ((A₁.map ofReal)ᵀ - (I * (ω i : ℂ)) • 1) * Y₁ i + Y₁ i * A₁.map ofReal =
      (vtf (Mvec₁ i)).map ofReal)
    (hY₂ : ∀ i : p, ((A₂.map ofReal)ᵀ - (I * (ω i : ℂ)) • 1) * Y₂ i + Y₂ i * A₂.map ofReal =
      (vtf (Mvec₂ i)).map ofReal)
    (hQhat : A₁ * Qhat + Qhat * A₂ᵀ = B₁ * B₂ᵀ) :
    antiDiagInnerProd A₁ B₁ Mvec₁ A₂ B₂ Mvec₂ ω =
      ((-4 * Real.pi : ℝ) : ℂ) * ∑ i : p,
        ((B₁.map ofReal)ᵀ * Y₁ i * Qhat.map ofReal * (Y₂ i)ᴴ * B₂.map ofReal).trace := by
  have hY₁s i := isSymm_transpose_of_shiftSylvester hA₁ (ω i)
    (by rw [← Matrix.transpose_map, (hM₁ i).eq]) (hY₁ i)
  have hY₂s i := isSymm_transpose_of_shiftSylvester hA₂ (ω i)
    (by rw [← Matrix.transpose_map, (hM₂ i).eq]) (hY₂ i)
  have hQhat_sol : Qhat = sylvesterSol A₁ A₂ᵀ (B₁ * B₂ᵀ) :=
    eq_sylvesterSol_of_sylvester hA₁ (isHurwitzStable_transpose hA₂) hQhat
  have hQhatT_sol : Qhatᵀ = sylvesterSol A₂ A₁ᵀ (B₂ * B₁ᵀ) :=
    eq_sylvesterSol_of_sylvester hA₂ (isHurwitzStable_transpose hA₁) (by
      simpa [Matrix.transpose_add, Matrix.transpose_mul, add_comm] using congr_arg transpose hQhat)
  have hint_i (i : p) : Integrable (fun τ : ℝ ↦ ∑ jk : m × m,
      bivarTransferQuad A₁ B₁ Mvec₁ (I * (τ : ℂ)) (I * (ω i : ℂ) - I * (τ : ℂ)) i jk *
        starRingEnd ℂ (bivarTransferQuad A₂ B₂ Mvec₂ (I * (τ : ℂ))
          (I * (ω i : ℂ) - I * (τ : ℂ)) i jk)) volume :=
    integrable_finsetSum .univ fun jk _ ↦ (integrable_conj_mul_of_memLp
      (memLp_bivarTransferQuad_shift_entry hA₂ B₂ Mvec₂ (ω i) i jk)
      (memLp_bivarTransferQuad_shift_entry hA₁ B₁ Mvec₁ (ω i) i jk)).congr
      (.of_forall fun τ ↦ by dsimp only; ring)
  rw [antiDiagInnerProd_eq_integral_sum_bivarTransferQuad,
    integral_finsetSum .univ fun i _ ↦ hint_i i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set B₁c := B₁.map ofReal; set B₂c := B₂.map ofReal
  let T₁ (τ : ℝ) := resBlockC A₁ (B₁cᵀ * Y₁ i) B₁c (I * (τ : ℂ))
  let T₂ (τ : ℝ) := resBlockC A₁ᵀ B₁cᵀ (Y₁ i * B₁c) (-(I * ((τ - ω i : ℝ) : ℂ)))
  let T₃ (τ : ℝ) := resBlockC A₂ (B₂cᵀ * Y₂ i) B₂c (I * (τ : ℂ))
  let T₄ (τ : ℝ) := resBlockC A₂ᵀ B₂cᵀ (Y₂ i * B₂c) (-(I * ((τ - ω i : ℝ) : ℂ)))
  have hB₂H : B₂cᴴ = B₂cᵀ := by ext r c; simp [B₂c, Matrix.conjTranspose_apply]
  have hB₂TH : (B₂cᵀ)ᴴ = B₂c := by ext r c; simp [B₂c, Matrix.conjTranspose_apply]
  have hT₃H τ : (T₃ τ)ᴴ = resBlockC A₂ᵀ B₂cᵀ ((Y₂ i)ᴴ * B₂c) (-(I * (τ : ℂ))) := by
    simp only [T₃, resBlockC, Matrix.conjTranspose_mul, resolventMat_conjTranspose_imag, hB₂H,
      hB₂TH, Matrix.mul_assoc]
  have hT₄H τ : (T₄ τ)ᴴ = resBlockC A₂ (B₂cᵀ * (Y₂ i)ᴴ) B₂c (I * ((τ - ω i : ℝ) : ℂ)) := by
    simp only [T₄, resBlockC, Matrix.conjTranspose_mul, resolventMat_conjTranspose_imag_shift,
      hB₂H, hB₂TH, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hpt : ∀ τ : ℝ, (∑ jk : m × m, bivarTransferQuad A₁ B₁ Mvec₁ (I * (τ : ℂ))
        (I * (ω i : ℂ) - I * (τ : ℂ)) i jk *
        starRingEnd ℂ (bivarTransferQuad A₂ B₂ Mvec₂ (I * (τ : ℂ))
          (I * (ω i : ℂ) - I * (τ : ℂ)) i jk)) =
      ((T₁ τ * (T₃ τ)ᴴ).trace + (T₁ τ * (T₄ τ)ᴴ).trace) +
        ((T₂ τ * (T₃ τ)ᴴ).trace + ((T₄ τ)ᴴ * T₂ τ).trace) := fun τ ↦ by
    have hUV (U V : Matrix m m ℂ) :
        (∑ jk : m × m, (-U).vec jk * starRingEnd ℂ ((-V).vec jk)) = (U * Vᴴ).trace := by
      simp only [Matrix.vec, Matrix.neg_apply, map_neg, neg_mul_neg, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [bivarTransferQuad_row_eq_neg_add_vec_shift hA₁ B₁ Mvec₁ (Y₁ i) (ω i) i (hY₁ i) τ,
      bivarTransferQuad_row_eq_neg_add_vec_shift hA₂ B₂ Mvec₂ (Y₂ i) (ω i) i (hY₂ i) τ, hUV]
    change ((T₁ τ + T₂ τ) * (T₃ τ + T₄ τ)ᴴ).trace = _
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm (T₂ τ) (T₄ τ)ᴴ]
  have hi13' : Integrable (fun τ ↦ (T₁ τ * (T₃ τ)ᴴ).trace) volume :=
    ((trace_resBlockC_mul (memLp_resolventMat_entry hA₁)
      (memLp_resolventMat_neg_entry (isHurwitzStable_transpose hA₂))
      (B₁cᵀ * Y₁ i) B₁c B₂cᵀ ((Y₂ i)ᴴ * B₂c)).1).congr (.of_forall fun τ ↦ by dsimp; rw [hT₃H τ])
  have hi14' : Integrable (fun τ ↦ (T₁ τ * (T₄ τ)ᴴ).trace) volume :=
    ((trace_resBlockC_mul (memLp_resolventMat_shift_entry hA₁ 0)
      (memLp_resolventMat_shift_entry hA₂ (ω i))
      (B₁cᵀ * Y₁ i) B₁c (B₂cᵀ * (Y₂ i)ᴴ) B₂c).1).congr (.of_forall fun τ ↦ by
        dsimp; rw [hT₄H τ]; simp [T₁])
  have hi23' : Integrable (fun τ ↦ (T₂ τ * (T₃ τ)ᴴ).trace) volume :=
    ((trace_resBlockC_mul (memLp_resolventMat_neg_shift_entry (isHurwitzStable_transpose hA₁) (ω i))
      (memLp_resolventMat_neg_shift_entry (isHurwitzStable_transpose hA₂) 0)
      B₁cᵀ (Y₁ i * B₁c) B₂cᵀ ((Y₂ i)ᴴ * B₂c)).1).congr (.of_forall fun τ ↦ by
        dsimp; rw [hT₃H τ]; simp [T₂])
  have hi42' : Integrable (fun τ ↦ ((T₄ τ)ᴴ * T₂ τ).trace) volume :=
    ((trace_resBlockC_mul (memLp_resolventMat_shift_entry hA₂ (ω i))
      (memLp_resolventMat_neg_shift_entry (isHurwitzStable_transpose hA₁) (ω i))
      (B₂cᵀ * (Y₂ i)ᴴ) B₂c B₁cᵀ (Y₁ i * B₁c)).1).congr (.of_forall fun τ ↦ by dsimp; rw [hT₄H τ])
  have hi12 : Integrable (fun τ ↦ (T₁ τ * (T₃ τ)ᴴ).trace + (T₁ τ * (T₄ τ)ᴴ).trace) volume :=
    hi13'.add hi14'
  have hi34 : Integrable (fun τ ↦ (T₂ τ * (T₃ τ)ᴴ).trace + ((T₄ τ)ᴴ * T₂ τ).trace) volume :=
    hi23'.add hi42'
  simp_rw [hpt]
  rw [integral_add hi12 hi34, integral_add hi13' hi14', integral_add hi23' hi42']
  have hI13 : (∫ τ : ℝ, (T₁ τ * (T₃ τ)ᴴ).trace) = ((-2 * Real.pi : ℝ) : ℂ) *
      (B₁cᵀ * Y₁ i * Qhat.map ofReal * (Y₂ i)ᴴ * B₂c).trace := by
    simp_rw [hT₃H]; rw [integral_trace_resBlockC_pos_neg hA₁ (isHurwitzStable_transpose hA₂)
      (B₁cᵀ * Y₁ i) B₁c B₂cᵀ ((Y₂ i)ᴴ * B₂c) (C := B₁ * B₂ᵀ)
      (by simp [B₁c, B₂c, map_ofReal_mul, Matrix.transpose_map]), ← hQhat_sol]
    simp only [Matrix.mul_assoc]
  have hI14 : (∫ τ : ℝ, (T₁ τ * (T₄ τ)ᴴ).trace) = 0 := by
    simp_rw [hT₄H]; simpa [T₁] using integral_trace_resBlockC_pos_pos_shift hA₁ hA₂ 0 (ω i)
      (B₁cᵀ * Y₁ i) B₁c (B₂cᵀ * (Y₂ i)ᴴ) B₂c
  have hI23 : (∫ τ : ℝ, (T₂ τ * (T₃ τ)ᴴ).trace) = 0 := by
    simp_rw [hT₃H]; simpa [T₂] using integral_trace_resBlockC_neg_neg_shift
      (isHurwitzStable_transpose hA₁) (isHurwitzStable_transpose hA₂) (ω i) 0
      B₁cᵀ (Y₁ i * B₁c) B₂cᵀ ((Y₂ i)ᴴ * B₂c)
  have hI42 : (∫ τ : ℝ, ((T₄ τ)ᴴ * T₂ τ).trace) = ((-2 * Real.pi : ℝ) : ℂ) *
      (B₁cᵀ * Y₁ i * Qhat.map ofReal * (Y₂ i)ᴴ * B₂c).trace := by
    simp_rw [hT₄H]
    have h42_eq : (∫ τ : ℝ, (resBlockC A₂ (B₂cᵀ * (Y₂ i)ᴴ) B₂c (I * ((τ - ω i : ℝ) : ℂ)) *
        T₂ τ).trace) =
        ∫ σ : ℝ, (resBlockC A₂ (B₂cᵀ * (Y₂ i)ᴴ) B₂c (I * (σ : ℂ)) *
          resBlockC A₁ᵀ B₁cᵀ (Y₁ i * B₁c) (-(I * (σ : ℂ)))).trace := by
      rw [← integral_add_right_eq_self (fun σ : ℝ ↦
        (resBlockC A₂ (B₂cᵀ * (Y₂ i)ᴴ) B₂c (I * (σ : ℂ)) *
          resBlockC A₁ᵀ B₁cᵀ (Y₁ i * B₁c) (-(I * (σ : ℂ)))).trace) (-ω i)]
      refine integral_congr_ae (.of_forall fun τ ↦ ?_); simp [T₂, sub_eq_add_neg]
    rw [h42_eq, integral_trace_resBlockC_pos_neg hA₂ (isHurwitzStable_transpose hA₁)
        (B₂cᵀ * (Y₂ i)ᴴ) B₂c B₁cᵀ (Y₁ i * B₁c) (C := B₂ * B₁ᵀ)
        (by simp [B₁c, B₂c, map_ofReal_mul, Matrix.transpose_map]), ← hQhatT_sol]
    congr 1; rw [← Matrix.trace_transpose]; congr 1
    have hY₂HT : ((Y₂ i)ᴴ)ᵀ = (Y₂ i)ᴴ := by
      ext r c; simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply]
      exact congr_arg star (congr_fun (congr_fun (hY₂s i) c) r)
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_map, hY₁s i,
      hY₂HT, Matrix.mul_assoc]
  rw [hI13, hI14, hI23, hI42]; push_cast; ring

/-- Real $\omega = 0$ specialization of Theorem 2 (`thm:lyap_formulation`, `Hil26.tex:241-256`). -/
theorem antiDiagInnerProd_zero_eq_sylvester_trace [Fintype m] [Fintype p]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    (hA₁ : A₁.IsHurwitzStable) (hA₂ : A₂.IsHurwitzStable)
    (B₁ : Matrix n₁ m ℝ) (Mvec₁ : Matrix p (n₁ × n₁) ℝ)
    (B₂ : Matrix n₂ m ℝ) (Mvec₂ : Matrix p (n₂ × n₂) ℝ)
    (hM₁ : ∀ i : p, (vtf (Mvec₁ i)).IsSymm) (hM₂ : ∀ i : p, (vtf (Mvec₂ i)).IsSymm)
    {Y₁ : p → Matrix n₁ n₁ ℝ} {Y₂ : p → Matrix n₂ n₂ ℝ} {Qhat : Matrix n₁ n₂ ℝ}
    (hY₁ : ∀ i : p, A₁ᵀ * Y₁ i + Y₁ i * A₁ = vtf (Mvec₁ i))
    (hY₂ : ∀ i : p, A₂ᵀ * Y₂ i + Y₂ i * A₂ = vtf (Mvec₂ i))
    (hQhat : A₁ * Qhat + Qhat * A₂ᵀ = B₁ * B₂ᵀ) :
    antiDiagInnerProd A₁ B₁ Mvec₁ A₂ B₂ Mvec₂ 0 =
      ((-4 * Real.pi * ∑ i : p, (B₁ᵀ * Y₁ i * Qhat * Y₂ i * B₂).trace : ℝ) : ℂ) := by
  have hY₁c : ∀ i : p, ((A₁.map ofReal)ᵀ - (I * ((0 : p → ℝ) i : ℂ)) • 1) *
      (Y₁ i).map ofReal + (Y₁ i).map ofReal * A₁.map ofReal = (vtf (Mvec₁ i)).map ofReal :=
    fun i ↦ by
      simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero,
        ← Matrix.transpose_map, ← map_ofReal_mul, ← map_ofReal_add, hY₁ i]
  have hY₂c : ∀ i : p, ((A₂.map ofReal)ᵀ - (I * ((0 : p → ℝ) i : ℂ)) • 1) *
      (Y₂ i).map ofReal + (Y₂ i).map ofReal * A₂.map ofReal = (vtf (Mvec₂ i)).map ofReal :=
    fun i ↦ by
      simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero,
        ← Matrix.transpose_map, ← map_ofReal_mul, ← map_ofReal_add, hY₂ i]
  have hY₂H : ∀ i : p, ((Y₂ i).map ofReal)ᴴ = (Y₂ i).map ofReal := fun i ↦ by
    have hsymm := isSymm_of_lyap hA₂ (hM₂ i) (hY₂ i)
    ext r c; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal, hsymm.apply]
  rw [antiDiagInnerProd_eq_sylvester_trace hA₁ hA₂ B₁ Mvec₁ B₂ Mvec₂ 0 hM₁ hM₂ hY₁c hY₂c hQhat]
  simp only [hY₂H, ← Matrix.transpose_map, ← map_ofReal_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.map_apply, Complex.ofReal_mul, Complex.ofReal_sum]

end TheoremTwoAndRemarks

end Papers.arxiv_2607_00552
