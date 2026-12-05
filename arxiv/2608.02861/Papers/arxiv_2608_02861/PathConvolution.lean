module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Thomas Cass, Samuel Crew,
   "Topological Recursion and Quantum Path Signatures", arXiv:2608.02861 (v1),
   https://arxiv.org/abs/2608.02861. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2608_02861.NCLaplaceTransform
public import Papers.arxiv_2608_02861.NCSeries
public import Papers.arxiv_2608_02861.PathSignature

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Path Convolution, Product--Convolution Theorem, and Classical Laplace Reduction

This module formalizes Definition `def:path-conv`, Theorem `prop:ev-props`, and Examples
`ex:classical` and `ex:classical-reduction` from Section 3 (`\label{sec:nc-laplace}`) of
Aniceto, Cass, and Crew, "Topological Recursion and Quantum Path Signatures"
(`arXiv:2608.02861v1`):

- Path convolution `pathConv` ($(f \star_\gamma g)(s,t)$) and doubly-marked signature identity
  `pathSig_marked_word` ($S^{K\mu L\mu}_{s,t}(\gamma)$).
- Integration property (`ev_dirLaplace`), product--convolution property (`ev_sum_dirLaplace_mul`),
  and shuffle--product property (`ev_ncShuffle`) of the non-commutative Laplace transform.
- Reduction on the $d = 1$ straight-line path `unitLinePath`: signature components
  (`pathSig_unitLinePath`), improper Laplace transform
  (`integral_Ioi_exp_neg_mul_pow_div_factorial`), directional shift
  (`dirLaplace_unitLinePath_basis`), classical convolution reduction
  (`pathConv_unitLinePath_sigFunctional`), and beta-integral identity
  (`pathConv_unitLinePath_monomial`).

## Main declarations

- `Papers.«arxiv-2608.02861».pathConv`, `Papers.«arxiv-2608.02861».pathSig_marked_word`
- `Papers.«arxiv-2608.02861».ev_dirLaplace`, `Papers.«arxiv-2608.02861».ev_sum_dirLaplace_mul`,
  `Papers.«arxiv-2608.02861».evSeries_sum_mul_ncVar_mul`, `Papers.«arxiv-2608.02861».ev_ncShuffle`
- `Papers.«arxiv-2608.02861».unitLinePath`, `Papers.«arxiv-2608.02861».pathSig_unitLinePath`,
  `Papers.«arxiv-2608.02861».integral_Ioi_exp_neg_mul_pow_div_factorial`,
  `Papers.«arxiv-2608.02861».pathConv_unitLinePath`,
  `Papers.«arxiv-2608.02861».pathConv_unitLinePath_monomial`
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped BigOperators ContDiff NNReal Topology

namespace Papers.arxiv_2608_02861

section PathConvolutionProperties

variable {d : ℕ}

/-- Path convolution $(f \star_\gamma g)(s, t) = \int_s^t \int_s^r f(\gamma; s, u)\,
g(\gamma; u, r)\,\langle \dot{\gamma}(u), \dot{\gamma}(r) \rangle\,\mathrm{d}u\,\mathrm{d}r$. -/
noncomputable def pathConv (f g : SmoothPath d → ℝ → ℝ → ℂ) (γ : SmoothPath d)
    (s t : ℝ) : ℂ :=
  ∫ r in s..t, ∫ u in s..r,
    f γ s u * g γ u r * ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ)

/-- Unfolded iterated-integral formula for `pathConv`. -/
theorem pathConv_def (f g : SmoothPath d → ℝ → ℝ → ℂ) (γ : SmoothPath d) (s t : ℝ) :
    pathConv f g γ s t = ∫ r in s..t, ∫ u in s..r,
      f γ s u * g γ u r * ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ) := rfl

private lemma const_mul_ofReal_intervalIntegral (c : ℂ) (g : ℝ → ℝ) (hg : Continuous g)
    (a b : ℝ) : c * (∫ x in a..b, g x : ℝ) = ∫ x in a..b, c * (g x : ℂ) := by
  rw [← Complex.ofRealCLM_apply,
    ← Complex.ofRealCLM.intervalIntegral_comp_comm (hg.intervalIntegrable a b),
    ← intervalIntegral.integral_const_mul]
  rfl

private lemma tsum_intervalIntegral_eq_of_bound {ι : Type*} [Countable ι]
    (F : ι → ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) (M : ι → ℝ)
    (hcont : ∀ i, Continuous (F i))
    (hbound : ∀ i, ∀ x ∈ Set.Icc a b, ‖F i x‖ ≤ M i) (hM : Summable M)
    (hsum : ∀ x ∈ Set.Icc a b, Summable (fun i ↦ F i x)) :
    (∑' i : ι, ∫ x in a..b, F i x) = ∫ x in a..b, ∑' i : ι, F i x :=
  (intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ ↦ M i)
    (fun i ↦ (hcont i).aestronglyMeasurable)
    (fun i ↦ ae_of_all _ fun x hx ↦ by
      rw [Set.uIoc_of_le hab] at hx; exact hbound i x ⟨hx.1.le, hx.2⟩)
    (ae_of_all _ fun _ _ ↦ hM) intervalIntegrable_const
    (ae_of_all _ fun x hx ↦ by
      rw [Set.uIoc_of_le hab] at hx; exact (hsum x ⟨hx.1.le, hx.2⟩).hasSum)).tsum_eq

private lemma summable_mul_of_summable_norm {α β : Type*} {f : α → ℂ} {g : β → ℂ}
    (hf : Summable (fun x ↦ ‖f x‖)) (hg : Summable (fun y ↦ ‖g y‖)) :
    Summable (fun p : α × β ↦ f p.1 * g p.2) :=
  Summable.of_norm_bounded (hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
    fun _ ↦ (norm_mul _ _).le

private lemma intervalIntegrable_finset_sum {ι E : Type*} [NormedAddCommGroup E]
    {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma pow_add_div_factorial_le (V : ℝ) (hV : 0 ≤ V) (m n : ℕ) :
    V ^ (m + n) / ((m + n).factorial : ℝ) ≤
      (V ^ m / (m.factorial : ℝ)) * (V ^ n / (n.factorial : ℝ)) := by
  have hch : m.factorial * n.factorial ≤ (m + n).factorial := by
    have hpos : 0 < (m + n).choose m := Nat.choose_pos (Nat.le_add_right m n)
    have heq : m.factorial * n.factorial * (m + n).choose m = (m + n).factorial := by
      rw [Nat.choose_symm_add, ← Nat.add_choose_mul_factorial_mul_factorial m n]; ring
    nlinarith
  rw [pow_add, div_mul_div_comm]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hch)

/-- Joint continuity of `(s, t) ↦ pathSig γ s t w` for a $C^1$ path `γ`. -/
lemma continuous_uncurry_pathSig {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ContDiff ℝ 1 γ) (w : List (Fin d)) :
    Continuous (fun p : ℝ × ℝ ↦ pathSig γ p.1 p.2 w) := by
  induction w using List.reverseRecOn with
  | nil => simpa using continuous_const
  | append_singleton w μ ih =>
    have hfn : (fun p : ℝ × ℝ ↦ pathSig γ p.1 p.2 (w ++ [μ])) =
        fun p : ℝ × ℝ ↦ (∫ x in 0..p.2, pathSig γ p.1 x w * deriv γ x μ) -
          (∫ x in 0..p.1, pathSig γ p.1 x w * deriv γ x μ) := by
      ext ⟨u, v⟩; rw [pathSig_append_singleton]
      have hc := (continuous_pathSig hγ u w).mul (continuous_coord_deriv hγ μ)
      exact (intervalIntegral.integral_interval_sub_left
        (hc.intervalIntegrable 0 v) (hc.intervalIntegrable 0 u)).symm
    rw [hfn]
    have hint_cont : Continuous (Function.uncurry
        fun (p : ℝ × ℝ) (x : ℝ) ↦ pathSig γ p.1 x w * deriv γ x μ) :=
      (ih.comp (continuous_fst.fst.prodMk continuous_snd)).mul
        ((continuous_coord_deriv hγ μ).comp continuous_snd)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      hint_cont continuous_snd).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        hint_cont continuous_fst)

private lemma pathSig_marked_prefix {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    (K L : List (Fin d)) (μ : Fin d) :
    ∀ {s r : ℝ}, s ≤ r →
      pathSig γ s r (K ++ [μ] ++ L) =
        ∫ u in s..r, pathSig γ s u K * deriv γ u μ * pathSig γ u r L := by
  induction L using List.reverseRecOn with
  | nil => intro s r _; simp [pathSig_append_singleton]
  | append_singleton L ν ih =>
    intro s r hsr
    rw [← List.append_assoc, pathSig_append_singleton]
    have hinner : ∀ v ∈ Set.uIcc s r,
        pathSig γ s v (K ++ [μ] ++ L) * deriv γ v ν =
          ∫ u in s..v, pathSig γ s u K * deriv γ u μ * pathSig γ u v L * deriv γ v ν := by
      intro v hv; rw [Set.uIcc_of_le hsr] at hv
      rw [ih hv.1, intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_congr hinner]
    have hcont : Continuous (Function.uncurry
        fun u v : ℝ ↦ pathSig γ s u K * deriv γ u μ * pathSig γ u v L * deriv γ v ν) :=
      ((((continuous_pathSig hγ s K).comp continuous_fst).mul
        ((continuous_coord_deriv hγ μ).comp continuous_fst)).mul
        (continuous_uncurry_pathSig hγ L)).mul
        ((continuous_coord_deriv hγ ν).comp continuous_snd)
    rw [integral_simplexTwo_eq_intervalIntegral hcont hsr]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hassoc : (fun v ↦ pathSig γ s u K * deriv γ u μ * pathSig γ u v L * deriv γ v ν) =
        fun v ↦ (pathSig γ s u K * deriv γ u μ) * (pathSig γ u v L * deriv γ v ν) :=
      funext fun v ↦ by ring
    rw [hassoc, intervalIntegral.integral_const_mul, pathSig_append_singleton]

/-- Word identity for doubly marked words:
$S^{K\mu L\mu}_{s,t}(\gamma) = \int_s^t \int_s^r S^K_{s,u}(\gamma) S^L_{u,r}(\gamma)
\dot{\gamma}^\mu(u)\dot{\gamma}^\mu(r)\,\mathrm{d}u\,\mathrm{d}r$. -/
theorem pathSig_marked_word {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    {s t : ℝ} (hst : s ≤ t) (K L : List (Fin d)) (μ : Fin d) :
    pathSig γ s t (K ++ [μ] ++ L ++ [μ]) =
      ∫ r in s..t, ∫ u in s..r,
        pathSig γ s u K * pathSig γ u r L * (deriv γ u μ * deriv γ r μ) := by
  rw [pathSig_append_singleton]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [Set.uIcc_of_le hst] at hr
  rw [pathSig_marked_prefix hγ K L μ hr.1, ← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_congr fun u _ ↦ by ring

private lemma evSeries_mul_ncVar (Ω : NCSeries d) (μ : Fin d)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    evSeries (Ω * ncVar μ) γ s t =
      ∑' K : List (Fin d), wordCoeff Ω K * (pathSig γ s t (K ++ [μ]) : ℂ) := by
  rw [evSeries_def]
  refine (Function.Injective.tsum_eq (g := fun K : List (Fin d) ↦ K ++ [μ])
    (fun K₁ K₂ h ↦ List.append_cancel_right h) ?_).symm.trans
    (tsum_congr fun K ↦ by rw [mul_ncVar_append_coeff])
  intro w hw
  obtain ⟨K, rfl⟩ := eq_append_of_mul_ncVar_ne_zero (left_ne_zero_of_mul hw)
  exact ⟨K, rfl⟩

/-- Uniform coordinatewise bound on the derivative of a smooth path on `[s, t]`. -/
lemma path_deriv_bound (γ : SmoothPath d) (s t : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Set.Icc s t, ∀ μ : Fin d, |deriv γ.1 u μ| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (γ.contDiff_one.continuous_deriv le_rfl).continuousOn
  exact ⟨max B 0, le_max_right _ _, fun u hu μ ↦
    (PiLp.norm_apply_le (deriv γ.1 u) μ).trans ((hB u hu).trans (le_max_left _ _))⟩

/-- Monotonicity of `oneVar` under subinterval inclusion `[u, v] ⊆ [a, b]`. -/
lemma oneVar_sub_le {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    {a b u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    oneVar γ u v ≤ oneVar γ a b := by
  have h1 := oneVar_add hγ hau huv; have h2 := oneVar_add hγ (hau.trans huv) hvb
  linarith [oneVar_nonneg hγ hau, oneVar_nonneg hγ hvb]

/-- Factorial bound on `pathSig` over a subinterval `[a, b] ⊆ [s, t]` in terms of
`oneVar γ s t`. -/
lemma abs_pathSig_le_sub {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    {s a b t : ℝ} (hsa : s ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (w : List (Fin d)) :
    |pathSig γ a b w| ≤ (oneVar γ s t) ^ w.length / (w.length.factorial : ℝ) :=
  (abs_pathSig_le_factorial hγ hab w).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (oneVar_nonneg hγ hab) (oneVar_sub_le hγ hsa hab hbt) _)
    (Nat.cast_nonneg _))

/-- Integration property of the directional non-commutative Laplace transform:
$\mathrm{ev}_\gamma(\mathcal{L}_\mu(f))_{s,t} = \int_s^t f(\gamma; s, u)\,
\dot{\gamma}^\mu(u)\,\mathrm{d}u$. -/
theorem ev_dirLaplace (μ : Fin d) (f : SigFunctional d) (γ : SmoothPath d)
    {s t : ℝ} (hst : s ≤ t) :
    evSeries (dirLaplace μ f).1 γ.1 s t =
      ∫ u in s..t, f γ s u * (deriv γ.1 u μ : ℂ) := by
  let Ω := (bareLaplace f).1; have hΩ : HasExpGrowth Ω := (bareLaplace f).2
  change evSeries (Ω * ncVar μ) γ.1 s t = ∫ u in s..t, f γ s u * (deriv γ.1 u μ : ℂ)
  rw [evSeries_mul_ncVar Ω μ γ.1 s t]
  have hint_word : ∀ K : List (Fin d), wordCoeff Ω K * (pathSig γ.1 s t (K ++ [μ]) : ℂ) =
      ∫ u in s..t, wordCoeff Ω K * (pathSig γ.1 s u K : ℂ) * (deriv γ.1 u μ : ℂ) := fun K ↦ by
    rw [pathSig_append_singleton, const_mul_ofReal_intervalIntegral (wordCoeff Ω K)
      (fun u ↦ pathSig γ.1 s u K * deriv γ.1 u μ)
      ((continuous_pathSig γ.contDiff_one s K).mul (continuous_coord_deriv γ.contDiff_one μ))]
    exact intervalIntegral.integral_congr fun u _ ↦ by push_cast; ring
  simp_rw [hint_word]
  rcases hΩ with ⟨C, hC, r, hr, hb⟩
  obtain ⟨B, hB, hderiv_le⟩ := path_deriv_bound γ s t
  let V := oneVar γ.1 s t; have hV : 0 ≤ V := oneVar_nonneg γ.contDiff_one hst
  let bound : List (Fin d) → ℝ :=
    fun K ↦ (C * B) * ((r * V) ^ K.length / (K.length.factorial : ℝ))
  have hswap := tsum_intervalIntegral_eq_of_bound
    (fun K u ↦ wordCoeff Ω K * (pathSig γ.1 s u K : ℂ) * (deriv γ.1 u μ : ℂ)) hst bound
    (fun K ↦ (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_pathSig γ.contDiff_one s K))).mul
      (Complex.continuous_ofReal.comp (continuous_coord_deriv γ.contDiff_one μ)))
    (fun K u hu ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have := hb K; have := abs_pathSig_le_sub γ.contDiff_one le_rfl hu.1 hu.2 K
      have := hderiv_le u hu μ
      calc ‖wordCoeff Ω K‖ * |pathSig γ.1 s u K| * |deriv γ.1 u μ|
          ≤ (C * r ^ K.length) * (V ^ K.length / (K.length.factorial : ℝ)) * B := by gcongr
        _ = bound K := by dsimp [bound]; rw [mul_pow]; ring)
    (summable_exp_bound d (C * B) (r * V))
    (fun u _ ↦ (summable_evSeries ⟨C, hC, r, hr, hb⟩ γ.contDiff_one s u).mul_right _)
  rw [hswap]
  exact intervalIntegral.integral_congr fun u _ ↦ by
    rw [tsum_mul_right, ← evSeries_def, evSeries_bareLaplace]

private lemma sigma_list_fin_ext {α : Type*} {u v : List α} (h : u = v)
    {i : Fin (u.length + 1)} {j : Fin (v.length + 1)} (hij : i.1 = j.1) :
    (⟨u, i⟩ : Σ w : List α, Fin (w.length + 1)) = ⟨v, j⟩ := by
  subst h; exact congrArg (Sigma.mk u) (Fin.ext hij)

private def listProdSplitEquiv (α : Type*) :
    (Σ w : List α, Fin (w.length + 1)) ≃ List α × List α where
  toFun p := (p.1.take p.2.1, p.1.drop p.2.1)
  invFun q := ⟨q.1 ++ q.2, ⟨q.1.length, by simp⟩⟩
  left_inv p := sigma_list_fin_ext (List.take_append_drop p.2.1 p.1)
    (List.length_take_of_le (Nat.lt_succ_iff.mp p.2.2))
  right_inv q := Prod.ext (by simp) (by simp)

private lemma evSeries_mul_eq_tsum_prod {A B : NCSeries d} (hA : HasExpGrowth A)
    (hB : HasExpGrowth B) {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    (s t : ℝ) :
    evSeries (A * B) γ s t =
      ∑' p : List (Fin d) × List (Fin d),
        wordCoeff A p.1 * wordCoeff B p.2 * (pathSig γ s t (p.1 ++ p.2) : ℂ) := by
  rw [evSeries_def]
  have hterm : ∀ w : List (Fin d), wordCoeff (A * B) w * (pathSig γ s t w : ℂ) =
      ∑ i : Fin (w.length + 1), wordCoeff A (w.take i.1) * wordCoeff B (w.drop i.1) *
        (pathSig γ s t (w.take i.1 ++ w.drop i.1) : ℂ) := fun w ↦ by
    rw [mul_wordCoeff, List.wordConv_def, List.sum_map_wordSplits, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [List.take_append_drop]
  simp_rw [hterm]
  let g : List (Fin d) × List (Fin d) → ℂ :=
    fun q ↦ wordCoeff A q.1 * wordCoeff B q.2 * (pathSig γ s t (q.1 ++ q.2) : ℂ)
  have hg_sum : Summable g := by
    rcases hA with ⟨C₁, hC₁, r₁, hr₁, hb₁⟩; rcases hB with ⟨C₂, hC₂, r₂, hr₂, hb₂⟩
    let V := ∫ u in min s t..max s t, ‖deriv γ u‖
    have hV : 0 ≤ V := intervalIntegral.integral_nonneg inf_le_sup fun x _ ↦ norm_nonneg _
    refine Summable.of_norm_bounded ((summable_exp_bound d C₁ (r₁ * V)).mul_of_nonneg
      (summable_exp_bound d C₂ (r₂ * V)) (fun _ ↦ by positivity) (fun _ ↦ by positivity))
      fun q ↦ ?_
    dsimp [g]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h3 : |pathSig γ s t (q.1 ++ q.2)| ≤
        V ^ (q.1.length + q.2.length) / ((q.1.length + q.2.length).factorial : ℝ) := by
      simpa [List.length_append] using abs_pathSig_le_factorial_any hγ s t (q.1 ++ q.2)
    have hdiv := pow_add_div_factorial_le V hV q.1.length q.2.length
    have := hb₁ q.1; have := hb₂ q.2
    calc ‖wordCoeff A q.1‖ * ‖wordCoeff B q.2‖ * |pathSig γ s t (q.1 ++ q.2)|
        ≤ (C₁ * r₁ ^ q.1.length) * (C₂ * r₂ ^ q.2.length) *
            (V ^ (q.1.length + q.2.length) / ((q.1.length + q.2.length).factorial : ℝ)) := by
          gcongr
      _ ≤ (C₁ * r₁ ^ q.1.length) * (C₂ * r₂ ^ q.2.length) *
            ((V ^ q.1.length / (q.1.length.factorial : ℝ)) *
              (V ^ q.2.length / (q.2.length.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = C₁ * ((r₁ * V) ^ q.1.length / (q.1.length.factorial : ℝ)) *
            (C₂ * ((r₂ * V) ^ q.2.length / (q.2.length.factorial : ℝ))) := by
          rw [mul_pow, mul_pow]; ring
  have hsum_sigma : Summable (fun p ↦ g (listProdSplitEquiv (Fin d) p)) :=
    (listProdSplitEquiv (Fin d)).summable_iff.mpr hg_sum
  have hcomp : (fun w : List (Fin d) ↦ ∑ i : Fin (w.length + 1),
      wordCoeff A (w.take i.1) * wordCoeff B (w.drop i.1) *
        (pathSig γ s t (w.take i.1 ++ w.drop i.1) : ℂ)) =
      fun w ↦ ∑ i : Fin (w.length + 1), g (listProdSplitEquiv (Fin d) ⟨w, i⟩) := by
    ext w; simp [g, listProdSplitEquiv]
  rw [hcomp, ← (listProdSplitEquiv (Fin d)).tsum_eq g, hsum_sigma.tsum_sigma]
  exact tsum_congr fun w ↦ (tsum_fintype _).symm

private lemma evSeries_dirLaplace_mul_single (μ : Fin d) (f g : SigFunctional d)
    (γ : SmoothPath d) {s t : ℝ} (hst : s ≤ t) :
    evSeries (dirLaplace μ f * dirLaplace μ g).1 γ.1 s t =
      ∫ r in s..t, ∫ u in s..r,
        f γ s u * g γ u r * ((deriv γ.1 u μ : ℂ) * (deriv γ.1 r μ : ℂ)) := by
  let Ω₁ := (bareLaplace f).1; let Ω₂ := (bareLaplace g).1
  have hΩ₁ : HasExpGrowth Ω₁ := (bareLaplace f).2; have hΩ₂ : HasExpGrowth Ω₂ := (bareLaplace g).2
  change evSeries ((Ω₁ * ncVar μ) * (Ω₂ * ncVar μ)) γ.1 s t =
    ∫ r in s..t, ∫ u in s..r, f γ s u * g γ u r * ((deriv γ.1 u μ : ℂ) * (deriv γ.1 r μ : ℂ))
  rw [evSeries_mul_eq_tsum_prod (hasExpGrowth_mul hΩ₁ (hasExpGrowth_ncVar μ))
    (hasExpGrowth_mul hΩ₂ (hasExpGrowth_ncVar μ)) γ.contDiff_one s t]
  have hbij : (∑' p : List (Fin d) × List (Fin d),
      wordCoeff (Ω₁ * ncVar μ) p.1 * wordCoeff (Ω₂ * ncVar μ) p.2 *
        (pathSig γ.1 s t (p.1 ++ p.2) : ℂ)) =
      ∑' q : List (Fin d) × List (Fin d),
        wordCoeff Ω₁ q.1 * wordCoeff Ω₂ q.2 *
          (pathSig γ.1 s t (q.1 ++ [μ] ++ q.2 ++ [μ]) : ℂ) := by
    refine (Function.Injective.tsum_eq
      (g := fun q : List (Fin d) × List (Fin d) ↦ (q.1 ++ [μ], q.2 ++ [μ]))
      (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (List.append_cancel_right h.1) (List.append_cancel_right h.2))
      ?_).symm.trans (tsum_congr fun q ↦ by
        simp only [mul_ncVar_append_coeff, List.append_assoc])
    intro p hp
    have h12 : wordCoeff (Ω₁ * ncVar μ) p.1 * wordCoeff (Ω₂ * ncVar μ) p.2 ≠ 0 :=
      left_ne_zero_of_mul hp
    obtain ⟨K, hK⟩ := eq_append_of_mul_ncVar_ne_zero (left_ne_zero_of_mul h12)
    obtain ⟨L, hL⟩ := eq_append_of_mul_ncVar_ne_zero (right_ne_zero_of_mul h12)
    exact ⟨(K, L), Prod.ext hK.symm hL.symm⟩
  rw [hbij]
  let F : List (Fin d) × List (Fin d) → ℝ → ℝ → ℂ := fun q r u ↦
    (wordCoeff Ω₁ q.1 * (pathSig γ.1 s u q.1 : ℂ)) *
      (wordCoeff Ω₂ q.2 * (pathSig γ.1 u r q.2 : ℂ)) *
      ((deriv γ.1 u μ : ℂ) * (deriv γ.1 r μ : ℂ))
  have hF_cont : ∀ q : List (Fin d) × List (Fin d), Continuous (Function.uncurry (F q)) := fun q ↦
    ((continuous_const.mul ((Complex.continuous_ofReal.comp
      (continuous_pathSig γ.contDiff_one s q.1)).comp continuous_snd)).mul
      (continuous_const.mul ((Complex.continuous_ofReal.comp
        (continuous_uncurry_pathSig γ.contDiff_one q.2)).comp continuous_swap))).mul
      (((Complex.continuous_ofReal.comp
        (continuous_coord_deriv γ.contDiff_one μ)).comp continuous_snd).mul
        ((Complex.continuous_ofReal.comp
          (continuous_coord_deriv γ.contDiff_one μ)).comp continuous_fst))
  have hint_pair : ∀ q : List (Fin d) × List (Fin d),
      wordCoeff Ω₁ q.1 * wordCoeff Ω₂ q.2 *
        (pathSig γ.1 s t (q.1 ++ [μ] ++ q.2 ++ [μ]) : ℂ) =
        ∫ r in s..t, ∫ u in s..r, F q r u := fun q ↦ by
    rw [pathSig_marked_word γ.contDiff_one hst q.1 q.2 μ]
    have hc_in : ∀ r : ℝ, Continuous (fun u ↦
        pathSig γ.1 s u q.1 * pathSig γ.1 u r q.2 * (deriv γ.1 u μ * deriv γ.1 r μ)) := fun r ↦
      ((continuous_pathSig γ.contDiff_one s q.1).mul
        ((continuous_uncurry_pathSig γ.contDiff_one q.2).comp
          (continuous_id.prodMk continuous_const))).mul
        ((continuous_coord_deriv γ.contDiff_one μ).mul continuous_const)
    have hc_out : Continuous (fun r ↦ ∫ u in s..r,
        pathSig γ.1 s u q.1 * pathSig γ.1 u r q.2 * (deriv γ.1 u μ * deriv γ.1 r μ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        ((((continuous_pathSig γ.contDiff_one s q.1).comp continuous_snd).mul
          ((continuous_uncurry_pathSig γ.contDiff_one q.2).comp continuous_swap)).mul
          (((continuous_coord_deriv γ.contDiff_one μ).comp continuous_snd).mul
            ((continuous_coord_deriv γ.contDiff_one μ).comp continuous_fst))) continuous_id
    rw [const_mul_ofReal_intervalIntegral _ _ hc_out]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [const_mul_ofReal_intervalIntegral _ _ (hc_in r)]
    exact intervalIntegral.integral_congr fun u _ ↦ by dsimp [F]; push_cast; ring
  simp_rw [hint_pair]
  rcases hΩ₁ with ⟨C₁, hC₁, r₁, hr₁, hb₁⟩; rcases hΩ₂ with ⟨C₂, hC₂, r₂, hr₂, hb₂⟩
  obtain ⟨B, hB, hderiv_le⟩ := path_deriv_bound γ s t
  let V := oneVar γ.1 s t; have hV : 0 ≤ V := oneVar_nonneg γ.contDiff_one hst
  let b₁ : List (Fin d) → ℝ := fun K ↦ (C₁ * B) * ((r₁ * V) ^ K.length / (K.length.factorial : ℝ))
  let b₂ : List (Fin d) → ℝ := fun L ↦ (C₂ * B) * ((r₂ * V) ^ L.length / (L.length.factorial : ℝ))
  have hprod_sum : Summable (fun q : List (Fin d) × List (Fin d) ↦ b₁ q.1 * b₂ q.2) :=
    (summable_exp_bound d (C₁ * B) (r₁ * V)).mul_of_nonneg
      (summable_exp_bound d (C₂ * B) (r₂ * V)) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hpt : ∀ (q : List (Fin d) × List (Fin d)) {u r : ℝ}, s ≤ u → u ≤ r → r ≤ t →
      ‖F q r u‖ ≤ b₁ q.1 * b₂ q.2 := fun q u r hsu hur hrt ↦ by
    dsimp [F]; rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    have := hb₁ q.1; have := hb₂ q.2
    have := abs_pathSig_le_sub γ.contDiff_one le_rfl hsu (hur.trans hrt) q.1
    have := abs_pathSig_le_sub γ.contDiff_one hsu hur hrt q.2
    have := hderiv_le u ⟨hsu, hur.trans hrt⟩ μ; have := hderiv_le r ⟨hsu.trans hur, hrt⟩ μ
    calc ‖wordCoeff Ω₁ q.1‖ * |pathSig γ.1 s u q.1| *
          (‖wordCoeff Ω₂ q.2‖ * |pathSig γ.1 u r q.2|) *
          (|deriv γ.1 u μ| * |deriv γ.1 r μ|)
        ≤ (C₁ * r₁ ^ q.1.length) * (V ^ q.1.length / (q.1.length.factorial : ℝ)) *
            ((C₂ * r₂ ^ q.2.length) *
              (V ^ q.2.length / (q.2.length.factorial : ℝ))) * (B * B) := by
          gcongr
      _ = b₁ q.1 * b₂ q.2 := by dsimp [b₁, b₂]; rw [mul_pow, mul_pow]; ring
  have houter_bound : ∀ q r, r ∈ Set.Icc s t →
      ‖∫ u in s..r, F q r u‖ ≤ (t - s) * (b₁ q.1 * b₂ q.2) := fun q r hr ↦ by
    calc ‖∫ u in s..r, F q r u‖ ≤ (b₁ q.1 * b₂ q.2) * |r - s| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
            rw [Set.uIoc_of_le hr.1] at hu; exact hpt q hu.1.le hu.2 hr.2
      _ ≤ (t - s) * (b₁ q.1 * b₂ q.2) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hr.1), mul_comm]
          exact mul_le_mul_of_nonneg_right (sub_le_sub_right hr.2 s) (by positivity)
  rw [tsum_intervalIntegral_eq_of_bound (fun q r ↦ ∫ u in s..r, F q r u) hst
    (fun q ↦ (t - s) * (b₁ q.1 * b₂ q.2))
    (fun q ↦ intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (hF_cont q)
      continuous_id)
    houter_bound (hprod_sum.mul_left (t - s))
    (fun r hr ↦ Summable.of_norm_bounded (hprod_sum.mul_left (t - s))
      fun q ↦ houter_bound q r hr)]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [Set.uIcc_of_le hst] at hr
  rw [tsum_intervalIntegral_eq_of_bound (fun q u ↦ F q r u) hr.1 (fun q ↦ b₁ q.1 * b₂ q.2)
    (fun q ↦ (hF_cont q).comp (continuous_const.prodMk continuous_id))
    (fun q u hu ↦ hpt q hu.1 hu.2 hr.2) hprod_sum
    (fun u _ ↦ (summable_mul_of_summable_norm
      (summable_norm_evSeries ⟨C₁, hC₁, r₁, hr₁, hb₁⟩ γ.contDiff_one s u)
      (summable_norm_evSeries ⟨C₂, hC₂, r₂, hr₂, hb₂⟩ γ.contDiff_one u r)).mul_right _)]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hs1 := summable_evSeries ⟨C₁, hC₁, r₁, hr₁, hb₁⟩ γ.contDiff_one s u
  have hs2 := summable_evSeries ⟨C₂, hC₂, r₂, hr₂, hb₂⟩ γ.contDiff_one u r
  have hp12 := summable_mul_of_summable_norm
    (summable_norm_evSeries ⟨C₁, hC₁, r₁, hr₁, hb₁⟩ γ.contDiff_one s u)
    (summable_norm_evSeries ⟨C₂, hC₂, r₂, hr₂, hb₂⟩ γ.contDiff_one u r)
  dsimp [F]
  rw [tsum_mul_right, ← hs1.tsum_mul_tsum hs2 hp12, ← evSeries_def, ← evSeries_def,
    evSeries_bareLaplace, evSeries_bareLaplace]

/-- Joint continuity of `(s, t) ↦ f γ s t` for any signature functional `f` and smooth path
`γ`. -/
lemma continuous_uncurry_sigFunctional (f : SigFunctional d) (γ : SmoothPath d) :
    Continuous (fun p : ℝ × ℝ ↦ f γ p.1 p.2) := by
  have h1 : Continuous (fun p : ℝ × ℝ ↦ evSeries (bareLaplace f).1 γ.1 p.1 p.2) := by
    rcases (bareLaplace f).2 with ⟨C, hC, r, hr, hb⟩
    refine continuous_iff_continuousAt.mpr fun ⟨a, b⟩ ↦ ?_
    let M := max (|a| + 1) (|b| + 1)
    let K : Set (ℝ × ℝ) := Set.Icc (-M) M ×ˢ Set.Icc (-M) M
    have haM : |a| < M := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
    have hbM : |b| < M := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hK_mem : K ∈ 𝓝 (a, b) :=
      prod_mem_nhds (Icc_mem_nhds (abs_lt.mp haM).1 (abs_lt.mp haM).2)
        (Icc_mem_nhds (abs_lt.mp hbM).1 (abs_lt.mp hbM).2)
    have hMM : -M ≤ M := by linarith [abs_nonneg a, le_max_left (|a| + 1) (|b| + 1)]
    let V := ∫ u in (-M)..M, ‖deriv γ.1 u‖
    have hV : 0 ≤ V := intervalIntegral.integral_nonneg hMM fun x _ ↦ norm_nonneg _
    have hunif : TendstoUniformlyOn
        (fun (s' : Finset (List (Fin d))) (p : ℝ × ℝ) ↦
          ∑ w ∈ s', wordCoeff (bareLaplace f).1 w * (pathSig γ.1 p.1 p.2 w : ℂ))
        (fun p : ℝ × ℝ ↦ evSeries (bareLaplace f).1 γ.1 p.1 p.2) atTop K := by
      refine tendstoUniformlyOn_tsum (summable_exp_bound d C (r * V)) fun w p hp ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hVsub : ∫ u in min p.1 p.2..max p.1 p.2, ‖deriv γ.1 u‖ ≤ V := by
        have h1' : -M ≤ min p.1 p.2 := le_inf hp.1.1 hp.2.1
        have h2' : min p.1 p.2 ≤ max p.1 p.2 := inf_le_sup
        have h3' : max p.1 p.2 ≤ M := sup_le hp.1.2 hp.2.2
        dsimp [V]
        rw [← oneVar_eq_integral_norm_deriv γ.contDiff_one h2',
          ← oneVar_eq_integral_norm_deriv γ.contDiff_one (h1'.trans (h2'.trans h3'))]
        exact oneVar_sub_le γ.contDiff_one h1' h2' h3'
      have h2 : |pathSig γ.1 p.1 p.2 w| ≤ V ^ w.length / (w.length.factorial : ℝ) :=
        (abs_pathSig_le_factorial_any γ.contDiff_one p.1 p.2 w).trans (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (intervalIntegral.integral_nonneg inf_le_sup fun x _ ↦ norm_nonneg _)
            hVsub _) (Nat.cast_nonneg _))
      calc ‖wordCoeff (bareLaplace f).1 w‖ * |pathSig γ.1 p.1 p.2 w|
          ≤ (C * r ^ w.length) * (V ^ w.length / (w.length.factorial : ℝ)) :=
            mul_le_mul (hb w) h2 (abs_nonneg _) (by positivity)
        _ = C * ((r * V) ^ w.length / (w.length.factorial : ℝ)) := by rw [mul_pow]; ring
    have hcont_sum : ∀ s' : Finset (List (Fin d)), ContinuousOn
        (fun p : ℝ × ℝ ↦
          ∑ w ∈ s', wordCoeff (bareLaplace f).1 w * (pathSig γ.1 p.1 p.2 w : ℂ)) K := by
      intro s'
      induction s' using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert w s' hw ih =>
        have hterm : ContinuousOn (fun p : ℝ × ℝ ↦
            wordCoeff (bareLaplace f).1 w * (pathSig γ.1 p.1 p.2 w : ℂ)) K :=
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_uncurry_pathSig γ.contDiff_one w))).continuousOn
        simpa only [Finset.sum_insert hw] using hterm.fun_add ih
    exact (hunif.continuousOn (Eventually.of_forall hcont_sum).frequently).continuousAt hK_mem
  simpa [evSeries_bareLaplace] using h1

/-- Product-convolution property of the directional non-commutative Laplace transform:
$\mathrm{ev}_\gamma\bigl(\sum_{\mu=0}^{d-1} \mathcal{L}_\mu(f)\mathcal{L}_\mu(g)
\bigr)_{s,t} = (f \star_\gamma g)(s, t)$. -/
theorem ev_sum_dirLaplace_mul (f g : SigFunctional d) (γ : SmoothPath d)
    {s t : ℝ} (hst : s ≤ t) :
    evSeries (∑ μ : Fin d, dirLaplace μ f * dirLaplace μ g).1 γ.1 s t =
      pathConv f g γ s t := by
  have hsum_ev : evSeries (∑ μ : Fin d, dirLaplace μ f * dirLaplace μ g).1 γ.1 s t =
      ∑ μ : Fin d, evSeries (dirLaplace μ f * dirLaplace μ g).1 γ.1 s t := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert μ s' hμ ih =>
      rw [Finset.sum_insert hμ, Finset.sum_insert hμ]
      have h1 := (dirLaplace μ f * dirLaplace μ g).2
      have h2 := (∑ ν ∈ s', dirLaplace ν f * dirLaplace ν g).2
      change evSeries ((dirLaplace μ f * dirLaplace μ g +
        ∑ ν ∈ s', dirLaplace ν f * dirLaplace ν g).1) γ.1 s t = _
      rw [NCSeriesExp.coe_add, evSeries_add h1 h2 γ.contDiff_one, ih]
  rw [hsum_ev]; simp_rw [evSeries_dirLaplace_mul_single _ f g γ hst]
  have hinner_eq : ∀ u r : ℝ, ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ) =
      ∑ μ : Fin d, (deriv γ.1 u μ : ℂ) * (deriv γ.1 r μ : ℂ) := fun u r ↦ by
    simp [PiLp.inner_apply, mul_comm]
  simp_rw [pathConv, hinner_eq, Finset.mul_sum]
  have hcont_f := continuous_uncurry_sigFunctional f γ
  have hcont_g := continuous_uncurry_sigFunctional g γ
  have hint_mu : ∀ μ : Fin d, Continuous (fun r : ℝ ↦ ∫ u in s..r,
      f γ s u * g γ u r * ((deriv γ.1 u μ : ℂ) * (deriv γ.1 r μ : ℂ))) := fun μ ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (((hcont_f.comp (continuous_const.prodMk continuous_snd)).mul
        (hcont_g.comp continuous_swap)).mul
        (((Complex.continuous_ofReal.comp (continuous_coord_deriv γ.contDiff_one μ)).comp
          continuous_snd).mul
          ((Complex.continuous_ofReal.comp (continuous_coord_deriv γ.contDiff_one μ)).comp
            continuous_fst)))
      continuous_id
  rw [← intervalIntegral_finset_sum fun μ _ ↦ (hint_mu μ).intervalIntegrable s t]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hint_u : ∀ μ : Fin d, Continuous (fun u : ℝ ↦
      f γ s u * g γ u r * ((deriv γ.1 u μ : ℂ) * (deriv γ.1 r μ : ℂ))) := fun μ ↦
    ((hcont_f.comp (continuous_const.prodMk continuous_id)).mul
      (hcont_g.comp (continuous_id.prodMk continuous_const))).mul
      ((Complex.continuous_ofReal.comp (continuous_coord_deriv γ.contDiff_one μ)).mul
        continuous_const)
  rw [intervalIntegral_finset_sum fun μ _ ↦ (hint_u μ).intervalIntegrable s r]

/-- Evaluation of $\sum_\mu (A\,\hat{x}_\mu)(B\,\hat{x}_\mu)$ against `γ` equals the path
convolution $\mathrm{ev}(A) \star_\gamma \mathrm{ev}(B)$. -/
theorem evSeries_sum_mul_ncVar_mul (A B : NCSeriesExp d) (γ : SmoothPath d)
    {s t : ℝ} (hst : s ≤ t) :
    evSeries (∑ μ : Fin d, (A * ncVarExp μ) * (B * ncVarExp μ)).1 γ.1 s t =
      pathConv (evEquiv A) (evEquiv B) γ s t := by
  simpa [dirLaplace_def, bareLaplace_evEquiv] using
    ev_sum_dirLaplace_mul (evEquiv A) (evEquiv B) γ hst

private lemma length_shuffleWords_le {α : Type*} (u v : List α) :
    ((List.shuffleWords u v).length : ℝ) ≤ (2 : ℝ) ^ (u.length + v.length) := by
  induction u generalizing v with
  | nil => simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  | cons a u ihu =>
    induction v with
    | nil => simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    | cons b v ihv =>
      rw [List.shuffleWords_cons_cons, List.length_append, List.length_map, List.length_map,
        Nat.cast_add, List.length_cons, List.length_cons]
      have h1 := ihu (b :: v); have h2 := ihv
      have hexp : (2 : ℝ) ^ (u.length + 1 + (v.length + 1)) =
          (2 : ℝ) ^ (u.length + (b :: v).length) + (2 : ℝ) ^ ((a :: u).length + v.length) := by
        simp only [List.length_cons]
        rw [show u.length + 1 + (v.length + 1) = (u.length + 1 + v.length) + 1 by omega,
          show u.length + (v.length + 1) = u.length + 1 + v.length by omega, pow_succ, mul_two]
      linarith

private lemma summable_ncShuffle_eval {Ω₁ Ω₂ : NCSeries d} (hΩ₁ : HasExpGrowth Ω₁)
    (hΩ₂ : HasExpGrowth Ω₂) {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    {s t : ℝ} (hst : s ≤ t) :
    Summable (fun q : (List (Fin d) × List (Fin d)) × List (Fin d) ↦
      wordCoeff Ω₁ q.1.1 * wordCoeff Ω₂ q.1.2 *
        wordCoeff (ncShuffle (ncWord q.1.1) (ncWord q.1.2)) q.2 * (pathSig γ s t q.2 : ℂ)) := by
  rcases hΩ₁ with ⟨C₁, hC₁, r₁, hr₁, hb₁⟩; rcases hΩ₂ with ⟨C₂, hC₂, r₂, hr₂, hb₂⟩
  let V := oneVar γ s t; have hV : 0 ≤ V := oneVar_nonneg hγ hst
  refine Summable.of_norm ?_
  rw [← (Equiv.sigmaEquivProd (List (Fin d) × List (Fin d)) (List (Fin d))).summable_iff]
  refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun p ↦ ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := (List.shuffleWords p.1 p.2).toFinset) fun w hw ↦ ?_
    rw [List.mem_toFinset] at hw
    rw [ncShuffle_ncWord_wordCoeff]
    simp [List.count_eq_zero.mpr hw]
  · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      ((summable_exp_bound d C₁ (2 * r₁ * V)).mul_of_nonneg
        (summable_exp_bound d C₂ (2 * r₂ * V)) (fun _ ↦ by positivity) (fun _ ↦ by positivity))
    let M := (C₁ * r₁ ^ p.1.length) * (C₂ * r₂ ^ p.2.length) *
      (V ^ (p.1.length + p.2.length) / ((p.1.length + p.2.length).factorial : ℝ))
    have hM : 0 ≤ M := by positivity
    have hterm_le : ∀ w : List (Fin d),
        ‖wordCoeff Ω₁ p.1 * wordCoeff Ω₂ p.2 *
          wordCoeff (ncShuffle (ncWord p.1) (ncWord p.2)) w *
          (pathSig γ s t w : ℂ)‖ ≤ ((List.shuffleWords p.1 p.2).count w : ℝ) * M := fun w ↦ by
      rw [norm_mul, norm_mul, norm_mul, ncShuffle_ncWord_wordCoeff, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs]
      by_cases hw : w ∈ List.shuffleWords p.1 p.2
      · have h3 : |pathSig γ s t w| ≤
            V ^ (p.1.length + p.2.length) / ((p.1.length + p.2.length).factorial : ℝ) := by
          simpa [List.length_mem_shuffleWords hw] using abs_pathSig_le_factorial hγ hst w
        have := hb₁ p.1; have := hb₂ p.2
        calc ‖wordCoeff Ω₁ p.1‖ * ‖wordCoeff Ω₂ p.2‖ *
              ((List.shuffleWords p.1 p.2).count w : ℝ) * |pathSig γ s t w|
            ≤ (C₁ * r₁ ^ p.1.length) * (C₂ * r₂ ^ p.2.length) *
                ((List.shuffleWords p.1 p.2).count w : ℝ) *
                (V ^ (p.1.length + p.2.length) / ((p.1.length + p.2.length).factorial : ℝ)) := by
              gcongr
          _ = ((List.shuffleWords p.1 p.2).count w : ℝ) * M := by dsimp [M]; ring
      · simp [List.count_eq_zero.mpr hw]
    have hdiv := pow_add_div_factorial_le V hV p.1.length p.2.length
    calc (∑' w : List (Fin d), ‖wordCoeff Ω₁ p.1 * wordCoeff Ω₂ p.2 *
          wordCoeff (ncShuffle (ncWord p.1) (ncWord p.2)) w * (pathSig γ s t w : ℂ)‖)
        ≤ ∑' w : List (Fin d), ((List.shuffleWords p.1 p.2).count w : ℝ) * M :=
          Summable.tsum_le_tsum hterm_le
            (summable_of_ne_finset_zero (s := (List.shuffleWords p.1 p.2).toFinset) fun w hw ↦ by
              rw [List.mem_toFinset] at hw
              rw [ncShuffle_ncWord_wordCoeff]
              simp [List.count_eq_zero.mpr hw])
            (summable_of_ne_finset_zero (s := (List.shuffleWords p.1 p.2).toFinset) fun w hw ↦ by
              rw [List.mem_toFinset] at hw; simp [List.count_eq_zero.mpr hw])
      _ = ((List.shuffleWords p.1 p.2).length : ℝ) * M := by
          simpa using tsum_list_count_mul (List.shuffleWords p.1 p.2) (fun _ ↦ M)
      _ ≤ (2 : ℝ) ^ (p.1.length + p.2.length) * M :=
          mul_le_mul_of_nonneg_right (length_shuffleWords_le p.1 p.2) hM
      _ ≤ (2 : ℝ) ^ (p.1.length + p.2.length) * ((C₁ * r₁ ^ p.1.length) * (C₂ * r₂ ^ p.2.length) *
            ((V ^ p.1.length / (p.1.length.factorial : ℝ)) *
              (V ^ p.2.length / (p.2.length.factorial : ℝ)))) := by dsimp [M]; gcongr
      _ = (C₁ * ((2 * r₁ * V) ^ p.1.length / (p.1.length.factorial : ℝ))) *
            (C₂ * ((2 * r₂ * V) ^ p.2.length / (p.2.length.factorial : ℝ))) := by
          rw [pow_add, mul_pow, mul_pow, mul_pow, mul_pow]; ring

/-- Shuffle-product property of the bare non-commutative Laplace transform:
$\mathrm{ev}_\gamma(\mathcal{L}_B(f) \shuffle \mathcal{L}_B(g))_{s,t} =
f(\gamma; s, t)\,g(\gamma; s, t)$. -/
theorem ev_ncShuffle (f g : SigFunctional d) (γ : SmoothPath d)
    {s t : ℝ} (hst : s ≤ t) :
    evSeries (ncShuffle (bareLaplace f).1 (bareLaplace g).1) γ.1 s t =
      f γ s t * g γ s t := by
  let Ω₁ := (bareLaplace f).1; let Ω₂ := (bareLaplace g).1
  let γ₀ : ℝ → EuclideanSpace ℝ (Fin d) := γ.1
  have hγ₀ : ContDiff ℝ 1 γ₀ := γ.contDiff_one
  have hΩ₁ : HasExpGrowth Ω₁ := (bareLaplace f).2; have hΩ₂ : HasExpGrowth Ω₂ := (bareLaplace g).2
  rw [← evSeries_bareLaplace f γ s t, ← evSeries_bareLaplace g γ s t]
  change evSeries (ncShuffle Ω₁ Ω₂) γ₀ s t = evSeries Ω₁ γ₀ s t * evSeries Ω₂ γ₀ s t
  have hs₁ := summable_evSeries hΩ₁ hγ₀ s t
  have hs₂ := summable_evSeries hΩ₂ hγ₀ s t
  have hp12 := summable_mul_of_summable_norm
    (summable_norm_evSeries hΩ₁ hγ₀ s t)
    (summable_norm_evSeries hΩ₂ hγ₀ s t)
  rw [evSeries_def Ω₁, evSeries_def Ω₂, hs₁.tsum_mul_tsum hs₂ hp12]
  have hprod_term : ∀ p : List (Fin d) × List (Fin d),
      (wordCoeff Ω₁ p.1 * (pathSig γ₀ s t p.1 : ℂ)) *
        (wordCoeff Ω₂ p.2 * (pathSig γ₀ s t p.2 : ℂ)) =
        ∑' w : List (Fin d), wordCoeff Ω₁ p.1 * wordCoeff Ω₂ p.2 *
          wordCoeff (ncShuffle (ncWord p.1) (ncWord p.2)) w * (pathSig γ₀ s t w : ℂ) := fun p ↦ by
    have hmul : (wordCoeff Ω₁ p.1 * (pathSig γ₀ s t p.1 : ℂ)) *
        (wordCoeff Ω₂ p.2 * (pathSig γ₀ s t p.2 : ℂ)) =
        wordCoeff Ω₁ p.1 * wordCoeff Ω₂ p.2 *
          ((pathSig γ₀ s t p.1 * pathSig γ₀ s t p.2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hmul, pathSig_mul_eq_shufSum hγ₀ s t p.1 p.2]
    have hshuf_cast : ((List.shufSum (pathSig γ₀ s t) p.1 p.2 : ℝ) : ℂ) =
        List.shufSum (fun w ↦ (pathSig γ₀ s t w : ℂ)) p.1 p.2 := by
      rw [List.shufSum_def, List.shufSum_def]
      induction p.1.shuffleWords p.2 <;> simp [*]
    rw [hshuf_cast, ← sum_ncShuffle_ncWord_eq_shufSum p.1 p.2 (fun w ↦ (pathSig γ₀ s t w : ℂ)),
      ← tsum_mul_left]
    exact tsum_congr fun w ↦ by ring
  simp_rw [hprod_term]
  rw [← (summable_ncShuffle_eval hΩ₁ hΩ₂ hγ₀ hst).tsum_comm, evSeries_def]
  refine tsum_congr fun w ↦ ?_
  symm; rw [tsum_mul_right]; congr 1
  simp_rw [ncShuffle_wordCoeff, Finset.mul_sum]
  have hzero_m : ∀ (m : Fin w.length → Bool) (p : List (Fin d) × List (Fin d)),
      p ≠ (sublistByMask w m, sublistByMask w (fun i ↦ !(m i))) →
        wordCoeff Ω₁ p.1 * wordCoeff Ω₂ p.2 *
          (wordCoeff (ncWord p.1) (sublistByMask w m) *
            wordCoeff (ncWord p.2) (sublistByMask w (fun i ↦ !(m i)))) = 0 := by
    intro m p hp
    by_cases h1 : sublistByMask w m = p.1
    · have h2 : sublistByMask w (fun i ↦ !(m i)) ≠ p.2 := fun h2 ↦
        hp (Prod.ext h1.symm h2.symm)
      simp [h2]
    · simp [h1]
  have hsum_m : ∀ m : Fin w.length → Bool,
      Summable (fun p : List (Fin d) × List (Fin d) ↦ wordCoeff Ω₁ p.1 * wordCoeff Ω₂ p.2 *
        (wordCoeff (ncWord p.1) (sublistByMask w m) *
          wordCoeff (ncWord p.2) (sublistByMask w (fun i ↦ !(m i))))) := fun m ↦
    summable_of_ne_finset_zero (s := {(sublistByMask w m, sublistByMask w (fun i ↦ !(m i)))})
      fun p hp ↦ hzero_m m p (Finset.notMem_singleton.mp hp)
  rw [Summable.tsum_finsetSum fun m _ ↦ hsum_m m]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [tsum_eq_single (sublistByMask w m, sublistByMask w (fun i ↦ !(m i))) (hzero_m m)]
  simp

end PathConvolutionProperties

section ClassicalReduction

/-- Straight-line path $\gamma(t) = t e_0$ in $\mathbb{R}^1$. -/
noncomputable def unitLinePathFun (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

/-- Smooth straight-line path $\gamma(t) = t e_0$ as an element of `SmoothPath 1`. -/
noncomputable def unitLinePath : SmoothPath 1 where
  val := unitLinePathFun
  property := contDiff_id.smul contDiff_const

/-- Derivative of the $d = 1$ straight-line path has constant coordinate $1$. -/
lemma deriv_unitLinePath (u : ℝ) (μ : Fin 1) :
    deriv unitLinePath.1 u μ = 1 := by
  have hd : HasDerivAt (fun y : ℝ ↦ y • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) u := by
    simpa using (hasDerivAt_id u).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  change deriv (fun y : ℝ ↦ y • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) u μ = 1
  rw [hd.deriv]; obtain rfl : μ = 0 := Fin.eq_zero μ; simp

/-- Signature components of the $d = 1$ straight-line path:
$S^w_{s,t}(\gamma) = (t - s)^{|w|} / |w|!$. -/
theorem pathSig_unitLinePath (s t : ℝ) (w : List (Fin 1)) :
    pathSig unitLinePath.1 s t w = (t - s) ^ w.length / (w.length.factorial : ℝ) := by
  induction w using List.reverseRecOn generalizing t with
  | nil => simp
  | append_singleton w μ ih =>
    rw [pathSig_append_singleton]
    simp_rw [ih, deriv_unitLinePath, mul_one, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ w.length) s,
      sub_self, integral_pow, zero_pow (Nat.succ_ne_zero w.length), sub_zero]
    rw [List.length_append, List.length_singleton, Nat.factorial_succ]
    push_cast; rw [div_div]

/-- Signature components of the $d = 1$ straight-line path from $0$ to $\tau$:
$S^w_{0,\tau}(\gamma) = \tau^{|w|} / |w|!$. -/
theorem pathSig_unitLinePath_zero (τ : ℝ) (w : List (Fin 1)) :
    pathSig unitLinePath.1 0 τ w = τ ^ w.length / (w.length.factorial : ℝ) := by
  simpa using pathSig_unitLinePath 0 τ w

private lemma norm_exp_neg_mul_pow_div_factorial_le {z : ℂ} (hz : 0 < z.re)
    {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) :
    ‖Complex.exp (-z * τ) * ((τ : ℂ) ^ n / (n.factorial : ℂ))‖ ≤
      (2 / z.re) ^ n * Real.exp (-(z.re / 2) * τ) := by
  rw [norm_mul, norm_div, Complex.norm_exp, Complex.norm_pow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg hτ, show (-z * (τ : ℂ)).re = -z.re * τ by simp]
  have hterm : ((z.re / 2) * τ) ^ n / (n.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (n + 1), ((z.re / 2) * τ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ ((z.re / 2) * τ) ^ i / (i.factorial : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hdiv : ((z.re / 2) ^ n) * (τ ^ n / (n.factorial : ℝ)) ≤ Real.exp ((z.re / 2) * τ) := by
    simpa [mul_pow, mul_div_assoc] using
      hterm.trans (Real.sum_le_exp_of_nonneg (by positivity) (n + 1))
  have hpow_le : τ ^ n / (n.factorial : ℝ) ≤ (2 / z.re) ^ n * Real.exp ((z.re / 2) * τ) := by
    calc τ ^ n / (n.factorial : ℝ)
        = (2 / z.re) ^ n * ((z.re / 2) ^ n * (τ ^ n / (n.factorial : ℝ))) := by
          rw [← mul_assoc, ← mul_pow, show (2 / z.re) * (z.re / 2) = 1 by field_simp,
            one_pow, one_mul]
      _ ≤ (2 / z.re) ^ n * Real.exp ((z.re / 2) * τ) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
  calc Real.exp (-z.re * τ) * (τ ^ n / (n.factorial : ℝ))
      ≤ Real.exp (-z.re * τ) * ((2 / z.re) ^ n * Real.exp ((z.re / 2) * τ)) :=
        mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
    _ = (2 / z.re) ^ n * Real.exp (-(z.re / 2) * τ) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf

/-- Classical Laplace transform of monomials $\tau^n / n!$:
$\int_0^\infty e^{-z\tau} \frac{\tau^n}{n!}\,\mathrm{d}\tau = z^{-(n+1)}$ for
$\mathrm{Re}(z) > 0$. -/
theorem integral_Ioi_exp_neg_mul_pow_div_factorial {z : ℂ} (hz : 0 < z.re) :
    ∀ n : ℕ,
      (∫ τ in Set.Ioi (0 : ℝ), Complex.exp (-z * τ) * ((τ : ℂ) ^ n / (n.factorial : ℂ))) =
        z⁻¹ ^ (n + 1) := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hint : ∀ n : ℕ, IntegrableOn
      (fun τ : ℝ ↦ Complex.exp (-z * τ) * ((τ : ℂ) ^ n / (n.factorial : ℂ))) (Set.Ioi 0) :=
    fun n ↦ by
      refine ((exp_neg_integrableOn_Ioi 0 (half_pos hz)).const_mul ((2 / z.re) ^ n)).mono'
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          ((Complex.continuous_ofReal.pow n).div_const _)).aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact ae_of_all _ fun τ (hτ : 0 < τ) ↦ norm_exp_neg_mul_pow_div_factorial_le hz hτ.le n
  have htend : ∀ n : ℕ, Tendsto
      (fun τ : ℝ ↦ Complex.exp (-z * τ) * ((τ : ℂ) ^ n / (n.factorial : ℂ))) atTop (𝓝 0) :=
    fun n ↦ by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using tendsto_inv_atTop_zero.const_mul ((n + 1 : ℝ) * (2 / z.re) ^ (n + 1))))
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with τ (hτ : 0 < τ)
      have hfac_eq : ‖Complex.exp (-z * τ) * ((τ : ℂ) ^ n / (n.factorial : ℂ))‖ =
          (n + 1 : ℝ) * τ⁻¹ *
            ‖Complex.exp (-z * τ) * ((τ : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ))‖ := by
        simp only [norm_mul, norm_div, Complex.norm_pow, Complex.norm_natCast,
          Complex.norm_real, Real.norm_of_nonneg hτ.le]
        rw [Nat.factorial_succ, pow_succ]; push_cast
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp
      have hexp_le : Real.exp (-(z.re / 2) * τ) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
      rw [hfac_eq]
      calc (n + 1 : ℝ) * τ⁻¹ *
            ‖Complex.exp (-z * τ) * ((τ : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ))‖
          ≤ (n + 1 : ℝ) * τ⁻¹ * ((2 / z.re) ^ (n + 1) * Real.exp (-(z.re / 2) * τ)) :=
            mul_le_mul_of_nonneg_left (norm_exp_neg_mul_pow_div_factorial_le hz hτ.le (n + 1))
              (by positivity)
        _ ≤ (n + 1 : ℝ) * τ⁻¹ * ((2 / z.re) ^ (n + 1) * 1) := by gcongr
        _ = (n + 1 : ℝ) * (2 / z.re) ^ (n + 1) * τ⁻¹ := by ring
  intro n
  induction n with
  | zero =>
    let F : ℝ → ℂ := fun τ ↦ -z⁻¹ * Complex.exp (-z * τ)
    have hderiv : ∀ τ ∈ Set.Ici (0 : ℝ), HasDerivAt F (Complex.exp (-z * τ)) τ := fun τ _ ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ -z * (x : ℂ)) (-z) τ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (-z)
      exact (hd1.cexp.const_mul (-z⁻¹)).congr_deriv (by field_simp)
    have h0 := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (by simpa using hint 0)
      (by simpa [F] using (htend 0).const_mul (-z⁻¹))
    simpa [F] using h0
  | succ n ih =>
    let F : ℝ → ℂ := fun τ ↦
      -z⁻¹ * (Complex.exp (-z * τ) * ((τ : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ)))
    let f₁ : ℝ → ℂ := fun τ ↦
      Complex.exp (-z * τ) * ((τ : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ))
    let f₂ : ℝ → ℂ := fun τ ↦ Complex.exp (-z * τ) * ((τ : ℂ) ^ n / (n.factorial : ℂ))
    have hderiv : ∀ τ ∈ Set.Ici (0 : ℝ), HasDerivAt F (f₁ τ - z⁻¹ * f₂ τ) τ := fun τ _ ↦ by
      have hd_exp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-z * x))
          (Complex.exp (-z * τ) * (-z)) τ := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (-z)).cexp
      have hd_pow : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ))
          ((τ : ℂ) ^ n / (n.factorial : ℂ)) τ := by
        have hp := ((Complex.ofRealCLM.hasDerivAt (x := τ)).pow (n + 1)).div_const
          (((n + 1).factorial : ℕ) : ℂ)
        refine hp.congr_deriv ?_
        rw [Nat.factorial_succ]; push_cast
        have hn1 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
        have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        simp; field_simp
      refine ((hd_exp.mul hd_pow).const_mul (-z⁻¹)).congr_deriv ?_
      dsimp [f₁, f₂]; field_simp; ring
    have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      ((hint (n + 1)).sub ((hint n).const_mul z⁻¹))
      (by simpa [F] using (htend (n + 1)).const_mul (-z⁻¹))
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero, integral_sub (hint (n + 1)) ((hint n).const_mul z⁻¹),
      integral_const_mul] at hres
    rw [sub_eq_zero.mp hres, ih, pow_succ']; ring

/-- On the $d = 1$ straight-line path, the directional Laplace transform maps the degree-$n$
basis functional $S^{[0]^n}$ to the degree-$(n+1)$ word $\hat{x}_0^{n+1}$, matching the classical
Laplace image $z^{-(n+1)}$. -/
theorem dirLaplace_unitLinePath_basis (n : ℕ) :
    dirLaplace (0 : Fin 1) (evEquiv (ncWordExp (List.replicate n (0 : Fin 1)))) =
      ncWordExp (List.replicate (n + 1) (0 : Fin 1)) := by
  apply NCSeriesExp.ext
  rw [dirLaplace_def, bareLaplace_evEquiv, NCSeriesExp.coe_mul, ncWordExp_coe,
    ncVarExp_coe, ncWordExp_coe, ncVar_eq_ncWord, ncWord_mul, ← List.replicate_succ']

/-- On the $d = 1$ straight-line path, path convolution simplifies to
$(f \star_\gamma g)(s, t) = \int_s^t \int_s^r f(\gamma; s, u)\,g(\gamma; u, r)\,
\mathrm{d}u\,\mathrm{d}r$. -/
theorem pathConv_unitLinePath (f g : SmoothPath 1 → ℝ → ℝ → ℂ) (s t : ℝ) :
    pathConv f g unitLinePath s t =
      ∫ r in s..t, ∫ u in s..r, f unitLinePath s u * g unitLinePath u r := by
  simp only [pathConv]
  refine intervalIntegral.integral_congr fun r _ ↦ intervalIntegral.integral_congr fun u _ ↦ ?_
  have hinner : inner ℝ (deriv unitLinePath.1 u) (deriv unitLinePath.1 r) = 1 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single (0 : Fin 1)
      (fun μ _ hμ ↦ (hμ (Fin.eq_zero μ)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [deriv_unitLinePath]
  simp [hinner]

/-- Every signature functional on the $d = 1$ straight-line path depends only on the interval
length $t - s$: $f(\gamma; s, t) = f(\gamma; 0, t - s)$. -/
theorem sigFunctional_unitLinePath_shift (f : SigFunctional 1) (s t : ℝ) :
    f unitLinePath s t = f unitLinePath 0 (t - s) := by
  rw [← evSeries_bareLaplace f unitLinePath s t, ← evSeries_bareLaplace f unitLinePath 0 (t - s)]
  simp only [evSeries_def, pathSig_unitLinePath, sub_zero]

/-- On the $d = 1$ straight-line path, path convolution of signature functionals reduces to the
integrated classical convolution:
$(f \star_\gamma g)(0, \tau) = \int_0^\tau \int_0^r f(\gamma; 0, u)\,g(\gamma; 0, r - u)\,
\mathrm{d}u\,\mathrm{d}r$. -/
theorem pathConv_unitLinePath_sigFunctional (f g : SigFunctional 1) (τ : ℝ) :
    pathConv f g unitLinePath 0 τ =
      ∫ r in 0..τ, ∫ u in 0..r, f unitLinePath 0 u * g unitLinePath 0 (r - u) := by
  rw [pathConv_unitLinePath]
  exact intervalIntegral.integral_congr fun r _ ↦
    intervalIntegral.integral_congr fun u _ ↦ by rw [sigFunctional_unitLinePath_shift g u r]

/-- Beta-integral monomial convolution identity on the $d = 1$ straight-line path:
$\int_0^\tau \int_0^r \frac{u^m}{m!} \frac{(r - u)^n}{n!}\,\mathrm{d}u\,\mathrm{d}r =
\frac{\tau^{m + n + 2}}{(m + n + 2)!}$. -/
theorem pathConv_unitLinePath_monomial (m n : ℕ) (τ : ℝ) :
    (∫ r in 0..τ, ∫ u in 0..r,
      ((u : ℂ) ^ m / (m.factorial : ℂ)) * (((r - u : ℝ) : ℂ) ^ n / (n.factorial : ℂ))) =
      (τ : ℂ) ^ (m + n + 2) / ((m + n + 2).factorial : ℂ) := by
  have hinner : ∀ (k l : ℕ) (r : ℝ),
      (∫ u in 0..r, (u ^ k / (k.factorial : ℝ)) * ((r - u) ^ l / (l.factorial : ℝ))) =
        r ^ (k + l + 1) / ((k + l + 1).factorial : ℝ) := by
    intro k l
    induction l generalizing k with
    | zero =>
      intro r
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, add_zero]
      rw [intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
      push_cast; rw [div_div]; ring
    | succ l ihl =>
      intro r
      have hderiv_u : ∀ u ∈ Set.uIcc 0 r,
          HasDerivAt (fun x : ℝ ↦ x ^ (k + 1) / ((k + 1).factorial : ℝ))
            (u ^ k / (k.factorial : ℝ)) u := fun u _ ↦ by
        refine ((hasDerivAt_pow (k + 1) u).div_const (((k + 1).factorial : ℕ) : ℝ)).congr_deriv ?_
        rw [Nat.factorial_succ]; push_cast
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp
      have hderiv_v : ∀ u ∈ Set.uIcc 0 r,
          HasDerivAt (fun x : ℝ ↦ (r - x) ^ (l + 1) / ((l + 1).factorial : ℝ))
            (-((r - u) ^ l / (l.factorial : ℝ))) u := fun u _ ↦ by
        have hsub : HasDerivAt (fun x : ℝ ↦ r - x) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub r
        refine ((hsub.pow (l + 1)).div_const (((l + 1).factorial : ℕ) : ℝ)).congr_deriv ?_
        rw [Nat.factorial_succ]; push_cast
        have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
        have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
        field_simp
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_u hderiv_v
        (((continuous_pow k).div_const _).intervalIntegrable 0 r)
        ((((continuous_const.sub continuous_id).pow l).div_const _).neg.intervalIntegrable 0 r)
      simp only [sub_self, zero_pow (Nat.succ_ne_zero l), zero_pow (Nat.succ_ne_zero k),
        zero_div, mul_zero, zero_mul, sub_zero, zero_sub, mul_neg,
        intervalIntegral.integral_neg] at hibp
      rw [← neg_inj.mp hibp, ihl (k + 1) r, show k + 1 + l + 1 = k + (l + 1) + 1 by omega]
  have hreal : (∫ r in 0..τ, ∫ u in 0..r,
      (u ^ m / (m.factorial : ℝ)) * ((r - u) ^ n / (n.factorial : ℝ))) =
      τ ^ (m + n + 2) / ((m + n + 2).factorial : ℝ) := by
    simp_rw [hinner m n, intervalIntegral.integral_div, integral_pow]
    rw [show m + n + 1 + 1 = m + n + 2 by omega, Nat.factorial_succ (m + n + 1)]
    push_cast; rw [div_div]; ring
  have hc_outer : Continuous (fun r : ℝ ↦ ∫ u in 0..r,
      (u ^ m / (m.factorial : ℝ)) * ((r - u) ^ n / (n.factorial : ℝ))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (((continuous_pow m).comp continuous_snd |>.div_const _).mul
        (((continuous_fst.sub continuous_snd).pow n).div_const _))
      continuous_id
  have hc_inner : ∀ r : ℝ, Continuous (fun u : ℝ ↦
      (u ^ m / (m.factorial : ℝ)) * ((r - u) ^ n / (n.factorial : ℝ))) := fun r ↦
    ((continuous_pow m).div_const _).mul
      (((continuous_const.sub continuous_id).pow n).div_const _)
  have hcast := congrArg Complex.ofReal hreal
  rw [← Complex.ofRealCLM_apply,
    ← Complex.ofRealCLM.intervalIntegral_comp_comm (hc_outer.intervalIntegrable 0 τ)] at hcast
  have hinner_c : ∀ r : ℝ, Complex.ofRealCLM (∫ u in 0..r,
      (u ^ m / (m.factorial : ℝ)) * ((r - u) ^ n / (n.factorial : ℝ))) =
      ∫ u in 0..r, ((u : ℂ) ^ m / (m.factorial : ℂ)) *
        (((r - u : ℝ) : ℂ) ^ n / (n.factorial : ℂ)) :=
    fun r ↦ by
      rw [← Complex.ofRealCLM.intervalIntegral_comp_comm ((hc_inner r).intervalIntegrable 0 r)]
      exact intervalIntegral.integral_congr fun u _ ↦ by simp
  simp_rw [hinner_c] at hcast
  simpa using hcast

end ClassicalReduction

end Papers.arxiv_2608_02861
