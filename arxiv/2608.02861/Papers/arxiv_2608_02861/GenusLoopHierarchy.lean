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

public import Papers.arxiv_2608_02861.GenusSeries

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Finite-$N$ Spectral Equation, Genus-$g$ Loop Hierarchy, and Interacting Models

This module formalizes the finite-$N$ non-commutative spectral equation and genus expansion,
the linear genus-$g$ loop equation hierarchy on path space, the genus-one source identification
with the planar two-point correlator, and the deformed spectral and path development equations for
interacting matrix models from `arXiv:2608.02861v1` (Sections 5.2 and 6) under standard Lean
axioms:

- Finite-$N$ generating series `finiteNMGF`, connected source `finiteNConnSource`, exact
  Schwinger--Dyson equation `finiteNMGF_solves_sd` (`\label{eq:nc-spectral-finN}`), and
  coefficientwise genus expansions `finiteNMGF_wordCoeff_eq_sum_genusMGF` and
  `finiteNConnSource_wordCoeff_eq_sum_connSourceSeries` (`\label{eq:genus-exp-W-Delta}`).
- Linearised path convolution `linPathConv` ($L_0$), higher-genus source `genusLoopSource`,
  linear genus-$g$ loop equation `genusWilsonLine_solves_loop_eq` (`\label{thm:genus-g-loop}`,
  `\label{eq:genus-g-loop}`, `\label{eq:lin-convolution}`), genus-one source identification
  `genusOneSource_eq_planarTwoPoint` (`\label{ex:g01}`), and genus-one integral equation
  `genusWilsonLine_one_eq` (`\label{eq:W1-int}`).
- Deformed spectral and path development equation `deformedSpectral_eval_eq` and its free
  Gaussian specialisation `deformedSpectral_zero_eq_planarWilsonLine` (`\label{eq:nc-int}`,
  `\label{eq:gen-CT}`).
-/

public section

open Filter Finset MeasureTheory Real
open scoped BigOperators ContDiff NNReal Topology

namespace Papers.arxiv_2608_02861

/-! ### 1. Finite-$N$ Non-Commutative Spectral Equation and Genus Expansion -/

section FiniteNSpectral

variable {d : ℕ}

/-- Finite-$N$ GUE moment generating series $W = \sum_I M^N_I\,\hat{x}_I$
(`\label{eq:nc-spectral-finN}`). -/
noncomputable def finiteNMGF (d N : ℕ) : NCSeries d :=
  ofWordCoeff (gueMomentFinN d N)

theorem finiteNMGF_def (d N : ℕ) : finiteNMGF d N = ofWordCoeff (gueMomentFinN d N) := by
  unfold finiteNMGF; rfl

@[simp]
theorem finiteNMGF_wordCoeff (d N : ℕ) (I : List (Fin d)) :
    wordCoeff (finiteNMGF d N) I = gueMomentFinN d N I := by
  rw [finiteNMGF_def, wordCoeff_ofWordCoeff]

/-- Word coefficients of the finite-$N$ connected two-trace source series
$\Delta = \sum_\mu \sum_{K,L} M^{\mathrm{conn}}_{K;L}\,\hat{x}_K\hat{x}_\mu\hat{x}_L\hat{x}_\mu$
(`\label{eq:nc-spectral-finN}`). -/
noncomputable def finiteNConnSourceCoeff (d N : ℕ) (w : List (Fin d)) : ℂ :=
  if hw : 0 < w.length then
    let I := w.dropLast
    let μ := w.getLast (List.length_pos_iff.mp hw)
    ∑ k : Fin I.length,
      if I.get k = μ then gueConnMomentFinN d N (I.take k.1) (I.drop (k.1 + 1)) else 0
  else 0

@[simp]
theorem finiteNConnSourceCoeff_nil (d N : ℕ) :
    finiteNConnSourceCoeff d N ([] : List (Fin d)) = 0 := by
  unfold finiteNConnSourceCoeff; simp

@[simp]
theorem finiteNConnSourceCoeff_append_singleton (d N : ℕ) (I : List (Fin d)) (μ : Fin d) :
    finiteNConnSourceCoeff d N (I ++ [μ]) =
      ∑ k : Fin I.length,
        if I.get k = μ then gueConnMomentFinN d N (I.take k.1) (I.drop (k.1 + 1)) else 0 := by
  unfold finiteNConnSourceCoeff
  have hpos : 0 < (I ++ [μ]).length := by simp
  rw [dite_eq_left hpos]
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun x ↦ ?_
  have hget : (I ++ [μ]).dropLast.get x = I.get (finCongr (by simp) x) := by simp
  have hlast : (I ++ [μ]).getLast (List.length_pos_iff.mp hpos) = μ := List.getLast_concat
  simp only [hget, hlast, List.dropLast_concat]; rfl

/-- Finite-$N$ connected two-trace source series
$\Delta \in \mathbb{C}\langle\langle\hat{x}\rangle\rangle$ (`\label{eq:nc-spectral-finN}`). -/
noncomputable def finiteNConnSource (d N : ℕ) : NCSeries d :=
  ofWordCoeff (finiteNConnSourceCoeff d N)

theorem finiteNConnSource_def (d N : ℕ) :
    finiteNConnSource d N = ofWordCoeff (finiteNConnSourceCoeff d N) := by
  unfold finiteNConnSource; rfl

@[simp]
theorem finiteNConnSource_wordCoeff (d N : ℕ) (w : List (Fin d)) :
    wordCoeff (finiteNConnSource d N) w = finiteNConnSourceCoeff d N w := by
  rw [finiteNConnSource_def, wordCoeff_ofWordCoeff]

/-- **Finite-$N$ non-commutative spectral equation (`\label{eq:nc-spectral-finN}`)**:
$W = 1 - W \cdot \Phi(W) - N^{-2}\,\Delta$. -/
theorem finiteNMGF_solves_sd (d N : ℕ) [NeZero N] :
    finiteNMGF d N =
      1 - finiteNMGF d N * ncPhi (finiteNMGF d N) -
        (1 / (N : ℂ) ^ 2) • finiteNConnSource d N := by
  ext w
  induction w using List.reverseRecOn with
  | nil =>
    rw [finiteNMGF_wordCoeff, gueMomentFinN_nil, sub_wordCoeff, sub_wordCoeff, one_wordCoeff,
      mul_ncPhi_nil_wordCoeff, smul_wordCoeff, finiteNConnSource_wordCoeff,
      finiteNConnSourceCoeff_nil]
    simp
  | append_singleton I μ _ =>
    rw [finiteNMGF_wordCoeff, gueMomentFinN_sd, sub_wordCoeff, sub_wordCoeff, one_wordCoeff,
      ite_eq_right_iff.mpr fun h ↦
        (List.append_ne_nil_of_right_ne_nil I (List.cons_ne_nil μ []) h).elim,
      zero_sub, mul_ncPhi_append_singleton_wordCoeff, smul_wordCoeff, finiteNConnSource_wordCoeff,
      finiteNConnSourceCoeff_append_singleton]
    simp only [finiteNMGF_wordCoeff]
    rw [Finset.mul_sum, ← neg_add', neg_inj, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring

/-- **Coefficientwise genus expansion of $W$ (`\label{eq:genus-exp-W-Delta}`)**:
$(W)_I = \sum_{g = 0}^{\lfloor |I| / 2 \rfloor} N^{-2g} (W_g)_I$. -/
theorem finiteNMGF_wordCoeff_eq_sum_genusMGF {d N : ℕ} [NeZero N] (I : List (Fin d)) :
    wordCoeff (finiteNMGF d N) I =
      ∑ g ∈ Finset.range (I.length / 2 + 1),
        (1 / (N : ℂ)) ^ (2 * g) * wordCoeff (genusMGF d g) I := by
  rw [finiteNMGF_wordCoeff, gueMomentFinN_eq_sum_genusMoment]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [genusMGF_wordCoeff]

/-- **Coefficientwise genus expansion of $\Delta$ (`\label{eq:genus-exp-W-Delta}`)**:
$(\Delta)_w = \sum_{h = 0}^{\lfloor |w| / 4 \rfloor} N^{-2h} (\Delta_h)_w$. -/
theorem finiteNConnSource_wordCoeff_eq_sum_connSourceSeries {d N : ℕ} [NeZero N]
    (w : List (Fin d)) :
    wordCoeff (finiteNConnSource d N) w =
      ∑ h ∈ Finset.range (w.length / 4 + 1),
        (1 / (N : ℂ)) ^ (2 * h) * wordCoeff (connSourceSeries d h) w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton I μ _ =>
    rw [finiteNConnSource_wordCoeff, finiteNConnSourceCoeff_append_singleton]
    simp_rw [connSourceSeries_wordCoeff, connSourceCoeff_append_singleton, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : I.get k = μ
    · simp only [hk, ↓reduceIte]
      let K := I.take k.1
      let L := I.drop (k.1 + 1)
      have hKL_le : (K.length + L.length) / 4 ≤ (I ++ [μ]).length / 4 := by
        have hklt : k.1 < I.length := k.2
        have hlen : K.length + L.length ≤ (I ++ [μ]).length := by
          simp [K, L, List.length_take, List.length_drop]; omega
        exact Nat.div_le_div_right hlen
      rw [gueConnMomentFinN_eq_sum_connGenusMoment]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hKL_le)) fun h _ hnot ↦ ?_
      rw [Finset.mem_range, not_lt] at hnot
      have hgt : (K.length + L.length) / 4 < h := by dsimp only [K, L] at *; omega
      rw [connGenusMoment_eq_zero_of_gt d K L hgt, mul_zero]
    · simp only [hk, ↓reduceIte, mul_zero, Finset.sum_const_zero]

end FiniteNSpectral

/-! ### 2. Analytic and Word-Splitting Lemmas for Path-Space Loop Equations -/

section LoopAnalyticLemmas

variable {d : ℕ}

/-- Scalar multiplication commutes with complexified real interval integration. -/
lemma const_mul_ofReal_intervalIntegral (c : ℂ) (g : ℝ → ℝ) (hg : Continuous g) (a b : ℝ) :
    c * (∫ x in a..b, g x : ℝ) = ∫ x in a..b, c * (g x : ℂ) := by
  rw [← Complex.ofRealCLM_apply,
    ← Complex.ofRealCLM.intervalIntegral_comp_comm (hg.intervalIntegrable a b),
    ← intervalIntegral.integral_const_mul]
  rfl

/-- Dominated convergence exchange of a countable `tsum` and an interval integral on `[a, b]`. -/
lemma tsum_intervalIntegral_eq_of_bound {ι : Type*} [Countable ι]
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

/-- Interval integrability of a finite sum of interval-integrable functions. -/
lemma intervalIntegrable_finset_sum_loop {ι E : Type*} [NormedAddCommGroup E]
    {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Interval integral of a finite sum of interval-integrable functions. -/
lemma intervalIntegral_finset_sum_loop {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum_loop fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Product of two exponential-factorial word bounds is summable over
`List (Fin d) × List (Fin d)`. -/
lemma summable_exp_bound_pair (d : ℕ) (C R₁ R₂ : ℝ) (hC : 0 ≤ C)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    Summable (fun p : List (Fin d) × List (Fin d) ↦
      C * (R₁ ^ p.1.length / (p.1.length.factorial : ℝ)) *
        (R₂ ^ p.2.length / (p.2.length.factorial : ℝ))) := by
  have h1 := summable_exp_bound d C R₁
  have h2 := summable_exp_bound d (1 : ℝ) R₂
  have hm := h1.mul_of_nonneg h2
    (fun _ ↦ mul_nonneg hC (div_nonneg (pow_nonneg hR₁ _) (by positivity)))
    (fun _ ↦ mul_nonneg zero_le_one (div_nonneg (pow_nonneg hR₂ _) (by positivity)))
  exact hm.congr fun _ ↦ by ring

/-- Product of three exponential-factorial word bounds is summable over triples of words. -/
lemma summable_exp_bound_triple (d : ℕ) (C R₁ R₂ R₃ : ℝ) (hC : 0 ≤ C)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hR₃ : 0 ≤ R₃) :
    Summable (fun q : List (Fin d) × List (Fin d) × List (Fin d) ↦
      C * (R₁ ^ q.1.length / (q.1.length.factorial : ℝ)) *
        (R₂ ^ q.2.1.length / (q.2.1.length.factorial : ℝ)) *
        (R₃ ^ q.2.2.length / (q.2.2.length.factorial : ℝ))) := by
  have h1 := summable_exp_bound d C R₁
  have h23 := summable_exp_bound_pair d 1 R₂ R₃ zero_le_one hR₂ hR₃
  have hm := h1.mul_of_nonneg h23
    (fun _ ↦ mul_nonneg hC (div_nonneg (pow_nonneg hR₁ _) (by positivity)))
    (fun _ ↦ mul_nonneg (mul_nonneg zero_le_one (div_nonneg (pow_nonneg hR₂ _) (by positivity)))
      (div_nonneg (pow_nonneg hR₃ _) (by positivity)))
  exact hm.congr fun _ ↦ by ring

/-- Submultiplicativity $V^{m+n}/(m+n)! \le (V^m/m!)(V^n/n!)$ for $V \ge 0$. -/
lemma pow_add_div_factorial_le_prod (V : ℝ) (hV : 0 ≤ V) (m n : ℕ) :
    V ^ (m + n) / ((m + n).factorial : ℝ) ≤
      (V ^ m / (m.factorial : ℝ)) * (V ^ n / (n.factorial : ℝ)) := by
  have hch : m.factorial * n.factorial ≤ (m + n).factorial := by
    have hpos : 0 < (m + n).choose m := Nat.choose_pos (Nat.le_add_right m n)
    have heq : m.factorial * n.factorial * (m + n).choose m = (m + n).factorial := by
      rw [Nat.choose_symm_add, ← Nat.add_choose_mul_factorial_mul_factorial m n]; ring
    nlinarith
  rw [pow_add, div_mul_div_comm]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hch)

/-- Marked-letter integral representation of the path signature:
$S^{K\mu L}_{s,r}(\gamma) = \int_s^r S^K_{s,u}(\gamma)\,\dot{\gamma}^\mu(u)\,
S^L_{u,r}(\gamma)\,\mathrm{d}u$ for $s \le r$. -/
theorem pathSig_marked_mid {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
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

/-- Reconstructing a list from a prefix, a marked element, and the remaining suffix. -/
lemma take_append_singleton_drop {α : Type*} (I : List α) (k : Fin I.length) :
    I.take k.1 ++ [I.get k] ++ I.drop (k.1 + 1) = I := by
  simp only [List.get_eq_getElem]
  rw [← List.take_succ_eq_append_getElem k.2, List.take_append_drop]

private def markFiberEquiv {d : ℕ} (μ : Fin d) (I : List (Fin d)) :
    {p : List (Fin d) × List (Fin d) // p.1 ++ [μ] ++ p.2 = I} ≃
      {k : Fin I.length // I.get k = μ} where
  toFun := fun ⟨⟨K, L⟩, h⟩ ↦
    ⟨⟨K.length, by have hl := congrArg List.length h; simp at hl; omega⟩, by
      subst h
      simp only [List.get_eq_getElem]
      have hidx : (K ++ [μ] ++ L)[K.length]'(by simp) = μ := by
        simp [List.append_assoc]
      exact hidx⟩
  invFun k := ⟨(I.take k.1.1, I.drop (k.1.1 + 1)), by
    have h := take_append_singleton_drop I k.1
    rwa [k.2] at h⟩
  left_inv := fun ⟨⟨K, L⟩, h⟩ ↦ Subtype.ext <| Prod.ext
    (by subst h; simp [List.append_assoc])
    (by subst h; simp [List.append_assoc])
  right_inv := fun ⟨k, hk⟩ ↦ Subtype.ext <| Fin.ext (List.length_take_of_le k.2.le)

/-- Fiberwise re-indexing identity for summing over a marked occurrence of `μ` inside `I`. -/
lemma tsum_split_mark {d : ℕ} (μ : Fin d) (F : List (Fin d) × List (Fin d) → ℂ)
    (hF : Summable F) :
    (∑' I : List (Fin d), ∑ k : Fin I.length,
      if I.get k = μ then F (I.take k.1, I.drop (k.1 + 1)) else 0) =
      ∑' p : List (Fin d) × List (Fin d), F p := by
  let f : List (Fin d) × List (Fin d) → List (Fin d) := fun p ↦ p.1 ++ [μ] ++ p.2
  have hfib_eq : ∀ I : List (Fin d),
      (∑ k : Fin I.length, if I.get k = μ then F (I.take k.1, I.drop (k.1 + 1)) else 0) =
        ∑' p : {p : List (Fin d) × List (Fin d) // f p = I}, F p.1 := fun I ↦ by
    let _ : Fintype {p : List (Fin d) × List (Fin d) // f p = I} :=
      Fintype.ofEquiv {k : Fin I.length // I.get k = μ} (markFiberEquiv μ I).symm
    rw [tsum_fintype, ← (markFiberEquiv μ I).symm.sum_comp, ← Finset.sum_filter,
      Finset.sum_subtype (Finset.univ.filter fun k : Fin I.length ↦ I.get k = μ)
        (p := fun k : Fin I.length ↦ I.get k = μ)
        (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
    rfl
  simp_rw [hfib_eq]
  have hs : Summable (fun q : Σ I : List (Fin d), {p : List (Fin d) × List (Fin d) // f p = I} ↦
      F q.2.1) := (Equiv.sigmaFiberEquiv f).summable_iff.mpr hF
  rw [← hs.tsum_sigma]
  exact (Equiv.sigmaFiberEquiv f).tsum_eq F

private lemma coe_finset_sum_ncSeriesExp' {ι : Type*} (s : Finset ι) (f : ι → NCSeriesExp d) :
    ((∑ i ∈ s, f i : NCSeriesExp d) : NCSeries d) = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, NCSeriesExp.coe_add, ih]

end LoopAnalyticLemmas

/-! ### 3. Genus-$g$ Loop Equation on Path Space -/

section GenusLoopEquation

variable {d : ℕ}

/-- Linearised path-convolution operator
$(L_0 f)(\gamma; s, t) = -(\mathcal{W}_0 \star_\gamma f + f \star_\gamma \mathcal{W}_0)(s, t)$
about the planar Wilson line (`\label{eq:lin-convolution}`). -/
noncomputable def linPathConv (d : ℕ) (f : SmoothPath d → ℝ → ℝ → ℂ) (γ : SmoothPath d)
    (s t : ℝ) : ℂ :=
  -(pathConv (planarWilsonLine d) f γ s t + pathConv f (planarWilsonLine d) γ s t)

theorem linPathConv_def (d : ℕ) (f : SmoothPath d → ℝ → ℝ → ℂ) (γ : SmoothPath d) (s t : ℝ) :
    linPathConv d f γ s t =
      -(pathConv (planarWilsonLine d) f γ s t + pathConv f (planarWilsonLine d) γ s t) := by
  unfold linPathConv; rfl

/-- Inhomogeneous source term
$\sigma_g(\gamma; s, t) = -\sum_{g_1 = 1}^{g-1} (\mathcal{W}_{g_1} \star_\gamma
\mathcal{W}_{g - g_1})(s, t) - \mathrm{ev}_\gamma(\Delta_{g-1})_{s,t}$
of the genus-$g$ loop equation (`\label{eq:genus-g-loop}`). -/
noncomputable def genusLoopSource (d g : ℕ) (γ : SmoothPath d) (s t : ℝ) : ℂ :=
  -(∑ g₁ ∈ Finset.Ico 1 g,
      pathConv (genusWilsonLine d g₁) (genusWilsonLine d (g - g₁)) γ s t) -
    evSeries (connSourceSeries d (g - 1)) γ.1 s t

theorem genusLoopSource_def (d g : ℕ) (γ : SmoothPath d) (s t : ℝ) :
    genusLoopSource d g γ s t =
      -(∑ g₁ ∈ Finset.Ico 1 g,
          pathConv (genusWilsonLine d g₁) (genusWilsonLine d (g - g₁)) γ s t) -
        evSeries (connSourceSeries d (g - 1)) γ.1 s t := by
  unfold genusLoopSource; rfl

private lemma sum_antidiagonal_split {g : ℕ} (hg : 1 ≤ g) (f : ℕ → ℕ → ℂ) :
    (∑ p ∈ Finset.antidiagonal g, f p.1 p.2) =
      f 0 g + f g 0 + ∑ g₁ ∈ Finset.Ico 1 g, f g₁ (g - g₁) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ f g, Finset.sum_range_succ]
  simp only [Nat.sub_self]
  have hico : (∑ k ∈ Finset.range (g - 1), f (k + 1) (g - (k + 1))) =
      ∑ g₁ ∈ Finset.Ico 1 g, f g₁ (g - g₁) := by
    refine Finset.sum_nbij (fun k ↦ k + 1) (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ by dsimp at h; omega)
      (fun g₁ hg₁ ↦ ⟨g₁ - 1, by
        simp only [Finset.mem_coe, Finset.mem_Ico, Finset.mem_range] at hg₁ ⊢; omega,
        by simp only [Finset.mem_coe, Finset.mem_Ico] at hg₁; dsimp; omega⟩)
      (fun _ _ ↦ rfl)
    simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
  have hrange : Finset.range g = Finset.range ((g - 1) + 1) := by congr 1; omega
  rw [show ∑ k ∈ Finset.range g, f k (g - k) =
      (∑ k ∈ Finset.range (g - 1), f (k + 1) (g - (k + 1))) + f 0 g from by
    rw [hrange, Finset.sum_range_succ']; simp]
  rw [hico]; ring

/-- **Genus-$g$ loop equation on path space (`\label{thm:genus-g-loop}`,
`\label{eq:genus-g-loop}`)**: for every $g \ge 1$ and $s \le t$,
$\mathcal{W}_g = L_0 \mathcal{W}_g + \sigma_g$. -/
theorem genusWilsonLine_solves_loop_eq (d : ℕ) {g : ℕ} (hg : 1 ≤ g)
    (γ : SmoothPath d) {s t : ℝ} (hst : s ≤ t) :
    genusWilsonLine d g γ s t =
      linPathConv d (genusWilsonLine d g) γ s t + genusLoopSource d g γ s t := by
  have halg : genusMGFExp d g =
      -(∑ p ∈ Finset.antidiagonal g,
          genusMGFExp d p.1 * ncPhiExp (genusMGFExp d p.2)) -
        connSourceSeriesExp d (g - 1) := by
    apply NCSeriesExp.ext
    rw [genusMGFExp_coe, NCSeriesExp.coe_sub, NCSeriesExp.coe_neg, coe_finset_sum_ncSeriesExp',
      connSourceSeriesExp_coe, genusMGF_sd_ncSeries d hg]
    congr 2
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [NCSeriesExp.coe_mul, ncPhiExp_coe, genusMGFExp_coe, genusMGFExp_coe]
  have hev := congrArg (fun Ω : NCSeriesExp d ↦ evEquiv Ω γ s t) halg
  have hterm : ∀ a b : ℕ,
      evEquiv (genusMGFExp d a * ncPhiExp (genusMGFExp d b)) γ s t =
        pathConv (genusWilsonLine d a) (genusWilsonLine d b) γ s t := fun a b ↦ by
    have h1 := ev_bareLaplace_mul_ncPhi (genusWilsonLineFunc d a) (genusWilsonLineFunc d b) γ hst
    rw [genusWilsonLineFunc_def, genusWilsonLineFunc_def, bareLaplace_evEquiv,
      bareLaplace_evEquiv] at h1
    rw [h1, pathConv_def, pathConv_def]
    simp_rw [← genusWilsonLineFunc_def, genusWilsonLineFunc_apply]
  have hsum_ev :
      evEquiv (∑ p ∈ Finset.antidiagonal g,
          genusMGFExp d p.1 * ncPhiExp (genusMGFExp d p.2)) γ s t =
        ∑ p ∈ Finset.antidiagonal g,
          pathConv (genusWilsonLine d p.1) (genusWilsonLine d p.2) γ s t := by
    rw [map_sum]
    change (∑ p ∈ Finset.antidiagonal g,
      evEquiv (genusMGFExp d p.1 * ncPhiExp (genusMGFExp d p.2))) γ s t = _
    have hfun : ∀ (S : Finset (ℕ × ℕ)) (F : ℕ × ℕ → SigFunctional d),
        (∑ p ∈ S, F p) γ s t = ∑ p ∈ S, F p γ s t := fun S F ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih => simp [Finset.sum_insert ha, ih]
    rw [hfun]
    exact Finset.sum_congr rfl fun p _ ↦ hterm p.1 p.2
  rw [map_sub, map_neg] at hev
  change evEquiv (genusMGFExp d g) γ s t =
    -evEquiv (∑ p ∈ Finset.antidiagonal g,
        genusMGFExp d p.1 * ncPhiExp (genusMGFExp d p.2)) γ s t -
      evEquiv (connSourceSeriesExp d (g - 1)) γ s t at hev
  rw [hsum_ev,
    sum_antidiagonal_split hg (f := fun a b ↦
      pathConv (genusWilsonLine d a) (genusWilsonLine d b) γ s t),
    evEquiv_apply, genusMGFExp_coe, ← genusWilsonLine_def,
    evEquiv_apply, connSourceSeriesExp_coe, genusWilsonLine_zero_eq] at hev
  rw [hev, linPathConv_def, genusLoopSource_def]
  ring

/-- **Genus-one connected source identification (`\label{ex:g01}`, `\label{eq:W1-int}`)**:
$\mathrm{ev}_\gamma(\Delta_0)_{s,t} = \int_s^t \int_s^r \mathcal{W}_{0,2}(\gamma; s, u; u, r)\,
\langle \dot{\gamma}(u), \dot{\gamma}(r) \rangle\,\mathrm{d}u\,\mathrm{d}r$. -/
theorem genusOneSource_eq_planarTwoPoint (d : ℕ) (γ : SmoothPath d) {s t : ℝ} (hst : s ≤ t) :
    evSeries (connSourceSeries d 0) γ.1 s t =
      ∫ r in s..t, ∫ u in s..r,
        planarTwoPoint d γ s u u r * ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ) := by
  obtain ⟨C, hC, r0, hr0, hb⟩ := exists_norm_connGenusMoment_bound d 0
  have hconn : ∀ K L : List (Fin d), ‖planarConnMoment d K L‖ ≤ C * r0 ^ (K.length + L.length) :=
    fun K L ↦ by simpa only [planarConnMoment_def] using hb K L
  obtain ⟨B, hB, hderiv_le⟩ := path_deriv_bound γ s t
  let V := oneVar γ.1 s t
  have hV : 0 ≤ V := oneVar_nonneg γ.contDiff_one hst
  have hsum_pair : ∀ μ : Fin d, Summable (fun p : List (Fin d) × List (Fin d) ↦
      planarConnMoment d p.1 p.2 * (pathSig γ.1 s t (p.1 ++ [μ] ++ p.2 ++ [μ]) : ℂ)) := fun μ ↦ by
    refine Summable.of_norm_bounded (summable_exp_bound_pair d (C * V ^ 2) (r0 * V) (r0 * V)
      (by positivity) (by positivity) (by positivity)) fun p ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hlen : (p.1 ++ [μ] ++ p.2 ++ [μ]).length = (p.1.length + p.2.length) + 2 := by
      simp; omega
    have hsig : |pathSig γ.1 s t (p.1 ++ [μ] ++ p.2 ++ [μ])| ≤
        V ^ 2 * ((V ^ p.1.length / (p.1.length.factorial : ℝ)) *
          (V ^ p.2.length / (p.2.length.factorial : ℝ))) := by
      have h1 := abs_pathSig_le_factorial γ.contDiff_one hst (p.1 ++ [μ] ++ p.2 ++ [μ])
      rw [hlen, pow_add] at h1
      have hfac : ((p.1.length + p.2.length).factorial : ℝ) ≤
          (((p.1.length + p.2.length) + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have h2 : V ^ (p.1.length + p.2.length) * V ^ 2 /
            (((p.1.length + p.2.length) + 2).factorial : ℝ) ≤
          V ^ 2 * (V ^ (p.1.length + p.2.length) / ((p.1.length + p.2.length).factorial : ℝ)) := by
        rw [mul_comm (V ^ (p.1.length + p.2.length)), mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (pow_nonneg hV _) (by positivity) hfac) (by positivity)
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
        (pow_add_div_factorial_le_prod V hV p.1.length p.2.length) (by positivity)))
    calc ‖planarConnMoment d p.1 p.2‖ * |pathSig γ.1 s t (p.1 ++ [μ] ++ p.2 ++ [μ])|
        ≤ (C * r0 ^ (p.1.length + p.2.length)) *
            (V ^ 2 * ((V ^ p.1.length / (p.1.length.factorial : ℝ)) *
              (V ^ p.2.length / (p.2.length.factorial : ℝ)))) :=
          mul_le_mul (hconn p.1 p.2) hsig (abs_nonneg _) (by positivity)
      _ = C * V ^ 2 * ((r0 * V) ^ p.1.length / (p.1.length.factorial : ℝ)) *
            ((r0 * V) ^ p.2.length / (p.2.length.factorial : ℝ)) := by
          rw [pow_add, mul_pow, mul_pow]; ring
  have hstep1 : evSeries (connSourceSeries d 0) γ.1 s t =
      ∑ μ : Fin d, ∑' p : List (Fin d) × List (Fin d),
        planarConnMoment d p.1 p.2 * (pathSig γ.1 s t (p.1 ++ [μ] ++ p.2 ++ [μ]) : ℂ) := by
    rw [evSeries_def]
    have hbij : (∑' w : List (Fin d),
          wordCoeff (connSourceSeries d 0) w * (pathSig γ.1 s t w : ℂ)) =
        ∑' q : List (Fin d) × Fin d,
          wordCoeff (connSourceSeries d 0) (q.1 ++ [q.2]) *
            (pathSig γ.1 s t (q.1 ++ [q.2]) : ℂ) := by
      refine (Function.Injective.tsum_eq
        (g := fun q : List (Fin d) × Fin d ↦ q.1 ++ [q.2])
        (fun ⟨I₁, μ₁⟩ ⟨I₂, μ₂⟩ h ↦ by
          have h1 := List.append_inj_left' h rfl
          have h2 := List.append_inj_right' h rfl
          exact Prod.ext h1 (List.singleton_injective h2)) ?_).symm
      intro w hw
      induction w using List.reverseRecOn with
      | nil => exact (hw (by simp)).elim
      | append_singleton I μ _ => exact ⟨(I, μ), rfl⟩
    rw [hbij]
    have hsum_q : Summable (fun q : List (Fin d) × Fin d ↦
        wordCoeff (connSourceSeries d 0) (q.1 ++ [q.2]) *
          (pathSig γ.1 s t (q.1 ++ [q.2]) : ℂ)) := by
      have h := summable_evSeries (hasExpGrowth_connSourceSeries d 0) γ.contDiff_one s t
      exact h.comp_injective fun ⟨I₁, μ₁⟩ ⟨I₂, μ₂⟩ h ↦
        Prod.ext (List.append_inj_left' h rfl)
          (List.singleton_injective (List.append_inj_right' h rfl))
    have hsum_q' : Summable (fun q : Fin d × List (Fin d) ↦
        wordCoeff (connSourceSeries d 0) (q.2 ++ [q.1]) *
          (pathSig γ.1 s t (q.2 ++ [q.1]) : ℂ)) :=
      (Equiv.prodComm (Fin d) (List (Fin d))).summable_iff.mpr hsum_q
    rw [← (Equiv.prodComm (Fin d) (List (Fin d))).tsum_eq]
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [hsum_q'.tsum_prod' (fun μ ↦ hsum_q'.comp_injective (Prod.mk_right_injective μ)),
      tsum_fintype]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hinner : (fun I : List (Fin d) ↦
        wordCoeff (connSourceSeries d 0) (I ++ [μ]) * (pathSig γ.1 s t (I ++ [μ]) : ℂ)) =
        fun I : List (Fin d) ↦ ∑ k : Fin I.length,
          if I.get k = μ then
            planarConnMoment d (I.take k.1) (I.drop (k.1 + 1)) *
              (pathSig γ.1 s t (I.take k.1 ++ [μ] ++ I.drop (k.1 + 1) ++ [μ]) : ℂ)
          else 0 := by
      ext I
      rw [connSourceSeries_wordCoeff, connSourceCoeff_append_singleton, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : I.get k = μ
      · simp only [hk, ↓reduceIte, ← planarConnMoment_def]
        have hI : I.take k.1 ++ [μ] ++ I.drop (k.1 + 1) = I := by
          have h := take_append_singleton_drop I k; rwa [hk] at h
        rw [hI]
      · simp only [hk, ↓reduceIte, zero_mul]
    rw [hinner]
    exact tsum_split_mark μ (fun p ↦ planarConnMoment d p.1 p.2 *
      (pathSig γ.1 s t (p.1 ++ [μ] ++ p.2 ++ [μ]) : ℂ)) (hsum_pair μ)
  rw [hstep1]
  have hsingle : ∀ μ : Fin d,
      (∑' p : List (Fin d) × List (Fin d),
        planarConnMoment d p.1 p.2 * (pathSig γ.1 s t (p.1 ++ [μ] ++ p.2 ++ [μ]) : ℂ)) =
      ∫ r in s..t, ∫ u in s..r,
        planarTwoPoint d γ s u u r * ((deriv γ.1 u μ : ℂ) * (deriv γ.1 r μ : ℂ)) := fun μ ↦ by
    let F : List (Fin d) × List (Fin d) → ℝ → ℝ → ℂ := fun p r u ↦
      planarConnMoment d p.1 p.2 * (pathSig γ.1 s u p.1 : ℂ) * (pathSig γ.1 u r p.2 : ℂ) *
        ((deriv γ.1 u μ : ℂ) * (deriv γ.1 r μ : ℂ))
    have hF_cont : ∀ p : List (Fin d) × List (Fin d), Continuous (Function.uncurry (F p)) := fun p ↦
      (((continuous_const.mul ((Complex.continuous_ofReal.comp
        (continuous_pathSig γ.contDiff_one s p.1)).comp continuous_snd)).mul
        ((Complex.continuous_ofReal.comp
          (continuous_uncurry_pathSig γ.contDiff_one p.2)).comp continuous_swap)).mul
        (((Complex.continuous_ofReal.comp
          (continuous_coord_deriv γ.contDiff_one μ)).comp continuous_snd).mul
          ((Complex.continuous_ofReal.comp
            (continuous_coord_deriv γ.contDiff_one μ)).comp continuous_fst)))
    have hpair : ∀ p : List (Fin d) × List (Fin d),
        planarConnMoment d p.1 p.2 * (pathSig γ.1 s t (p.1 ++ [μ] ++ p.2 ++ [μ]) : ℂ) =
          ∫ r in s..t, ∫ u in s..r, F p r u := fun p ↦ by
      rw [pathSig_marked_word γ.contDiff_one hst p.1 p.2 μ]
      have hc_in : ∀ r : ℝ, Continuous (fun u ↦
          pathSig γ.1 s u p.1 * pathSig γ.1 u r p.2 * (deriv γ.1 u μ * deriv γ.1 r μ)) := fun r ↦
        ((continuous_pathSig γ.contDiff_one s p.1).mul
          ((continuous_uncurry_pathSig γ.contDiff_one p.2).comp
            (continuous_id.prodMk continuous_const))).mul
          ((continuous_coord_deriv γ.contDiff_one μ).mul continuous_const)
      have hc_out : Continuous (fun r ↦ ∫ u in s..r,
          pathSig γ.1 s u p.1 * pathSig γ.1 u r p.2 * (deriv γ.1 u μ * deriv γ.1 r μ)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          ((((continuous_pathSig γ.contDiff_one s p.1).comp continuous_snd).mul
            ((continuous_uncurry_pathSig γ.contDiff_one p.2).comp continuous_swap)).mul
            (((continuous_coord_deriv γ.contDiff_one μ).comp continuous_snd).mul
              ((continuous_coord_deriv γ.contDiff_one μ).comp continuous_fst))) continuous_id
      rw [const_mul_ofReal_intervalIntegral _ _ hc_out]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [const_mul_ofReal_intervalIntegral _ _ (hc_in r)]
      exact intervalIntegral.integral_congr fun u _ ↦ by dsimp [F]; push_cast; ring
    simp_rw [hpair]
    let M : List (Fin d) × List (Fin d) → ℝ := fun p ↦
      (C * B ^ 2) * ((r0 * V) ^ p.1.length / (p.1.length.factorial : ℝ)) *
        ((r0 * V) ^ p.2.length / (p.2.length.factorial : ℝ))
    have hM_sum : Summable M :=
      summable_exp_bound_pair d (C * B ^ 2) (r0 * V) (r0 * V)
        (by positivity) (by positivity) (by positivity)
    have hpt : ∀ (p : List (Fin d) × List (Fin d)) {u r : ℝ}, s ≤ u → u ≤ r → r ≤ t →
        ‖F p r u‖ ≤ M p := fun p u r hsu hur hrt ↦ by
      dsimp [F, M]; rw [norm_mul, norm_mul, norm_mul, norm_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      have h1 := hconn p.1 p.2
      have h2 := abs_pathSig_le_sub γ.contDiff_one le_rfl hsu (hur.trans hrt) p.1
      have h3 := abs_pathSig_le_sub γ.contDiff_one hsu hur hrt p.2
      have h4 := hderiv_le u ⟨hsu, hur.trans hrt⟩ μ
      have h5 := hderiv_le r ⟨hsu.trans hur, hrt⟩ μ
      calc ‖planarConnMoment d p.1 p.2‖ * |pathSig γ.1 s u p.1| * |pathSig γ.1 u r p.2| *
              (|deriv γ.1 u μ| * |deriv γ.1 r μ|)
          ≤ (C * r0 ^ (p.1.length + p.2.length)) *
              (V ^ p.1.length / (p.1.length.factorial : ℝ)) *
              (V ^ p.2.length / (p.2.length.factorial : ℝ)) * (B * B) := by gcongr
        _ = C * B ^ 2 * ((r0 * V) ^ p.1.length / (p.1.length.factorial : ℝ)) *
              ((r0 * V) ^ p.2.length / (p.2.length.factorial : ℝ)) := by
            rw [pow_add, mul_pow, mul_pow]; ring
    have houter_bound : ∀ p r, r ∈ Set.Icc s t →
        ‖∫ u in s..r, F p r u‖ ≤ (t - s) * M p := fun p r hr ↦ by
      calc ‖∫ u in s..r, F p r u‖ ≤ M p * |r - s| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
              rw [Set.uIoc_of_le hr.1] at hu; exact hpt p hu.1.le hu.2 hr.2
        _ ≤ (t - s) * M p := by
            rw [abs_of_nonneg (sub_nonneg.mpr hr.1), mul_comm]
            exact mul_le_mul_of_nonneg_right (sub_le_sub_right hr.2 s)
              (by dsimp [M]; positivity)
    rw [tsum_intervalIntegral_eq_of_bound (fun p r ↦ ∫ u in s..r, F p r u) hst
      (fun p ↦ (t - s) * M p)
      (fun p ↦ intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (hF_cont p)
        continuous_id)
      houter_bound (hM_sum.mul_left (t - s))
      (fun r hr ↦ Summable.of_norm_bounded (hM_sum.mul_left (t - s))
        fun p ↦ houter_bound p r hr)]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hst] at hr
    rw [tsum_intervalIntegral_eq_of_bound (fun p u ↦ F p r u) hr.1 M
      (fun p ↦ (hF_cont p).comp (continuous_const.prodMk continuous_id))
      (fun p u hu ↦ hpt p hu.1 hu.2 hr.2) hM_sum
      (fun u _ ↦ (summable_planarTwoPoint d γ s u u r).mul_right _)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [F]
    rw [tsum_mul_right, ← planarTwoPoint_def]
  simp_rw [hsingle]
  have hinner_eq : ∀ u r : ℝ, ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ) =
      ∑ μ : Fin d, (deriv γ.1 u μ : ℂ) * (deriv γ.1 r μ : ℂ) := fun u r ↦ by
    simp [PiLp.inner_apply, mul_comm]
  simp_rw [hinner_eq, Finset.mul_sum]
  have hcont_w2 : Continuous (fun p : ℝ × ℝ ↦ planarTwoPoint d γ s p.2 p.2 p.1) :=
    (continuous_planarTwoPoint d γ).comp
      ((continuous_const.prodMk continuous_snd).prodMk
        (continuous_snd.prodMk continuous_fst))
  have hint_mu : ∀ μ : Fin d, Continuous (fun r : ℝ ↦ ∫ u in s..r,
      planarTwoPoint d γ s u u r * ((deriv γ.1 u μ : ℂ) * (deriv γ.1 r μ : ℂ))) := fun μ ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (hcont_w2.mul
        (((Complex.continuous_ofReal.comp (continuous_coord_deriv γ.contDiff_one μ)).comp
          continuous_snd).mul
          ((Complex.continuous_ofReal.comp (continuous_coord_deriv γ.contDiff_one μ)).comp
            continuous_fst)))
      continuous_id
  rw [← intervalIntegral_finset_sum_loop fun μ _ ↦ (hint_mu μ).intervalIntegrable s t]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hint_u : ∀ μ : Fin d, Continuous (fun u : ℝ ↦
      planarTwoPoint d γ s u u r * ((deriv γ.1 u μ : ℂ) * (deriv γ.1 r μ : ℂ))) := fun μ ↦
    (hcont_w2.comp (continuous_const.prodMk continuous_id)).mul
      ((Complex.continuous_ofReal.comp (continuous_coord_deriv γ.contDiff_one μ)).mul
        continuous_const)
  rw [intervalIntegral_finset_sum_loop fun μ _ ↦ (hint_u μ).intervalIntegrable s r]

/-- **Genus-one integral loop equation (`\label{eq:W1-int}`, `\label{eq:int-1-app}`)**:
$\mathcal{W}_1(s, t) = -\int_s^t \int_s^r (\mathcal{W}_0(s, u)\mathcal{W}_1(u, r) +
\mathcal{W}_1(s, u)\mathcal{W}_0(u, r) + \mathcal{W}_{0,2}(s, u; u, r))\,
\langle \dot{\gamma}(u), \dot{\gamma}(r) \rangle\,\mathrm{d}u\,\mathrm{d}r$. -/
theorem genusWilsonLine_one_eq (d : ℕ) (γ : SmoothPath d) {s t : ℝ} (hst : s ≤ t) :
    genusWilsonLine d 1 γ s t =
      -(∫ r in s..t, ∫ u in s..r,
        (planarWilsonLine d γ s u * genusWilsonLine d 1 γ u r +
          genusWilsonLine d 1 γ s u * planarWilsonLine d γ u r +
          planarTwoPoint d γ s u u r) *
        ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ)) := by
  have h1 := genusWilsonLine_solves_loop_eq d (le_refl 1) γ hst
  rw [linPathConv_def, genusLoopSource_def, Finset.Ico_self, Finset.sum_empty, neg_zero, zero_sub,
    Nat.sub_self, genusOneSource_eq_planarTwoPoint d γ hst, pathConv_def, pathConv_def] at h1
  rw [h1]
  have hK_cont : Continuous (fun p : ℝ × ℝ ↦
      ((inner ℝ (deriv γ.1 p.2) (deriv γ.1 p.1) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (((γ.contDiff_one.continuous_deriv le_rfl).comp continuous_snd).inner
        ((γ.contDiff_one.continuous_deriv le_rfl).comp continuous_fst))
  have hcA : Continuous (Function.uncurry fun r u : ℝ ↦
      planarWilsonLine d γ s u * genusWilsonLine d 1 γ u r *
        ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ)) :=
    (((continuous_planarWilsonLine d γ).comp (continuous_const.prodMk continuous_snd)).mul
      ((continuous_genusWilsonLine d 1 γ).comp continuous_swap)).mul hK_cont
  have hcB : Continuous (Function.uncurry fun r u : ℝ ↦
      genusWilsonLine d 1 γ s u * planarWilsonLine d γ u r *
        ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ)) :=
    (((continuous_genusWilsonLine d 1 γ).comp (continuous_const.prodMk continuous_snd)).mul
      ((continuous_planarWilsonLine d γ).comp continuous_swap)).mul hK_cont
  have hcC : Continuous (Function.uncurry fun r u : ℝ ↦
      planarTwoPoint d γ s u u r *
        ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ)) :=
    ((continuous_planarTwoPoint d γ).comp
      ((continuous_const.prodMk continuous_snd).prodMk
        (continuous_snd.prodMk continuous_fst))).mul hK_cont
  have hoA : IntervalIntegrable (fun r ↦ ∫ u in s..r,
      planarWilsonLine d γ s u * genusWilsonLine d 1 γ u r *
        ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ)) volume s t :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hcA
      continuous_id).intervalIntegrable s t
  have hoB : IntervalIntegrable (fun r ↦ ∫ u in s..r,
      genusWilsonLine d 1 γ s u * planarWilsonLine d γ u r *
        ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ)) volume s t :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hcB
      continuous_id).intervalIntegrable s t
  have hoC : IntervalIntegrable (fun r ↦ ∫ u in s..r,
      planarTwoPoint d γ s u u r *
        ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ)) volume s t :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hcC
      continuous_id).intervalIntegrable s t
  rw [show ∀ a b c : ℂ, -(a + b) + -c = -(a + b + c) by intros; ring,
    ← intervalIntegral.integral_add hoA hoB, ← intervalIntegral.integral_add (hoA.add hoB) hoC]
  congr 1
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hiA : IntervalIntegrable (fun u ↦
      planarWilsonLine d γ s u * genusWilsonLine d 1 γ u r *
        ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ)) volume s r :=
    (hcA.comp (continuous_const.prodMk continuous_id)).intervalIntegrable s r
  have hiB : IntervalIntegrable (fun u ↦
      genusWilsonLine d 1 γ s u * planarWilsonLine d γ u r *
        ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ)) volume s r :=
    (hcB.comp (continuous_const.prodMk continuous_id)).intervalIntegrable s r
  have hiC : IntervalIntegrable (fun u ↦
      planarTwoPoint d γ s u u r *
        ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ)) volume s r :=
    (hcC.comp (continuous_const.prodMk continuous_id)).intervalIntegrable s r
  rw [← intervalIntegral.integral_add hiA hiB, ← intervalIntegral.integral_add (hiA.add hiB) hiC]
  exact intervalIntegral.integral_congr fun u _ ↦ by ring

end GenusLoopEquation

/-! ### 4. Section 6 Interacting Models: Deformed Spectral and Path Development Equations -/

section InteractingModels

variable {d : ℕ}

/-- **Deformed path development equation for interacting models (`\label{eq:nc-int}`,
`\label{eq:gen-CT}`)**: if $W \in \mathbb{C}\langle\langle\hat{x}\rangle\rangle_{\exp}$ solves
$W = 1 - W \cdot \Phi(W) - \sum_\mu G_\mu^{(\mathrm{int})}\,\hat{x}_\mu$, then its path
evaluation satisfies
$\mathcal{W}(\gamma; s, t) = 1 - (\mathcal{W} \star_\gamma \mathcal{W})(s, t) -
\sum_\mu \mathrm{ev}_\gamma(G_\mu^{(\mathrm{int})}\,\hat{x}_\mu)_{s,t}$. -/
theorem deformedSpectral_eval_eq (Gint : Fin d → NCSeriesExp d) {Wint : NCSeriesExp d}
    (hW : Wint = 1 - Wint * ncPhiExp Wint - ∑ μ : Fin d, Gint μ * ncVarExp μ)
    (γ : SmoothPath d) {s t : ℝ} (hst : s ≤ t) :
    evEquiv Wint γ s t =
      1 - pathConv (evEquiv Wint) (evEquiv Wint) γ s t -
        ∑ μ : Fin d, evSeries ((Gint μ).1 * ncVar μ) γ.1 s t := by
  have hev := congrArg (fun Ω : NCSeriesExp d ↦ evEquiv Ω γ s t) hW
  rw [map_sub, map_sub, map_sum] at hev
  change evEquiv Wint γ s t =
    evEquiv 1 γ s t - evEquiv (Wint * ncPhiExp Wint) γ s t -
      (∑ μ : Fin d, evEquiv (Gint μ * ncVarExp μ)) γ s t at hev
  have hconv : evEquiv (Wint * ncPhiExp Wint) γ s t =
      pathConv (evEquiv Wint) (evEquiv Wint) γ s t := by
    have h := ev_bareLaplace_mul_ncPhi (evEquiv Wint) (evEquiv Wint) γ hst
    simpa [bareLaplace_evEquiv] using h
  have hsum : (∑ μ : Fin d, evEquiv (Gint μ * ncVarExp μ)) γ s t =
      ∑ μ : Fin d, evSeries ((Gint μ).1 * ncVar μ) γ.1 s t := by
    have hfun : ∀ (S : Finset (Fin d)) (F : Fin d → SigFunctional d),
        (∑ μ ∈ S, F μ) γ s t = ∑ μ ∈ S, F μ γ s t := fun S F ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih => simp [Finset.sum_insert ha, ih]
    rw [hfun]
    exact Finset.sum_congr rfl fun μ _ ↦ by
      rw [evEquiv_apply, NCSeriesExp.coe_mul, ncVarExp_coe]
  rw [hev, evEquiv_one, hconv, hsum]

/-- Specialisation of the deformed spectral equation (`\label{eq:nc-int}`, `\label{eq:gen-CT}`)
at vanishing interaction $G_\mu^{(\mathrm{int})} = 0$: the solution coincides with `planarMGFExp d`
and its path evaluation equals `planarWilsonLine d`. -/
theorem deformedSpectral_zero_eq_planarWilsonLine {Wint : NCSeriesExp d}
    (hW : Wint = 1 - Wint * ncPhiExp Wint - ∑ μ : Fin d, (0 : NCSeriesExp d) * ncVarExp μ) :
    Wint = planarMGFExp d ∧ ∀ γ s t, evEquiv Wint γ s t = planarWilsonLine d γ s t := by
  have h1 : Wint.1 = 1 - Wint.1 * ncPhi Wint.1 := by
    have h0 : (∑ μ : Fin d, (0 : NCSeriesExp d) * ncVarExp μ) = 0 := by simp
    rw [h0, sub_zero] at hW
    have hc := congrArg (fun Ω : NCSeriesExp d ↦ Ω.1) hW
    simpa [NCSeriesExp.coe_sub, NCSeriesExp.coe_one, NCSeriesExp.coe_mul, ncPhiExp_coe] using hc
  have hW_eq : Wint = planarMGFExp d := by
    apply NCSeriesExp.ext
    rw [planarMGFExp_coe]
    exact ncSpectral_unique h1 (planarMGF_solves_ncSpectral d)
  refine ⟨hW_eq, fun γ s t ↦ ?_⟩
  rw [hW_eq, evEquiv_apply, planarMGFExp_coe, planarWilsonLine_def]

end InteractingModels

end Papers.arxiv_2608_02861
