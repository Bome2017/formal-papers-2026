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

public import PaperLib.LinearAlgebra.TensorAlgebra.Shuffle
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Monoid

/-!
# Path Signatures, $1$-Variation, Chen's Identity, Shuffles, and Smooth Concatenation

This module formalizes the foundational path signature calculus on Euclidean space
$\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`):

- Iterated integrals $S^{i_1 \cdots i_n}_{s,t}(\gamma)$ (`pathSigFin`, `pathSig`) and the
  controlled differential equation $\mathrm{d}S = S \otimes \mathrm{d}\gamma$
  (`hasDerivAt_pathSig_append`).
- Path $1$-variation $\|\gamma\|_{1,[s,t]}$ (`oneVar`) defined via `eVariationOn`, its equality
  with finite-partition suprema (`oneVar_eq_sSup_partitions`) and with
  $\int_s^t \|\dot{\gamma}(u)\|\,\mathrm{d}u$ for $C^1$ paths (`oneVar_eq_integral_norm_deriv`),
  and factorial decay $|S^I_{s,t}(\gamma)| \le \|\gamma\|_{1,[s,t]}^{|I|} / |I|!$
  (`abs_pathSig_le_factorial`).
- Chen's multiplicative identity $S_{s,t} = S_{s,u} \otimes S_{u,t}$ (`pathSig_chen`).
- The shuffle product identity
  $S^I_{s,t}(\gamma) S^J_{s,t}(\gamma) = S^{I \shuffle J}_{s,t}(\gamma)$
  (`pathSig_mul_eq_shufSum`).
- Equivalence with the ordered simplex integral
  $\int_{\Delta_n[s,t]} \prod_{k=1}^n \dot{\gamma}^{i_k}(t_k)$ w.r.t. Lebesgue measure
  (`pathSig_eq_simplexIntegral`), and 2-simplex Fubini identity
  (`integral_simplexTwo_eq_intervalIntegral`).
- Smooth reparametrization invariance (`pathSig_comp`) and smooth path concatenation
  (`smoothConcat`, `pathSig_smoothConcat`).

## Main declarations

- `Papers.«arxiv-2608.02861».pathSigFin`, `Papers.«arxiv-2608.02861».pathSig`
- `Papers.«arxiv-2608.02861».hasDerivAt_pathSig_append`
- `Papers.«arxiv-2608.02861».oneVar`, `Papers.«arxiv-2608.02861».oneVar_def`,
  `Papers.«arxiv-2608.02861».boundedVariationOn_Icc`,
  `Papers.«arxiv-2608.02861».oneVar_eq_sSup_partitions`,
  `Papers.«arxiv-2608.02861».oneVar_eq_integral_norm_deriv`,
  `Papers.«arxiv-2608.02861».abs_pathSig_le_factorial`
- `Papers.«arxiv-2608.02861».pathSig_chen`, `Papers.«arxiv-2608.02861».pathSig_mul_eq_shufSum`
- `Papers.«arxiv-2608.02861».simplexSet`, `Papers.«arxiv-2608.02861».pathSig_eq_simplexIntegral`,
  `Papers.«arxiv-2608.02861».integral_simplexTwo_eq_intervalIntegral`
- `Papers.«arxiv-2608.02861».smoothStep`, `Papers.«arxiv-2608.02861».smoothConcat`,
  `Papers.«arxiv-2608.02861».pathSig_comp`, `Papers.«arxiv-2608.02861».pathSig_smoothConcat`
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_02861

section Coordinates

variable {d : ℕ}

/-- Coordinate projection on $\mathbb{R}^d$ as a continuous linear map. -/
noncomputable def coordProj (μ : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  EuclideanSpace.proj μ

@[simp, grind =]
theorem coordProj_apply (μ : Fin d) (x : EuclideanSpace ℝ (Fin d)) : coordProj μ x = x μ :=
  rfl

/-- Coordinatewise derivative of a $C^1$ path $\gamma : \mathbb{R} \to \mathbb{R}^d$. -/
theorem hasDerivAt_coord {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ) (μ : Fin d)
    (t : ℝ) : HasDerivAt (fun u ↦ γ u μ) (deriv γ t μ) t := by
  simpa only [Function.comp_def, coordProj_apply] using
    (coordProj μ).hasFDerivAt.comp_hasDerivAt t (hγ.differentiable one_ne_zero t).hasDerivAt

/-- Continuity of the coordinate derivative $\dot{\gamma}^\mu$ for a $C^1$ path. -/
theorem continuous_coord_deriv {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    (μ : Fin d) : Continuous (fun u ↦ deriv γ u μ) :=
  (coordProj μ).continuous.comp (hγ.continuous_deriv le_rfl)

end Coordinates

section IteratedIntegrals

variable {d : ℕ}

/-- Fixed-length iterated path integral $S^{i_0 \cdots i_{n-1}}_{s,t}(\gamma)$. -/
noncomputable def pathSigFin (γ : ℝ → EuclideanSpace ℝ (Fin d)) :
    (n : ℕ) → ℝ → ℝ → (Fin n → Fin d) → ℝ
  | 0, _, _, _ => 1
  | n + 1, s, t, w =>
    ∫ u in s..t, pathSigFin γ n s u (fun i ↦ w i.castSucc) * deriv γ u (w (Fin.last n))

@[simp]
theorem pathSigFin_zero (γ : ℝ → EuclideanSpace ℝ (Fin d)) (s t : ℝ) (w : Fin 0 → Fin d) :
    pathSigFin γ 0 s t w = 1 := rfl

theorem pathSigFin_succ (γ : ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (s t : ℝ)
    (w : Fin (n + 1) → Fin d) :
    pathSigFin γ (n + 1) s t w =
      ∫ u in s..t, pathSigFin γ n s u (fun i ↦ w i.castSucc) * deriv γ u (w (Fin.last n)) :=
  rfl

@[simp]
theorem pathSigFin_self_succ (γ : ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (s : ℝ)
    (w : Fin (n + 1) → Fin d) : pathSigFin γ (n + 1) s s w = 0 := by
  simp [pathSigFin_succ]

private lemma pathSigFin_cast {γ : ℝ → EuclideanSpace ℝ (Fin d)} {n m : ℕ} (h : n = m)
    (s t : ℝ) (w : Fin n → Fin d) :
    pathSigFin γ n s t w = pathSigFin γ m s t (fun i ↦ w ⟨i.1, by omega⟩) := by
  subst h; rfl

/-- Iterated path signature component $S^{i_1 \cdots i_n}_{s,t}(\gamma)$
indexed by `List (Fin d)`. -/
noncomputable def pathSig (γ : ℝ → EuclideanSpace ℝ (Fin d)) (s t : ℝ) (w : List (Fin d)) : ℝ :=
  pathSigFin γ w.length s t (fun k ↦ w.get k)

@[simp]
theorem pathSig_nil (γ : ℝ → EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    pathSig γ s t [] = 1 := rfl

@[simp]
theorem pathSig_self_cons (γ : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) (μ : Fin d)
    (w : List (Fin d)) : pathSig γ s s (μ :: w) = 0 :=
  pathSigFin_self_succ γ w.length s _

theorem pathSig_self (γ : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) (w : List (Fin d)) :
    pathSig γ s s w = if w = [] then 1 else 0 := by
  cases w with
  | nil => simp
  | cons μ w' => simp

/-- Inductive integral formula for `pathSig γ s t (w ++ [μ])`. -/
theorem pathSig_append_singleton (γ : ℝ → EuclideanSpace ℝ (Fin d)) (s t : ℝ)
    (w : List (Fin d)) (μ : Fin d) :
    pathSig γ s t (w ++ [μ]) = ∫ u in s..t, pathSig γ s u w * deriv γ u μ := by
  unfold pathSig
  have hlen : (w ++ [μ]).length = w.length + 1 := List.length_append
  rw [pathSigFin_cast hlen s t (fun k ↦ (w ++ [μ]).get k), pathSigFin_succ]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hpref : (fun i : Fin w.length ↦ (w ++ [μ]).get ⟨i.castSucc.1, by omega⟩) =
      fun i : Fin w.length ↦ w.get i := by
    ext i
    simp [List.getElem_append_left i.isLt]
  have hlast : (w ++ [μ]).get ⟨(Fin.last w.length).1, by omega⟩ = μ := by
    simp
  rw [hpref, hlast]

/-- First-level signature component equals the coordinate increment
$\gamma^\mu(t) - \gamma^\mu(s)$. -/
theorem pathSig_singleton {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    (s t : ℝ) (μ : Fin d) : pathSig γ s t [μ] = γ t μ - γ s μ := by
  rw [← List.nil_append [μ], pathSig_append_singleton]
  simp only [pathSig_nil, one_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_coord hγ μ u) ((continuous_coord_deriv hγ μ).intervalIntegrable s t)

/-- Continuity of $t \mapsto S^w_{s,t}(\gamma)$ for a $C^1$ path $\gamma$. -/
theorem continuous_pathSigFin {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    (n : ℕ) (s : ℝ) (w : Fin n → Fin d) : Continuous (fun t ↦ pathSigFin γ n s t w) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous (fun u ↦
        pathSigFin γ n s u (fun i ↦ w i.castSucc) * deriv γ u (w (Fin.last n))) :=
      (ih (fun i ↦ w i.castSucc)).mul (continuous_coord_deriv hγ (w (Fin.last n)))
    exact intervalIntegral.continuous_primitive (fun a b ↦ hc.intervalIntegrable a b) s

/-- Continuity of $t \mapsto S^w_{s,t}(\gamma)$ on words for a $C^1$ path. -/
theorem continuous_pathSig {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    (s : ℝ) (w : List (Fin d)) : Continuous (fun t ↦ pathSig γ s t w) :=
  continuous_pathSigFin hγ w.length s _

/-- Controlled differential equation $\frac{\mathrm{d}}{\mathrm{d}t} S^{w\mu}_{s,t}(\gamma) =
S^w_{s,t}(\gamma)\,\dot{\gamma}^\mu(t)$. -/
theorem hasDerivAt_pathSig_append {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    (s t : ℝ) (w : List (Fin d)) (μ : Fin d) :
    HasDerivAt (fun r ↦ pathSig γ s r (w ++ [μ])) (pathSig γ s t w * deriv γ t μ) t := by
  have hfun : (fun r ↦ pathSig γ s r (w ++ [μ])) =
      fun r ↦ ∫ u in s..r, pathSig γ s u w * deriv γ u μ :=
    funext fun r ↦ pathSig_append_singleton γ s r w μ
  rw [hfun]
  have hc : Continuous (fun u ↦ pathSig γ s u w * deriv γ u μ) :=
    (continuous_pathSig hγ s w).mul (continuous_coord_deriv hγ μ)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

/-- Scaling property $S^w_{s,t}(c \cdot \gamma) = c^{|w|} S^w_{s,t}(\gamma)$. -/
theorem pathSig_const_smul {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    (c s t : ℝ) (w : List (Fin d)) :
    pathSig (fun u ↦ c • γ u) s t w = c ^ w.length * pathSig γ s t w := by
  induction w using List.reverseRecOn generalizing t with
  | nil => simp
  | append_singleton w μ ih =>
    rw [pathSig_append_singleton, pathSig_append_singleton, List.length_append,
      List.length_singleton, pow_succ]
    have hderiv : ∀ u, deriv (fun r ↦ c • γ r) u μ = c * deriv γ u μ := fun u ↦ by
      have hd : HasDerivAt (fun r ↦ c • γ r) (c • deriv γ u) u :=
        (hγ.differentiable one_ne_zero u).hasDerivAt.const_smul c
      rw [hd.deriv, PiLp.smul_apply, smul_eq_mul]
    simp_rw [ih, hderiv, show ∀ u, c ^ w.length * pathSig γ s u w * (c * deriv γ u μ) =
      (c ^ w.length * c) * (pathSig γ s u w * deriv γ u μ) from fun u ↦ by ring,
      intervalIntegral.integral_const_mul]

/-- Translation invariance $S^w_{s,t}(\gamma + v) = S^w_{s,t}(\gamma)$. -/
theorem pathSig_add_const {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    (v : EuclideanSpace ℝ (Fin d)) (s t : ℝ) (w : List (Fin d)) :
    pathSig (fun u ↦ γ u + v) s t w = pathSig γ s t w := by
  induction w using List.reverseRecOn generalizing t with
  | nil => simp
  | append_singleton w μ ih =>
    rw [pathSig_append_singleton, pathSig_append_singleton]
    have hderiv : ∀ u, deriv (fun r ↦ γ r + v) u μ = deriv γ u μ := fun u ↦ by
      have hd : HasDerivAt (fun r ↦ γ r + v) (deriv γ u) u :=
        (hγ.differentiable one_ne_zero u).hasDerivAt.add_const v
      rw [hd.deriv]
    simp_rw [ih, hderiv]

end IteratedIntegrals

section OneVariationAndDecay

variable {d : ℕ}

/-- The $1$-variation $\|\gamma\|_{1,[s,t]}$ of a path $\gamma$ on $[s, t]$, defined as the
real-valued total variation `(eVariationOn γ (Set.Icc s t)).toReal`. -/
noncomputable def oneVar (γ : ℝ → EuclideanSpace ℝ (Fin d)) (s t : ℝ) : ℝ :=
  (eVariationOn γ (Set.Icc s t)).toReal

/-- Unfolded `eVariationOn` formula for `oneVar`. -/
theorem oneVar_def (γ : ℝ → EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    oneVar γ s t = (eVariationOn γ (Set.Icc s t)).toReal := rfl

private lemma oneVar_set_nonempty (γ : ℝ → EuclideanSpace ℝ (Fin d)) {s t : ℝ} (hst : s ≤ t) :
    {v : ℝ | ∃ (m : ℕ) (p : Fin (m + 1) → ℝ),
      Monotone p ∧ p 0 = s ∧ p (Fin.last m) = t ∧
        v = ∑ k : Fin m, ‖γ (p k.succ) - γ (p k.castSucc)‖}.Nonempty := by
  refine ⟨‖γ t - γ s‖, 1, ![s, t], ?_, rfl, rfl, by simp⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma partition_sum_le_integral_norm_deriv {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ContDiff ℝ 1 γ) {m : ℕ} (p : Fin (m + 1) → ℝ) (hmono : Monotone p) :
    (∑ k : Fin m, ‖γ (p k.succ) - γ (p k.castSucc)‖) ≤
      ∫ u in p 0..p (Fin.last m), ‖deriv γ u‖ := by
  have hcont : Continuous (fun u ↦ ‖deriv γ u‖) := (hγ.continuous_deriv le_rfl).norm
  have hstep : ∀ k : Fin m,
      ‖γ (p k.succ) - γ (p k.castSucc)‖ ≤ ∫ u in p k.castSucc..p k.succ, ‖deriv γ u‖ := by
    intro k
    have hftc : γ (p k.succ) - γ (p k.castSucc) = ∫ u in p k.castSucc..p k.succ, deriv γ u :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ (hγ.differentiable one_ne_zero u).hasDerivAt)
        ((hγ.continuous_deriv le_rfl).intervalIntegrable _ _)).symm
    rw [hftc]
    exact intervalIntegral.norm_integral_le_integral_norm (hmono k.castSucc_le_succ)
  refine (Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq ?_
  have hsum : ∀ (n : ℕ) (q : Fin (n + 1) → ℝ),
      (∑ k : Fin n, ∫ u in q k.castSucc..q k.succ, ‖deriv γ u‖) =
        ∫ u in q 0..q (Fin.last n), ‖deriv γ u‖ := by
    intro n q
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp_rw [Fin.succ_castSucc]
      rw [ih (fun i ↦ q i.castSucc)]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  exact hsum m p

private lemma eVariationOn_Icc_le_ofReal_integral_norm_deriv
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ) (s t : ℝ) :
    eVariationOn γ (Set.Icc s t) ≤ ENNReal.ofReal (∫ u in s..t, ‖deriv γ u‖) := by
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun q ↦ ?_
  let n := q.1
  let u := q.2.1
  have hstrict : StrictMonoOn u (Set.Iic n) := q.2.2.1
  have hmem : ∀ i ∈ Set.Iic n, u i ∈ Set.Icc s t := q.2.2.2
  let p : Fin (n + 1) → ℝ := fun k ↦ u k.1
  have hp_mono : Monotone p := fun i j hij ↦
    hstrict.monotoneOn (Set.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2))
      (Set.mem_Iic.mpr (Nat.lt_succ_iff.mp j.2)) hij
  have hed : (∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))) =
      ENNReal.ofReal (∑ k : Fin n, ‖γ (p k.succ) - γ (p k.castSucc)‖) := by
    rw [← Fin.sum_univ_eq_sum_range,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [edist_dist, dist_eq_norm]
    rfl
  rw [hed]
  refine ENNReal.ofReal_le_ofReal
    ((partition_sum_le_integral_norm_deriv hγ p hp_mono).trans ?_)
  have hcont : Continuous (fun x ↦ ‖deriv γ x‖) := (hγ.continuous_deriv le_rfl).norm
  have hp0 : p 0 ∈ Set.Icc s t := hmem 0 (Set.mem_Iic.mpr (Nat.zero_le n))
  have hpn : p (Fin.last n) ∈ Set.Icc s t := hmem n (Set.mem_Iic.mpr le_rfl)
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) s (p 0))
    (hcont.intervalIntegrable (μ := volume) (p 0) (p (Fin.last n)))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) s (p (Fin.last n)))
    (hcont.intervalIntegrable (μ := volume) (p (Fin.last n)) t)
  have h1 : 0 ≤ ∫ x in s..p 0, ‖deriv γ x‖ :=
    intervalIntegral.integral_nonneg hp0.1 fun _ _ ↦ norm_nonneg _
  have h2 : 0 ≤ ∫ x in p (Fin.last n)..t, ‖deriv γ x‖ :=
    intervalIntegral.integral_nonneg hpn.2 fun _ _ ↦ norm_nonneg _
  linarith

/-- Any $C^1$ path $\gamma : \mathbb{R} \to \mathbb{R}^d$ has bounded variation on every
compact interval $[s, t]$. -/
theorem boundedVariationOn_Icc {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ContDiff ℝ 1 γ) (s t : ℝ) : BoundedVariationOn γ (Set.Icc s t) :=
  ((eVariationOn_Icc_le_ofReal_integral_norm_deriv hγ s t).trans_lt ENNReal.ofReal_lt_top).ne

private lemma oneVar_le_integral_norm_deriv {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ContDiff ℝ 1 γ) {s t : ℝ} (hst : s ≤ t) :
    oneVar γ s t ≤ ∫ u in s..t, ‖deriv γ u‖ := by
  rw [oneVar_def]
  have hle := eVariationOn_Icc_le_ofReal_integral_norm_deriv hγ s t
  have hnn : 0 ≤ ∫ u in s..t, ‖deriv γ u‖ :=
    intervalIntegral.integral_nonneg hst fun _ _ ↦ norm_nonneg _
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal hnn)

private lemma sSup_partitions_le_oneVar {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ContDiff ℝ 1 γ) {s t : ℝ} (hst : s ≤ t) :
    sSup {v : ℝ | ∃ (m : ℕ) (p : Fin (m + 1) → ℝ),
      Monotone p ∧ p 0 = s ∧ p (Fin.last m) = t ∧
        v = ∑ k : Fin m, ‖γ (p k.succ) - γ (p k.castSucc)‖} ≤ oneVar γ s t := by
  refine csSup_le (oneVar_set_nonempty γ hst) ?_
  rintro v ⟨m, p, hmono, hp0, hpm, rfl⟩
  let u : ℕ → ℝ := fun i ↦ if hi : i ≤ m then p ⟨i, Nat.lt_succ_of_le hi⟩ else t
  have hu_mono : Monotone u := by
    intro i j hij
    dsimp only [u]
    split_ifs with hi hj hj
    · exact hmono hij
    · exact hpm ▸ hmono (Fin.le_last _)
    · omega
    · exact le_rfl
  have hu_mem : ∀ i, u i ∈ Set.Icc s t := by
    intro i
    dsimp only [u]
    split_ifs with hi
    · exact ⟨hp0 ▸ hmono (Fin.zero_le _), hpm ▸ hmono (Fin.le_last _)⟩
    · exact ⟨hst, le_rfl⟩
  have hsum_edist : ENNReal.ofReal (∑ k : Fin m, ‖γ (p k.succ) - γ (p k.castSucc)‖) =
      ∑ i ∈ Finset.range m, edist (γ (u (i + 1))) (γ (u i)) := by
    rw [← Fin.sum_univ_eq_sum_range,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk0 : k.1 ≤ m := k.2.le
    have hk1 : k.1 + 1 ≤ m := k.2
    simp only [u, hk0, hk1, ↓reduceDIte, edist_dist, dist_eq_norm]
    rfl
  have hle : ENNReal.ofReal (∑ k : Fin m, ‖γ (p k.succ) - γ (p k.castSucc)‖) ≤
      eVariationOn γ (Set.Icc s t) :=
    hsum_edist ▸ eVariationOn.sum_le hu_mono hu_mem
  have hsum_nn : 0 ≤ ∑ k : Fin m, ‖γ (p k.succ) - γ (p k.castSucc)‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [oneVar_def]
  exact (ENNReal.toReal_ofReal hsum_nn) ▸ ENNReal.toReal_mono (boundedVariationOn_Icc hγ s t) hle

private lemma integral_norm_deriv_le_sSup_partitions {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ContDiff ℝ 1 γ) {s t : ℝ} (hst : s ≤ t) :
    (∫ u in s..t, ‖deriv γ u‖) ≤
      sSup {v : ℝ | ∃ (m : ℕ) (p : Fin (m + 1) → ℝ),
        Monotone p ∧ p 0 = s ∧ p (Fin.last m) = t ∧
          v = ∑ k : Fin m, ‖γ (p k.succ) - γ (p k.castSucc)‖} := by
  let S : Set ℝ := {v : ℝ | ∃ (m : ℕ) (p : Fin (m + 1) → ℝ),
    Monotone p ∧ p 0 = s ∧ p (Fin.last m) = t ∧
      v = ∑ k : Fin m, ‖γ (p k.succ) - γ (p k.castSucc)‖}
  have hbdd : BddAbove S :=
    ⟨∫ u in s..t, ‖deriv γ u‖, fun v ⟨m, p, hmono, hp0, hpm, hv⟩ ↦
      hv ▸ by simpa [hp0, hpm] using partition_sum_le_integral_norm_deriv hγ p hmono⟩
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp only [intervalIntegral.integral_same]
    exact le_csSup hbdd ⟨0, fun _ ↦ s, fun _ _ _ ↦ le_rfl, rfl, rfl, by simp⟩
  have hcont_d : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hcont_n : Continuous (fun u ↦ ‖deriv γ u‖) := hcont_d.norm
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hunif : UniformContinuousOn (deriv γ) (Set.Icc s t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont_d.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (2 * (t - s)))
    (by positivity)
  obtain ⟨m, hm_pos, hm_step⟩ : ∃ m : ℕ, 0 < m ∧ (t - s) / m < δ := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((t - s) / δ)
    refine ⟨m + 1, Nat.succ_pos m, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ_pos] at hm
    have hm1 : (m : ℝ) < (m : ℝ) + 1 := lt_add_one (m : ℝ)
    push_cast
    nlinarith
  let p : Fin (m + 1) → ℝ := fun k ↦ s + (k : ℝ) * ((t - s) / m)
  have hp_mono : Monotone p := by
    intro i j hij
    have hij' : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    have hnonneg : 0 ≤ (t - s) / m := by positivity
    dsimp [p]
    linarith [mul_le_mul_of_nonneg_right hij' hnonneg]
  have hp0 : p 0 = s := by simp [p]
  have hpm : p (Fin.last m) = t := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    dsimp [p]
    field_simp
    ring
  have hp_mem : ∀ k : Fin (m + 1), p k ∈ Set.Icc s t := fun k ↦
    ⟨hp0 ▸ hp_mono (Fin.zero_le k), hpm ▸ hp_mono (Fin.le_last k)⟩
  have hsum_int : (∫ u in s..t, ‖deriv γ u‖) =
      ∑ k : Fin m, ∫ u in p k.castSucc..p k.succ, ‖deriv γ u‖ := by
    have hsum : ∀ (n : ℕ) (q : Fin (n + 1) → ℝ),
        (∑ k : Fin n, ∫ u in q k.castSucc..q k.succ, ‖deriv γ u‖) =
          ∫ u in q 0..q (Fin.last n), ‖deriv γ u‖ := by
      intro n q
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]
        simp_rw [Fin.succ_castSucc]
        rw [ih (fun i ↦ q i.castSucc)]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hcont_n.intervalIntegrable _ _) (hcont_n.intervalIntegrable _ _)
    rw [hsum m p, hp0, hpm]
  have hstep_le : ∀ k : Fin m,
      (∫ u in p k.castSucc..p k.succ, ‖deriv γ u‖) ≤
        ‖γ (p k.succ) - γ (p k.castSucc)‖ + (ε / (t - s)) * (p k.succ - p k.castSucc) := by
    intro k
    have hsub : p k.succ - p k.castSucc = (t - s) / m := by
      dsimp [p]
      push_cast
      ring
    have hle_k : p k.castSucc ≤ p k.succ := hp_mono k.castSucc_le_succ
    have h1 : (∫ u in p k.castSucc..p k.succ, ‖deriv γ u‖) ≤
        (‖deriv γ (p k.castSucc)‖ + ε / (2 * (t - s))) * (p k.succ - p k.castSucc) := by
      refine (intervalIntegral.integral_mono_on hle_k
        (hcont_n.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        fun u hu ↦ ?_).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
      have hu_mem : u ∈ Set.Icc s t :=
        ⟨(hp_mem k.castSucc).1.trans hu.1, hu.2.trans (hp_mem k.succ).2⟩
      have hdist : dist u (p k.castSucc) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
        linarith [hu.2]
      have hnorm_diff : ‖deriv γ u - deriv γ (p k.castSucc)‖ < ε / (2 * (t - s)) :=
        hδ u hu_mem (p k.castSucc) (hp_mem k.castSucc) hdist
      have htri : ‖deriv γ u‖ ≤
          ‖deriv γ (p k.castSucc)‖ + ‖deriv γ u - deriv γ (p k.castSucc)‖ := by
        simpa [sub_add_cancel] using norm_add_le (deriv γ (p k.castSucc))
          (deriv γ u - deriv γ (p k.castSucc))
      linarith
    have h2 : ‖(p k.succ - p k.castSucc) • deriv γ (p k.castSucc)‖ ≤
        ‖γ (p k.succ) - γ (p k.castSucc)‖ + (ε / (2 * (t - s))) * (p k.succ - p k.castSucc) := by
      have hftc : γ (p k.succ) - γ (p k.castSucc) = ∫ u in p k.castSucc..p k.succ, deriv γ u :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ ↦ (hγ.differentiable one_ne_zero u).hasDerivAt)
          (hcont_d.intervalIntegrable _ _)).symm
      have hconst_int : (p k.succ - p k.castSucc) • deriv γ (p k.castSucc) =
          ∫ _ in p k.castSucc..p k.succ, deriv γ (p k.castSucc) := by
        rw [intervalIntegral.integral_const]
      have hdiff_int : (p k.succ - p k.castSucc) • deriv γ (p k.castSucc) -
          (γ (p k.succ) - γ (p k.castSucc)) =
          ∫ u in p k.castSucc..p k.succ, (deriv γ (p k.castSucc) - deriv γ u) := by
        rw [hftc, hconst_int, ← intervalIntegral.integral_sub
          (continuous_const.intervalIntegrable _ _) (hcont_d.intervalIntegrable _ _)]
      have hdiff_norm : ‖(p k.succ - p k.castSucc) • deriv γ (p k.castSucc) -
          (γ (p k.succ) - γ (p k.castSucc))‖ ≤
          (ε / (2 * (t - s))) * (p k.succ - p k.castSucc) := by
        rw [hdiff_int]
        have hbound : ∀ u ∈ Set.uIoc (p k.castSucc) (p k.succ),
            ‖deriv γ (p k.castSucc) - deriv γ u‖ ≤ ε / (2 * (t - s)) := by
          intro u hu
          rw [Set.uIoc_of_le hle_k] at hu
          have hu_mem : u ∈ Set.Icc s t :=
            ⟨(hp_mem k.castSucc).1.trans hu.1.le, hu.2.trans (hp_mem k.succ).2⟩
          have hdist : dist u (p k.castSucc) < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
            linarith [hu.2]
          rw [norm_sub_rev]
          exact (hδ u hu_mem (p k.castSucc) (hp_mem k.castSucc) hdist).le
        exact (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_eq
          (by rw [abs_of_nonneg (sub_nonneg.mpr hle_k)])
      have htri : ‖(p k.succ - p k.castSucc) • deriv γ (p k.castSucc)‖ ≤
          ‖(p k.succ - p k.castSucc) • deriv γ (p k.castSucc) -
            (γ (p k.succ) - γ (p k.castSucc))‖ +
          ‖γ (p k.succ) - γ (p k.castSucc)‖ := by
        simpa [sub_add_cancel] using norm_add_le
          ((p k.succ - p k.castSucc) • deriv γ (p k.castSucc) -
            (γ (p k.succ) - γ (p k.castSucc)))
          (γ (p k.succ) - γ (p k.castSucc))
      linarith
    have hsmul_norm : ‖(p k.succ - p k.castSucc) • deriv γ (p k.castSucc)‖ =
        ‖deriv γ (p k.castSucc)‖ * (p k.succ - p k.castSucc) := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hle_k), mul_comm]
    rw [hsmul_norm] at h2
    have hhalf : (ε / (2 * (t - s))) * (p k.succ - p k.castSucc) +
        (ε / (2 * (t - s))) * (p k.succ - p k.castSucc) =
        (ε / (t - s)) * (p k.succ - p k.castSucc) := by
      field_simp
      ring
    linarith
  have htel : (∑ k : Fin m, (p k.succ - p k.castSucc)) = t - s := by
    have htel' : ∀ (n : ℕ) (q : Fin (n + 1) → ℝ),
        (∑ k : Fin n, (q k.succ - q k.castSucc)) = q (Fin.last n) - q 0 := by
      intro n q
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]
        simp_rw [Fin.succ_castSucc]
        rw [ih (fun i ↦ q i.castSucc)]
        simp only [Fin.succ_last, Fin.castSucc_zero]
        ring
    rw [htel' m p, hp0, hpm]
  have hmem : (∑ k : Fin m, ‖γ (p k.succ) - γ (p k.castSucc)‖) ≤ sSup S :=
    le_csSup hbdd ⟨m, p, hp_mono, hp0, hpm, rfl⟩
  calc (∫ u in s..t, ‖deriv γ u‖)
      = ∑ k : Fin m, ∫ u in p k.castSucc..p k.succ, ‖deriv γ u‖ := hsum_int
    _ ≤ ∑ k : Fin m,
        (‖γ (p k.succ) - γ (p k.castSucc)‖ + (ε / (t - s)) * (p k.succ - p k.castSucc)) :=
        Finset.sum_le_sum fun k _ ↦ hstep_le k
    _ = (∑ k : Fin m, ‖γ (p k.succ) - γ (p k.castSucc)‖) +
        (ε / (t - s)) * ∑ k : Fin m, (p k.succ - p k.castSucc) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (∑ k : Fin m, ‖γ (p k.succ) - γ (p k.castSucc)‖) + ε := by
        rw [htel, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
    _ ≤ sSup S + ε := add_le_add_left hmem ε

/-- For a $C^1$ path $\gamma$ and $s \le t$, the $1$-variation $\|\gamma\|_{1,[s,t]}$ equals
$\int_s^t \|\dot{\gamma}(u)\|\,\mathrm{d}u$. -/
theorem oneVar_eq_integral_norm_deriv {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ContDiff ℝ 1 γ) {s t : ℝ} (hst : s ≤ t) :
    oneVar γ s t = ∫ u in s..t, ‖deriv γ u‖ :=
  le_antisymm (oneVar_le_integral_norm_deriv hγ hst)
    ((integral_norm_deriv_le_sSup_partitions hγ hst).trans (sSup_partitions_le_oneVar hγ hst))

/-- For a $C^1$ path $\gamma$ and $s \le t$, the $1$-variation `oneVar γ s t` agrees with the
supremum of finite partition sums $\sum_{k=0}^{m-1} \|\gamma(t_{k+1}) - \gamma(t_k)\|$ over
monotone partitions $s = t_0 \le \dots \le t_m = t$. -/
theorem oneVar_eq_sSup_partitions {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ContDiff ℝ 1 γ) {s t : ℝ} (hst : s ≤ t) :
    oneVar γ s t = sSup {v : ℝ | ∃ (m : ℕ) (p : Fin (m + 1) → ℝ),
      Monotone p ∧ p 0 = s ∧ p (Fin.last m) = t ∧
        v = ∑ k : Fin m, ‖γ (p k.succ) - γ (p k.castSucc)‖} :=
  le_antisymm
    ((oneVar_le_integral_norm_deriv hγ hst).trans (integral_norm_deriv_le_sSup_partitions hγ hst))
    (sSup_partitions_le_oneVar hγ hst)

/-- Nonnegativity of $1$-variation for $s \le t$. -/
theorem oneVar_nonneg {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    {s t : ℝ} (hst : s ≤ t) : 0 ≤ oneVar γ s t := by
  rw [oneVar_eq_integral_norm_deriv hγ hst]
  exact intervalIntegral.integral_nonneg hst fun u _ ↦ norm_nonneg _

/-- Additivity of $1$-variation on $[s, u] \cup [u, t]$ for $s \le u \le t$. -/
theorem oneVar_add {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) :
    oneVar γ s u + oneVar γ u t = oneVar γ s t := by
  rw [oneVar_eq_integral_norm_deriv hγ hsu, oneVar_eq_integral_norm_deriv hγ hut,
    oneVar_eq_integral_norm_deriv hγ (hsu.trans hut)]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((hγ.continuous_deriv le_rfl).norm.intervalIntegrable s u)
    ((hγ.continuous_deriv le_rfl).norm.intervalIntegrable u t)

private lemma abs_pathSigFin_le_integral_pow_div_factorial {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ContDiff ℝ 1 γ) :
    ∀ (n : ℕ) {s t : ℝ}, s ≤ t → ∀ (w : Fin n → Fin d),
      |pathSigFin γ n s t w| ≤ (∫ u in s..t, ‖deriv γ u‖) ^ n / (n.factorial : ℝ)
  | 0, s, t, hst, _ => by simp
  | n + 1, s, t, hst, w => by
    rw [pathSigFin_succ, ← Real.norm_eq_abs]
    let V : ℝ → ℝ := fun r ↦ ∫ u in s..r, ‖deriv γ u‖
    have hcont_n : Continuous (fun u ↦ ‖deriv γ u‖) := (hγ.continuous_deriv le_rfl).norm
    have hV_deriv : ∀ u, HasDerivAt V ‖deriv γ u‖ u := fun u ↦
      intervalIntegral.integral_hasDerivAt_right (hcont_n.intervalIntegrable s u)
        (hcont_n.stronglyMeasurableAtFilter volume (𝓝 u)) hcont_n.continuousAt
    have hpow_deriv : ∀ u,
        HasDerivAt (fun r ↦ V r ^ (n + 1) / ((n + 1).factorial : ℝ))
          (V u ^ n / (n.factorial : ℝ) * ‖deriv γ u‖) u := fun u ↦ by
      have hp := ((hV_deriv u).pow (n + 1)).div_const ((n + 1).factorial : ℝ)
      refine hp.congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp
    have hVs : V s = 0 := intervalIntegral.integral_same
    have hint_rhs : (∫ u in s..t, V u ^ n / (n.factorial : ℝ) * ‖deriv γ u‖) =
        V t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      have hc : Continuous (fun u ↦ V u ^ n / (n.factorial : ℝ) * ‖deriv γ u‖) :=
        (((intervalIntegral.continuous_primitive (fun a b ↦ hcont_n.intervalIntegrable a b) s).pow
          n).div_const _).mul hcont_n
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hpow_deriv u)
        (hc.intervalIntegrable s t), hVs, zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero]
    have hle_integrand : ∀ u ∈ Set.Icc s t,
        ‖pathSigFin γ n s u (fun i ↦ w i.castSucc) * deriv γ u (w (Fin.last n))‖ ≤
          V u ^ n / (n.factorial : ℝ) * ‖deriv γ u‖ := by
      intro u hu
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := abs_pathSigFin_le_integral_pow_div_factorial hγ n hu.1 (fun i ↦ w i.castSucc)
      have h2 : |deriv γ u (w (Fin.last n))| ≤ ‖deriv γ u‖ :=
        PiLp.norm_apply_le (deriv γ u) (w (Fin.last n))
      have hVu : 0 ≤ V u := intervalIntegral.integral_nonneg hu.1 fun x _ ↦ norm_nonneg _
      exact mul_le_mul h1 h2 (abs_nonneg _)
        (div_nonneg (pow_nonneg hVu n) (Nat.cast_nonneg _))
    have hint_lhs : ‖∫ u in s..t,
        pathSigFin γ n s u (fun i ↦ w i.castSucc) * deriv γ u (w (Fin.last n))‖ ≤
        ∫ u in s..t, ‖pathSigFin γ n s u (fun i ↦ w i.castSucc) *
          deriv γ u (w (Fin.last n))‖ :=
      intervalIntegral.norm_integral_le_integral_norm hst
    have hc1 : Continuous (fun u ↦
        ‖pathSigFin γ n s u (fun i ↦ w i.castSucc) * deriv γ u (w (Fin.last n))‖) :=
      ((continuous_pathSigFin hγ n s _).mul (continuous_coord_deriv hγ _)).norm
    have hc2 : Continuous (fun u ↦ V u ^ n / (n.factorial : ℝ) * ‖deriv γ u‖) :=
      (((intervalIntegral.continuous_primitive (fun a b ↦ hcont_n.intervalIntegrable a b) s).pow
        n).div_const _).mul hcont_n
    exact hint_lhs.trans ((intervalIntegral.integral_mono_on hst
      (hc1.intervalIntegrable s t) (hc2.intervalIntegrable s t) hle_integrand).trans_eq hint_rhs)

/-- **Factorial decay of path signature**: for any $C^1$ path $\gamma$, $s \le t$, and word $w$,
$|S^w_{s,t}(\gamma)| \le \|\gamma\|_{1,[s,t]}^{|w|} / |w|!$. -/
theorem abs_pathSig_le_factorial {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    {s t : ℝ} (hst : s ≤ t) (w : List (Fin d)) :
    |pathSig γ s t w| ≤ (oneVar γ s t) ^ w.length / (w.length.factorial : ℝ) := by
  rw [oneVar_eq_integral_norm_deriv hγ hst]
  exact abs_pathSigFin_le_integral_pow_div_factorial hγ w.length hst _

end OneVariationAndDecay

section ChenAndShuffle

variable {d : ℕ}

private lemma pathSigFin_eq_one_of_zero (γ : ℝ → EuclideanSpace ℝ (Fin d)) :
    ∀ {m : ℕ}, m = 0 → ∀ s t w, pathSigFin γ m s t w = 1 := by
  rintro _ rfl _ _ _; rfl

private lemma pathSigFin_chen {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    (k : ℕ) (s u t : ℝ) (w : Fin k → Fin d) :
    (∑ j : Fin (k + 1), pathSigFin γ j.1 s u (fun i ↦ w ⟨i.1, by omega⟩) *
        pathSigFin γ (k - j.1) u t (fun i ↦ w ⟨j.1 + i.1, by omega⟩)) =
      pathSigFin γ k s t w := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    let S := pathSigFin γ
    let g : Fin (k + 2) → ℝ → ℝ := fun j r ↦
      S j.1 s u (fun i ↦ w ⟨i.1, by omega⟩) * S (k + 1 - j.1) u r (fun i ↦ w ⟨j.1 + i.1, by omega⟩)
    let F : ℝ → ℝ := fun r ↦ (∑ j : Fin (k + 2), g j r) - S (k + 1) s r w
    have hlast_g : ∀ r, g (Fin.last (k + 1)) r = S (k + 1) s u w := fun _ ↦ by
      simp only [g, S, Fin.val_last, pathSigFin_eq_one_of_zero γ (Nat.sub_self (k + 1)), mul_one]
    have hFu : F u = 0 := by
      simp only [F]
      rw [Finset.sum_eq_single (Fin.last (k + 1)), hlast_g, sub_self]
      · intro j _ hj
        have hlt : j.1 < k + 1 :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun h ↦ hj (Fin.ext h))
        obtain ⟨m, hm⟩ : ∃ m, k + 1 - j.1 = m + 1 := ⟨k - j.1, by omega⟩
        have hz : S (k + 1 - j.1) u u (fun i ↦ w ⟨j.1 + i.1, by omega⟩) = 0 := by
          generalize_proofs hp; revert hp; rw [hm]; intro _; exact pathSigFin_self_succ ..
        simp [g, hz]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    have hderiv : ∀ r : ℝ, HasDerivAt F 0 r := fun r ↦ by
      have hterm : ∀ j : Fin (k + 1), HasDerivAt (g j.castSucc)
          (S j.1 s u (fun i ↦ w ⟨i.1, by omega⟩) *
            (S (k - j.1) u r (fun i ↦ w ⟨j.1 + i.1, by omega⟩) *
              deriv γ r (w (Fin.last k)))) r := fun j ↦ by
        have hm : k + 1 - j.1 = (k - j.1) + 1 := by omega
        have hc : Continuous (fun z ↦
            S (k - j.1) u z (fun i ↦ w ⟨j.1 + i.1, by omega⟩) *
              deriv γ z (w (Fin.last k))) :=
          (continuous_pathSigFin hγ (k - j.1) u
            (fun i ↦ w ⟨j.1 + i.1, by omega⟩)).mul
            (continuous_coord_deriv hγ (w (Fin.last k)))
        have hd0 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable u r)
          (hc.stronglyMeasurableAtFilter volume (𝓝 r)) hc.continuousAt
        have hlast : (⟨j.1 + (Fin.last (k - j.1)).1, by omega⟩ : Fin (k + 1)) = Fin.last k :=
          Fin.ext (by simp; omega)
        have hg_eq : g j.castSucc = fun z ↦ S j.1 s u (fun i ↦ w ⟨i.1, by omega⟩) *
            ∫ x in u..z, S (k - j.1) u x (fun i ↦ w ⟨j.1 + i.1, by omega⟩) *
              deriv γ x (w (Fin.last k)) := by
          ext z
          simp only [g, S, Fin.val_castSucc]
          congr 1
          have hfn : ∀ (m : ℕ) (hm' : m = (k - j.1) + 1)
              (w' : Fin m → Fin d)
              (hw' : ∀ i : Fin m, w' i = w ⟨j.1 + i.1, by omega⟩),
              pathSigFin γ m u z w' = ∫ x in u..z,
                pathSigFin γ (k - j.1) u x (fun i ↦ w ⟨j.1 + i.1, by omega⟩) *
                  deriv γ x (w (Fin.last k)) := by
            rintro _ rfl w' hw'
            rw [pathSigFin_succ]
            refine intervalIntegral.integral_congr fun x _ ↦ ?_
            have h1 : (fun i : Fin (k - j.1) ↦ w' i.castSucc) =
                fun i ↦ w ⟨j.1 + i.1, by omega⟩ := funext fun i ↦ hw' i.castSucc
            have h2 : w' (Fin.last (k - j.1)) = w (Fin.last k) := by
              rw [hw' (Fin.last (k - j.1)), hlast]
            rw [h1, h2]
          exact hfn (k + 1 - j.1) hm _ (fun _ ↦ rfl)
        rw [hg_eq]
        exact hd0.const_mul (S j.1 s u (fun i ↦ w ⟨i.1, by omega⟩))
      have hsum_hd : HasDerivAt (fun z ↦ ∑ j : Fin (k + 2), g j z)
          (S k s r (fun i ↦ w i.castSucc) * deriv γ r (w (Fin.last k))) r := by
        rw [show (fun z ↦ ∑ j : Fin (k + 2), g j z) = fun z ↦ (∑ j : Fin (k + 1), g j.castSucc z) +
              S (k + 1) s u w from funext fun z ↦ by rw [Fin.sum_univ_castSucc, hlast_g],
          show S k s r (fun i ↦ w i.castSucc) * deriv γ r (w (Fin.last k)) =
            ∑ j : Fin (k + 1), S j.1 s u (fun i ↦ w ⟨i.1, by omega⟩) *
              (S (k - j.1) u r (fun i ↦ w ⟨j.1 + i.1, by omega⟩) * deriv γ r (w (Fin.last k))) from
            by simp_rw [← mul_assoc, ← Finset.sum_mul]
               exact (congrArg (· * _) (ih r (fun i ↦ w i.castSucc))).symm]
        exact (HasDerivAt.fun_sum fun j _ ↦ hterm j).add_const _
      have hc_main : Continuous (fun z ↦
          S k s z (fun i ↦ w i.castSucc) * deriv γ z (w (Fin.last k))) :=
        (continuous_pathSigFin hγ k s (fun i ↦ w i.castSucc)).mul
          (continuous_coord_deriv hγ (w (Fin.last k)))
      have hd_main := intervalIntegral.integral_hasDerivAt_right (hc_main.intervalIntegrable s r)
        (hc_main.stronglyMeasurableAtFilter volume (𝓝 r)) hc_main.continuousAt
      have hF_eq : F = fun z ↦ (∑ j : Fin (k + 2), g j z) -
          ∫ x in s..z, S k s x (fun i ↦ w i.castSucc) * deriv γ x (w (Fin.last k)) := rfl
      rw [hF_eq]
      simpa only [sub_self] using hsum_hd.fun_sub hd_main
    exact sub_eq_zero.mp ((is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
      (fun r ↦ (hderiv r).deriv) t u).trans hFu)

/-- **Chen's identity**: $S^w_{s,t}(\gamma) = \sum_{(u,v) \in \mathrm{wordSplits}(w)}
S^u_{s,r}(\gamma) S^v_{r,t}(\gamma)$ for any $C^1$ path $\gamma$ and $s, r, t \in \mathbb{R}$. -/
theorem pathSig_chen {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    (s r t : ℝ) (w : List (Fin d)) :
    pathSig γ s t w = ((w.wordSplits).map fun p ↦ pathSig γ s r p.1 * pathSig γ r t p.2).sum := by
  rw [List.sum_map_wordSplits]
  dsimp only
  unfold pathSig
  rw [← pathSigFin_chen hγ w.length s r t (fun k ↦ w.get k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : pathSigFin γ (w.take j.1).length s r (fun k ↦ (w.take j.1).get k) =
      pathSigFin γ j.1 s r (fun i ↦ w.get ⟨i.1, by omega⟩) := by
    have hl : (w.take j.1).length = j.1 := List.length_take_of_le (by omega)
    rw [pathSigFin_cast hl s r _]
    congr 1
    ext i
    simp [List.getElem_take]
  have h2 : pathSigFin γ (w.drop j.1).length r t (fun k ↦ (w.drop j.1).get k) =
      pathSigFin γ (w.length - j.1) r t (fun i ↦ w.get ⟨j.1 + i.1, by omega⟩) := by
    have hl : (w.drop j.1).length = w.length - j.1 := List.length_drop
    rw [pathSigFin_cast hl r t _]
    congr 1
    ext i
    simp [List.getElem_drop]
  rw [h1, h2]

private lemma list_sum_map_pathSig_append {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    (s t : ℝ) (c : Fin d) (L : List (List (Fin d))) :
    (L.map (fun w ↦ pathSig γ s t (w ++ [c]))).sum =
      ∫ r in s..t, (L.map (fun w ↦ pathSig γ s r w)).sum * deriv γ r c := by
  induction L with
  | nil => simp
  | cons w tail ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_mul]
    have hc1 : Continuous (fun r ↦ pathSig γ s r w * deriv γ r c) :=
      (continuous_pathSig hγ s w).mul (continuous_coord_deriv hγ c)
    have hc2 : Continuous (fun r ↦ (tail.map (fun w' ↦ pathSig γ s r w')).sum * deriv γ r c) := by
      have hsum_cont : Continuous (fun r ↦ (tail.map (fun w' ↦ pathSig γ s r w')).sum) := by
        clear ih hc1
        induction tail with
        | nil => exact continuous_const
        | cons hd tl iht =>
          simp only [List.map_cons, List.sum_cons]
          exact (continuous_pathSig hγ s hd).add iht
      exact hsum_cont.mul (continuous_coord_deriv hγ c)
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable s t) (hc2.intervalIntegrable s t),
      pathSig_append_singleton]

/-- **Shuffle product identity**: $S^u_{s,t}(\gamma) S^v_{s,t}(\gamma) =
\sum_{w \in u \shuffle v} S^w_{s,t}(\gamma)$ for any $C^1$ path $\gamma$. -/
theorem pathSig_mul_eq_shufSum {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    (s t : ℝ) (u v : List (Fin d)) :
    pathSig γ s t u * pathSig γ s t v = List.shufSum (pathSig γ s t) u v := by
  rw [List.shufSum_def]
  induction u using List.reverseRecOn generalizing t v with
  | nil => simp
  | append_singleton u a ihu =>
    induction v using List.reverseRecOn generalizing t with
    | nil => simp
    | append_singleton v b ihv =>
      have hperm := (List.shuffleWords_append_singleton_perm u v a b).map (pathSig γ s t)
      rw [hperm.sum_eq, List.map_append, List.sum_append, List.map_map, List.map_map]
      simp only [Function.comp_def]
      rw [list_sum_map_pathSig_append hγ s t a _, list_sum_map_pathSig_append hγ s t b _]
      have hu_hd : ∀ r, HasDerivAt (fun x ↦ pathSig γ s x (u ++ [a]))
          (pathSig γ s r u * deriv γ r a) r := fun r ↦ hasDerivAt_pathSig_append hγ s r u a
      have hv_hd : ∀ r, HasDerivAt (fun x ↦ pathSig γ s x (v ++ [b]))
          (pathSig γ s r v * deriv γ r b) r := fun r ↦ hasDerivAt_pathSig_append hγ s r v b
      have hprod_hd : ∀ r, HasDerivAt
          (fun x ↦ pathSig γ s x (u ++ [a]) * pathSig γ s x (v ++ [b]))
          ((pathSig γ s r u * pathSig γ s r (v ++ [b])) * deriv γ r a +
            (pathSig γ s r (u ++ [a]) * pathSig γ s r v) * deriv γ r b) r :=
        fun r ↦ ((hu_hd r).mul (hv_hd r)).congr_deriv (by ring)
      have hc1 : Continuous (fun r ↦
          (pathSig γ s r u * pathSig γ s r (v ++ [b])) * deriv γ r a) :=
        ((continuous_pathSig hγ s u).mul (continuous_pathSig hγ s (v ++ [b]))).mul
          (continuous_coord_deriv hγ a)
      have hc2 : Continuous (fun r ↦
          (pathSig γ s r (u ++ [a]) * pathSig γ s r v) * deriv γ r b) :=
        ((continuous_pathSig hγ s (u ++ [a])).mul (continuous_pathSig hγ s v)).mul
          (continuous_coord_deriv hγ b)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hprod_hd r) ((hc1.add hc2).intervalIntegrable s t)
      have hss : pathSig γ s s (u ++ [a]) = 0 := by simp [pathSig_self]
      rw [hss, zero_mul, sub_zero,
        intervalIntegral.integral_add (hc1.intervalIntegrable s t)
          (hc2.intervalIntegrable s t)] at hftc
      rw [← hftc]
      congr 1
      · refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [ihu r (v ++ [b])]
      · refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [ihv r]

end ChenAndShuffle

section SimplexIntegral

variable {d : ℕ}

/-- The open $n$-simplex $\Delta_n[s, t] = \{s < t_0 < \dots < t_{n-1} < t\}$. -/
def simplexSet (n : ℕ) (s t : ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | (∀ k : Fin n, s < x k ∧ x k < t) ∧ StrictMono x}

theorem measurableSet_simplexSet (n : ℕ) (s t : ℝ) : MeasurableSet (simplexSet n s t) := by
  have h1 : MeasurableSet {x : Fin n → ℝ | ∀ k : Fin n, s < x k ∧ x k < t} := by
    rw [show {x : Fin n → ℝ | ∀ k : Fin n, s < x k ∧ x k < t} =
        ⋂ k : Fin n, (fun x : Fin n → ℝ ↦ x k) ⁻¹' Set.Ioo s t from by ext; simp]
    exact MeasurableSet.iInter fun k ↦ measurableSet_Ioo.preimage (measurable_pi_apply k)
  have h2 : MeasurableSet {x : Fin n → ℝ | StrictMono x} := by
    rw [show {x : Fin n → ℝ | StrictMono x} =
        ⋂ p : {p : Fin n × Fin n // p.1 < p.2},
          {x : Fin n → ℝ | x p.1.1 < x p.1.2} from by
        ext x; simp [StrictMono]]
    exact MeasurableSet.iInter fun p ↦
      measurableSet_lt (measurable_pi_apply p.1.1) (measurable_pi_apply p.1.2)
  exact h1.inter h2

private lemma mem_simplexSet_snoc_iff {n : ℕ} {s t u : ℝ} (y : Fin n → ℝ) :
    Fin.snoc (α := fun _ ↦ ℝ) y u ∈ simplexSet (n + 1) s t ↔
      u ∈ Set.Ioo s t ∧ y ∈ simplexSet n s u := by
  constructor
  · rintro ⟨hbounds, hmono⟩
    have hu : u ∈ Set.Ioo s t := by
      simpa using hbounds (Fin.last n)
    refine ⟨hu, fun k ↦ ⟨?_, ?_⟩, fun k₁ k₂ hk ↦ ?_⟩
    · simpa using (hbounds k.castSucc).1
    · simpa using hmono (Fin.castSucc_lt_last k)
    · simpa using hmono (Fin.castSucc_lt_castSucc_iff.mpr hk)
  · rintro ⟨hu, hy_bounds, hy_mono⟩
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rcases eq_or_ne i (Fin.last n) with rfl | hi
      · simpa using hu
      · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
        simp only [Fin.snoc_castSucc]
        exact ⟨(hy_bounds k).1, (hy_bounds k).2.trans hu.2⟩
    · rcases eq_or_ne i (Fin.last n) with rfl | hi <;>
        rcases eq_or_ne j (Fin.last n) with rfl | hj
      · exact (lt_irrefl _ hij).elim
      · obtain ⟨k₂, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
        exact (not_lt_of_gt (Fin.castSucc_lt_last k₂) hij).elim
      · obtain ⟨k₁, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact (hy_bounds k₁).2
      · obtain ⟨k₁, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
        obtain ⟨k₂, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
        simp only [Fin.snoc_castSucc]
        exact hy_mono (Fin.castSucc_lt_castSucc_iff.mp hij)

private lemma pathSigFin_eq_simplexIntegral {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : ContDiff ℝ 1 γ) :
    ∀ (n : ℕ) {s t : ℝ}, s ≤ t → ∀ (w : Fin n → Fin d),
      pathSigFin γ n s t w =
        ∫ x in simplexSet n s t, ∏ k : Fin n, deriv γ (x k) (w k)
  | 0, s, t, _, w => by
    have huniv : simplexSet 0 s t = Set.univ := by
      ext x
      simp [simplexSet, StrictMono]
    rw [pathSigFin_zero, huniv, Measure.restrict_univ]
    simp [Measure.real_def, volume_pi]
  | n + 1, s, t, hst, w => by
    rw [pathSigFin_succ]
    let F : (Fin (n + 1) → ℝ) → ℝ := fun x ↦ ∏ k : Fin (n + 1), deriv γ (x k) (w k)
    rw [← integral_indicator (measurableSet_simplexSet (n + 1) s t)]
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
    rw [← hmp.integral_comp']
    let G : ℝ → (Fin n → ℝ) → ℝ := fun u y ↦
      (Set.Ioo s t).indicator (fun u' ↦
        (simplexSet n s u').indicator
          (fun y' ↦ (∏ k : Fin n, deriv γ (y' k) (w k.castSucc)) *
            deriv γ u' (w (Fin.last n))) y) u
    have hpt : ∀ p : ℝ × (Fin n → ℝ),
        (simplexSet (n + 1) s t).indicator F
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm p) =
          G p.1 p.2 := by
      rintro ⟨u, y⟩
      have heq : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
          (u, y) = Fin.snoc (α := fun _ ↦ ℝ) y u := by
        ext i
        cases i using Fin.lastCases <;> simp [← Fin.succAbove_last]
      rw [heq]
      by_cases hu : u ∈ Set.Ioo s t <;> by_cases hy : y ∈ simplexSet n s u
      · have hmem : Fin.snoc (α := fun _ ↦ ℝ) y u ∈ simplexSet (n + 1) s t :=
          (mem_simplexSet_snoc_iff y).mpr ⟨hu, hy⟩
        simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hu, Set.indicator_of_mem hy, F,
          G, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      · have hnmem : Fin.snoc (α := fun _ ↦ ℝ) y u ∉ simplexSet (n + 1) s t :=
          fun h ↦ hy ((mem_simplexSet_snoc_iff y).mp h).2
        simp [hnmem, hu, hy, G]
      · have hnmem : Fin.snoc (α := fun _ ↦ ℝ) y u ∉ simplexSet (n + 1) s t :=
          fun h ↦ hu ((mem_simplexSet_snoc_iff y).mp h).1
        simp [hnmem, hu, G]
      · have hnmem : Fin.snoc (α := fun _ ↦ ℝ) y u ∉ simplexSet (n + 1) s t :=
          fun h ↦ hu ((mem_simplexSet_snoc_iff y).mp h).1
        simp [hnmem, hu, G]
    rw [integral_congr_ae (ae_of_all _ hpt)]
    have hcont_F : Continuous (fun p : ℝ × (Fin n → ℝ) ↦
        (∏ k : Fin n, deriv γ (p.2 k) (w k.castSucc)) * deriv γ p.1 (w (Fin.last n))) :=
      (continuous_finsetProd _ fun k _ ↦
        (continuous_coord_deriv hγ (w k.castSucc)).comp
          ((continuous_apply k).comp continuous_snd)).mul
        ((continuous_coord_deriv hγ (w (Fin.last n))).comp continuous_fst)
    have hint_G : Integrable (Function.uncurry G) (volume.prod volume) := by
      let f : ℝ × (Fin n → ℝ) → ℝ := fun p ↦
        (∏ k : Fin n, deriv γ (p.2 k) (w k.castSucc)) * deriv γ p.1 (w (Fin.last n))
      let K : Set (ℝ × (Fin n → ℝ)) :=
        Set.Icc s t ×ˢ Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc s t)
      let S : Set (ℝ × (Fin n → ℝ)) :=
        {q : ℝ × (Fin n → ℝ) | q.1 ∈ Set.Ioo s t ∧ q.2 ∈ simplexSet n s q.1}
      have hK : IsCompact K :=
        isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
      have hS_sub : S ⊆ K := fun ⟨u, y⟩ ⟨hu, hy⟩ ↦
        ⟨Set.Ioo_subset_Icc_self hu,
          fun k _ ↦ ⟨(hy.1 k).1.le, (hy.1 k).2.le.trans hu.2.le⟩⟩
      have hsimplex_prod : MeasurableSet {q : ℝ × (Fin n → ℝ) | q.2 ∈ simplexSet n s q.1} := by
        have h_eq' : {q : ℝ × (Fin n → ℝ) | q.2 ∈ simplexSet n s q.1} =
            {q | ∀ k : Fin n, s < q.2 k ∧ q.2 k < q.1} ∩
            {q | StrictMono q.2} := by
          ext ⟨u, y⟩
          simp [simplexSet]
        rw [h_eq']
        refine MeasurableSet.inter ?_ ?_
        · rw [show {q : ℝ × (Fin n → ℝ) | ∀ k : Fin n, s < q.2 k ∧ q.2 k < q.1} =
              ⋂ k : Fin n, ({q : ℝ × (Fin n → ℝ) | s < q.2 k} ∩
                {q : ℝ × (Fin n → ℝ) | q.2 k < q.1}) from by ext; simp]
          exact MeasurableSet.iInter fun k ↦
            (measurableSet_lt measurable_const ((measurable_pi_apply k).comp measurable_snd)).inter
              (measurableSet_lt ((measurable_pi_apply k).comp measurable_snd) measurable_fst)
        · rw [show {q : ℝ × (Fin n → ℝ) | StrictMono q.2} =
              ⋂ p : {p : Fin n × Fin n // p.1 < p.2},
                {q : ℝ × (Fin n → ℝ) | q.2 p.1.1 < q.2 p.1.2} from by
              ext q; simp [StrictMono]]
          exact MeasurableSet.iInter fun p ↦ measurableSet_lt
            ((measurable_pi_apply p.1.1).comp measurable_snd)
            ((measurable_pi_apply p.1.2).comp measurable_snd)
      have hS_meas : MeasurableSet S :=
        (measurableSet_Ioo.preimage measurable_fst).inter hsimplex_prod
      have hG_eq : Function.uncurry G = S.indicator f := by
        ext ⟨u, y⟩
        by_cases hu : u ∈ Set.Ioo s t <;> by_cases hy : y ∈ simplexSet n s u
        · have hmem : (u, y) ∈ S := ⟨hu, hy⟩
          simp only [Function.uncurry, G, f, Set.indicator_of_mem hu, Set.indicator_of_mem hy,
            Set.indicator_of_mem hmem]
        · have hnmem : (u, y) ∉ S := fun h ↦ hy h.2
          simp only [Function.uncurry, G, Set.indicator_of_mem hu, Set.indicator_of_notMem hy,
            Set.indicator_of_notMem hnmem]
        · have hnmem : (u, y) ∉ S := fun h ↦ hu h.1
          simp only [Function.uncurry, G, Set.indicator_of_notMem hu,
            Set.indicator_of_notMem hnmem]
        · have hnmem : (u, y) ∉ S := fun h ↦ hu h.1
          simp only [Function.uncurry, G, Set.indicator_of_notMem hu,
            Set.indicator_of_notMem hnmem]
      rw [hG_eq]
      exact ((hcont_F.continuousOn.integrableOn_compact hK).mono_set
        hS_sub).integrable_indicator hS_meas
    have hprod : (∫ a : ℝ × (Fin n → ℝ), G a.1 a.2 ∂(volume.prod volume)) =
        ∫ u : ℝ, ∫ y : Fin n → ℝ, G u y :=
      MeasureTheory.integral_prod (Function.uncurry G) hint_G
    rw [Measure.volume_eq_prod, hprod]
    have h_outer : (∫ u : ℝ, ∫ y : Fin n → ℝ, G u y) =
        ∫ u in Set.Ioo s t, (∫ y in simplexSet n s u,
          ∏ k : Fin n, deriv γ (y k) (w k.castSucc)) * deriv γ u (w (Fin.last n)) := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Set.Ioo s t
      · simp only [G, Set.indicator_of_mem hu, integral_indicator (measurableSet_simplexSet n s u),
          integral_mul_const]
      · simp [G, hu]
    rw [h_outer, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hst] at hu
    rw [pathSigFin_eq_simplexIntegral hγ n hu.1 (fun k ↦ w k.castSucc)]

/-- **Simplex integral representation**: for any $C^1$ path $\gamma$, $s \le t$, and word $w$,
$S^w_{s,t}(\gamma) = \int_{\Delta_{|w|}[s,t]} \prod_{k=0}^{|w|-1} \dot{\gamma}^{w_k}(t_k)$
w.r.t. Lebesgue measure. -/
theorem pathSig_eq_simplexIntegral {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    {s t : ℝ} (hst : s ≤ t) (w : List (Fin d)) :
    pathSig γ s t w =
      ∫ x in simplexSet w.length s t, ∏ k : Fin w.length, deriv γ (x k) (w.get k) :=
  pathSigFin_eq_simplexIntegral hγ w.length hst _

/-- Fubini's theorem on the $2$-simplex $\{s < u < r < t\}$:
$\int_s^t \left(\int_s^r F(u, r)\,\mathrm{d}u\right)\mathrm{d}r =
\int_s^t \left(\int_u^t F(u, r)\,\mathrm{d}r\right)\mathrm{d}u$. -/
theorem integral_simplexTwo_eq_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ → E} (hF : Continuous (Function.uncurry F)) {s t : ℝ} (hst : s ≤ t) :
    (∫ r in s..t, ∫ u in s..r, F u r) = ∫ u in s..t, ∫ r in u..t, F u r := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | s < p.2 ∧ p.2 < p.1 ∧ p.1 < t}
  let G : ℝ → ℝ → E := Function.curry (S.indicator (fun p : ℝ × ℝ ↦ F p.2 p.1))
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const))
  have hS_sub : S ⊆ Set.Icc s t ×ˢ Set.Icc s t := fun ⟨r, u⟩ ⟨hsu, hur, hrt⟩ ↦
    ⟨⟨(hsu.trans hur).le, hrt.le⟩, ⟨hsu.le, (hur.trans hrt).le⟩⟩
  have hint : Integrable (Function.uncurry G) (volume.prod volume) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ F p.2 p.1) := hF.comp continuous_swap
    exact ((hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hS_sub).integrable_indicator hS_meas
  have h_lhs : (∫ r in s..t, ∫ u in s..r, F u r) = ∫ r : ℝ, ∫ u : ℝ, G r u := by
    rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    by_cases hr : r ∈ Set.Ioo s t
    · rw [Set.indicator_of_mem hr, intervalIntegral.integral_of_le hr.1.le,
        integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Set.Ioo s r
      · have hmem : (r, u) ∈ S := ⟨hu.1, hu.2, hr.2⟩
        simp [G, hmem, hu]
      · have hnmem : (r, u) ∉ S := fun h ↦ hu ⟨h.1, h.2.1⟩
        simp [G, hnmem, hu]
    · rw [Set.indicator_of_notMem hr]
      have hzero : (fun u ↦ G r u) = 0 := by
        ext u
        have hnmem : (r, u) ∉ S := fun h ↦ hr ⟨h.1.trans h.2.1, h.2.2⟩
        simp [G, hnmem]
      simp [hzero]
  have h_rhs : (∫ u in s..t, ∫ r in u..t, F u r) = ∫ u : ℝ, ∫ r : ℝ, G r u := by
    rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ Set.Ioo s t
    · rw [Set.indicator_of_mem hu, intervalIntegral.integral_of_le hu.2.le,
        integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      by_cases hr : r ∈ Set.Ioo u t
      · have hmem : (r, u) ∈ S := ⟨hu.1, hr.1, hr.2⟩
        simp [G, hmem, hr]
      · have hnmem : (r, u) ∉ S := fun h ↦ hr ⟨h.2.1, h.2.2⟩
        simp [G, hnmem, hr]
    · rw [Set.indicator_of_notMem hu]
      have hzero : (fun r ↦ G r u) = 0 := by
        ext r
        have hnmem : (r, u) ∉ S := fun h ↦ hu ⟨h.1, h.2.1.trans h.2.2⟩
        simp [G, hnmem]
      simp [hzero]
  rw [h_lhs, h_rhs, MeasureTheory.integral_integral_swap hint]

end SimplexIntegral

section SmoothReparamAndConcat

open scoped ContDiff

variable {d : ℕ}

/-- Smooth $C^\infty$ step function $\chi : \mathbb{R} \to [0, 1]$ with $\chi(t) = 0$ for $t \le 0$
and $\chi(t) = 1$ for $t \ge 1$. -/
noncomputable def smoothStep (t : ℝ) : ℝ :=
  Real.smoothTransition t

/-- Infinitely differentiable (`ContDiff ℝ ∞`) regularity of `smoothStep`. -/
theorem contDiff_smoothStep : ContDiff ℝ ∞ smoothStep :=
  Real.smoothTransition.contDiff

@[simp]
theorem smoothStep_of_nonpos {t : ℝ} (ht : t ≤ 0) : smoothStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos ht

@[simp]
theorem smoothStep_of_one_le {t : ℝ} (ht : 1 ≤ t) : smoothStep t = 1 :=
  Real.smoothTransition.one_of_one_le ht

/-- Smooth reparametrization invariance:
$S^w_{s,t}(\gamma \circ \tau) = S^w_{\tau(s), \tau(t)}(\gamma)$
for any $C^1$ path $\gamma$ and $C^1$ time-change $\tau : \mathbb{R} \to \mathbb{R}$. -/
theorem pathSig_comp {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ : ContDiff ℝ 1 γ)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ 1 τ) (s t : ℝ) (w : List (Fin d)) :
    pathSig (γ ∘ τ) s t w = pathSig γ (τ s) (τ t) w := by
  induction w using List.reverseRecOn generalizing t with
  | nil => simp
  | append_singleton w μ ih =>
    rw [pathSig_append_singleton, pathSig_append_singleton]
    have hderiv : ∀ u, deriv (γ ∘ τ) u μ = deriv γ (τ u) μ * deriv τ u := fun u ↦ by
      have hd : HasDerivAt (γ ∘ τ) (deriv τ u • deriv γ (τ u)) u :=
        (hγ.differentiable one_ne_zero (τ u)).hasDerivAt.scomp u
          (hτ.differentiable one_ne_zero u).hasDerivAt
      rw [hd.deriv, PiLp.smul_apply, smul_eq_mul, mul_comm]
    simp_rw [ih, hderiv, ← mul_assoc]
    exact intervalIntegral.integral_comp_mul_deriv
      (fun u _ ↦ (hτ.differentiable one_ne_zero u).hasDerivAt)
      (hτ.continuous_deriv le_rfl).continuousOn
      ((continuous_pathSig hγ (τ s) w).mul (continuous_coord_deriv hγ μ))

/-- Smooth concatenation $\gamma_1|_{[a_1,b_1]} * \gamma_2|_{[a_2,b_2]}$ parametrized on $[0, 1]$,
remaining $C^\infty$ for all smooth paths $\gamma_1, \gamma_2$. -/
noncomputable def smoothConcat (γ₁ : ℝ → EuclideanSpace ℝ (Fin d)) (a₁ b₁ : ℝ)
    (γ₂ : ℝ → EuclideanSpace ℝ (Fin d)) (a₂ b₂ : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (γ₁ (a₁ + (b₁ - a₁) * smoothStep (2 * t)) - γ₁ a₁) +
    (γ₂ (a₂ + (b₂ - a₂) * smoothStep (2 * t - 1)) - γ₂ a₂)

/-- Smoothness (`ContDiff ℝ ∞`) of `smoothConcat` for smooth input paths $\gamma_1, \gamma_2$. -/
theorem contDiff_smoothConcat {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ₁ : ContDiff ℝ ∞ γ₁) (hγ₂ : ContDiff ℝ ∞ γ₂) (a₁ b₁ a₂ b₂ : ℝ) :
    ContDiff ℝ ∞ (smoothConcat γ₁ a₁ b₁ γ₂ a₂ b₂) := by
  have hs1 : ContDiff ℝ ∞ (fun t : ℝ ↦ a₁ + (b₁ - a₁) * smoothStep (2 * t)) :=
    contDiff_const.add (contDiff_const.mul
      (contDiff_smoothStep.comp (contDiff_const.mul contDiff_id)))
  have hs2 : ContDiff ℝ ∞ (fun t : ℝ ↦ a₂ + (b₂ - a₂) * smoothStep (2 * t - 1)) :=
    contDiff_const.add (contDiff_const.mul
      (contDiff_smoothStep.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  exact ((hγ₁.comp hs1).sub contDiff_const).add ((hγ₂.comp hs2).sub contDiff_const)

/-- $C^1$ regularity of `smoothConcat` for $C^1$ input paths $\gamma_1, \gamma_2$. -/
theorem contDiff_one_smoothConcat {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂) (a₁ b₁ a₂ b₂ : ℝ) :
    ContDiff ℝ 1 (smoothConcat γ₁ a₁ b₁ γ₂ a₂ b₂) := by
  have hs1 : ContDiff ℝ 1 (fun t : ℝ ↦ a₁ + (b₁ - a₁) * smoothStep (2 * t)) :=
    contDiff_const.add (contDiff_const.mul
      ((contDiff_smoothStep.of_le (by simp)).comp (contDiff_const.mul contDiff_id)))
  have hs2 : ContDiff ℝ 1 (fun t : ℝ ↦ a₂ + (b₂ - a₂) * smoothStep (2 * t - 1)) :=
    contDiff_const.add (contDiff_const.mul
      ((contDiff_smoothStep.of_le (by simp)).comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  exact ((hγ₁.comp hs1).sub contDiff_const).add ((hγ₂.comp hs2).sub contDiff_const)

private lemma pathSig_congr_uIcc {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    {s t : ℝ} (hst : s ≤ t) (heq : ∀ u ∈ Set.Icc s t, γ₁ u = γ₂ u) (w : List (Fin d)) :
    pathSig γ₁ s t w = pathSig γ₂ s t w := by
  induction w using List.reverseRecOn generalizing t with
  | nil => simp
  | append_singleton w μ ih =>
    rw [pathSig_append_singleton, pathSig_append_singleton]
    have h1 : ∀ u ∈ Set.Icc s t, pathSig γ₁ s u w = pathSig γ₂ s u w := fun u hu ↦
      ih hu.1 fun v hv ↦ heq v ⟨hv.1, hv.2.trans hu.2⟩
    have h2 : ∀ u ∈ Set.Ioo s t, deriv γ₁ u μ = deriv γ₂ u μ := fun u hu ↦ by
      have hnhds : γ₁ =ᶠ[𝓝 u] γ₂ :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hu.1 hu.2) fun v hv ↦
          heq v (Set.Ioo_subset_Icc_self hv)
      rw [hnhds.deriv_eq]
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [h1 u (Set.Ioo_subset_Icc_self hu), h2 u hu]

/-- Multiplicativity of the path signature under smooth concatenation:
$S^w_{0,1}(\gamma_1|_{[a_1,b_1]} * \gamma_2|_{[a_2,b_2]}) =
\sum_{(u,v) \in \mathrm{wordSplits}(w)} S^u_{a_1,b_1}(\gamma_1) S^v_{a_2,b_2}(\gamma_2)$. -/
theorem pathSig_smoothConcat {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂) (a₁ b₁ a₂ b₂ : ℝ) (w : List (Fin d)) :
    pathSig (smoothConcat γ₁ a₁ b₁ γ₂ a₂ b₂) 0 1 w =
      ((w.wordSplits).map fun p ↦ pathSig γ₁ a₁ b₁ p.1 * pathSig γ₂ a₂ b₂ p.2).sum := by
  have hc := contDiff_one_smoothConcat hγ₁ hγ₂ a₁ b₁ a₂ b₂
  rw [pathSig_chen hc 0 (1 / 2) 1 w]
  let τ₁ : ℝ → ℝ := fun t ↦ a₁ + (b₁ - a₁) * smoothStep (2 * t)
  let τ₂ : ℝ → ℝ := fun t ↦ a₂ + (b₂ - a₂) * smoothStep (2 * t - 1)
  have hτ₁ : ContDiff ℝ 1 τ₁ :=
    contDiff_const.add (contDiff_const.mul
      ((contDiff_smoothStep.of_le (by simp)).comp (contDiff_const.mul contDiff_id)))
  have hτ₂ : ContDiff ℝ 1 τ₂ :=
    contDiff_const.add (contDiff_const.mul
      ((contDiff_smoothStep.of_le (by simp)).comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hleft : ∀ u, pathSig (smoothConcat γ₁ a₁ b₁ γ₂ a₂ b₂) 0 (1 / 2) u = pathSig γ₁ a₁ b₁ u := by
    intro u
    have hcongr : pathSig (smoothConcat γ₁ a₁ b₁ γ₂ a₂ b₂) 0 (1 / 2) u =
        pathSig (fun t ↦ (γ₁ ∘ τ₁) t + (-γ₁ a₁)) 0 (1 / 2) u := by
      refine pathSig_congr_uIcc (by norm_num) (fun t ht ↦ ?_) u
      have hstep : smoothStep (2 * t - 1) = 0 := smoothStep_of_nonpos (by linarith [ht.2])
      dsimp [smoothConcat, τ₁]
      rw [hstep]
      simp only [mul_zero, add_zero, sub_self, sub_eq_add_neg]
    rw [hcongr, pathSig_add_const (hγ₁.comp hτ₁), pathSig_comp hγ₁ hτ₁]
    have h0 : τ₁ 0 = a₁ := by simp [τ₁]
    have hhalf : τ₁ (1 / 2) = b₁ := by simp [τ₁]
    rw [h0, hhalf]
  have hright : ∀ v, pathSig (smoothConcat γ₁ a₁ b₁ γ₂ a₂ b₂) (1 / 2) 1 v = pathSig γ₂ a₂ b₂ v := by
    intro v
    have hcongr : pathSig (smoothConcat γ₁ a₁ b₁ γ₂ a₂ b₂) (1 / 2) 1 v =
        pathSig (fun t ↦ (γ₂ ∘ τ₂) t + (γ₁ b₁ - γ₁ a₁ - γ₂ a₂)) (1 / 2) 1 v := by
      refine pathSig_congr_uIcc (by norm_num) (fun t ht ↦ ?_) v
      have hstep : smoothStep (2 * t) = 1 := smoothStep_of_one_le (by linarith [ht.1])
      dsimp [smoothConcat, τ₂]
      rw [hstep]
      simp only [mul_one, add_sub_cancel]
      abel
    rw [hcongr, pathSig_add_const (hγ₂.comp hτ₂), pathSig_comp hγ₂ hτ₂]
    have hhalf : τ₂ (1 / 2) = a₂ := by simp [τ₂]
    have h1 : τ₂ 1 = b₂ := by
      dsimp [τ₂]
      rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, smoothStep_of_one_le le_rfl]
      ring
    rw [hhalf, h1]
  simp_rw [hleft, hright]

end SmoothReparamAndConcat

end Papers.arxiv_2608_02861
