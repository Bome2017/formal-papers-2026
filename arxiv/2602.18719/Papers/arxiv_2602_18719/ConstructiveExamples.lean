module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdellah Chkifa, Matthieu Dolbeault, David
   Krieg, Mario Ullrich, "Constructive discretization and approximation in reproducing kernel
   Hilbert spaces", arXiv:2602.18719, https://arxiv.org/abs/2602.18719. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18719.ConstructiveRates
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Illustrative Examples: Christoffel Sample Complexity and Mixed Sobolev Spaces

This module formalizes Example 23 (`\label{ex:christoffel}`, lines 1337–1375) and Example 29
(`\label{ex:mixed-smoothness}`, lines 1534–1568) of `arXiv:2602.18719v1` (`arXiv:2602.18719`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2602.18719».christoffelExampleBasis`: piecewise-constant and localized
  trigonometric orthonormal system $(b_k)_{k \in \mathbb{Z} \setminus \{-m, \dots, 0\}}$ on
  $D = [0, m]$ (`CDKU.tex`, lines 1341–1347).
- `Papers.«arxiv-2602.18719».christoffelExample_christoffelDensity`,
  `Papers.«arxiv-2602.18719».christoffelExample_christoffelMeasure_eq`, and
  `Papers.«arxiv-2602.18719».christoffelExample_unitInterval_prob`: proof that the Christoffel
  density of $V_m = \mathrm{span}\{b_1, \dots, b_m\}$ is uniform equal to $1/m$ on $[0, m]$ and
  assigns probability $1/m$ to $[0, 1]$.
- `Papers.«arxiv-2602.18719».christoffelExample_algorithm_reflection_lower_bound`,
  `Papers.«arxiv-2602.18719».christoffelExample_tail_lower_bound`, and
  `Papers.«arxiv-2602.18719».christoffelExample_iid_uniform_sample_bound`: worst-case reflection
  lower bound $\Omega(1 / \max(n', \sqrt{m n'}))$ and $\Omega(m^2)$ i.i.d. Christoffel sample
  complexity (`CDKU.tex`, Example 23, lines 1353–1375).
- `Papers.«arxiv-2602.18719».hyperbolicWeight`, `Papers.«arxiv-2602.18719».trigMonomial`,
  `Papers.«arxiv-2602.18719».trigMonomial_isL2OrthonormalSystem`, and
  `Papers.«arxiv-2602.18719».trigMonomial_uniform_basis_bound`: multivariate trigonometric
  monomials ordered by hyperbolic cross weight $w_k = \prod_{i=1}^d \max\{1, |k_i|\}$ with
  $C_\eta = 1$ and $\theta = 1/2$.
- `Papers.«arxiv-2602.18719».mixedSobolev_l2_truncation_bound` and
  `Papers.«arxiv-2602.18719».mixedSobolev_sampling_recovery`: optimal constructive sampling
  recovery rate $m^{-\alpha} (\log_2 m)^{\alpha(d-1)} \|f\|_\alpha$ on periodic Sobolev spaces
  $H^\alpha_{\mathrm{mix}}$ with dominating mixed smoothness (`CDKU.tex`, Example 29,
  `\eqref{eq:order-mix}`, lines 1534–1568).

## Source correspondence

- Section 5.1 (`CDKU.tex`, Example 23 (`\label{ex:christoffel}`), lines 1337–1375):
  `christoffelExampleBasis`, `christoffelExample_christoffelDensity`,
  `christoffelExample_christoffelMeasure_eq`, `christoffelExample_unitInterval_prob`,
  `christoffelExample_algorithm_reflection_lower_bound`, `christoffelExample_tail_lower_bound`,
  `christoffelExample_iid_uniform_sample_bound`.
- Section 5.2 (`CDKU.tex`, Example 29 (`\label{ex:mixed-smoothness}`), `\eqref{eq:order-mix}`,
  lines 1534–1568): `unitCubeMeasure`, `isProbabilityMeasure_unitCubeMeasure`,
  `hyperbolicWeight`, `trigMonomial`, `trigMonomial_isL2OrthonormalSystem`,
  `trigMonomial_uniform_basis_bound`, `mixedSobolev_l2_truncation_bound`,
  `mixedSobolev_sampling_recovery`.

-/

public section

namespace Papers.arxiv_2602_18719

open Filter Finset Function MeasureTheory Metric InnerProductSpace ProbabilityTheory
open scoped BigOperators ComplexConjugate ENNReal NNReal Topology

/-! ### Example 23: Christoffel Sample Complexity Lower Bound -/

section ChristoffelExample

/-- Basis functions $(b_k)_{k \in \mathbb{Z} \setminus \{-m, \dots, 0\}}$ on $[0, m]$ in Example 23
(`CDKU.tex`, `\label{ex:christoffel}`, lines 1341–1347). -/
noncomputable def christoffelExampleBasis (m : ℕ) (k : ℤ) (x : ℝ) : ℂ :=
  if 1 ≤ k ∧ k ≤ m then
    (Set.Icc ((k - 1 : ℤ) : ℝ) (k : ℝ)).indicator (fun _ ↦ (1 : ℂ)) x
  else if (m : ℤ) < k then
    (Set.Icc (0 : ℝ) 1).indicator
      (fun t ↦ (Real.cos (2 * Real.pi * ((k - m : ℤ) : ℝ) * t) : ℂ)) x
  else if k < -(m : ℤ) then
    (Set.Icc (0 : ℝ) 1).indicator
      (fun t ↦ (Real.sin (2 * Real.pi * ((m - k : ℤ) : ℝ) * t) : ℂ)) x
  else 0

theorem christoffelExampleBasis_of_mem_Icc {m : ℕ} {k : ℤ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (x : ℝ) :
    christoffelExampleBasis m k x =
      (Set.Icc ((k - 1 : ℤ) : ℝ) (k : ℝ)).indicator (fun _ ↦ (1 : ℂ)) x := by
  simp [christoffelExampleBasis, hk1, hkm]

/-- Pointwise uniformity of the Christoffel density of $V_m = \mathrm{span}\{b_1, \dots, b_m\}$
away from the interior breakpoints $\{1, \dots, m - 1\}$ (`CDKU.tex`, line 1370). -/
theorem christoffelExample_christoffelDensity {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx0 : 0 ≤ x) (hxm : x ≤ m)
    (hnot_int : ∀ r : ℕ, 1 ≤ r → r < m → x ≠ (r : ℝ)) :
    christoffelDensity (fun j : Fin m ↦ christoffelExampleBasis m (j.1 + 1 : ℕ)) x =
      1 / (m : ℝ) := by
  have hj_eval : ∀ j : Fin m,
      ‖christoffelExampleBasis m (j.1 + 1 : ℕ) x‖ ^ 2 =
        if (j.1 : ℝ) ≤ x ∧ x ≤ (j.1 + 1 : ℝ) then 1 else 0 := by
    intro j
    have hk1 : (1 : ℤ) ≤ ((j.1 + 1 : ℕ) : ℤ) := by exact_mod_cast (Nat.succ_pos j.1)
    have hkm : ((j.1 + 1 : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast j.2
    rw [christoffelExampleBasis_of_mem_Icc hk1 hkm]
    have hlo : ((((j.1 + 1 : ℕ) : ℤ) - 1 : ℤ) : ℝ) = (j.1 : ℝ) := by push_cast; ring
    have hhi : (((j.1 + 1 : ℕ) : ℤ) : ℝ) = (j.1 : ℝ) + 1 := by push_cast; ring
    rw [hlo, hhi]
    by_cases hxI : x ∈ Set.Icc (j.1 : ℝ) ((j.1 : ℝ) + 1)
    · rw [Set.indicator_of_mem hxI]; simp [Set.mem_Icc.mp hxI]
    · rw [Set.indicator_of_notMem hxI]
      have hnot : ¬ ((j.1 : ℝ) ≤ x ∧ x ≤ (j.1 : ℝ) + 1) := fun h ↦ hxI (Set.mem_Icc.mpr h)
      simp [hnot]
  rw [christoffelDensity_def, Fintype.card_fin]
  simp_rw [hj_eval]
  by_cases hx_eq_m : x = (m : ℝ)
  · subst hx_eq_m
    let j₀ : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    have hsum1 :
        ∑ j : Fin m, (if (j.1 : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (j.1 : ℝ) + 1 then (1 : ℝ) else 0) =
        1 := by
      rw [Finset.sum_eq_single j₀]
      · have hj₀_eq : (j₀.1 : ℝ) + 1 = (m : ℝ) := by
          dsimp [j₀]; exact_mod_cast Nat.sub_add_cancel hm
        have hmem : (j₀.1 : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (j₀.1 : ℝ) + 1 :=
          ⟨by exact_mod_cast Nat.sub_le m 1, hj₀_eq.ge⟩
        simp [hmem]
      · intro j _ hne
        have hj_lt : j.1 + 1 < m := by
          have : j.1 ≠ m - 1 := fun h ↦ hne (Fin.ext h)
          omega
        have hj_lt_r : (j.1 : ℝ) + 1 < (m : ℝ) := by exact_mod_cast hj_lt
        simp [not_le_of_gt hj_lt_r]
      · intro h; exact (h (Finset.mem_univ j₀)).elim
    rw [hsum1]
  · have hx_lt_m : x < (m : ℝ) := lt_of_le_of_ne hxm hx_eq_m
    have hfl_lt : Nat.floor x < m := (Nat.floor_lt hx0).mpr hx_lt_m
    let j₀ : Fin m := ⟨Nat.floor x, hfl_lt⟩
    have hsum1 : ∑ j : Fin m, (if (j.1 : ℝ) ≤ x ∧ x ≤ (j.1 : ℝ) + 1 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single j₀]
      · have hmem : (j₀.1 : ℝ) ≤ x ∧ x ≤ (j₀.1 : ℝ) + 1 :=
          ⟨Nat.floor_le hx0, (Nat.lt_floor_add_one x).le⟩
        simp [hmem]
      · intro j _ hne
        have hj_ne : j.1 ≠ Nat.floor x := fun h ↦ hne (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hj_ne with hlt | hgt
        · have hle_fl : j.1 + 1 ≤ Nat.floor x := hlt
          have hr1 : 1 ≤ j.1 + 1 := Nat.succ_pos j.1
          have hrm : j.1 + 1 < m := lt_of_le_of_lt hle_fl hfl_lt
          have hne_x : x ≠ ((j.1 + 1 : ℕ) : ℝ) := hnot_int (j.1 + 1) hr1 hrm
          have hle_x : ((j.1 + 1 : ℕ) : ℝ) ≤ x :=
            (Nat.cast_le.mpr hle_fl).trans (Nat.floor_le hx0)
          have hlt_x : (j.1 : ℝ) + 1 < x := by
            have hcast : ((j.1 + 1 : ℕ) : ℝ) = (j.1 : ℝ) + 1 := by push_cast; ring
            rw [← hcast]
            exact lt_of_le_of_ne hle_x hne_x.symm
          simp [not_le_of_gt hlt_x]
        · have hfl_add_le : Nat.floor x + 1 ≤ j.1 := hgt
          have hx_lt_j : x < (j.1 : ℝ) :=
            (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hfl_add_le)
          simp [not_le_of_gt hx_lt_j]
      · intro h; exact (h (Finset.mem_univ j₀)).elim
    rw [hsum1]

/-- The Christoffel measure of $V_m = \mathrm{span}\{b_1, \dots, b_m\}$ on $[0, m]$ is the
uniform probability measure $\frac{1}{m}\,dx|_{[0, m]}$ (`CDKU.tex`, line 1370). -/
theorem christoffelExample_christoffelMeasure_eq {m : ℕ} (hm : 1 ≤ m) :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) m)
    let a : Fin m → ℝ → ℂ := fun j ↦ christoffelExampleBasis m (j.1 + 1 : ℕ)
    christoffelMeasure μ a = ENNReal.ofReal (1 / (m : ℝ)) • μ := by
  intro μ a
  let bad : Set ℝ := (fun r : ℕ ↦ (r : ℝ)) '' Set.Ioo 0 m
  have hbad_null : volume bad = 0 := (Set.finite_Ioo 0 m).image _ |>.measure_zero volume
  have hbad_μ : μ bad = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (le_of_eq hbad_null))
  have hae : christoffelDensity a =ᵐ[μ] fun _ ↦ 1 / (m : ℝ) := by
    have hmem_Icc : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) m :=
      ae_restrict_mem measurableSet_Icc
    have hnot_bad : ∀ᵐ x ∂μ, x ∉ bad :=
      compl_mem_ae_iff.mpr (by simpa [compl_compl] using hbad_μ)
    filter_upwards [hmem_Icc, hnot_bad] with x hx hnb
    refine christoffelExample_christoffelDensity hm hx.1 hx.2 fun r hr1 hrm hxr ↦ ?_
    exact hnb ⟨r, ⟨by omega, hrm⟩, hxr.symm⟩
  have hae_enn : (fun x ↦ ENNReal.ofReal (christoffelDensity a x)) =ᵐ[μ]
      fun _ ↦ ENNReal.ofReal (1 / (m : ℝ)) := by
    filter_upwards [hae] with x hx; rw [hx]
  rw [christoffelMeasure_def, withDensity_congr_ae hae_enn, withDensity_const]

/-- Under the Christoffel measure of $V_m$ on $[0, m]$, the interval $[0, 1]$ has probability
$1/m$ (`CDKU.tex`, lines 1370–1372). -/
theorem christoffelExample_unitInterval_prob {m : ℕ} (hm : 1 ≤ m) :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) m)
    let a : Fin m → ℝ → ℂ := fun j ↦ christoffelExampleBasis m (j.1 + 1 : ℕ)
    (christoffelMeasure μ a (Set.Icc (0 : ℝ) 1)).toReal = 1 / (m : ℝ) := by
  intro μ a
  rw [christoffelExample_christoffelMeasure_eq hm]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) m :=
    Set.Icc_subset_Icc_right (by exact_mod_cast hm)
  have hμ1 : μ (Set.Icc (0 : ℝ) 1) = 1 := by
    dsimp [μ]
    rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub, Real.volume_Icc]
    norm_num
  rw [hμ1, ENNReal.toReal_one, mul_one,
    ENNReal.toReal_ofReal (div_nonneg zero_le_one (Nat.cast_nonneg m))]

/-- Reflection lower bound (`CDKU.tex`, lines 1357–1362): for any reconstruction algorithm $A_n$
using samples at $x_1, \dots, x_n$ and any $f \in L_2([0, m])$ vanishing at $x_1, \dots, x_n$,
$\max\{\|f - A_n(f)\|_{L_2([0, m])}, \|-f - A_n(-f)\|_{L_2([0, m])}\} \ge \|f\|_{L_2([0, 1])}$. -/
theorem christoffelExample_algorithm_reflection_lower_bound {m n : ℕ} (hm : 1 ≤ m)
    (x : Fin n → ℝ) (A : (Fin n → ℂ) → ℝ → ℂ)
    (hA_mem : MemLp (A (fun _ ↦ 0)) 2 (volume.restrict (Set.Icc (0 : ℝ) m)))
    {f : ℝ → ℂ} (hf_mem : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) m)))
    (hf_zero : ∀ i : Fin n, f (x i) = 0) :
    let μ_m : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) m)
    let μ_1 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    lpNorm f 2 μ_1 ≤
      max (lpNorm (fun t ↦ f t - A (fun i ↦ f (x i)) t) 2 μ_m)
          (lpNorm (fun t ↦ (-f) t - A (fun i ↦ (-f) (x i)) t) 2 μ_m) := by
  intro μ_m μ_1
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) m :=
    Set.Icc_subset_Icc_right (by exact_mod_cast hm)
  have hμ_le : μ_1 ≤ μ_m := Measure.restrict_mono hsub le_rfl
  have hf_eq0 : (fun i : Fin n ↦ f (x i)) = fun _ ↦ 0 := funext hf_zero
  have hnegf_eq0 : (fun i : Fin n ↦ (-f) (x i)) = fun _ ↦ 0 :=
    funext fun i ↦ by simp [hf_zero i]
  rw [hf_eq0, hnegf_eq0]
  set g := A (fun _ ↦ 0)
  have h2f : (fun t ↦ (2 : ℂ) • f t) = (fun t ↦ f t - g t) - (fun t ↦ (-f) t - g t) := by
    ext t; simp only [Pi.sub_apply, Pi.neg_apply]; ring
  have hmem1 : MemLp (fun t ↦ f t - g t) 2 μ_m := hf_mem.sub hA_mem
  have hmem2 : MemLp (fun t ↦ (-f) t - g t) 2 μ_m := hf_mem.neg.sub hA_mem
  have htri : lpNorm (fun t ↦ (2 : ℂ) • f t) 2 μ_m ≤
      lpNorm (fun t ↦ f t - g t) 2 μ_m + lpNorm (fun t ↦ (-f) t - g t) 2 μ_m := by
    rw [h2f]
    have := hmem1.aestronglyMeasurable
    have := hmem2.aestronglyMeasurable
    simp only [lpNorm]
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hmem1.eLpNorm_ne_top, hmem2.eLpNorm_ne_top⟩)
      (eLpNorm_sub_le (p := 2) (μ := μ_m) one_le_two)).trans_eq
      (ENNReal.toReal_add hmem1.eLpNorm_ne_top hmem2.eLpNorm_ne_top)
  have hnorm_2f : lpNorm (fun t ↦ (2 : ℂ) • f t) 2 μ_m = 2 * lpNorm f 2 μ_m := by
    have hfn : (fun t ↦ (2 : ℂ) • f t) = (2 : ℂ) • f := rfl
    rw [hfn, lpNorm_const_smul]
    norm_num
  have hmono : lpNorm f 2 μ_1 ≤ lpNorm f 2 μ_m := by
    simp only [lpNorm]
    exact ENNReal.toReal_mono hf_mem.eLpNorm_lt_top.ne (eLpNorm_mono_measure f hμ_le)
  rw [hnorm_2f] at htri
  have hmax : lpNorm f 2 μ_m ≤
      max (lpNorm (fun t ↦ f t - g t) 2 μ_m) (lpNorm (fun t ↦ (-f) t - g t) 2 μ_m) := by
    have h1 := le_max_left (lpNorm (fun t ↦ f t - g t) 2 μ_m) (lpNorm (fun t ↦ (-f) t - g t) 2 μ_m)
    have h2 := le_max_right (lpNorm (fun t ↦ f t - g t) 2 μ_m) (lpNorm (fun t ↦ (-f) t - g t) 2 μ_m)
    linarith
  exact hmono.trans hmax

/-- Tail lower bound from Example 23 (`CDKU.tex`, lines 1365–1367): with $\lambda_0 = 1$ and
$\lambda_k = \sigma_{|k|+m}^2 = \frac{1}{(|k|+m)^2}$ for $k \neq 0$,
$\sqrt{\min\left\{\frac{\lambda_0}{2}, \frac{1}{8n'}\sum_{|k|>4n'}\lambda_k\right\}} \ge
\frac{1}{10\max(n', \sqrt{mn'})} = \Omega\left(\frac{1}{\max(n', \sqrt{mn'})}\right)$. -/
theorem christoffelExample_tail_lower_bound {m n' : ℕ} (hm : 1 ≤ m) (hn' : 1 ≤ n') :
    1 / (10 * max (n' : ℝ) (√((m : ℝ) * n'))) ≤
      √(min (1 / 2)
        ((1 / (8 * (n' : ℝ))) *
          (2 * ∑ k ∈ Finset.Icc (4 * n' + 1) (8 * n' + 2 * m + 1),
            (1 : ℝ) / ((k : ℝ) + m) ^ 2))) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn'_pos : (0 : ℝ) < n' := by positivity
  have hLHS_nn : 0 ≤ 1 / (10 * max (n' : ℝ) (√((m : ℝ) * n'))) := by positivity
  rw [← Real.sqrt_sq hLHS_nn]
  refine Real.sqrt_le_sqrt (le_min ?_ ?_)
  · have hmax_ge1 : (1 : ℝ) ≤ max (n' : ℝ) (√((m : ℝ) * n')) :=
      (by exact_mod_cast hn' : (1 : ℝ) ≤ n').trans (le_max_left _ _)
    have hden_ge2 : (2 : ℝ) ≤ (10 * max (n' : ℝ) (√((m : ℝ) * n'))) ^ 2 := by nlinarith
    rw [one_div_pow]
    exact one_div_le_one_div_of_le two_pos hden_ge2
  · let a : ℕ := 4 * n' + 1
    let b : ℕ := 8 * n' + 2 * m + 1
    have hab : a ≤ b := by dsimp [a, b]; omega
    have hterm_ge : ∀ k ∈ Finset.Icc a b,
        (1 : ℝ) / ((k : ℝ) + m + 1) - (1 : ℝ) / ((k : ℝ) + m + 2) ≤
          (1 : ℝ) / ((k : ℝ) + m) ^ 2 := by
      intro k _
      have hk_pos : (0 : ℝ) < (k : ℝ) + m := by positivity
      have hdiff : (1 : ℝ) / ((k : ℝ) + m + 1) - (1 : ℝ) / ((k : ℝ) + m + 2) =
          1 / (((k : ℝ) + m + 1) * ((k : ℝ) + m + 2)) := by
        field_simp; ring
      rw [hdiff]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hk_pos) (by nlinarith)
    have htele : ∑ k ∈ Finset.Icc a b,
          ((1 : ℝ) / ((k : ℝ) + m + 1) - (1 : ℝ) / ((k : ℝ) + m + 2)) =
        (1 : ℝ) / ((a : ℝ) + m + 1) - (1 : ℝ) / ((b : ℝ) + m + 2) := by
      have hsplit : Finset.Icc a b = (Finset.range (b + 1 - a)).image (fun i ↦ a + i) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hk; exact ⟨k - a, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩; omega
      rw [hsplit, Finset.sum_image (fun i _ j _ h ↦ by omega)]
      have hshift : ∀ i : ℕ,
          (1 : ℝ) / (((a + i : ℕ) : ℝ) + m + 1) - (1 : ℝ) / (((a + i : ℕ) : ℝ) + m + 2) =
            (1 : ℝ) / ((a : ℝ) + m + 1 + i) - (1 : ℝ) / ((a : ℝ) + m + 1 + (i + 1 : ℕ)) := by
        intro i; push_cast; ring
      simp_rw [hshift]
      rw [Finset.sum_range_sub' (fun i ↦ (1 : ℝ) / ((a : ℝ) + m + 1 + i)) (b + 1 - a)]
      have hb_cast : (a : ℝ) + m + 1 + ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + m + 2 := by
        have : a + (b + 1 - a) = b + 1 := by omega
        have hcast : ((a + (b + 1 - a) : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := congrArg Nat.cast this
        push_cast at hcast
        linarith
      rw [hb_cast, Nat.cast_zero, add_zero]
    have hsum_ge : (1 : ℝ) / ((a : ℝ) + m + 1) - (1 : ℝ) / ((b : ℝ) + m + 2) ≤
        ∑ k ∈ Finset.Icc a b, (1 : ℝ) / ((k : ℝ) + m) ^ 2 :=
      htele.symm.le.trans (Finset.sum_le_sum hterm_ge)
    have hsub_eq : (1 : ℝ) / ((a : ℝ) + m + 1) - (1 : ℝ) / ((b : ℝ) + m + 2) =
        ((b : ℝ) - (a : ℝ) + 1) / (((a : ℝ) + m + 1) * ((b : ℝ) + m + 2)) := by
      have ha_pos : (0 : ℝ) < (a : ℝ) + m + 1 := by positivity
      have hb_pos : (0 : ℝ) < (b : ℝ) + m + 2 := by positivity
      field_simp; ring
    have hba_eq : (b : ℝ) - (a : ℝ) + 1 = 4 * (n' : ℝ) + 2 * (m : ℝ) + 1 := by
      dsimp [a, b]; push_cast; ring
    have hbm_eq : (b : ℝ) + m + 2 = 8 * (n' : ℝ) + 3 * (m : ℝ) + 3 := by
      dsimp [b]; push_cast; ring
    have ham_eq : (a : ℝ) + m + 1 = 4 * (n' : ℝ) + (m : ℝ) + 2 := by
      dsimp [a]; push_cast; ring
    let M : ℝ := max (n' : ℝ) (m : ℝ)
    have hM_n' : (n' : ℝ) ≤ M := le_max_left _ _
    have hM_m : (m : ℝ) ≤ M := le_max_right _ _
    have hM_ge1 : (1 : ℝ) ≤ M := (by exact_mod_cast hn' : (1 : ℝ) ≤ n').trans hM_n'
    have hM_pos : 0 < M := by positivity
    have hratio_ge : (4 : ℝ) / (98 * M) ≤
        ((b : ℝ) - (a : ℝ) + 1) / (((a : ℝ) + m + 1) * ((b : ℝ) + m + 2)) := by
      rw [hba_eq, hbm_eq, ham_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hmax_sq : (max (n' : ℝ) (√((m : ℝ) * n'))) ^ 2 = (n' : ℝ) * M := by
      have hsq_eq : (max (n' : ℝ) (√((m : ℝ) * n'))) ^ 2 =
          max ((n' : ℝ) ^ 2) ((√((m : ℝ) * n')) ^ 2) := by
        rcases le_total (n' : ℝ) (√((m : ℝ) * n')) with h | h
        · rw [max_eq_right h, max_eq_right (sq_le_sq.mpr (by
            rwa [abs_of_nonneg hn'_pos.le, abs_of_nonneg (Real.sqrt_nonneg _)]))]
        · rw [max_eq_left h, max_eq_left (sq_le_sq.mpr (by
            rwa [abs_of_nonneg hn'_pos.le, abs_of_nonneg (Real.sqrt_nonneg _)]))]
      rw [hsq_eq, Real.sq_sqrt (by positivity), sq, mul_comm (m : ℝ) (n' : ℝ),
        ← mul_max_of_nonneg _ _ hn'_pos.le]
    have hden_sq : (10 * max (n' : ℝ) (√((m : ℝ) * n'))) ^ 2 = 100 * ((n' : ℝ) * M) := by
      rw [mul_pow, hmax_sq]; ring
    rw [one_div_pow, hden_sq]
    have hLHS_le : 1 / (100 * ((n' : ℝ) * M)) ≤
        (1 / (8 * (n' : ℝ))) * (2 * ((4 : ℝ) / (98 * M))) := by
      have hsimp : (1 / (8 * (n' : ℝ))) * (2 * ((4 : ℝ) / (98 * M))) =
          1 / (98 * ((n' : ℝ) * M)) := by field_simp; ring
      rw [hsimp]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    refine hLHS_le.trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zero_le_two) (by positivity)
    exact hratio_ge.trans (hsub_eq.symm.trans_le hsum_ge)

/-- Markov/Chebyshev concentration bound (`CDKU.tex`, lines 1370–1374): if $X_1, \dots, X_n$ are
drawn from a distribution giving probability at most $1/m$ to $[0, 1]$, then the probability that at
least $n'$ samples fall in $[0, 1]$ is at most $\frac{n}{m n'}$; thus $n' \gtrsim m$ with
probability $\ge 1/2$ requires $n \gtrsim m^2$. -/
theorem christoffelExample_iid_uniform_sample_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m n n' : ℕ} (hm : 1 ≤ m) (hn' : 1 ≤ n')
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_prob : ∀ i, P {ω | X i ω ∈ Set.Icc (0 : ℝ) 1} ≤ ENNReal.ofReal (1 / (m : ℝ))) :
    P.real {ω | (n' : ℝ) ≤ ∑ i : Fin n, (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (X i ω)} ≤
      (n : ℝ) / ((m : ℝ) * n') := by
  have hn'_pos : (0 : ℝ) < n' := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  let ind : Fin n → Ω → ℝ := fun i ω ↦ (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (X i ω)
  let S : Ω → ℝ := fun ω ↦ ∑ i : Fin n, ind i ω
  have hind_meas : ∀ i, Measurable (ind i) := fun i ↦
    (measurable_const.indicator measurableSet_Icc).comp (hX_meas i)
  have hind_int : ∀ i, Integrable (ind i) P := fun i ↦
    Integrable.of_bound (hind_meas i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp [ind]
        by_cases hω : X i ω ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hω]; norm_num
        · rw [Set.indicator_of_notMem hω]; norm_num)
  have hS_int : Integrable S P := integrable_finsetSum Finset.univ fun i _ ↦ hind_int i
  have hS_nn : 0 ≤ᵐ[P] S := Filter.Eventually.of_forall fun ω ↦
    Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hS_nn hS_int (n' : ℝ)
  have hint_S : ∫ ω, S ω ∂P ≤ (n : ℝ) / (m : ℝ) := by
    dsimp [S]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hind_int i]
    have hterm : ∀ i : Fin n, ∫ ω, ind i ω ∂P ≤ 1 / (m : ℝ) := by
      intro i
      have hset : {ω | ind i ω ≠ 0} = {ω | X i ω ∈ Set.Icc (0 : ℝ) 1} := by
        ext ω
        simp only [ind, Set.mem_ofPred_eq, ne_eq, Set.indicator_apply_eq_zero, one_ne_zero,
          imp_false, not_not]
      have hmeas_set : MeasurableSet {ω | X i ω ∈ Set.Icc (0 : ℝ) 1} :=
        (hX_meas i) measurableSet_Icc
      have heq_ind : ind i = {ω | X i ω ∈ Set.Icc (0 : ℝ) 1}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [ind, Set.indicator]
      rw [heq_ind, integral_indicator hmeas_set, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real]
      exact (ENNReal.toReal_mono (ENNReal.ofReal_ne_top) (hX_prob i)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    calc ∑ i : Fin n, ∫ ω, ind i ω ∂P
        ≤ ∑ _ : Fin n, (1 / (m : ℝ)) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (n : ℝ) / (m : ℝ) := by simp [div_eq_mul_inv]
  have hreal : (n' : ℝ) * P.real {ω | (n' : ℝ) ≤ S ω} ≤ (n : ℝ) / (m : ℝ) := by
    rw [Measure.real]
    exact hmarkov.trans hint_S
  rw [le_div_iff₀ (mul_pos hm_pos hn'_pos)]
  calc P.real {ω | (n' : ℝ) ≤ S ω} * ((m : ℝ) * n')
      = (m : ℝ) * ((n' : ℝ) * P.real {ω | (n' : ℝ) ≤ S ω}) := by ring
    _ ≤ (m : ℝ) * ((n : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left hreal hm_pos.le
    _ = (n : ℝ) := mul_div_cancel₀ _ hm_pos.ne'

end ChristoffelExample

/-! ### Example 29: Multivariate Periodic Sobolev Spaces with Dominating Mixed Smoothness -/

section MixedSmoothnessExample

/-- Product Lebesgue probability measure on $[0, 1]^d$ (`CDKU.tex`, Example 29, line 1541). -/
noncomputable def unitCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1)

instance isProbabilityMeasure_unitCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure d) := by
  have h1 : ∀ _ : Fin d, IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := fun _ ↦
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  dsimp [unitCubeMeasure]
  infer_instance

/-- Hyperbolic cross weight $w_k = \prod_{i=1}^d \max\{1, |k_i|\}$ for $k \in \mathbb{Z}^d$
(`CDKU.tex`, Example 29, line 1544). -/
def hyperbolicWeight {d : ℕ} (k : Fin d → ℤ) : ℝ :=
  ∏ i : Fin d, max 1 (|(k i : ℝ)|)

theorem one_le_hyperbolicWeight {d : ℕ} (k : Fin d → ℤ) : 1 ≤ hyperbolicWeight k := by
  dsimp [hyperbolicWeight]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact one_le_mul_of_one_le_of_one_le (le_max_left 1 _) ih

/-- $d$-variate trigonometric monomial $x \mapsto e^{2\pi i k \cdot x}$ (`CDKU.tex`, line 1549). -/
noncomputable def trigMonomial {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((k i : ℝ) * x i : ℂ))

theorem norm_trigMonomial {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    ‖trigMonomial k x‖ = 1 := by
  unfold trigMonomial
  have harg : (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin d, ((k i : ℝ) * x i : ℂ)) =
      (((2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * x i : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma continuous_trigMonomial {d : ℕ} (k : Fin d → ℤ) :
    Continuous (trigMonomial k) := by
  unfold trigMonomial
  fun_prop

private lemma memLp_trigMonomial {d : ℕ} (k : Fin d → ℤ) :
    MemLp (trigMonomial k) 2 (unitCubeMeasure d) :=
  MemLp.of_bound (continuous_trigMonomial k).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ (norm_trigMonomial k x).le)

private lemma integral_exp_two_pi_I_int (n : ℤ) :
    ∫ t in (0 : ℝ)..(1 : ℝ), Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ite_eq_right (fun h ↦ (hn h).elim)]
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ≠ 0 := by
      have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hn']
    have hprim : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt
          (fun s : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ)) /
            (2 * Real.pi * Complex.I * (n : ℂ)))
          (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi * Complex.I * (n : ℂ)) * (s : ℂ))
          (2 * Real.pi * Complex.I * (n : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
          (2 * Real.pi * Complex.I * (n : ℂ))
      have hdiv : HasDerivAt
          (fun s : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ)) /
            (2 * Real.pi * Complex.I * (n : ℂ)))
          ((Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) *
            (2 * Real.pi * Complex.I * (n : ℂ))) / (2 * Real.pi * Complex.I * (n : ℂ))) t :=
        (h1.cexp).div_const _
      rwa [mul_div_cancel_right₀ _ hc] at hdiv
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((by fun_prop : Continuous fun s : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ))).intervalIntegrable 0 1)]
    have hexp1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) =
          (n : ℤ) * (2 * Real.pi * Complex.I) := by ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [hexp1, sub_self]

private lemma integral_star_trigMonomial_mul {d : ℕ} (k k' : Fin d → ℤ) :
    ∫ x, star (trigMonomial k x) * trigMonomial k' x ∂(unitCubeMeasure d) =
      if k = k' then 1 else 0 := by
  have hprod_fn : (fun x : Fin d → ℝ ↦ star (trigMonomial k x) * trigMonomial k' x) =
      fun x ↦ ∏ i : Fin d,
        Complex.exp (2 * Real.pi * Complex.I * (((k' i - k i : ℤ) : ℝ) : ℂ) * (x i : ℂ)) := by
    ext x
    unfold trigMonomial
    have hexp_star :
        star (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ∑ i : Fin d, ((k i : ℝ) * x i : ℂ))) =
        Complex.exp (star (2 * (Real.pi : ℂ) * Complex.I *
          ∑ i : Fin d, ((k i : ℝ) * x i : ℂ))) :=
      (Complex.exp_conj _).symm
    rw [hexp_star, ← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    have hconj :
        star (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin d, ((k i : ℝ) * x i : ℂ)) =
          -(2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin d, ((k i : ℝ) * x i : ℂ)) := by
      simp_rw [Complex.star_def, map_mul, map_sum, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_ofNat]
      simp_rw [map_mul, Complex.conj_ofReal]
      ring
    rw [hconj]
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  rw [hprod_fn]
  have hpi := integral_fintype_prod_eq_prod (ι := Fin d)
    (μ := fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1))
    (f := fun (i : Fin d) (t : ℝ) ↦
      Complex.exp (2 * Real.pi * Complex.I * (((k' i - k i : ℤ) : ℝ) : ℂ) * (t : ℂ)))
  dsimp [unitCubeMeasure]
  convert hpi using 2
  have h1d : ∀ i : Fin d,
      (∫ t, Complex.exp (2 * Real.pi * Complex.I * (((k' i - k i : ℤ) : ℝ) : ℂ) * (t : ℂ))
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) = if k i = k' i then 1 else 0 := by
    intro i
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [Complex.ofReal_intCast]
    rw [integral_exp_two_pi_I_int]
    by_cases hi : k i = k' i
    · simp [hi]
    · have hsub_ne : k' i - k i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
      simp [hi, hsub_ne]
  simp_rw [h1d]
  by_cases hkk' : k = k'
  · subst hkk'; simp
  · rw [ite_eq_right (fun h ↦ (hkk' h).elim)]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, k i₀ ≠ k' i₀ := by
      by_contra h; exact hkk' (funext fun i ↦ by push Not at h; exact h i)
    have hi₀_eq : (if k i₀ = k' i₀ then (1 : ℂ) else 0) = 0 := ite_eq_right (fun h ↦ (hi₀ h).elim)
    exact (Finset.prod_eq_zero (f := fun i ↦ if k i = k' i then (1 : ℂ) else 0)
      (Finset.mem_univ i₀) hi₀_eq).symm

/-- Any injective enumeration `freq : ℕ → Fin d → ℤ` induces an $L_2([0, 1]^d)$-orthonormal
system of trigonometric monomials $\eta_r(x) = e^{2\pi i\,\mathrm{freq}(r - 1) \cdot x}$
(`CDKU.tex`, Example 29, line 1549). -/
theorem trigMonomial_isL2OrthonormalSystem {d : ℕ} {freq : ℕ → Fin d → ℤ}
    (hinj : Function.Injective freq) :
    IsL2OrthonormalSystem (unitCubeMeasure d) (fun r ↦ trigMonomial (freq (r - 1))) where
  memLp_two k _ := memLp_trigMonomial (freq (k - 1))
  integral_star_mul j k hj hk := by
    rw [integral_star_trigMonomial_mul]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [ite_eq_right (fun h ↦ (hjk h).elim)]
      refine ite_eq_right fun hfreq ↦ hjk ?_
      have hsub := hinj hfreq
      omega

/-- The trigonometric monomial system satisfies the uniform basis bound
$\sum_{r=1}^\ell |\eta_r(x)|^2 \le C_\eta^2 \ell^{2\theta}$ with $C_\eta = 1$ and $\theta = 1/2$
(`CDKU.tex`, Example 29, line 1551). -/
theorem trigMonomial_uniform_basis_bound {d : ℕ} (freq : ℕ → Fin d → ℤ) (ℓ : ℕ)
    (x : Fin d → ℝ) :
    ∑ r ∈ Finset.Icc 1 ℓ, ‖trigMonomial (freq (r - 1)) x‖ ^ 2 ≤
      (1 : ℝ) ^ 2 * (ℓ : ℝ) ^ (2 * (1 / 2 : ℝ)) := by
  simp_rw [norm_trigMonomial]
  simp only [one_pow, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one,
    one_mul]
  have h2 : (2 * (1 / 2 : ℝ)) = 1 := by ring
  rw [h2, Real.rpow_one]

/-- $L_2([0, 1]^d)$ hyperbolic-cross truncation error bound for $f \in H^\alpha_{\mathrm{mix}}$:
if $\mathrm{freq} : \mathbb{N} \to \mathbb{Z}^d$ orders frequencies by nondecreasing hyperbolic
weight $w_k$ and $w_{\mathrm{freq}(\ell)} \ge c_d \ell (\log_2 \ell)^{-(d-1)}$, then
$\|f - f_\ell\|_{L_2} \le c_d^{-\alpha} \|f\|_\alpha \ell^{-\alpha} (\log_2 \ell)^{\alpha(d-1)}$
(`CDKU.tex`, Example 29, lines 1541–1558). -/
theorem mixedSobolev_l2_truncation_bound {d : ℕ} {freq : ℕ → Fin d → ℤ}
    (_hinj : Function.Injective freq)
    (hmono : Monotone fun j ↦ hyperbolicWeight (freq j))
    {α c_d normSq : ℝ} (hα : 0 ≤ α) (hcd : 0 < c_d)
    (hcard : ∀ ℓ : ℕ, 2 ≤ ℓ →
      c_d * (ℓ : ℝ) * (Real.logb 2 (ℓ : ℝ)) ^ (-(d - 1 : ℝ)) ≤ hyperbolicWeight (freq ℓ))
    {f : (Fin d → ℝ) → ℂ} (_hf_l2 : MemLp f 2 (unitCubeMeasure d))
    (hf_parseval : ∀ ℓ : ℕ,
      lpNorm (fun x ↦ f x - orthonormalPartialSum (unitCubeMeasure d)
        (fun r ↦ trigMonomial (freq (r - 1))) ℓ f x) 2 (unitCubeMeasure d) ^ 2 ≤
      ∑' j : ℕ, ‖orthonormalCoeff (unitCubeMeasure d)
        (fun r ↦ trigMonomial (freq (r - 1))) f (ℓ + j + 1)‖ ^ 2)
    (hsob_summable : Summable fun j : ℕ ↦
      (hyperbolicWeight (freq j)) ^ (2 * α) *
        ‖orthonormalCoeff (unitCubeMeasure d)
          (fun r ↦ trigMonomial (freq (r - 1))) f (j + 1)‖ ^ 2)
    (hsob_bound : ∑' j : ℕ,
      (hyperbolicWeight (freq j)) ^ (2 * α) *
        ‖orthonormalCoeff (unitCubeMeasure d)
          (fun r ↦ trigMonomial (freq (r - 1))) f (j + 1)‖ ^ 2 ≤ normSq) :
    let η : ℕ → (Fin d → ℝ) → ℂ := fun r ↦ trigMonomial (freq (r - 1))
    ∀ ℓ : ℕ, 2 ≤ ℓ →
      lpNorm (fun x ↦ f x - orthonormalPartialSum (unitCubeMeasure d) η ℓ f x)
        2 (unitCubeMeasure d) ≤
        (c_d ^ (-α) * √normSq) * (ℓ : ℝ) ^ (-α) *
          (Real.logb 2 (ℓ : ℝ)) ^ (α * (d - 1 : ℝ)) := by
  intro η ℓ hℓ
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hℓ_ge2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hlog_ge1 : 1 ≤ Real.logb 2 (ℓ : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact (Real.logb_le_logb one_lt_two two_pos hℓ_pos).mpr hℓ_ge2
  have hlog_pos : 0 < Real.logb 2 (ℓ : ℝ) := by linarith
  have hnormSq_nn : 0 ≤ normSq :=
    (tsum_nonneg fun j ↦ by
      have hw_pos : 0 < hyperbolicWeight (freq j) :=
        zero_lt_one.trans_le (one_le_hyperbolicWeight _)
      positivity).trans hsob_bound
  have hwℓ_pos : 0 < hyperbolicWeight (freq ℓ) :=
    zero_lt_one.trans_le (one_le_hyperbolicWeight _)
  have htail_le : ∑' j : ℕ, ‖orthonormalCoeff (unitCubeMeasure d) η f (ℓ + j + 1)‖ ^ 2 ≤
      (hyperbolicWeight (freq ℓ)) ^ (-2 * α) * normSq := by
    have hterm : ∀ j : ℕ,
        ‖orthonormalCoeff (unitCubeMeasure d) η f (ℓ + j + 1)‖ ^ 2 ≤
          (hyperbolicWeight (freq ℓ)) ^ (-2 * α) *
            ((hyperbolicWeight (freq (ℓ + j))) ^ (2 * α) *
              ‖orthonormalCoeff (unitCubeMeasure d) η f (ℓ + j + 1)‖ ^ 2) := by
      intro j
      have hw_ge : hyperbolicWeight (freq ℓ) ≤ hyperbolicWeight (freq (ℓ + j)) :=
        hmono (Nat.le_add_right ℓ j)
      have hpow_ge : (hyperbolicWeight (freq ℓ)) ^ (2 * α) ≤
          (hyperbolicWeight (freq (ℓ + j))) ^ (2 * α) :=
        Real.rpow_le_rpow hwℓ_pos.le hw_ge (by positivity)
      have hcancel : (hyperbolicWeight (freq ℓ)) ^ (-2 * α) *
          (hyperbolicWeight (freq ℓ)) ^ (2 * α) = 1 := by
        rw [← Real.rpow_add hwℓ_pos]; norm_num
      calc ‖orthonormalCoeff (unitCubeMeasure d) η f (ℓ + j + 1)‖ ^ 2
          = ((hyperbolicWeight (freq ℓ)) ^ (-2 * α) * (hyperbolicWeight (freq ℓ)) ^ (2 * α)) *
              ‖orthonormalCoeff (unitCubeMeasure d) η f (ℓ + j + 1)‖ ^ 2 := by rw [hcancel, one_mul]
        _ ≤ ((hyperbolicWeight (freq ℓ)) ^ (-2 * α) *
              (hyperbolicWeight (freq (ℓ + j))) ^ (2 * α)) *
              ‖orthonormalCoeff (unitCubeMeasure d) η f (ℓ + j + 1)‖ ^ 2 := by
            gcongr
        _ = (hyperbolicWeight (freq ℓ)) ^ (-2 * α) *
              ((hyperbolicWeight (freq (ℓ + j))) ^ (2 * α) *
                ‖orthonormalCoeff (unitCubeMeasure d) η f (ℓ + j + 1)‖ ^ 2) := by ring
    have hshift_sum : Summable fun j : ℕ ↦
        (hyperbolicWeight (freq (ℓ + j))) ^ (2 * α) *
          ‖orthonormalCoeff (unitCubeMeasure d) η f (ℓ + j + 1)‖ ^ 2 := by
      have heq : (fun j : ℕ ↦
          (hyperbolicWeight (freq (ℓ + j))) ^ (2 * α) *
            ‖orthonormalCoeff (unitCubeMeasure d) η f (ℓ + j + 1)‖ ^ 2) =
          fun j ↦ (hyperbolicWeight (freq (j + ℓ))) ^ (2 * α) *
            ‖orthonormalCoeff (unitCubeMeasure d) η f ((j + ℓ) + 1)‖ ^ 2 := by
        ext j; simp [Nat.add_comm]
      rw [heq]
      exact (summable_nat_add_iff ℓ).mpr hsob_summable
    have hsum_le_full : ∑' j : ℕ,
          (hyperbolicWeight (freq (ℓ + j))) ^ (2 * α) *
            ‖orthonormalCoeff (unitCubeMeasure d) η f (ℓ + j + 1)‖ ^ 2 ≤
        ∑' j : ℕ,
          (hyperbolicWeight (freq j)) ^ (2 * α) *
            ‖orthonormalCoeff (unitCubeMeasure d) η f (j + 1)‖ ^ 2 := by
      have heq : (fun j : ℕ ↦
          (hyperbolicWeight (freq (ℓ + j))) ^ (2 * α) *
            ‖orthonormalCoeff (unitCubeMeasure d) η f (ℓ + j + 1)‖ ^ 2) =
          fun j ↦ (hyperbolicWeight (freq (j + ℓ))) ^ (2 * α) *
            ‖orthonormalCoeff (unitCubeMeasure d) η f ((j + ℓ) + 1)‖ ^ 2 := by
        ext j; simp [Nat.add_comm]
      rw [heq]
      have hsplit_sum := hsob_summable.sum_add_tsum_nat_add ℓ
      dsimp only [η]
      have hfin_nn : 0 ≤ ∑ i ∈ Finset.range ℓ,
          (hyperbolicWeight (freq i)) ^ (2 * α) *
            ‖orthonormalCoeff (unitCubeMeasure d) (fun r ↦ trigMonomial (freq (r - 1))) f
              (i + 1)‖ ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ by
          have : 0 < hyperbolicWeight (freq i) := zero_lt_one.trans_le (one_le_hyperbolicWeight _)
          positivity
      linarith
    have hshift_mul : Summable fun j : ℕ ↦
        (hyperbolicWeight (freq ℓ)) ^ (-2 * α) *
          ((hyperbolicWeight (freq (ℓ + j))) ^ (2 * α) *
            ‖orthonormalCoeff (unitCubeMeasure d) η f (ℓ + j + 1)‖ ^ 2) :=
      Summable.mul_left _ hshift_sum
    have htail_sum : Summable fun j : ℕ ↦
        ‖orthonormalCoeff (unitCubeMeasure d) η f (ℓ + j + 1)‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm hshift_mul
    calc ∑' j : ℕ, ‖orthonormalCoeff (unitCubeMeasure d) η f (ℓ + j + 1)‖ ^ 2
        ≤ ∑' j : ℕ, (hyperbolicWeight (freq ℓ)) ^ (-2 * α) *
            ((hyperbolicWeight (freq (ℓ + j))) ^ (2 * α) *
              ‖orthonormalCoeff (unitCubeMeasure d) η f (ℓ + j + 1)‖ ^ 2) :=
          Summable.tsum_le_tsum hterm htail_sum hshift_mul
      _ = (hyperbolicWeight (freq ℓ)) ^ (-2 * α) *
            ∑' j : ℕ, (hyperbolicWeight (freq (ℓ + j))) ^ (2 * α) *
              ‖orthonormalCoeff (unitCubeMeasure d) η f (ℓ + j + 1)‖ ^ 2 := tsum_mul_left
      _ ≤ (hyperbolicWeight (freq ℓ)) ^ (-2 * α) * normSq :=
          mul_le_mul_of_nonneg_left (hsum_le_full.trans hsob_bound) (by positivity)
  have hsq_le : lpNorm (fun x ↦ f x - orthonormalPartialSum (unitCubeMeasure d) η ℓ f x)
        2 (unitCubeMeasure d) ^ 2 ≤
      ((c_d ^ (-α) * √normSq) * (ℓ : ℝ) ^ (-α) *
        (Real.logb 2 (ℓ : ℝ)) ^ (α * (d - 1 : ℝ))) ^ 2 := by
    have hcard_pow : (hyperbolicWeight (freq ℓ)) ^ (-2 * α) ≤
        (c_d * (ℓ : ℝ) * (Real.logb 2 (ℓ : ℝ)) ^ (-(d - 1 : ℝ))) ^ (-2 * α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (hcard ℓ hℓ) (by linarith)
    have hdecomp : (c_d * (ℓ : ℝ) * (Real.logb 2 (ℓ : ℝ)) ^ (-(d - 1 : ℝ))) ^ (-2 * α) * normSq =
        ((c_d ^ (-α) * √normSq) * (ℓ : ℝ) ^ (-α) *
          (Real.logb 2 (ℓ : ℝ)) ^ (α * (d - 1 : ℝ))) ^ 2 := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hcd.le hℓ_pos.le,
        ← Real.rpow_mul hlog_pos.le]
      have hcd_sq : (c_d ^ (-α)) ^ 2 = c_d ^ (-2 * α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hcd.le]; congr 1; ring
      have hℓ_sq : ((ℓ : ℝ) ^ (-α)) ^ 2 = (ℓ : ℝ) ^ (-2 * α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ_pos.le]; congr 1; ring
      have hlog_sq : ((Real.logb 2 (ℓ : ℝ)) ^ (α * (d - 1 : ℝ))) ^ 2 =
          (Real.logb 2 (ℓ : ℝ)) ^ (-(d - 1 : ℝ) * (-2 * α)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; congr 1; ring
      calc c_d ^ (-2 * α) * (ℓ : ℝ) ^ (-2 * α) *
            (Real.logb 2 (ℓ : ℝ)) ^ (-(d - 1 : ℝ) * (-2 * α)) * normSq
          = (c_d ^ (-α)) ^ 2 * (√normSq) ^ 2 * ((ℓ : ℝ) ^ (-α)) ^ 2 *
              ((Real.logb 2 (ℓ : ℝ)) ^ (α * (d - 1 : ℝ))) ^ 2 := by
            rw [hcd_sq, hℓ_sq, hlog_sq, Real.sq_sqrt hnormSq_nn]; ring
        _ = ((c_d ^ (-α) * √normSq) * (ℓ : ℝ) ^ (-α) *
              (Real.logb 2 (ℓ : ℝ)) ^ (α * (d - 1 : ℝ))) ^ 2 := by ring
    exact (hf_parseval ℓ).trans (htail_le.trans
      ((mul_le_mul_of_nonneg_right hcard_pow hnormSq_nn).trans_eq hdecomp))
  have hRHS_nn : 0 ≤ (c_d ^ (-α) * √normSq) * (ℓ : ℝ) ^ (-α) *
      (Real.logb 2 (ℓ : ℝ)) ^ (α * (d - 1 : ℝ)) := by positivity
  exact (Real.le_sqrt_of_sq_le hsq_le).trans_eq (Real.sqrt_sq hRHS_nn)

/-- Example 29 (`CDKU.tex`, `\label{ex:mixed-smoothness}`, `\eqref{eq:order-mix}`,
lines 1534–1568): for periodic functions $f \in H^\alpha_{\mathrm{mix}}([0, 1]^d)$ with dominating
mixed smoothness $\alpha \ge \alpha_0 > 1/2$ ($d \ge 1$), ordering the trigonometric monomials by
their hyperbolic weight $w_k = \prod_{i=1}^d \max\{1, |k_i|\}$ yields constructive weighted
least-squares recovery from $2m$ sample points with optimal error order
$\|f - \tilde f\|_{L_2([0, 1]^d)} \lesssim m^{-\alpha} (\log_2 m)^{\alpha(d-1)} \|f\|_\alpha$. -/
theorem mixedSobolev_sampling_recovery {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    {freq : ℕ → Fin d → ℤ} (hinj : Function.Injective freq) (hfreq0 : freq 0 = 0)
    (hmono : Monotone fun j ↦ hyperbolicWeight (freq j))
    {α₀ c_d : ℝ} (hα₀ : 1 / 2 < α₀) (hcd : 0 < c_d)
    (hcard : ∀ ℓ : ℕ, 2 ≤ ℓ →
      c_d * (ℓ : ℝ) * (Real.logb 2 (ℓ : ℝ)) ^ (-(d - 1 : ℝ)) ≤ hyperbolicWeight (freq ℓ)) :
    let η : ℕ → (Fin d → ℝ) → ℂ := fun r ↦ trigMonomial (freq (r - 1))
    let V_fun : Submodule ℂ ((Fin d → ℝ) → ℂ) :=
      Submodule.span ℂ (Set.range fun i : Fin m ↦ η (i.1 + 1))
    ∃ (x : Fin (2 * m) → (Fin d → ℝ)) (w : Fin (2 * m) → ℝ),
      (∀ i, 0 < w i) ∧
      ∀ {f : (Fin d → ℝ) → ℂ} {α normSq : ℝ},
        MemLp f 2 (unitCubeMeasure d) →
        α₀ ≤ α →
        (∀ i : Fin (2 * m),
          Tendsto (fun ℓ ↦ orthonormalPartialSum (unitCubeMeasure d) η ℓ f (x i))
            atTop (𝓝 (f (x i)))) →
        (∀ ℓ : ℕ,
          lpNorm (fun x ↦ f x - orthonormalPartialSum (unitCubeMeasure d) η ℓ f x)
            2 (unitCubeMeasure d) ^ 2 ≤
          ∑' j : ℕ, ‖orthonormalCoeff (unitCubeMeasure d) η f (ℓ + j + 1)‖ ^ 2) →
        Summable (fun j : ℕ ↦
          (hyperbolicWeight (freq j)) ^ (2 * α) *
            ‖orthonormalCoeff (unitCubeMeasure d) η f (j + 1)‖ ^ 2) →
        (∑' j : ℕ,
          (hyperbolicWeight (freq j)) ^ (2 * α) *
            ‖orthonormalCoeff (unitCubeMeasure d) η f (j + 1)‖ ^ 2 ≤ normSq) →
        let t : ℝ := (α₀ + 1 / 2) / 2
        let β : ℝ := α * (d - 1 : ℝ)
        let C_H : ℝ := (2 : ℝ) ^ (t + β) *
          √(1 + ∑' j : ℕ, (2 : ℝ) ^ ((2 * t - 2 * α) * ((j + 1 : ℕ) : ℝ)) *
            ((j + 1 : ℕ) : ℝ) ^ (2 * β))
        let C_inf : ℝ := 1 * (2 : ℝ) ^ (1 / 2 + β) *
          (1 + ∑' j : ℕ, (2 : ℝ) ^ ((1 / 2 - α) * ((j + 1 : ℕ) : ℝ)) *
            ((j + 1 : ℕ) : ℝ) ^ β)
        let C : ℝ := (1 + 32 * C_H + 16 * C_inf) * (2 * α₀ / (α₀ - 1 / 2)) ^ (β + 1 / 2)
        let fTilde := weightedLeastSquares V_fun x w (fun i ↦ f (x i))
        lpNorm (fun y ↦ f y - fTilde y) 2 (unitCubeMeasure d) ≤
          (c_d ^ (-α) * √normSq) * C * (m : ℝ) ^ (-α) * (Real.logb 2 (m : ℝ)) ^ β := by
  intro η V_fun
  have hconst : ∃ c₀ : Fin m → ℂ, ∀ y : Fin d → ℝ, ∑ i : Fin m, c₀ i * η (i.1 + 1) y = 1 := by
    refine ⟨Pi.single ⟨0, by omega⟩ 1, fun y ↦ ?_⟩
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [η, hfreq0, trigMonomial]
    · intro i _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  obtain ⟨x, w, hw, hrec⟩ := constructive_sampling_recovery (μ := unitCubeMeasure d) (η := η)
    (trigMonomial_isL2OrthonormalSystem hinj) hm le_rfl hα₀ zero_le_one
    (fun ℓ _ y ↦ trigMonomial_uniform_basis_bound freq ℓ y) hconst
  refine ⟨x, w, hw, fun {f α normSq} hf_l2 hα htend hparseval hsob_sum hsob_bound ↦ ?_⟩
  have hα_pos : 0 < α := by linarith
  have hd1_nn : (0 : ℝ) ≤ (d - 1 : ℝ) := sub_nonneg.mpr (by exact_mod_cast hd)
  have hβ_nn : 0 ≤ α * (d - 1 : ℝ) := mul_nonneg hα_pos.le hd1_nn
  have hCf_nn : 0 ≤ c_d ^ (-α) * √normSq := by positivity
  have hL2 := mixedSobolev_l2_truncation_bound hinj hmono hα_pos.le hcd hcard
    hf_l2 hparseval hsob_sum hsob_bound
  have hrec' := hrec hf_l2 hα hβ_nn hCf_nn hL2 htend
  dsimp only at hrec' ⊢
  have hexp_eq : -2 * (α - (α₀ + 1 / 2) / 2) = 2 * ((α₀ + 1 / 2) / 2) - 2 * α := by ring
  rwa [hexp_eq] at hrec'

end MixedSmoothnessExample

end Papers.arxiv_2602_18719
