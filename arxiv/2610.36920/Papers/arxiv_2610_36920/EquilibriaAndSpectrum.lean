module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin R Nelson, Jonathan J Crofts,
   "Exploring Neural Dynamics with Time Delays: A Numerical and Bifurcation Analysis Approach",
   arXiv:2610.36920 (v1), https://arxiv.org/abs/2610.36920v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36920.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import PaperLib.Dynamics.FixedPoints.EuclideanDegree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equilibria, Linearisation, and Characteristic Factorization for the Wilson--Cowan Model

Existence and uniqueness of equilibria, explicit Fréchet linearisation of the delayed
Wilson--Cowan vector field, eigenvector decomposition in the symmetric case, and factorization of
the two-dimensional characteristic quasi-polynomial into scalar modes for Martin R. Nelson and
Jonathan J. Crofts, *Exploring Neural Dynamics with Time Delays: A Numerical and Bifurcation
Analysis Approach* (`arXiv:2610.36920v1`, Section 3.1 and Remark 3.1).

## Main declarations

* `Papers.arxiv_2610_36920.isWCEquilibrium_diag_iff`,
  `Papers.arxiv_2610_36920.exists_symm_isWCEquilibrium`:
  existence of a symmetric equilibrium `(u*, u*) ∈ (0, 1)^2` via the intermediate value theorem.
* `Papers.arxiv_2610_36920.existsUnique_isWCEquilibrium_of_symmetric_nonpos`,
  `Papers.arxiv_2610_36920.existsUnique_isWCEquilibrium_richParams`:
  global uniqueness of the equilibrium in the dissipative symmetric regime (`a + b ≤ 0`,
  `a - b ≤ 0`), covering `richParams`.
* `Papers.arxiv_2610_36920.exists_isWCEquilibrium`:
  existence of an interior equilibrium `(u*, v*) ∈ (0, 1)^2` for arbitrary `WCParams` via the
  two-dimensional fixed-point index on `(0, 1)^2`.
* `Papers.arxiv_2610_36920.existsUnique_isWCEquilibrium_gentleParams`:
  uniqueness of the equilibrium for the nonsymmetric `gentleParams` benchmark.
* `Papers.arxiv_2610_36920.contDiff_wcRHS`, `Papers.arxiv_2610_36920.wcLinearizedCLM`,
  `Papers.arxiv_2610_36920.hasFDerivAt_wcRHS_at_equilibrium`:
  smoothness and Fréchet linearisation `DF = -I_2`, `DF_τ` at an equilibrium.
* `Papers.arxiv_2610_36920.wcJacDelay_mulVec_inPhase`,
  `Papers.arxiv_2610_36920.wcJacDelay_mulVec_antiPhase`,
  `Papers.arxiv_2610_36920.delayCharQuasipoly_symmetric_eq_mul`,
  `Papers.arxiv_2610_36920.delayCharQuasipoly_wcJac0Real_eq_mul`,
  `Papers.arxiv_2610_36920.exists_eigenvalues_fin_two`:
  in-phase / anti-phase eigenvectors, scalar characteristic factorization
  `\eqref{eqn:scalarchar}`, and its general `2 × 2` counterpart (`Remark 3.1`).

## Source correspondence

* `DDEsSIAMRev.tex`: Section 3.1 (`\label{sec:WCHopf}`,
  lines 230--243, Equation `\eqref{eqn:scalarchar}`) and Remark 3.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36920

/-! ### Equilibrium Existence and Uniqueness -/

/-- For symmetric parameters `a = d`, `b = c`, `P = Q`, a diagonal pair `(uStar, uStar)` is a
Wilson--Cowan equilibrium if and only if `uStar = f((a + b) uStar + P)`. -/
theorem isWCEquilibrium_diag_iff {p : WCParams} (hp : p.IsSymmetric) (uStar : ℝ) :
    IsWCEquilibrium p uStar uStar ↔ uStar = wcSigmoid p.β ((p.a + p.b) * uStar + p.P) := by
  rw [isWCEquilibrium_def, WCParams.isSymmetric_def] at *
  rcases hp with ⟨had, hbc, hPQ⟩
  have harg1 : p.a * uStar + p.b * uStar + p.P = (p.a + p.b) * uStar + p.P := by ring
  have harg2 : p.c * uStar + p.d * uStar + p.Q = (p.a + p.b) * uStar + p.P := by
    rw [← had, ← hbc, ← hPQ]
    ring
  rw [harg1, harg2, and_self]

/-- In the symmetric case `a = d`, `b = c`, `P = Q`, there exists a symmetric equilibrium
`(u*, u*)` with `u* ∈ (0, 1)`, proved via the intermediate value theorem applied to
`g(u) = f((a + b) u + P) - u` on `[0, 1]`. -/
theorem exists_symm_isWCEquilibrium (p : WCParams) (hp : p.IsSymmetric) :
    ∃ uStar ∈ Set.Ioo (0 : ℝ) 1, IsWCEquilibrium p uStar uStar := by
  let g : ℝ → ℝ := fun u ↦ wcSigmoid p.β ((p.a + p.b) * u + p.P) - u
  have hg_cont : Continuous g :=
    ((continuous_wcSigmoid p.β).comp (by fun_prop)).sub continuous_id
  have hg0 : 0 < g 0 := by
    simp only [g, mul_zero, zero_add, sub_zero]
    exact wcSigmoid_pos p.β p.P
  have hg1 : g 1 < 0 := by
    simp only [g, mul_one, sub_neg]
    exact wcSigmoid_lt_one p.β (p.a + p.b + p.P)
  have hmem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨le_of_lt hg1, le_of_lt hg0⟩
  obtain ⟨uStar, hu_icc, hu_zero⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
    hg_cont.continuousOn hmem
  have hu_ne0 : uStar ≠ 0 := by
    rintro rfl
    linarith
  have hu_ne1 : uStar ≠ 1 := by
    rintro rfl
    linarith
  have hu_ioo : uStar ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hu_icc.1 hu_ne0.symm, lt_of_le_of_ne hu_icc.2 hu_ne1⟩
  have heq_u : uStar = wcSigmoid p.β ((p.a + p.b) * uStar + p.P) := by
    dsimp only [g] at hu_zero
    linarith
  exact ⟨uStar, hu_ioo, (isWCEquilibrium_diag_iff hp uStar).mpr heq_u⟩

private lemma wcSigmoid_monotone {β : ℝ} (hβ : 0 ≤ β) : Monotone (wcSigmoid β) := by
  intro x y hxy
  rw [wcSigmoid_def, wcSigmoid_def]
  exact Real.sigmoid_monotone (mul_le_mul_of_nonneg_left hxy hβ)

/-- When `p` is symmetric with `0 ≤ β`, `a + b ≤ 0`, and `a - b ≤ 0`, every equilibrium lies on the
diagonal `u* = v*` and the equilibrium `(u*, v*)` is unique. -/
theorem existsUnique_isWCEquilibrium_of_symmetric_nonpos (p : WCParams) (hp : p.IsSymmetric)
    (hβ : 0 ≤ p.β) (hab_sum : p.a + p.b ≤ 0) (hab_diff : p.a - p.b ≤ 0) :
    ∃! uv : ℝ × ℝ, IsWCEquilibrium p uv.1 uv.2 := by
  have hmono := wcSigmoid_monotone hβ
  have hsym : p.a = p.d ∧ p.b = p.c ∧ p.P = p.Q := (WCParams.isSymmetric_def p).mp hp
  have hdiag : ∀ {u v : ℝ}, IsWCEquilibrium p u v → u = v := by
    intro u v huv_eq
    obtain ⟨hu, hv⟩ := (isWCEquilibrium_def p u v).mp huv_eq
    rcases hsym with ⟨had, hbc, hPQ⟩
    by_cases huv : v < u
    · have harg : p.a * u + p.b * v + p.P ≤ p.c * u + p.d * v + p.Q := by
        rw [← had, ← hbc, ← hPQ]
        nlinarith
      have hle : u ≤ v := by
        calc u = wcSigmoid p.β (p.a * u + p.b * v + p.P) := hu
          _ ≤ wcSigmoid p.β (p.c * u + p.d * v + p.Q) := hmono harg
          _ = v := hv.symm
      linarith
    · by_cases hvu : u < v
      · have harg : p.c * u + p.d * v + p.Q ≤ p.a * u + p.b * v + p.P := by
          rw [← had, ← hbc, ← hPQ]
          nlinarith
        have hle : v ≤ u := by
          calc v = wcSigmoid p.β (p.c * u + p.d * v + p.Q) := hv
            _ ≤ wcSigmoid p.β (p.a * u + p.b * v + p.P) := hmono harg
            _ = u := hu.symm
        linarith
      · linarith
  obtain ⟨uStar, _, huStar⟩ := exists_symm_isWCEquilibrium p hp
  refine ⟨(uStar, uStar), huStar, ?_⟩
  rintro ⟨u, v⟩ huv
  have heq_uv : u = v := hdiag huv
  subst heq_uv
  have hu1 : u = wcSigmoid p.β ((p.a + p.b) * u + p.P) :=
    (isWCEquilibrium_diag_iff hp u).mp huv
  have hu2 : uStar = wcSigmoid p.β ((p.a + p.b) * uStar + p.P) :=
    (isWCEquilibrium_diag_iff hp uStar).mp huStar
  have hu_eq : u = uStar := by
    by_cases hlt : u < uStar
    · have harg : (p.a + p.b) * uStar + p.P ≤ (p.a + p.b) * u + p.P := by nlinarith
      have hle : uStar ≤ u := by
        calc uStar = wcSigmoid p.β ((p.a + p.b) * uStar + p.P) := hu2
          _ ≤ wcSigmoid p.β ((p.a + p.b) * u + p.P) := hmono harg
          _ = u := hu1.symm
      linarith
    · by_cases hgt : uStar < u
      · have harg : (p.a + p.b) * u + p.P ≤ (p.a + p.b) * uStar + p.P := by nlinarith
        have hle : u ≤ uStar := by
          calc u = wcSigmoid p.β ((p.a + p.b) * u + p.P) := hu1
            _ ≤ wcSigmoid p.β ((p.a + p.b) * uStar + p.P) := hmono harg
            _ = uStar := hu2.symm
        linarith
      · linarith
  subst hu_eq
  rfl

/-- The benchmark parameter set `richParams` (`a = d = -6`, `b = c = 2.5`, `P = Q = 0.2`, `β = 60`)
admits a unique Wilson--Cowan equilibrium. -/
theorem existsUnique_isWCEquilibrium_richParams :
    ∃! uv : ℝ × ℝ, IsWCEquilibrium richParams uv.1 uv.2 :=
  existsUnique_isWCEquilibrium_of_symmetric_nonpos richParams richParams_isSymmetric
    (by norm_num) (by norm_num) (by norm_num)

/-- For arbitrary `WCParams`, there exists at least one interior equilibrium
`(u*, v*) ∈ (0, 1) × (0, 1)`, proved via homotopy invariance of the two-dimensional fixed-point
index on `(0, 1)^2`. -/
theorem exists_isWCEquilibrium (p : WCParams) :
    ∃ uStar ∈ Set.Ioo (0 : ℝ) 1, ∃ vStar ∈ Set.Ioo (0 : ℝ) 1, IsWCEquilibrium p uStar vStar := by
  let U : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1)
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hU_cl : closure U = Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    rw [closure_pi_set]
    ext x
    simp [closure_Ioo zero_ne_one]
  have hU_cl_compact : IsCompact (closure U) := by
    rw [hU_cl]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  let Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦
    if i = 0 then wcSigmoid p.β (p.a * x 0 + p.b * x 1 + p.P)
    else wcSigmoid p.β (p.c * x 0 + p.d * x 1 + p.Q)
  have hΦ_cont : Continuous Φ := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (continuous_wcSigmoid p.β).comp (by fun_prop)
    · exact (continuous_wcSigmoid p.β).comp (by fun_prop)
  have hΦ_mem : ∀ x : Fin 2 → ℝ, Φ x ∈ U := by
    intro x i _
    fin_cases i
    · simpa [Φ] using ⟨wcSigmoid_pos _ _, wcSigmoid_lt_one _ _⟩
    · simpa [Φ] using ⟨wcSigmoid_pos _ _, wcSigmoid_lt_one _ _⟩
  let c : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hc_mem : c ∈ U := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  let H : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t x ↦ (1 - t) • c + t • Φ x
  have hH_cont : Continuous (fun q : ℝ × (Fin 2 → ℝ) ↦ H q.1 q.2) :=
    ((continuous_const.sub continuous_fst).smul continuous_const).add
      (continuous_fst.smul (hΦ_cont.comp continuous_snd))
  have hH_mem : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ∀ x : Fin 2 → ℝ, H t x ∈ U := by
    intro t ht x i _
    have hci : c i = 1 / 2 := rfl
    have hΦi := hΦ_mem x i (Set.mem_univ i)
    simp only [H, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hci, Set.mem_Ioo] at hΦi ⊢
    exact ⟨by nlinarith [ht.1, ht.2, hΦi.1, hΦi.2], by nlinarith [ht.1, ht.2, hΦi.1, hΦi.2]⟩
  have hH_adm : Dynamics.IsIterateAdmissibleHomotopy 1 H U := by
    refine ⟨hU_open, ?_, ?_, ?_⟩
    · simpa only [Function.iterate_one] using hH_cont.continuousOn
    · rintro ⟨t, x⟩ ⟨ht, _, hx_fix⟩
      rw [Function.iterate_one] at hx_fix
      exact ⟨ht, hx_fix ▸ hH_mem ht x⟩
    · have hsub : Dynamics.homotopyIterateFixedLocus 1 H U =
          (Set.Icc (0 : ℝ) 1 ×ˢ closure U) ∩
            {q : ℝ × (Fin 2 → ℝ) | H q.1 q.2 = q.2} := by
        ext ⟨t, x⟩
        simp only [Dynamics.mem_homotopyIterateFixedLocus, Function.iterate_one, Set.mem_inter_iff,
          Set.mem_prod, Set.mem_ofPred_eq]
        tauto
      rw [hsub]
      exact (isCompact_Icc.prod hU_cl_compact).of_isClosed_subset
        ((isCompact_Icc.prod hU_cl_compact).isClosed.inter (isClosed_eq hH_cont continuous_snd))
        Set.inter_subset_left
  have hidx_hom : Dynamics.fixedPointIndex (H 0) U = Dynamics.fixedPointIndex (H 1) U :=
    Dynamics.FixedPointIndexTheory.homotopy_invariant hH_adm
  have hH0 : H 0 = fun _ ↦ c := by
    ext x i
    simp [H]
  have hH1 : H 1 = Φ := by
    ext x i
    simp [H]
  have hidx_one : Dynamics.fixedPointIndex Φ U = 1 := by
    rw [← hH1, ← hidx_hom, hH0]
    exact Dynamics.FixedPointIndexTheory.norm_in hU_open hc_mem
  have hne_empty : (Function.fixedPoints Φ ∩ U).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    have hzero := (Dynamics.instIsFixedPointIndex (X := Fin 2 → ℝ)).apply_eq_zero_of_disjoint
      hH_adm.at_one (hH1.symm ▸ hemp)
    rw [hH1, hidx_one] at hzero
    exact one_ne_zero hzero
  obtain ⟨xStar, hx_fix, hx_mem⟩ := hne_empty
  have hx0 : xStar 0 ∈ Set.Ioo (0 : ℝ) 1 := hx_mem 0 (Set.mem_univ 0)
  have hx1 : xStar 1 ∈ Set.Ioo (0 : ℝ) 1 := hx_mem 1 (Set.mem_univ 1)
  refine ⟨xStar 0, hx0, xStar 1, hx1, ?_⟩
  rw [isWCEquilibrium_def]
  have h0 := congr_fun hx_fix 0
  have h1 := congr_fun hx_fix 1
  simp only [Φ, ↓reduceIte, one_ne_zero] at h0 h1
  exact ⟨h0.symm, h1.symm⟩

private noncomputable def gentleReducedFn (v : ℝ) : ℝ :=
  wcSigmoid 1 (Real.log (v / (1 - v)) - 12 * v + 2) -
    (Real.log (v / (1 - v)) - 2 * v + 4) / 10

private lemma gentleParams_eq_iff_reduced {u v : ℝ} :
    IsWCEquilibrium gentleParams u v ↔
      v ∈ Set.Ioo (0 : ℝ) 1 ∧
        u = (Real.log (v / (1 - v)) - 2 * v + 4) / 10 ∧
        gentleReducedFn v = 0 := by
  rw [isWCEquilibrium_def]
  simp only [gentleParams_a, gentleParams_b, gentleParams_c, gentleParams_d,
    gentleParams_P, gentleParams_Q, gentleParams_β]
  constructor
  · rintro ⟨hu, hv⟩
    have hv_pos : 0 < v := hv ▸ wcSigmoid_pos 1 _
    have hv_lt : v < 1 := hv ▸ wcSigmoid_lt_one 1 _
    have h1v_pos : 0 < 1 - v := sub_pos.mpr hv_lt
    have hpos : 0 < 1 + Real.exp (-1 * (10 * u + 2 * v + -4)) := by positivity
    have hv_prod : v + v * Real.exp (-1 * (10 * u + 2 * v + -4)) = 1 := by
      have hv' := hv
      rw [wcSigmoid_eq] at hv'
      field_simp [ne_of_gt hpos] at hv'
      have harg_eq : -1 * (10 * u + 2 * v + -4) = -(10 * u + v * 2 + -4) := by ring
      rw [harg_eq]
      linear_combination hv'
    have hexp_neg : Real.exp (-(10 * u + 2 * v - 4)) = (1 - v) / v := by
      have hneg1 : -(10 * u + 2 * v - 4) = -1 * (10 * u + 2 * v + -4) := by ring
      rw [hneg1, eq_div_iff (ne_of_gt hv_pos)]
      linear_combination hv_prod
    have hexp : v / (1 - v) = Real.exp (10 * u + 2 * v - 4) := by
      rw [← inv_inv (Real.exp (10 * u + 2 * v - 4)), ← Real.exp_neg, hexp_neg, inv_div]
    have hlog : Real.log (v / (1 - v)) = 10 * u + 2 * v - 4 := by
      rw [hexp, Real.log_exp]
    have hu_eq : u = (Real.log (v / (1 - v)) - 2 * v + 4) / 10 := by linarith
    have harg : 10 * u + -10 * v + -2 = Real.log (v / (1 - v)) - 12 * v + 2 := by linarith
    refine ⟨⟨hv_pos, hv_lt⟩, hu_eq, ?_⟩
    dsimp only [gentleReducedFn]
    rw [← hu_eq, ← harg, ← hu, sub_self]
  · rintro ⟨hv_mem, hu_eq, hred⟩
    have hv_pos : 0 < v := hv_mem.1
    have hv_lt : v < 1 := hv_mem.2
    have h1v_pos : 0 < 1 - v := sub_pos.mpr hv_lt
    have hlog : Real.log (v / (1 - v)) = 10 * u + 2 * v - 4 := by linarith
    have hexp : Real.exp (10 * u + 2 * v + -4) = v / (1 - v) := by
      have harg2 : 10 * u + 2 * v + -4 = 10 * u + 2 * v - 4 := by ring
      rw [harg2, ← hlog, Real.exp_log (div_pos hv_pos h1v_pos)]
    have hv : v = wcSigmoid 1 (10 * u + 2 * v + -4) := by
      rw [wcSigmoid_eq]
      have h1 : -1 * (10 * u + 2 * v + -4) = -(10 * u + 2 * v + -4) := by ring
      rw [h1, Real.exp_neg, hexp, inv_div]
      field_simp [ne_of_gt hv_pos, ne_of_gt h1v_pos]
      ring
    have hu : u = wcSigmoid 1 (10 * u + -10 * v + -2) := by
      dsimp only [gentleReducedFn] at hred
      rw [← hu_eq] at hred
      have harg : Real.log (v / (1 - v)) - 12 * v + 2 = 10 * u + -10 * v + -2 := by linarith
      rw [harg] at hred
      linarith
    exact ⟨hu, hv⟩

private lemma wcSigmoid_ge_tangent_neg_log_six {z : ℝ} (hz : z ≤ 0) :
    (1 / 7 : ℝ) + (6 / 49 : ℝ) * (z + (Real.log 2 + Real.log 3)) ≤ wcSigmoid 1 z := by
  let z₀ : ℝ := -(Real.log 2 + Real.log 3)
  have hz₀_val : wcSigmoid 1 z₀ = 1 / 7 := by
    rw [wcSigmoid_eq]
    have h1 : -1 * z₀ = Real.log 2 + Real.log 3 := by dsimp only [z₀]; ring
    rw [h1, Real.exp_add, Real.exp_log two_pos, Real.exp_log three_pos]
    norm_num
  have hderiv : ∀ t : ℝ, HasDerivAt (wcSigmoid 1) (wcSigmoid 1 t * (1 - wcSigmoid 1 t)) t := by
    intro t
    simpa using hasDerivAt_wcSigmoid 1 t
  have hslope_mono : ∀ {a b : ℝ}, a < b → b ≤ 0 →
      wcSigmoid 1 a * (1 - wcSigmoid 1 a) < wcSigmoid 1 b * (1 - wcSigmoid 1 b) := by
    intro a b hab hb0
    have ha_lt_b : wcSigmoid 1 a < wcSigmoid 1 b := wcSigmoid_strictMono zero_lt_one hab
    have hb_le_half : wcSigmoid 1 b ≤ 1 / 2 := by
      have h0 : wcSigmoid 1 0 = 1 / 2 := by
        rw [wcSigmoid_def, mul_zero, Real.sigmoid_zero]
        norm_num
      calc wcSigmoid 1 b ≤ wcSigmoid 1 0 := wcSigmoid_monotone zero_le_one hb0
        _ = 1 / 2 := h0
    nlinarith
  have hz₀_le : z₀ ≤ 0 := by
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    dsimp only [z₀]
    linarith
  rcases lt_trichotomy z z₀ with hlt | rfl | hgt
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (wcSigmoid 1) hlt
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
    rw [(hderiv c).deriv] at hc_eq
    have hsc : wcSigmoid 1 c * (1 - wcSigmoid 1 c) < 6 / 49 := by
      have hlt0 := hslope_mono hc_mem.2 hz₀_le
      rw [hz₀_val] at hlt0
      linarith
    have hdiff_pos : 0 < z₀ - z := sub_pos.mpr hlt
    have hmul : (wcSigmoid 1 z₀ - wcSigmoid 1 z) < (6 / 49 : ℝ) * (z₀ - z) := by
      rw [← div_lt_iff₀ hdiff_pos, ← hc_eq]
      exact hsc
    rw [hz₀_val] at hmul
    have hz_diff : z + (Real.log 2 + Real.log 3) = -(z₀ - z) := by dsimp only [z₀]; ring
    linarith
  · rw [hz₀_val]
    have hz_zero : z₀ + (Real.log 2 + Real.log 3) = 0 := by dsimp only [z₀]; ring
    rw [hz_zero, mul_zero, add_zero]
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (wcSigmoid 1) hgt
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
    rw [(hderiv c).deriv] at hc_eq
    have hsc : (6 / 49 : ℝ) < wcSigmoid 1 c * (1 - wcSigmoid 1 c) := by
      have hgt0 := hslope_mono hc_mem.1 (le_trans hc_mem.2.le hz)
      rw [hz₀_val] at hgt0
      linarith
    have hdiff_pos : 0 < z - z₀ := sub_pos.mpr hgt
    have hmul : (6 / 49 : ℝ) * (z - z₀) < wcSigmoid 1 z - wcSigmoid 1 z₀ := by
      rw [← lt_div_iff₀ hdiff_pos, ← hc_eq]
      exact hsc
    rw [hz₀_val] at hmul
    have hz_diff : z + (Real.log 2 + Real.log 3) = z - z₀ := by dsimp only [z₀]; ring
    linarith

private lemma gentleParams_v_mem_Ioo {u v : ℝ} (heq : IsWCEquilibrium gentleParams u v) :
    v ∈ Set.Ioo (0.092 : ℝ) 0.908 := by
  obtain ⟨hv_mem, hu_eq, hred⟩ := gentleParams_eq_iff_reduced.mp heq
  obtain ⟨hu_raw, _⟩ := (isWCEquilibrium_def gentleParams u v).mp heq
  have hu_pos : 0 < u := hu_raw ▸ wcSigmoid_pos _ _
  have hu_lt : u < 1 := hu_raw ▸ wcSigmoid_lt_one _ _
  have h1v_pos : 0 < 1 - v := sub_pos.mpr hv_mem.2
  have hexp1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp2 : Real.exp 2 < (9 : ℝ) := by
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hexp1_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [h2]
    nlinarith
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hdiv : v / (1 - v) ≤ 0.092 / 0.908 := by
      rw [div_le_div_iff₀ h1v_pos (by norm_num)]
      linarith
    have hdiv_lt : v / (1 - v) < Real.exp (-2) := by
      rw [Real.exp_neg]
      calc v / (1 - v) ≤ 0.092 / 0.908 := hdiv
        _ < (Real.exp 2)⁻¹ := by
          rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos 2)]
          norm_num
          linarith
    have hlog_lt : Real.log (v / (1 - v)) < -2 := by
      rw [← Real.log_exp (-2)]
      exact Real.log_lt_log (div_pos hv_mem.1 h1v_pos) hdiv_lt
    set L : ℝ := Real.log (v / (1 - v)) - 2 * v + 4
    have hL_pos : 0 < L := by
      dsimp only [L]
      linarith
    have hL_lt : L < 2 := by
      dsimp only [L]
      linarith [hv_mem.1]
    have harg_ge : L - 2.92 ≤ Real.log (v / (1 - v)) - 12 * v + 2 := by
      dsimp only [L]
      linarith
    have harg_le : L - 2.92 ≤ 0 := by linarith
    have hsig_ge : (1 / 7 : ℝ) + (6 / 49 : ℝ) * (L - 2.92 + (Real.log 2 + Real.log 3)) ≤
        wcSigmoid 1 (Real.log (v / (1 - v)) - 12 * v + 2) :=
      le_trans (wcSigmoid_ge_tangent_neg_log_six harg_le)
        (wcSigmoid_monotone zero_le_one harg_ge)
    have hlog23 : (1.791759 : ℝ) < Real.log 2 + Real.log 3 := by
      linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
    have hred_pos : 0 < gentleReducedFn v := by
      change 0 < wcSigmoid 1 (Real.log (v / (1 - v)) - 12 * v + 2) - L / 10
      nlinarith
    linarith
  · by_contra hge
    push Not at hge
    have hdiv : 0.908 / 0.092 ≤ v / (1 - v) := by
      rw [div_le_div_iff₀ (by norm_num) h1v_pos]
      linarith
    have hlog_gt : (2 : ℝ) < Real.log (v / (1 - v)) := by
      rw [← Real.log_exp 2]
      exact Real.log_lt_log (Real.exp_pos 2) (by linarith)
    have h10u_gt : (4 : ℝ) < 10 * u := by linarith [hv_mem.2]
    have harg_lt : gentleParams.a * u + gentleParams.b * v + gentleParams.P < -1 := by
      simp only [gentleParams_a, gentleParams_b, gentleParams_P]
      linarith
    have hu_lt_sig : u < wcSigmoid 1 (-1) := by
      rw [hu_raw]
      exact wcSigmoid_strictMono zero_lt_one harg_lt
    have hsig_lt : wcSigmoid 1 (-1) < 2 / 5 := by
      rw [wcSigmoid_eq]
      have h1 : -1 * (-1 : ℝ) = 1 := by ring
      rw [h1, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith

private lemma hasDerivAt_gentleReducedFn {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    HasDerivAt gentleReducedFn
      (let s := wcSigmoid 1 (Real.log (v / (1 - v)) - 12 * v + 2)
       s * (1 - s) * (1 / (v * (1 - v)) - 12) - (1 / (v * (1 - v)) - 2) / 10) v := by
  have h1v : 0 < 1 - v := sub_pos.mpr hv1
  have hdiv_pos : 0 < v / (1 - v) := div_pos hv0 h1v
  have hquot : HasDerivAt (fun x : ℝ ↦ x / (1 - x))
      ((1 * (1 - v) - v * (-1)) / (1 - v) ^ 2) v :=
    (hasDerivAt_id v).div ((hasDerivAt_id v).const_sub 1) (ne_of_gt h1v)
  have hlog_comp := (Real.hasDerivAt_log (ne_of_gt hdiv_pos)).comp v hquot
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x / (1 - x))) (1 / (v * (1 - v))) v := by
    have hval : (v / (1 - v))⁻¹ * ((1 * (1 - v) - v * (-1)) / (1 - v) ^ 2) =
        1 / (v * (1 - v)) := by
      field_simp [ne_of_gt hv0, ne_of_gt h1v]
      ring
    rwa [hval] at hlog_comp
  have hz1 : HasDerivAt (fun x : ℝ ↦ Real.log (x / (1 - x)) - 12 * x + 2)
      (1 / (v * (1 - v)) - 12) v := by
    simpa using (hlog.sub ((hasDerivAt_id v).const_mul 12)).add_const 2
  have hz2 : HasDerivAt (fun x : ℝ ↦ (Real.log (x / (1 - x)) - 2 * x + 4) / 10)
      ((1 / (v * (1 - v)) - 2) / 10) v := by
    simpa using (((hlog.sub ((hasDerivAt_id v).const_mul 2)).add_const 4).div_const 10)
  have hsig : HasDerivAt (fun x : ℝ ↦ wcSigmoid 1 (Real.log (x / (1 - x)) - 12 * x + 2))
      (1 * wcSigmoid 1 (Real.log (v / (1 - v)) - 12 * v + 2) *
        (1 - wcSigmoid 1 (Real.log (v / (1 - v)) - 12 * v + 2)) *
        (1 / (v * (1 - v)) - 12)) v :=
    (hasDerivAt_wcSigmoid 1 _).comp v hz1
  convert hsig.sub hz2 using 1
  · rfl
  · dsimp only
    ring

private lemma strictAntiOn_gentleReducedFn :
    StrictAntiOn gentleReducedFn (Set.Ioo (0.092 : ℝ) 0.908) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0.092 0.908) ?_ ?_
  · intro v hv
    have hv0 : 0 < v := by linarith [hv.1]
    have hv1 : v < 1 := by linarith [hv.2]
    exact (hasDerivAt_gentleReducedFn hv0 hv1).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Ioo] at hv
    have hv0 : 0 < v := by linarith [hv.1]
    have hv1 : v < 1 := by linarith [hv.2]
    rw [(hasDerivAt_gentleReducedFn hv0 hv1).deriv]
    dsimp only
    have hprod_gt : (1 / 12 : ℝ) < v * (1 - v) := by nlinarith [hv.1, hv.2]
    have hprod_le : v * (1 - v) ≤ 1 / 4 := by nlinarith [sq_nonneg (v - 1 / 2)]
    have hW_lt : 1 / (v * (1 - v)) < 12 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hW_ge : (4 : ℝ) ≤ 1 / (v * (1 - v)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hs_pos : 0 < wcSigmoid 1 (Real.log (v / (1 - v)) - 12 * v + 2) := wcSigmoid_pos _ _
    have hs_lt : wcSigmoid 1 (Real.log (v / (1 - v)) - 12 * v + 2) < 1 := wcSigmoid_lt_one _ _
    have hterm1 : wcSigmoid 1 (Real.log (v / (1 - v)) - 12 * v + 2) *
        (1 - wcSigmoid 1 (Real.log (v / (1 - v)) - 12 * v + 2)) *
        (1 / (v * (1 - v)) - 12) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hs_pos (sub_pos.mpr hs_lt)) (sub_neg.mpr hW_lt)
    linarith

/-- The nonsymmetric benchmark parameter set `gentleParams` (`a = 10`, `b = -10`, `c = 10`,
`d = 2`, `P = -2`, `Q = -4`, `β = 1`) admits a unique Wilson--Cowan equilibrium `(u*, v*)`. -/
theorem existsUnique_isWCEquilibrium_gentleParams :
    ∃! uv : ℝ × ℝ, IsWCEquilibrium gentleParams uv.1 uv.2 := by
  obtain ⟨uStar, _, vStar, _, heqStar⟩ := exists_isWCEquilibrium gentleParams
  refine ⟨(uStar, vStar), heqStar, ?_⟩
  rintro ⟨u, v⟩ heq
  have hv1_ioo : v ∈ Set.Ioo (0.092 : ℝ) 0.908 := gentleParams_v_mem_Ioo heq
  have hv2_ioo : vStar ∈ Set.Ioo (0.092 : ℝ) 0.908 := gentleParams_v_mem_Ioo heqStar
  obtain ⟨_, hu1_eq, hred1⟩ := gentleParams_eq_iff_reduced.mp heq
  obtain ⟨_, hu2_eq, hred2⟩ := gentleParams_eq_iff_reduced.mp heqStar
  have hv_eq : v = vStar :=
    strictAntiOn_gentleReducedFn.injOn hv1_ioo hv2_ioo (hred1.trans hred2.symm)
  subst hv_eq
  dsimp only at hu1_eq
  rw [hu1_eq, hu2_eq]

/-! ### Smoothness and Fréchet Linearisation at Equilibrium -/

/-- The uncurried Wilson--Cowan vector field `(x, xd) ↦ wcRHS p x xd` is `C^∞`. -/
theorem contDiff_wcRHS (p : WCParams) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (wcRHS p)) := by
  open scoped ContDiff in
  have homega : ContDiff ℝ ω (Function.uncurry (wcRHS p)) := by
    have hfn : Function.uncurry (wcRHS p) =
        fun (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (i : Fin 2) ↦
          if i = 0 then -q.1 0 + Real.sigmoid (p.β * (p.a * q.2 0 + p.b * q.2 1 + p.P))
          else -q.1 1 + Real.sigmoid (p.β * (p.c * q.2 0 + p.d * q.2 1 + p.Q)) := by
      ext q i
      fin_cases i
      · change wcRHS p q.1 q.2 0 = _
        rw [wcRHS_zero, wcSigmoid_def]
        rfl
      · change wcRHS p q.1 q.2 1 = _
        rw [wcRHS_one, wcSigmoid_def]
        rfl
    rw [hfn]
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero] <;> fun_prop
  exact homega.of_le le_top

/-- Continuous linear map
`(δ₀, δ₁) ↦ wcJac0Real.mulVec δ₀ + (wcJacDelayReal p uStar vStar).mulVec δ₁`
representing the Fréchet derivative of `Function.uncurry (wcRHS p)` at `(![uStar, vStar],
![uStar, vStar])`. -/
@[expose] noncomputable def wcLinearizedCLM (p : WCParams) (uStar vStar : ℝ) :
    ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] (Fin 2 → ℝ) :=
  (Matrix.toLin' wcJac0Real).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) +
    (Matrix.toLin' (wcJacDelayReal p uStar vStar)).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))

/-- Definitional equality for `wcLinearizedCLM`. -/
theorem wcLinearizedCLM_def (p : WCParams) (uStar vStar : ℝ) :
    wcLinearizedCLM p uStar vStar =
      (Matrix.toLin' wcJac0Real).toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) +
        (Matrix.toLin' (wcJacDelayReal p uStar vStar)).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) := rfl

/-- Pointwise evaluation of `wcLinearizedCLM`. -/
@[simp]
theorem wcLinearizedCLM_apply (p : WCParams) (uStar vStar : ℝ) (δ₀ δ₁ : Fin 2 → ℝ) :
    wcLinearizedCLM p uStar vStar (δ₀, δ₁) =
      wcJac0Real.mulVec δ₀ + (wcJacDelayReal p uStar vStar).mulVec δ₁ := rfl

/-- At an equilibrium `(u*, v*)` (`IsWCEquilibrium p uStar vStar`), the Fréchet derivative of
`Function.uncurry (wcRHS p)` at `(![uStar, vStar], ![uStar, vStar])` is `wcLinearizedCLM p uStar
vStar`, sending `(δ₀, δ₁)` to `DF δ₀ + DF_τ δ₁` with `DF = -I_2` and
`DF_τ = wcJacDelayReal p uStar vStar`. -/
theorem hasFDerivAt_wcRHS_at_equilibrium (p : WCParams) {uStar vStar : ℝ}
    (heq : IsWCEquilibrium p uStar vStar) :
    HasFDerivAt (Function.uncurry (wcRHS p)) (wcLinearizedCLM p uStar vStar)
      (![uStar, vStar], ![uStar, vStar]) := by
  have heq' := (isWCEquilibrium_def p uStar vStar).mp heq
  let xStar : Fin 2 → ℝ := ![uStar, vStar]
  have hx0 : xStar 0 = uStar := rfl
  have hx1 : xStar 1 = vStar := rfl
  let fstCLM := ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)
  let sndCLM := ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)
  let ev0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let ev1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let L0 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    -(ev0.comp fstCLM) + (p.β * uStar * (1 - uStar)) •
      (p.a • (ev0.comp sndCLM) + p.b • (ev1.comp sndCLM))
  let L1 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    -(ev1.comp fstCLM) + (p.β * vStar * (1 - vStar)) •
      (p.c • (ev0.comp sndCLM) + p.d • (ev1.comp sndCLM))
  have h0 : HasFDerivAt
      (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ Function.uncurry (wcRHS p) q 0)
      L0 (xStar, xStar) := by
    have hfn0 : (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ Function.uncurry (wcRHS p) q 0) =
        fun q ↦ -q.1 0 + wcSigmoid p.β (p.a * q.2 0 + p.b * q.2 1 + p.P) := by
      ext q
      exact wcRHS_zero p q.1 q.2
    rw [hfn0]
    have hL0_fderiv : HasFDerivAt
        (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.a * q.2 0 + p.b * q.2 1 + p.P)
        (p.a • (ev0.comp sndCLM) + p.b • (ev1.comp sndCLM)) (xStar, xStar) := by
      have ha : HasFDerivAt (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.a * q.2 0)
          (p.a • (ev0.comp sndCLM)) (xStar, xStar) :=
        ((ev0.comp sndCLM).hasFDerivAt).const_mul p.a
      have hb : HasFDerivAt (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.b * q.2 1)
          (p.b • (ev1.comp sndCLM)) (xStar, xStar) :=
        ((ev1.comp sndCLM).hasFDerivAt).const_mul p.b
      simpa [add_assoc] using (ha.add hb).add_const p.P
    have hsig0 : HasDerivAt (wcSigmoid p.β) (p.β * uStar * (1 - uStar))
        (p.a * xStar 0 + p.b * xStar 1 + p.P) := by
      have hraw := hasDerivAt_wcSigmoid p.β (p.a * xStar 0 + p.b * xStar 1 + p.P)
      have hval : wcSigmoid p.β (p.a * xStar 0 + p.b * xStar 1 + p.P) = uStar := by
        rw [hx0, hx1]
        exact heq'.1.symm
      rwa [hval] at hraw
    have hcomp0 := hsig0.comp_hasFDerivAt (xStar, xStar) hL0_fderiv
    have hneg0 : HasFDerivAt (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ -q.1 0)
        (-(ev0.comp fstCLM)) (xStar, xStar) :=
      ((ev0.comp fstCLM).hasFDerivAt).neg
    exact hneg0.add hcomp0
  have h1 : HasFDerivAt
      (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ Function.uncurry (wcRHS p) q 1)
      L1 (xStar, xStar) := by
    have hfn1 : (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ Function.uncurry (wcRHS p) q 1) =
        fun q ↦ -q.1 1 + wcSigmoid p.β (p.c * q.2 0 + p.d * q.2 1 + p.Q) := by
      ext q
      exact wcRHS_one p q.1 q.2
    rw [hfn1]
    have hL1_fderiv : HasFDerivAt
        (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.c * q.2 0 + p.d * q.2 1 + p.Q)
        (p.c • (ev0.comp sndCLM) + p.d • (ev1.comp sndCLM)) (xStar, xStar) := by
      have hc : HasFDerivAt (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.c * q.2 0)
          (p.c • (ev0.comp sndCLM)) (xStar, xStar) :=
        ((ev0.comp sndCLM).hasFDerivAt).const_mul p.c
      have hd : HasFDerivAt (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.d * q.2 1)
          (p.d • (ev1.comp sndCLM)) (xStar, xStar) :=
        ((ev1.comp sndCLM).hasFDerivAt).const_mul p.d
      simpa [add_assoc] using (hc.add hd).add_const p.Q
    have hsig1 : HasDerivAt (wcSigmoid p.β) (p.β * vStar * (1 - vStar))
        (p.c * xStar 0 + p.d * xStar 1 + p.Q) := by
      have hraw := hasDerivAt_wcSigmoid p.β (p.c * xStar 0 + p.d * xStar 1 + p.Q)
      have hval : wcSigmoid p.β (p.c * xStar 0 + p.d * xStar 1 + p.Q) = vStar := by
        rw [hx0, hx1]
        exact heq'.2.symm
      rwa [hval] at hraw
    have hcomp1 := hsig1.comp_hasFDerivAt (xStar, xStar) hL1_fderiv
    have hneg1 : HasFDerivAt (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ -q.1 1)
        (-(ev1.comp fstCLM)) (xStar, xStar) :=
      ((ev1.comp fstCLM).hasFDerivAt).neg
    exact hneg1.add hcomp1
  have hpi := hasFDerivAt_pi.mpr (fun i : Fin 2 ↦
    show HasFDerivAt (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ Function.uncurry (wcRHS p) q i)
      ((![L0, L1] : Fin 2 → (((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ)) i) (xStar, xStar) by
      fin_cases i
      · exact h0
      · exact h1)
  have hlin : wcLinearizedCLM p uStar vStar = ContinuousLinearMap.pi ![L0, L1] := by
    refine ContinuousLinearMap.ext fun ⟨δ₀, δ₁⟩ ↦ funext fun i ↦ ?_
    fin_cases i <;>
      simp [wcLinearizedCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, wcJac0Real_def,
        fstCLM, sndCLM, ev0, ev1, L0, L1] <;>
      ring
  rw [hlin]
  exact hpi

/-! ### Eigenvector Decomposition and Characteristic Factorization -/

/-- In the symmetric case `a = d`, `b = c`, `P = Q`, the in-phase vector `(1, 1)^T` is a real
eigenvector of `wcJacDelayReal p uStar uStar` with eigenvalue `inPhaseEig p uStar = k (a + b)`. -/
theorem wcJacDelayReal_mulVec_inPhase (p : WCParams) (hp : p.IsSymmetric) (uStar : ℝ) :
    (wcJacDelayReal p uStar uStar).mulVec (![1, 1] : Fin 2 → ℝ) =
      inPhaseEig p uStar • (![1, 1] : Fin 2 → ℝ) := by
  rcases (WCParams.isSymmetric_def p).mp hp with ⟨had, hbc, _⟩
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, inPhaseEig_def, had, hbc] <;>
    ring

/-- In the symmetric case `a = d`, `b = c`, `P = Q`, the anti-phase vector `(1, -1)^T` is a real
eigenvector of `wcJacDelayReal p uStar uStar` with eigenvalue `antiPhaseEig p uStar = k (a - b)`.
-/
theorem wcJacDelayReal_mulVec_antiPhase (p : WCParams) (hp : p.IsSymmetric) (uStar : ℝ) :
    (wcJacDelayReal p uStar uStar).mulVec (![1, -1] : Fin 2 → ℝ) =
      antiPhaseEig p uStar • (![1, -1] : Fin 2 → ℝ) := by
  rcases (WCParams.isSymmetric_def p).mp hp with ⟨had, hbc, _⟩
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, antiPhaseEig_def, had, hbc] <;>
    ring

/-- Complexified version of `wcJacDelayReal_mulVec_inPhase`: `(1, 1)^T` is an eigenvector of
`wcJacDelay p uStar uStar` with eigenvalue `(inPhaseEig p uStar : ℂ)`. -/
theorem wcJacDelay_mulVec_inPhase (p : WCParams) (hp : p.IsSymmetric) (uStar : ℝ) :
    (wcJacDelay p uStar uStar).mulVec (![1, 1] : Fin 2 → ℂ) =
      (inPhaseEig p uStar : ℂ) • (![1, 1] : Fin 2 → ℂ) := by
  rcases (WCParams.isSymmetric_def p).mp hp with ⟨had, hbc, _⟩
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, inPhaseEig_def, had, hbc] <;>
    ring

/-- Complexified version of `wcJacDelayReal_mulVec_antiPhase`: `(1, -1)^T` is an eigenvector of
`wcJacDelay p uStar uStar` with eigenvalue `(antiPhaseEig p uStar : ℂ)`. -/
theorem wcJacDelay_mulVec_antiPhase (p : WCParams) (hp : p.IsSymmetric) (uStar : ℝ) :
    (wcJacDelay p uStar uStar).mulVec (![1, -1] : Fin 2 → ℂ) =
      (antiPhaseEig p uStar : ℂ) • (![1, -1] : Fin 2 → ℂ) := by
  rcases (WCParams.isSymmetric_def p).mp hp with ⟨had, hbc, _⟩
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, antiPhaseEig_def, had, hbc] <;>
    ring

/-- General `2 × 2` characteristic quasi-polynomial factorization (`Remark 3.1`): for any
`B : Matrix (Fin 2) (Fin 2) ℝ` and any pair `η₁, η₂ : ℂ` with `η₁ + η₂ = tr B` and
`η₁ * η₂ = det B`, `ODE.delayCharQuasipoly wcJac0Real B τ lam` factors as
`scalarCharPoly η₁ τ lam * scalarCharPoly η₂ τ lam`. -/
theorem delayCharQuasipoly_wcJac0Real_eq_mul (B : Matrix (Fin 2) (Fin 2) ℝ)
    {η₁ η₂ : ℂ} (htr : η₁ + η₂ = ((B 0 0 + B 1 1 : ℝ) : ℂ))
    (hdet : η₁ * η₂ = ((B 0 0 * B 1 1 - B 0 1 * B 1 0 : ℝ) : ℂ))
    (τ : ℝ) (lam : ℂ) :
    ODE.delayCharQuasipoly wcJac0Real B τ lam =
      scalarCharPoly η₁ τ lam * scalarCharPoly η₂ τ lam := by
  have hmap : ∀ r : ℝ, (algebraMap ℝ ℂ) r = (r : ℂ) := fun _ ↦ rfl
  rw [ODE.delayCharQuasipoly_def, ODE.delayCharMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, hmap,
    Matrix.smul_apply, smul_eq_mul, wcJac0Real_def, Matrix.neg_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    scalarCharPoly_def]
  push_cast at htr hdet ⊢
  calc (-1 + Complex.exp (-lam * (τ : ℂ)) * (B 0 0 : ℂ) - lam * 1) *
          (-1 + Complex.exp (-lam * (τ : ℂ)) * (B 1 1 : ℂ) - lam * 1) -
        (-0 + Complex.exp (-lam * (τ : ℂ)) * (B 0 1 : ℂ) - lam * 0) *
          (-0 + Complex.exp (-lam * (τ : ℂ)) * (B 1 0 : ℂ) - lam * 0)
      = (lam + 1) ^ 2 -
          (lam + 1) * Complex.exp (-lam * (τ : ℂ)) * ((B 0 0 : ℂ) + (B 1 1 : ℂ)) +
          (Complex.exp (-lam * (τ : ℂ))) ^ 2 *
            ((B 0 0 : ℂ) * (B 1 1 : ℂ) - (B 0 1 : ℂ) * (B 1 0 : ℂ)) := by ring
    _ = (lam + 1) ^ 2 -
          (lam + 1) * Complex.exp (-lam * (τ : ℂ)) * (η₁ + η₂) +
          (Complex.exp (-lam * (τ : ℂ))) ^ 2 * (η₁ * η₂) := by rw [← htr, ← hdet]
    _ = (lam + 1 - η₁ * Complex.exp (-lam * (τ : ℂ))) *
          (lam + 1 - η₂ * Complex.exp (-lam * (τ : ℂ))) := by ring

/-- Root characterization corresponding to `delayCharQuasipoly_wcJac0Real_eq_mul`. -/
theorem delayCharQuasipoly_wcJac0Real_eq_zero_iff (B : Matrix (Fin 2) (Fin 2) ℝ)
    {η₁ η₂ : ℂ} (htr : η₁ + η₂ = ((B 0 0 + B 1 1 : ℝ) : ℂ))
    (hdet : η₁ * η₂ = ((B 0 0 * B 1 1 - B 0 1 * B 1 0 : ℝ) : ℂ))
    (τ : ℝ) (lam : ℂ) :
    ODE.delayCharQuasipoly wcJac0Real B τ lam = 0 ↔
      scalarCharPoly η₁ τ lam = 0 ∨ scalarCharPoly η₂ τ lam = 0 := by
  rw [delayCharQuasipoly_wcJac0Real_eq_mul B htr hdet τ lam, mul_eq_zero]

/-- In the symmetric case `a = d`, `b = c`, `P = Q`, the `2 × 2` characteristic quasi-polynomial
factors into the in-phase and anti-phase scalar factors (`\eqref{eqn:scalarchar}`). -/
theorem delayCharQuasipoly_symmetric_eq_mul (p : WCParams) (hp : p.IsSymmetric)
    (uStar τ : ℝ) (lam : ℂ) :
    ODE.delayCharQuasipoly wcJac0Real (wcJacDelayReal p uStar uStar) τ lam =
      scalarCharPoly (inPhaseEig p uStar : ℂ) τ lam *
        scalarCharPoly (antiPhaseEig p uStar : ℂ) τ lam := by
  rcases (WCParams.isSymmetric_def p).mp hp with ⟨had, hbc, _⟩
  refine delayCharQuasipoly_wcJac0Real_eq_mul (wcJacDelayReal p uStar uStar) ?_ ?_ τ lam
  · norm_cast
    simp only [wcJacDelayReal_00, wcJacDelayReal_11, inPhaseEig_def, antiPhaseEig_def, had]
    ring
  · norm_cast
    simp only [wcJacDelayReal_00, wcJacDelayReal_01, wcJacDelayReal_10, wcJacDelayReal_11,
      inPhaseEig_def, antiPhaseEig_def, had, hbc]
    ring

/-- Characteristic root equivalence `\eqref{eqn:scalarchar}` in the symmetric case: `λ` is a
characteristic root if and only if it solves either the in-phase or anti-phase scalar equation. -/
theorem delayCharQuasipoly_symmetric_eq_zero_iff (p : WCParams) (hp : p.IsSymmetric)
    (uStar τ : ℝ) (lam : ℂ) :
    ODE.delayCharQuasipoly wcJac0Real (wcJacDelayReal p uStar uStar) τ lam = 0 ↔
      scalarCharPoly (inPhaseEig p uStar : ℂ) τ lam = 0 ∨
        scalarCharPoly (antiPhaseEig p uStar : ℂ) τ lam = 0 := by
  rw [delayCharQuasipoly_symmetric_eq_mul p hp uStar τ lam, mul_eq_zero]

/-- When the discriminant `(tr B)^2 - 4 det B` of `B : Matrix (Fin 2) (Fin 2) ℝ` is nonnegative,
`B` admits two real eigenvalues `r₁, r₂ : ℝ` whose sum is `tr B` and product is `det B`. -/
theorem exists_real_eigenvalues_fin_two_of_nonneg_disc (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hdisc : 0 ≤ (B 0 0 + B 1 1) ^ 2 - 4 * (B 0 0 * B 1 1 - B 0 1 * B 1 0)) :
    ∃ r₁ r₂ : ℝ,
      (r₁ : ℂ) + (r₂ : ℂ) = ((B 0 0 + B 1 1 : ℝ) : ℂ) ∧
      (r₁ : ℂ) * (r₂ : ℂ) = ((B 0 0 * B 1 1 - B 0 1 * B 1 0 : ℝ) : ℂ) := by
  let tr : ℝ := B 0 0 + B 1 1
  let detB : ℝ := B 0 0 * B 1 1 - B 0 1 * B 1 0
  let disc : ℝ := tr ^ 2 - 4 * detB
  refine ⟨(tr + Real.sqrt disc) / 2, (tr - Real.sqrt disc) / 2, ?_, ?_⟩
  · norm_cast
    dsimp only [tr]
    ring
  · norm_cast
    have hsq : (Real.sqrt disc) ^ 2 = disc := Real.sq_sqrt hdisc
    calc (tr + Real.sqrt disc) / 2 * ((tr - Real.sqrt disc) / 2)
        = (tr ^ 2 - (Real.sqrt disc) ^ 2) / 4 := by ring
      _ = (tr ^ 2 - disc) / 4 := by rw [hsq]
      _ = detB := by dsimp only [disc]; ring

/-- When the discriminant `(tr B)^2 - 4 det B` of `B : Matrix (Fin 2) (Fin 2) ℝ` is strictly
negative, `B` admits a non-real complex conjugate pair `η` (`0 < η.im`) and `starRingEnd ℂ η`
whose sum is `tr B` and product is `det B`. -/
theorem exists_conj_eigenvalues_fin_two_of_neg_disc (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hdisc : (B 0 0 + B 1 1) ^ 2 - 4 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) < 0) :
    ∃ η : ℂ, 0 < η.im ∧
      η + starRingEnd ℂ η = ((B 0 0 + B 1 1 : ℝ) : ℂ) ∧
      η * starRingEnd ℂ η = ((B 0 0 * B 1 1 - B 0 1 * B 1 0 : ℝ) : ℂ) := by
  let tr : ℝ := B 0 0 + B 1 1
  let detB : ℝ := B 0 0 * B 1 1 - B 0 1 * B 1 0
  let disc : ℝ := tr ^ 2 - 4 * detB
  have hneg : 0 < -disc := by
    dsimp only [disc, tr, detB]
    linarith
  let η : ℂ := ⟨tr / 2, Real.sqrt (-disc) / 2⟩
  refine ⟨η, ?_, ?_, ?_⟩
  · change 0 < Real.sqrt (-disc) / 2
    exact div_pos (Real.sqrt_pos.mpr hneg) two_pos
  · apply Complex.ext
    · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re]
      change tr / 2 + tr / 2 = tr
      ring
    · simp only [Complex.add_im, Complex.conj_im, Complex.ofReal_im]
      change Real.sqrt (-disc) / 2 + -(Real.sqrt (-disc) / 2) = 0
      ring
  · have hsq : (Real.sqrt (-disc)) ^ 2 = -disc := Real.sq_sqrt (le_of_lt hneg)
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
      change tr / 2 * (tr / 2) - Real.sqrt (-disc) / 2 * -(Real.sqrt (-disc) / 2) = detB
      calc tr / 2 * (tr / 2) - Real.sqrt (-disc) / 2 * -(Real.sqrt (-disc) / 2)
          = (tr ^ 2 + (Real.sqrt (-disc)) ^ 2) / 4 := by ring
        _ = (tr ^ 2 + -disc) / 4 := by rw [hsq]
        _ = detB := by dsimp only [disc]; ring
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
      change tr / 2 * -(Real.sqrt (-disc) / 2) + Real.sqrt (-disc) / 2 * (tr / 2) = 0
      ring

/-- Every real `2 × 2` matrix `B` admits complex eigenvalues `η₁, η₂ : ℂ` (either both real or
complex conjugates) with `η₁ + η₂ = tr B` and `η₁ * η₂ = det B`. -/
theorem exists_eigenvalues_fin_two (B : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ η₁ η₂ : ℂ,
      η₁ + η₂ = ((B 0 0 + B 1 1 : ℝ) : ℂ) ∧
      η₁ * η₂ = ((B 0 0 * B 1 1 - B 0 1 * B 1 0 : ℝ) : ℂ) := by
  by_cases hdisc : 0 ≤ (B 0 0 + B 1 1) ^ 2 - 4 * (B 0 0 * B 1 1 - B 0 1 * B 1 0)
  · obtain ⟨r₁, r₂, htr, hdet⟩ := exists_real_eigenvalues_fin_two_of_nonneg_disc B hdisc
    exact ⟨(r₁ : ℂ), (r₂ : ℂ), htr, hdet⟩
  · push Not at hdisc
    obtain ⟨η, _, htr, hdet⟩ := exists_conj_eigenvalues_fin_two_of_neg_disc B hdisc
    exact ⟨η, starRingEnd ℂ η, htr, hdet⟩

/-- Existence of complex eigenvalues `η₁, η₂ : ℂ` of `wcJacDelayReal p uStar vStar` factoring
the general nonsymmetric characteristic quasi-polynomial (`Remark 3.1`). -/
theorem exists_wcJacDelay_eigenvalues (p : WCParams) (uStar vStar : ℝ) :
    ∃ η₁ η₂ : ℂ,
      (∀ (τ : ℝ) (lam : ℂ),
        ODE.delayCharQuasipoly wcJac0Real (wcJacDelayReal p uStar vStar) τ lam =
          scalarCharPoly η₁ τ lam * scalarCharPoly η₂ τ lam) := by
  obtain ⟨η₁, η₂, htr, hdet⟩ := exists_eigenvalues_fin_two (wcJacDelayReal p uStar vStar)
  exact ⟨η₁, η₂, fun τ lam ↦
    delayCharQuasipoly_wcJac0Real_eq_mul (wcJacDelayReal p uStar vStar) htr hdet τ lam⟩

end Papers.arxiv_2610_36920
