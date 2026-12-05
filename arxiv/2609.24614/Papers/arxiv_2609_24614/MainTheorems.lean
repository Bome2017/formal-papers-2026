module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangfu Cao, Li He, Shuqing Zhang,
   "Compactness of Toeplitz Operators on the Bergman Space", arXiv:2609.24614 (2026-09-23),
   https://arxiv.org/abs/2609.24614. Original paper copyright (c) 2026 Guangfu Cao, Li He,
   Shuqing Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_24614.AutomorphismWeakStar
public import Papers.arxiv_2609_24614.OscillationApprox
public import Papers.arxiv_2609_24614.SingleRadiusBlowup
public import Papers.arxiv_2609_24614.CarlesonNecessity
public import Papers.arxiv_2609_24614.CarlesonSufficiency
public import Papers.arxiv_2609_24614.Counterexample

import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Main Theorems: Bergman-Disk and Carleson-Box Compactness Criteria

Assembles the main results of Guangfu Cao, Li He, and Shuqing Zhang,
*Compactness of Toeplitz Operators on the Bergman Space* (`arXiv:2609.24614`):

1. **Radius & boundary-filter equivalences**: metric-to-pseudohyperbolic radius equivalence
   (`tendsto_bergmanMetricAvgFun_forall_iff_bergmanDiskAvgFun_forall`) and
   `diskUnitBoundaryFilter`/`diskBoundaryFilter` equivalence.
2. **Theorem 1.1 (`\label{thm:main}`)**: 5-way equivalence (`List.TFAE`) between compactness of
   $T_\varphi$ on $A^2(\mathbb{D})$ (`IsCompactOperator (bergmanToeplitz φ)`), vanishing of
   Bergman metric disk averages for all $r > 0$, along a strictly decreasing sequence
   $r_j \downarrow 0$, for a prescribed radius $r_0 > 0$, and for some $r_* > 0$, together with
   the pseudohyperbolic equivalence `\label{eq:main}` and the global `diskBoundaryFilter` form.
3. **Theorem 1.2 (`\label{thm:carleson}`)**: compactness of $T_\varphi$ on $A^2(\mathbb{D})$ if
   and only if the Carleson box averages vanish uniformly in $\theta \in \mathbb{R}$
   (`\label{eq:boxcondition}`), together with the implication `\label{eq:boximpliesdisk}`.
4. **Zhu's conjecture and counterexample (Section 1 & Section 5)**: confirms `(C1) ↔ (C2)` for
   any fixed $r_0 > 0$, proves `(C1) ⇒ (C3)`, and refutes `(C3) ⇒ (C1)` via `counterexampleSymbol`.

## Source correspondence

* `arXiv:2609.24614`:
  - Section 1 & Section 3, Theorem 1.1 (`\label{thm:main}`, `\label{eq:bergman}`,
    `\label{eq:main}`): `tendsto_bergmanMetricAvgFun_forall_iff_bergmanDiskAvgFun_forall`,
    `tendsto_bergmanMetricAvgFun_eq_diskBoundaryFilter`,
    `tendsto_bergmanDiskAvgFun_eq_diskBoundaryFilter`,
    `theorem_main_tfae`, `theorem_main_diskBoundaryFilter_tfae`,
    `theorem_main_pseudohyperbolic_iff`, `theorem_main_single_radius_iff`,
    `theorem_main_single_pseudohyperbolic_iff`.
  - Section 1 & Section 4, Theorem 1.2 (`\label{thm:carleson}`, `\label{eq:boxcondition}`,
    `\label{eq:boximpliesdisk}`): `theorem_carleson_iff`, `theorem_carleson_box_implies_disk`.
  - Section 1 (Conjecture) & Section 5 (`\label{thm:box-pointwise-counterexample}`):
    `theorem_zhu_conjecture_C1_iff_C2`, `theorem_zhu_conjecture_C1_implies_C3`,
    `counterexampleSymbolFun_zero_or_one`, `not_zhu_conjecture_pointwise_carleson`,
    `counterexample_pointwise_carleson_not_compact`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2609_24614

/-! ### 1. Radius and Boundary-Filter Equivalences -/

section RadiusConversion

private lemma tanh_pos_of_pos {r : ℝ} (hr : 0 < r) : 0 < Real.tanh r := by
  have hexp := Real.exp_lt_exp.mpr (neg_lt_self hr)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  exact div_pos (by linarith) (Real.cosh_pos r)

/-- Equivalence between boundary vanishing of Bergman metric disk averages over all $r > 0$
(`\label{eq:bergman}`) and pseudohyperbolic disk averages over all $\rho \in (0, 1)$
(`\label{eq:main}`). -/
theorem tendsto_bergmanMetricAvgFun_forall_iff_bergmanDiskAvgFun_forall
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    (∀ r : ℝ, 0 < r →
      Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r φ a)
        diskUnitBoundaryFilter (𝓝 0)) ↔
    (∀ ρ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanDiskAvgFun ρ φ a)
        diskUnitBoundaryFilter (𝓝 0)) := by
  refine ⟨fun h ρ hρ ↦ ?_, fun h r hr ↦ ?_⟩
  · have hr_pos : 0 < Real.artanh ρ := Real.artanh_pos hρ
    have hr_lim := h (Real.artanh ρ) hr_pos
    refine hr_lim.congr fun a ↦ ?_
    rw [bergmanMetricAvgFun_eq_bergmanDiskAvgFun _ φ a.2,
      Real.tanh_artanh ⟨by linarith [hρ.1], hρ.2⟩]
  · have hρ_lim := h (Real.tanh r) ⟨tanh_pos_of_pos hr, Real.tanh_lt_one r⟩
    exact hρ_lim.congr fun a ↦ (bergmanMetricAvgFun_eq_bergmanDiskAvgFun r φ a.2).symm

/-- Equivalence between `diskUnitBoundaryFilter` and `diskBoundaryFilter` convergence for
`bergmanMetricAvgFun r φ`. -/
theorem tendsto_bergmanMetricAvgFun_eq_diskBoundaryFilter
    (r : ℝ) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r φ a)
        diskUnitBoundaryFilter (𝓝 0) ↔
      Tendsto (bergmanMetricAvgFun r φ) diskBoundaryFilter (𝓝 0) :=
  tendsto_comp_diskUnitBoundaryFilter

/-- Equivalence between `diskUnitBoundaryFilter` and `diskBoundaryFilter` convergence for
`bergmanDiskAvgFun ρ φ`. -/
theorem tendsto_bergmanDiskAvgFun_eq_diskBoundaryFilter
    (ρ : ℝ) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanDiskAvgFun ρ φ a)
        diskUnitBoundaryFilter (𝓝 0) ↔
      Tendsto (bergmanDiskAvgFun ρ φ) diskBoundaryFilter (𝓝 0) :=
  tendsto_comp_diskUnitBoundaryFilter

end RadiusConversion

/-! ### 2. Theorem 1.1 (`\label{thm:main}`) -/

section TheoremMain

/-- **Theorem 1.1 (`\label{thm:main}`)**: for any $\varphi \in L^\infty(\mathbb{D})$ and any
prescribed $r_0 > 0$, the five conditions `(i)`--`(v)` are equivalent:
- `(i)` $T_\varphi$ is compact on $A^2(\mathbb{D})$;
- `(ii)` for every fixed Bergman radius $r > 0$, $\lim_{|a| \to 1^-} M_{\tanh r}\varphi(a) = 0$;
- `(iii)` there exists a strictly decreasing sequence $r_j \downarrow 0$ with
  $\lim_{|a| \to 1^-} M_{\tanh r_j}\varphi(a) = 0$ for each $j$;
- `(iv)` for the fixed radius $r_0$, $\lim_{|a| \to 1^-} M_{\tanh r_0}\varphi(a) = 0$;
- `(v)` there exists $r_* > 0$ with $\lim_{|a| \to 1^-} M_{\tanh r_*}\varphi(a) = 0$. -/
theorem theorem_main_tfae (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    List.TFAE
      [ IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ),
        ∀ r : ℝ, 0 < r →
          Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r φ a)
            diskUnitBoundaryFilter (𝓝 0),
        ∃ r : ℕ → ℝ, StrictAnti r ∧ (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧
          ∀ j, Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun (r j) φ a)
            diskUnitBoundaryFilter (𝓝 0),
        Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r₀ φ a)
          diskUnitBoundaryFilter (𝓝 0),
        ∃ r' : ℝ, 0 < r' ∧
          Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r' φ a)
            diskUnitBoundaryFilter (𝓝 0) ] := by
  have h12 :
      IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ) →
      ∀ r : ℝ, 0 < r →
        Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r φ a)
          diskUnitBoundaryFilter (𝓝 0) :=
    fun hT r hr ↦ tendsto_bergmanMetricAvgFun_zero_of_isCompactOperator hT hr
  have h23 :
      (∀ r : ℝ, 0 < r →
        Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r φ a)
          diskUnitBoundaryFilter (𝓝 0)) →
      ∃ r : ℕ → ℝ, StrictAnti r ∧ (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧
        ∀ j, Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun (r j) φ a)
          diskUnitBoundaryFilter (𝓝 0) := by
    intro h
    refine ⟨fun j : ℕ ↦ 1 / ((j : ℝ) + 1), ?_, fun j ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat, fun j ↦ h (1 / ((j : ℝ) + 1)) (by positivity)⟩
    intro m n hmn
    have hmn_real : ((m : ℝ) + 1) < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hmn
    exact div_lt_div_of_pos_left zero_lt_one (by positivity) hmn_real
  have h31 :
      (∃ r : ℕ → ℝ, StrictAnti r ∧ (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧
        ∀ j, Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun (r j) φ a)
          diskUnitBoundaryFilter (𝓝 0)) →
      IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ) := by
    rintro ⟨r, _, hr_pos, hr_lim, hvanish⟩
    exact isCompactOperator_bergmanToeplitz_of_exists_seq_vanishing φ hr_pos hr_lim hvanish
  have h24 :
      (∀ r : ℝ, 0 < r →
        Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r φ a)
          diskUnitBoundaryFilter (𝓝 0)) →
      Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r₀ φ a)
        diskUnitBoundaryFilter (𝓝 0) :=
    fun h ↦ h r₀ hr₀
  have h45 :
      Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r₀ φ a)
        diskUnitBoundaryFilter (𝓝 0) →
      ∃ r' : ℝ, 0 < r' ∧
        Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r' φ a)
          diskUnitBoundaryFilter (𝓝 0) :=
    fun h ↦ ⟨r₀, hr₀, h⟩
  have h52 :
      (∃ r' : ℝ, 0 < r' ∧
        Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r' φ a)
          diskUnitBoundaryFilter (𝓝 0)) →
      ∀ r : ℝ, 0 < r →
        Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r φ a)
          diskUnitBoundaryFilter (𝓝 0) :=
    fun hex _ hr ↦ tendsto_bergmanMetricAvgFun_zero_of_exists_single_radius hex hr
  have h14 :
      IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ) →
      Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r₀ φ a)
        diskUnitBoundaryFilter (𝓝 0) :=
    fun hT ↦ h24 (h12 hT)
  have h41 :
      Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r₀ φ a)
        diskUnitBoundaryFilter (𝓝 0) →
      IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ) :=
    fun h ↦ h31 (h23 (h52 (h45 h)))
  have h51 :
      (∃ r' : ℝ, 0 < r' ∧
        Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r' φ a)
          diskUnitBoundaryFilter (𝓝 0)) →
      IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ) :=
    fun h ↦ h31 (h23 (h52 h))
  refine List.tfae_of_forall (b := IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ))
    fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun h ↦ h31 (h23 h), h12⟩
  · exact ⟨h31, fun hT ↦ h23 (h12 hT)⟩
  · exact ⟨h41, h14⟩
  · exact ⟨h51, fun hT ↦ h45 (h14 hT)⟩

/-- `diskBoundaryFilter` (`a : ℂ`, `‖a‖ → 1⁻`) formulation of the five-way equivalence in
Theorem 1.1 (`\label{thm:main}`). -/
theorem theorem_main_diskBoundaryFilter_tfae (φ : Lp ℂ ∞ Complex.diskAreaMeasure)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    List.TFAE
      [ IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ),
        ∀ r : ℝ, 0 < r → Tendsto (bergmanMetricAvgFun r φ) diskBoundaryFilter (𝓝 0),
        ∃ r : ℕ → ℝ, StrictAnti r ∧ (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧
          ∀ j, Tendsto (bergmanMetricAvgFun (r j) φ) diskBoundaryFilter (𝓝 0),
        Tendsto (bergmanMetricAvgFun r₀ φ) diskBoundaryFilter (𝓝 0),
        ∃ r' : ℝ, 0 < r' ∧ Tendsto (bergmanMetricAvgFun r' φ) diskBoundaryFilter (𝓝 0) ] := by
  have htfae := theorem_main_tfae φ hr₀
  have h1 :
      (∀ r : ℝ, 0 < r →
        Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r φ a)
          diskUnitBoundaryFilter (𝓝 0)) ↔
      (∀ r : ℝ, 0 < r → Tendsto (bergmanMetricAvgFun r φ) diskBoundaryFilter (𝓝 0)) :=
    forall₂_congr fun r _ ↦ tendsto_bergmanMetricAvgFun_eq_diskBoundaryFilter r φ
  have h2 :
      (∃ r : ℕ → ℝ, StrictAnti r ∧ (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧
        ∀ j, Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun (r j) φ a)
          diskUnitBoundaryFilter (𝓝 0)) ↔
      (∃ r : ℕ → ℝ, StrictAnti r ∧ (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧
        ∀ j, Tendsto (bergmanMetricAvgFun (r j) φ) diskBoundaryFilter (𝓝 0)) := by
    simp_rw [tendsto_bergmanMetricAvgFun_eq_diskBoundaryFilter]
  have h3 :
      Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r₀ φ a)
          diskUnitBoundaryFilter (𝓝 0) ↔
        Tendsto (bergmanMetricAvgFun r₀ φ) diskBoundaryFilter (𝓝 0) :=
    tendsto_bergmanMetricAvgFun_eq_diskBoundaryFilter r₀ φ
  have h4 :
      (∃ r' : ℝ, 0 < r' ∧
        Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r' φ a)
          diskUnitBoundaryFilter (𝓝 0)) ↔
      (∃ r' : ℝ, 0 < r' ∧ Tendsto (bergmanMetricAvgFun r' φ) diskBoundaryFilter (𝓝 0)) := by
    simp_rw [tendsto_bergmanMetricAvgFun_eq_diskBoundaryFilter]
  refine List.tfae_of_forall (b := IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ))
    fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact h1.symm.trans (htfae.out 2 1)
  · exact h2.symm.trans (htfae.out 3 1)
  · exact h3.symm.trans (htfae.out 4 1)
  · exact h4.symm.trans (htfae.out 5 1)

/-- Pseudohyperbolic characterization in Theorem 1.1 (`\label{eq:main}`): $T_\varphi$ is compact
on $A^2(\mathbb{D})$ if and only if $M_\rho \varphi(a) \to 0$ as $|a| \to 1^-$ for every
$\rho \in (0, 1)$. -/
theorem theorem_main_pseudohyperbolic_iff (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ) ↔
      ∀ ρ ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanDiskAvgFun ρ φ a)
          diskUnitBoundaryFilter (𝓝 0) := by
  have h12 :
      IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ) ↔
        ∀ r : ℝ, 0 < r →
          Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r φ a)
            diskUnitBoundaryFilter (𝓝 0) :=
    (theorem_main_tfae φ zero_lt_one).out 1 2
  exact h12.trans (tendsto_bergmanMetricAvgFun_forall_iff_bergmanDiskAvgFun_forall φ)

/-- Single prescribed Bergman metric radius equivalence in Theorem 1.1: for any fixed $r_0 > 0$,
$T_\varphi$ is compact if and only if the $D(a, r_0)$-averages vanish as $|a| \to 1^-$. -/
theorem theorem_main_single_radius_iff (φ : Lp ℂ ∞ Complex.diskAreaMeasure)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ) ↔
      Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r₀ φ a)
        diskUnitBoundaryFilter (𝓝 0) :=
  (theorem_main_tfae φ hr₀).out 1 4

/-- Single prescribed pseudohyperbolic radius equivalence in Theorem 1.1: for any fixed
$\rho_0 \in (0, 1)$, $T_\varphi$ is compact if and only if $M_{\rho_0} \varphi(a) \to 0$ as
$|a| \to 1^-$. -/
theorem theorem_main_single_pseudohyperbolic_iff (φ : Lp ℂ ∞ Complex.diskAreaMeasure)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioo (0 : ℝ) 1) :
    IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ) ↔
      Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanDiskAvgFun ρ₀ φ a)
        diskUnitBoundaryFilter (𝓝 0) := by
  have hr₀ : 0 < Real.artanh ρ₀ := Real.artanh_pos hρ₀
  have heq :
      Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun (Real.artanh ρ₀) φ a)
          diskUnitBoundaryFilter (𝓝 0) ↔
        Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanDiskAvgFun ρ₀ φ a)
          diskUnitBoundaryFilter (𝓝 0) := by
    refine Filter.tendsto_congr fun a ↦ ?_
    rw [bergmanMetricAvgFun_eq_bergmanDiskAvgFun _ φ a.2,
      Real.tanh_artanh ⟨by linarith [hρ₀.1], hρ₀.2⟩]
  exact (theorem_main_single_radius_iff φ hr₀).trans heq

end TheoremMain

/-! ### 3. Theorem 1.2 (`\label{thm:carleson}`) -/

section TheoremCarleson

/-- **Theorem 1.2 (`\label{thm:carleson}`, `\label{eq:boxcondition}`)**: for
$\varphi \in L^\infty(\mathbb{D})$, $T_\varphi$ is compact on $A^2(\mathbb{D})$ if and only if
$\lim_{h \downarrow 0} \sup_{\theta \in \mathbb{R}} |C_h\varphi(\theta)| = 0$. -/
theorem theorem_carleson_iff (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ) ↔
      Tendsto (fun h : ℝ ↦ ⨆ θ : ℝ, ‖carlesonBoxAvg h φ θ‖) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun hT ↦ tendsto_ciSup_norm_carlesonBoxAvg_zero_of_isCompactOperator hT, fun hbox ↦ ?_⟩
  exact isCompactOperator_bergmanToeplitz_of_forall_radius_vanishing φ
    fun _ hr ↦ tendsto_bergmanMetricAvgFun_zero_of_uniform_carlesonBoxAvg hbox hr

/-- **Theorem 1.2 (`\label{eq:boximpliesdisk}`)**: uniform vanishing of Carleson box averages
implies vanishing of pseudohyperbolic disk averages $M_\rho \varphi(a) \to 0$ as $|a| \to 1^-$ for
every fixed $\rho \in (0, 1)$. -/
theorem theorem_carleson_box_implies_disk (φ : Lp ℂ ∞ Complex.diskAreaMeasure)
    (hbox : Tendsto (fun h : ℝ ↦ ⨆ θ : ℝ, ‖carlesonBoxAvg h φ θ‖) (𝓝[>] 0) (𝓝 0)) :
    ∀ ρ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanDiskAvgFun ρ φ a)
        diskUnitBoundaryFilter (𝓝 0) :=
  fun _ hρ ↦ tendsto_bergmanDiskAvgFun_zero_of_uniform_carlesonBoxAvg hbox hρ

end TheoremCarleson

/-! ### 4. Resolution of Zhu's Conjecture and Section 5 Counterexample -/

section ConjectureAndCounterexample

/-- Part `(C1) ⇔ (C2)` of Zhu's Conjecture (Section 1): for every fixed $r_0 > 0$, compactness of
$T_\varphi$ is equivalent to $\lim_{|a| \to 1^-} M_{\tanh r_0}\varphi(a) = 0$. -/
theorem theorem_zhu_conjecture_C1_iff_C2 (φ : Lp ℂ ∞ Complex.diskAreaMeasure)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ) ↔
      Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r₀ φ a)
        diskUnitBoundaryFilter (𝓝 0) :=
  theorem_main_single_radius_iff φ hr₀

/-- One-way implication `(C1) ⇒ (C3)` of Zhu's Conjecture (Section 1, `\label{eq:conj-box}`):
if $T_\varphi$ is compact on $A^2(\mathbb{D})$, then the Carleson box averages
$C_h\varphi(\theta)$ vanish as $h \downarrow 0$ for every fixed $\theta \in \mathbb{R}$. -/
theorem theorem_zhu_conjecture_C1_implies_C3 (φ : Lp ℂ ∞ Complex.diskAreaMeasure)
    (hT : IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ)) :
    ∀ θ : ℝ, Tendsto (fun h : ℝ ↦ carlesonBoxAvg h φ θ) (𝓝[>] 0) (𝓝 0) := by
  intro θ
  have hsup := (theorem_carleson_iff φ).mp hT
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) ?_ hsup)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
  exact le_ciSup (bddAbove_range_norm_carlesonBoxAvg hh.1 hh.2 φ) θ

/-- The counterexample symbol `counterexampleSymbolFun` takes values strictly in `{0, 1}`. -/
theorem counterexampleSymbolFun_zero_or_one (z : ℂ) :
    counterexampleSymbolFun z = 0 ∨ counterexampleSymbolFun z = 1 := by
  by_cases hz : z ∈ counterexampleSupport
  · exact Or.inr (counterexampleSymbolFun_apply_of_mem hz)
  · exact Or.inl (counterexampleSymbolFun_apply_of_notMem hz)

/-- Refutation of the angular pointwise part `(C3) ⇒ (C1)` of Zhu's Conjecture (Section 5,
`\label{thm:box-pointwise-counterexample}`): pointwise vanishing of Carleson box averages for all
$\theta \in \mathbb{R}$ does not imply compactness of $T_\varphi$. -/
theorem not_zhu_conjecture_pointwise_carleson :
    ¬ ∀ φ : Lp ℂ ∞ Complex.diskAreaMeasure,
      (∀ θ : ℝ, Tendsto (fun h : ℝ ↦ carlesonBoxAvg h φ θ) (𝓝[>] 0) (𝓝 0)) →
      IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ) := by
  intro hall
  exact box_pointwise_counterexample.2.2 (hall counterexampleSymbol box_pointwise_counterexample.1)

/-- Combined summary of Section 5 (`\label{thm:box-pointwise-counterexample}`):
`counterexampleSymbol` is represented by a measurable $\{0, 1\}$-valued symbol whose Carleson box
averages vanish at every fixed angle $\theta \in \mathbb{R}$, fail to vanish uniformly in $\theta$
at scales $h_{n+1} = 2^{-(n+1)^2 - 10}$, and generate a non-compact Toeplitz operator. -/
theorem counterexample_pointwise_carleson_not_compact :
    (∀ z : ℂ, counterexampleSymbolFun z = 0 ∨ counterexampleSymbolFun z = 1) ∧
    (∀ θ : ℝ,
      Tendsto (fun h : ℝ ↦ carlesonBoxAvg h counterexampleSymbol θ) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ n : ℕ, (1 / 32 : ℝ) ≤
      ⨆ θ : ℝ, ‖carlesonBoxAvg (counterexampleHeight n) counterexampleSymbol θ‖) ∧
    ¬ IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz counterexampleSymbol) :=
  ⟨counterexampleSymbolFun_zero_or_one, box_pointwise_counterexample⟩

end ConjectureAndCounterexample

end Papers.arxiv_2609_24614
