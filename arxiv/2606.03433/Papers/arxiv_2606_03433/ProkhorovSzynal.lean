module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradovic, Nikola Tuneski,
   "First-order Schwartian derivative and some classes of univalent functions",
   arXiv:2606.03433, https://arxiv.org/abs/2606.03433. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03433.Defs
public import PaperLib.Analysis.UnivalentFunctions.SchwarzCoeff
public import PaperLib.Analysis.UnivalentFunctions.QuadraticDiscMax

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Section 2: Prokhorov–Szynal Coefficient Lemma and Parameter Regions

Formalizes Lemma 1 (`\label{lem-1}`, Prokhorov–Szynal 1984) and the parameter-region memberships
used in Theorems 1–3 of Milutin Obradović and Nikola Tuneski, *First-order Schwartian derivative
and some classes of univalent functions* (`arXiv:2606.03433v1`), using standard Lean axioms:

- Defines the cubic Schwarz-class coefficient functional
  `prokhorovSzynalPsi ω μ ν = |c₃ + μ c₁ c₂ + ν c₁³|` via `Complex.taylorCoeffZero`, together with
  the parameter regions `prokhorovSzynalD1`, `prokhorovSzynalD2`, `prokhorovSzynalD6`, and the
  piecewise bound `prokhorovSzynalPhi`.
- Proves the sharp estimate `prokhorovSzynalPsi ω μ ν ≤ prokhorovSzynalPhi μ ν` for every Schwarz
  map `ω` (`Complex.IsSchwarzMap`) on `D₁ ∪ D₂ ∪ {(2, 1)} ∪ D₆`, with sharpness witnesses
  `ω(z) = z³` on `D₁ ∪ D₂ ∪ {(2, 1)}` and `ω(z) = z` on `D₆`.
- Proves the three parameter-region membership lemmas invoked in Theorems 1, 2, and 3.
-/

public section

namespace Papers.arxiv_2606_03433

open Complex Filter Metric Set Topology

/-! ### 1. Functional $\Psi$, parameter regions $D_1, D_2, D_6$, and bound $\Phi$ -/

/-- The cubic Prokhorov–Szynal coefficient functional
$$\Psi(\omega) = |c_3 + \mu c_1 c_2 + \nu c_1^3|$$
evaluated on Taylor coefficients $c_n = \mathrm{taylorCoeffZero}\,\omega\,n$ at the origin. -/
noncomputable def prokhorovSzynalPsi (ω : ℂ → ℂ) (μ ν : ℝ) : ℝ :=
  ‖taylorCoeffZero ω 3 + (μ : ℂ) * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
    (ν : ℂ) * (taylorCoeffZero ω 1) ^ 3‖

/-- Definitional unfolding of `prokhorovSzynalPsi`. -/
theorem prokhorovSzynalPsi_def :
    prokhorovSzynalPsi = fun (ω : ℂ → ℂ) (μ ν : ℝ) ↦
      ‖taylorCoeffZero ω 3 + (μ : ℂ) * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
        (ν : ℂ) * (taylorCoeffZero ω 1) ^ 3‖ := by
  rfl

/-- Evaluation formula for `prokhorovSzynalPsi`. -/
@[simp]
theorem prokhorovSzynalPsi_apply (ω : ℂ → ℂ) (μ ν : ℝ) :
    prokhorovSzynalPsi ω μ ν =
      ‖taylorCoeffZero ω 3 + (μ : ℂ) * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
        (ν : ℂ) * (taylorCoeffZero ω 1) ^ 3‖ := by
  rfl

/-- Expresses `prokhorovSzynalPsi` directly in terms of iterated derivatives at the origin. -/
theorem prokhorovSzynalPsi_eq_iteratedDeriv (ω : ℂ → ℂ) (μ ν : ℝ) :
    prokhorovSzynalPsi ω μ ν =
      ‖iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
        (ν : ℂ) * (deriv ω 0) ^ 3‖ := by
  rw [prokhorovSzynalPsi_apply]
  congr 1
  simp only [taylorCoeffZero_def, iteratedDeriv_one, Nat.factorial]
  push_cast
  ring

/-- The parameter region $D_1 = \{(\mu, \nu) : |\mu| \le 1/2,\; -1 \le \nu \le 1\}$. -/
def prokhorovSzynalD1 : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ 1 / 2 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1}

/-- The parameter region
$D_2 = \{(\mu, \nu) : 1/2 \le |\mu| \le 2,\; \frac{4}{27}(|\mu|+1)^3 - (|\mu|+1) \le \nu \le 1\}$.
-/
def prokhorovSzynalD2 : Set (ℝ × ℝ) :=
  {p | 1 / 2 ≤ |p.1| ∧ |p.1| ≤ 2 ∧
    (4 / 27) * (|p.1| + 1) ^ 3 - (|p.1| + 1) ≤ p.2 ∧ p.2 ≤ 1}

/-- The parameter region
$D_6 = \{(\mu, \nu) : 2 \le |\mu| \le 4,\; \frac{1}{12}(\mu^2 + 8) \le \nu\}$. -/
def prokhorovSzynalD6 : Set (ℝ × ℝ) :=
  {p | 2 ≤ |p.1| ∧ |p.1| ≤ 4 ∧ (p.1 ^ 2 + 8) / 12 ≤ p.2}

/-- Piecewise sharp upper bound $\Phi(\mu, \nu)$ on $D_1 \cup D_2 \cup \{(2, 1)\} \cup D_6$. -/
noncomputable def prokhorovSzynalPhi (μ ν : ℝ) : ℝ := by
  classical
  exact if (μ, ν) ∈ prokhorovSzynalD1 ∪ prokhorovSzynalD2 ∪ {((2 : ℝ), (1 : ℝ))} then 1
    else if (μ, ν) ∈ prokhorovSzynalD6 then |ν|
    else 0

/-- Characterization of membership in `prokhorovSzynalD1`. -/
@[simp]
theorem mem_prokhorovSzynalD1_iff {p : ℝ × ℝ} :
    p ∈ prokhorovSzynalD1 ↔ |p.1| ≤ 1 / 2 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 := by
  rfl

/-- Characterization of membership in `prokhorovSzynalD2`. -/
@[simp]
theorem mem_prokhorovSzynalD2_iff {p : ℝ × ℝ} :
    p ∈ prokhorovSzynalD2 ↔
      1 / 2 ≤ |p.1| ∧ |p.1| ≤ 2 ∧
        (4 / 27) * (|p.1| + 1) ^ 3 - (|p.1| + 1) ≤ p.2 ∧ p.2 ≤ 1 := by
  rfl

/-- Characterization of membership in `prokhorovSzynalD6`. -/
@[simp]
theorem mem_prokhorovSzynalD6_iff {p : ℝ × ℝ} :
    p ∈ prokhorovSzynalD6 ↔ 2 ≤ |p.1| ∧ |p.1| ≤ 4 ∧ (p.1 ^ 2 + 8) / 12 ≤ p.2 := by
  rfl

/-- The boundary point $(2, 1)$ belongs to $D_2$. -/
theorem two_one_mem_prokhorovSzynalD2 : ((2 : ℝ), (1 : ℝ)) ∈ prokhorovSzynalD2 := by
  rw [mem_prokhorovSzynalD2_iff]
  norm_num

/-- Evaluation of `prokhorovSzynalPhi` on $D_1 \cup D_2 \cup \{(2, 1)\}$. -/
theorem prokhorovSzynalPhi_of_mem_D1_D2 {μ ν : ℝ}
    (hp : (μ, ν) ∈ prokhorovSzynalD1 ∪ prokhorovSzynalD2 ∪ {((2 : ℝ), (1 : ℝ))}) :
    prokhorovSzynalPhi μ ν = 1 := by
  classical
  change (if (μ, ν) ∈ prokhorovSzynalD1 ∪ prokhorovSzynalD2 ∪ {((2 : ℝ), (1 : ℝ))} then 1
    else if (μ, ν) ∈ prokhorovSzynalD6 then |ν| else 0) = 1
  simp only [hp, ↓reduceIte]

/-- Evaluation of `prokhorovSzynalPhi` on $D_6$. -/
theorem prokhorovSzynalPhi_of_mem_D6 {μ ν : ℝ} (hp : (μ, ν) ∈ prokhorovSzynalD6) :
    prokhorovSzynalPhi μ ν = |ν| := by
  classical
  change (if (μ, ν) ∈ prokhorovSzynalD1 ∪ prokhorovSzynalD2 ∪ {((2 : ℝ), (1 : ℝ))} then 1
    else if (μ, ν) ∈ prokhorovSzynalD6 then |ν| else 0) = |ν|
  split_ifs with h12
  · rw [mem_prokhorovSzynalD6_iff] at hp
    have hν1 : ν ≤ 1 := by
      rcases h12 with (h1 | h2) | hpt
      · exact (mem_prokhorovSzynalD1_iff.mp h1).2.2
      · exact (mem_prokhorovSzynalD2_iff.mp h2).2.2.2
      · rw [mem_singleton_iff, Prod.mk.injEq] at hpt
        exact hpt.2.le
    have hμsq : 4 ≤ μ ^ 2 := by
      have h2 : (2 : ℝ) ^ 2 ≤ |μ| ^ 2 := by nlinarith [hp.1]
      rw [sq_abs] at h2
      linarith
    have hν_eq : ν = 1 := by linarith [hp.2.2]
    rw [hν_eq, abs_one]
  · rfl

/-! ### 2. Region $D_6$ and invariance / convexity helpers -/

/-- Prokhorov–Szynal bound on region $D_6$: $\Psi(\omega) \le |\nu|$. -/
theorem prokhorovSzynalPsi_le_of_mem_D6 {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {μ ν : ℝ}
    (hp : (μ, ν) ∈ prokhorovSzynalD6) :
    prokhorovSzynalPsi ω μ ν ≤ |ν| := by
  rw [mem_prokhorovSzynalD6_iff] at hp
  have hν_pos : 0 < ν := by nlinarith [sq_nonneg μ, hp.2.2]
  rw [prokhorovSzynalPsi_eq_iteratedDeriv, abs_of_pos hν_pos]
  exact hω.norm_prokhorovSzynal_le hp.1 hp.2.1 hp.2.2

private lemma prokhorovSzynalPsi_comp_mul {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {u : ℂ}
    (hu : ‖u‖ = 1) (μ ν : ℝ) :
    prokhorovSzynalPsi (fun z ↦ ω (u * z)) μ ν = prokhorovSzynalPsi ω μ ν := by
  rw [prokhorovSzynalPsi_eq_iteratedDeriv, prokhorovSzynalPsi_eq_iteratedDeriv,
    hω.deriv_comp_mul_zero u, hω.iteratedDeriv_two_comp_mul_zero_div_two u,
    hω.iteratedDeriv_three_comp_mul_zero_div_six u]
  have hfac :
      u ^ 3 * (iteratedDeriv 3 ω 0 / 6) +
        (μ : ℂ) * (u * deriv ω 0) * (u ^ 2 * (iteratedDeriv 2 ω 0 / 2)) +
        (ν : ℂ) * (u * deriv ω 0) ^ 3 =
      u ^ 3 * (iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
        (ν : ℂ) * (deriv ω 0) ^ 3) := by ring
  rw [hfac, norm_mul, norm_pow, hu, one_pow, one_mul]

private lemma prokhorovSzynalPsi_neg (ω : ℂ → ℂ) (μ ν : ℝ) :
    prokhorovSzynalPsi (fun z ↦ -ω z) (-μ) ν = prokhorovSzynalPsi ω μ ν := by
  rw [prokhorovSzynalPsi_eq_iteratedDeriv, prokhorovSzynalPsi_eq_iteratedDeriv]
  have hd1 : deriv (fun z ↦ -ω z) 0 = -deriv ω 0 := deriv.neg
  have hd2 : iteratedDeriv 2 (fun z ↦ -ω z) 0 / 2 = -(iteratedDeriv 2 ω 0 / 2) := by
    rw [iteratedDeriv_fun_neg]; ring
  have hd3 : iteratedDeriv 3 (fun z ↦ -ω z) 0 / 6 = -(iteratedDeriv 3 ω 0 / 6) := by
    rw [iteratedDeriv_fun_neg]; ring
  rw [hd1, hd2, hd3]
  have hrew :
      -(iteratedDeriv 3 ω 0 / 6) + ((-μ : ℝ) : ℂ) * -deriv ω 0 * -(iteratedDeriv 2 ω 0 / 2) +
        (ν : ℂ) * (-deriv ω 0) ^ 3 =
      -(iteratedDeriv 3 ω 0 / 6 + (μ : ℂ) * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
        (ν : ℂ) * (deriv ω 0) ^ 3) := by push_cast; ring
  rw [hrew, norm_neg]

private lemma prokhorovSzynalPsi_of_norm_deriv_eq_one {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (hc1 : ‖deriv ω 0‖ = 1) (μ ν : ℝ) :
    prokhorovSzynalPsi ω μ ν = |ν| := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ_diff : DifferentiableOn ℂ (dslope ω 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hω.differentiableOn
  have hψ0 : dslope ω 0 0 = deriv ω 0 := dslope_same ω 0
  have hismax : IsMaxOn (norm ∘ dslope ω 0) (Metric.ball 0 1) 0 := fun z hz ↦ by
    change ‖dslope ω 0 z‖ ≤ ‖dslope ω 0 0‖
    rw [hψ0, hc1]; exact hω.norm_dslope_le_one hz
  have hconst : EqOn (dslope ω 0) (Function.const ℂ (dslope ω 0 0)) (Metric.ball 0 1) :=
    eq_const_of_exists_max hψ_diff h0 hismax
  have hω_eq : EqOn ω (fun z ↦ deriv ω 0 * z) (Metric.ball 0 1) := fun z hz ↦ by
    have h := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
    rw [← h, hconst hz, Function.const_apply, hψ0, mul_comm]
  have hev : ω =ᶠ[𝓝 (0 : ℂ)] fun z ↦ deriv ω 0 * z :=
    hω_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)
  have hc2 : iteratedDeriv 2 ω 0 = 0 := by
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]; simp
  have hc3 : iteratedDeriv 3 ω 0 = 0 := by
    rw [hev.iteratedDeriv_eq 3, iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]; simp
  rw [prokhorovSzynalPsi_eq_iteratedDeriv, hc2, hc3]
  simp only [zero_div, mul_zero, add_zero, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_pow, hc1, one_pow, mul_one]

private lemma exists_schur_rotated {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (hlt : ‖deriv ω 0‖ < 1) (μ ν : ℝ) :
    ∃ (r : ℝ) (d₁ d₂ : ℂ),
      0 ≤ r ∧ r < 1 ∧ ‖d₁‖ ≤ 1 ∧ ‖d₂‖ ≤ 1 - ‖d₁‖ ^ 2 ∧
      prokhorovSzynalPsi ω μ ν =
        ‖((1 - r ^ 2 : ℝ) : ℂ) * d₂ - (r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * d₁ ^ 2 +
          (μ : ℂ) * (r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * d₁ + (ν : ℂ) * (r : ℂ) ^ 3‖ := by
  set c₁ : ℂ := deriv ω 0
  set r : ℝ := ‖c₁‖
  have hr0 : 0 ≤ r := norm_nonneg c₁
  let α : ℂ := if c₁ = 0 then 1 else (r : ℂ) / c₁
  have hα_norm : ‖α‖ = 1 := by
    by_cases hc0 : c₁ = 0
    · simp [α, hc0]
    · simp only [α, hc0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact div_self (norm_ne_zero_iff.mpr hc0)
  have hα_mul : α * c₁ = (r : ℂ) := by
    by_cases hc0 : c₁ = 0
    · simp [α, hc0, r]
    · simp [α, hc0, div_mul_cancel₀ _ hc0]
  let ω₁ : ℂ → ℂ := fun z ↦ ω (α * z)
  have hω₁ : IsSchwarzMap ω₁ := hω.comp_mul hα_norm.le
  have hω₁_d : deriv ω₁ 0 = (r : ℂ) := by rw [hω.deriv_comp_mul_zero α]; exact hα_mul
  have hω₁_lt : ‖deriv ω₁ 0‖ < 1 := by
    rw [hω₁_d, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hlt
  obtain ⟨g, _, hd₁_le, hd₂_le, h2_rep, h3_rep⟩ := hω₁.exists_schur_coeff_two_three_repr hω₁_lt
  rw [hω₁_d, Complex.norm_real, Real.norm_of_nonneg hr0] at h2_rep h3_rep
  simp only [conj_ofReal, ofReal_pow] at h2_rep h3_rep
  refine ⟨r, deriv g 0, iteratedDeriv 2 g 0 / 2, hr0, hlt, hd₁_le, hd₂_le, ?_⟩
  rw [← prokhorovSzynalPsi_comp_mul hω hα_norm μ ν, prokhorovSzynalPsi_eq_iteratedDeriv]
  change ‖iteratedDeriv 3 ω₁ 0 / 6 + (μ : ℂ) * deriv ω₁ 0 * (iteratedDeriv 2 ω₁ 0 / 2) +
    (ν : ℂ) * (deriv ω₁ 0) ^ 3‖ = _
  rw [hω₁_d, h2_rep, h3_rep]
  congr 1; push_cast; ring

private lemma norm_affine_le_max {A B : ℂ} {x₁ x x₂ M : ℝ}
    (h1 : x₁ ≤ x) (h2 : x ≤ x₂) (hM1 : ‖A + (x₁ : ℂ) * B‖ ≤ M) (hM2 : ‖A + (x₂ : ℂ) * B‖ ≤ M) :
    ‖A + (x : ℂ) * B‖ ≤ M := by
  rcases eq_or_lt_of_le (h1.trans h2) with heq | hlt
  · rwa [show x = x₁ from le_antisymm (h2.trans heq.symm.le) h1]
  · set t : ℝ := (x - x₁) / (x₂ - x₁)
    have hden : 0 < x₂ - x₁ := sub_pos.mpr hlt
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h1) hden.le
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hden).mpr (sub_le_sub_right h2 x₁))
    have hlin : (x : ℂ) = ((1 - t : ℝ) : ℂ) * (x₁ : ℂ) + (t : ℂ) * (x₂ : ℂ) := by
      have hr : x = (1 - t) * x₁ + t * x₂ := by dsimp [t]; field_simp [hden.ne']; ring
      exact_mod_cast hr
    have hcomb : A + (x : ℂ) * B =
        ((1 - t : ℝ) : ℂ) * (A + (x₁ : ℂ) * B) + (t : ℂ) * (A + (x₂ : ℂ) * B) := by
      rw [hlin]; push_cast; ring
    calc
      ‖A + (x : ℂ) * B‖
          ≤ ‖((1 - t : ℝ) : ℂ) * (A + (x₁ : ℂ) * B)‖ + ‖(t : ℂ) * (A + (x₂ : ℂ) * B)‖ := by
            rw [hcomb]; exact norm_add_le _ _
      _ = (1 - t) * ‖A + (x₁ : ℂ) * B‖ + t * ‖A + (x₂ : ℂ) * B‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
      _ ≤ (1 - t) * M + t * M := by gcongr
      _ = M := by ring

/-! ### 3. Region $D_1$ -/

/-- Prokhorov–Szynal bound on region $D_1$: $\Psi(\omega) \le 1$. -/
theorem prokhorovSzynalPsi_le_one_of_mem_D1 {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {μ ν : ℝ}
    (hp : (μ, ν) ∈ prokhorovSzynalD1) :
    prokhorovSzynalPsi ω μ ν ≤ 1 := by
  rw [mem_prokhorovSzynalD1_iff] at hp
  dsimp only at hp
  have hν_abs : |ν| ≤ 1 := abs_le.mpr hp.2
  have hc1_le : ‖deriv ω 0‖ ≤ 1 := by
    simpa [dslope_same] using hω.norm_dslope_le_one (mem_ball_self one_pos)
  rcases hc1_le.eq_or_lt with hc1_eq | hc1_lt
  · rw [prokhorovSzynalPsi_of_norm_deriv_eq_one hω hc1_eq μ ν]; exact hν_abs
  · obtain ⟨r, d₁, d₂, hr0, hr1, hd1, hd2, hpsi⟩ := exists_schur_rotated hω hc1_lt μ ν
    set s : ℝ := ‖d₁‖
    have hs0 : 0 ≤ s := norm_nonneg d₁
    have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
    have hn1 : ‖((1 - r ^ 2 : ℝ) : ℂ) * d₂‖ ≤ (1 - r ^ 2) * (1 - s ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r]
      exact mul_le_mul_of_nonneg_left hd2 h1r
    have hn2 : ‖(r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * d₁ ^ 2‖ = (1 - r ^ 2) * r * s ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hr0, Real.norm_of_nonneg h1r, norm_pow]; ring
    have hn3 : ‖(μ : ℂ) * (r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * d₁‖ ≤
        (1 / 2) * r * (1 - r ^ 2) * s := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hr0, Real.norm_of_nonneg h1r]
      have hfac : 0 ≤ r * (1 - r ^ 2) * s := by positivity
      calc |μ| * r * (1 - r ^ 2) * s = |μ| * (r * (1 - r ^ 2) * s) := by ring
        _ ≤ (1 / 2) * (r * (1 - r ^ 2) * s) := mul_le_mul_of_nonneg_right hp.1 hfac
        _ = (1 / 2) * r * (1 - r ^ 2) * s := by ring
    have hn4 : ‖(ν : ℂ) * (r : ℂ) ^ 3‖ ≤ r ^ 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr0]
      nlinarith [pow_nonneg hr0 3]
    have htri : prokhorovSzynalPsi ω μ ν ≤ (1 - r ^ 2) * (1 - s ^ 2) +
        (1 - r ^ 2) * r * s ^ 2 + (1 / 2) * r * (1 - r ^ 2) * s + r ^ 3 := by
      rw [hpsi]
      have t1 := norm_add_le (((1 - r ^ 2 : ℝ) : ℂ) * d₂ -
        (r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * d₁ ^ 2 +
        (μ : ℂ) * (r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * d₁) ((ν : ℂ) * (r : ℂ) ^ 3)
      have t2 := norm_add_le (((1 - r ^ 2 : ℝ) : ℂ) * d₂ -
        (r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * d₁ ^ 2)
        ((μ : ℂ) * (r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * d₁)
      have t3 := norm_sub_le (((1 - r ^ 2 : ℝ) : ℂ) * d₂)
        ((r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * d₁ ^ 2)
      linarith
    have hsos :
        1 - ((1 - r ^ 2) * (1 - s ^ 2) + (1 - r ^ 2) * r * s ^ 2 +
          (1 / 2) * r * (1 - r ^ 2) * s + r ^ 3) =
        (1 - r) * ((1 / 4) * (r - s) ^ 2 + (1 / 2) * r ^ 2 * (1 - s) +
          (3 / 4) * s ^ 2 * (1 - r ^ 2) + (1 / 4) * r ^ 2 * (1 - s ^ 2)) := by ring
    have hsos_nn :
        0 ≤ (1 - r) * ((1 / 4) * (r - s) ^ 2 + (1 / 2) * r ^ 2 * (1 - s) +
          (3 / 4) * s ^ 2 * (1 - r ^ 2) + (1 / 4) * r ^ 2 * (1 - s ^ 2)) := by
      have : 0 ≤ 1 - s := by linarith
      have : 0 ≤ 1 - s ^ 2 := by nlinarith
      have : 0 ≤ 1 - r := by linarith
      positivity
    linarith

/-! ### 4. Region $D_2$ via the Choi–Kim–Sugawa quadratic disc maximum -/

private lemma lower_boundary_cubic_le_one {m r : ℝ} (hm0 : 0 ≤ m) (hr0 : 0 ≤ r) :
    -(4 * m ^ 3 - 3 * m) * r ^ 3 + (3 * m) * r * (1 - r ^ 2) ≤ 1 := by
  have hid :
      1 - (-(4 * m ^ 3 - 3 * m) * r ^ 3 + (3 * m) * r * (1 - r ^ 2)) =
      (1 + m * r) * (1 - 2 * m * r) ^ 2 := by ring
  have hnn : 0 ≤ (1 + m * r) * (1 - 2 * m * r) ^ 2 := by positivity
  linarith

private lemma lower_boundary_affine_le_one {m r : ℝ} (hm1 : 1 / 2 ≤ m) (hm2 : m ≤ 1)
    (hr0 : 0 < r) (hrB : (3 * m - 1) * r < 2 * (1 - r)) :
    1 - r ^ 2 - (4 * m ^ 3 - 3 * m) * r ^ 3 +
      (1 / 4) * (3 * m - 1) ^ 2 * r ^ 2 * (1 + r) ≤ 1 := by
  set μ : ℝ := 3 * m - 1
  set ν₀ : ℝ := 4 * m ^ 3 - 3 * m
  have hμ0 : 0 ≤ μ := by dsimp [μ]; linarith
  have hμ2 : μ ≤ 2 := by dsimp [μ]; linarith
  set r₁ : ℝ := 2 / (μ + 2)
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
  have hr_lt : r < r₁ := by dsimp [r₁]; rw [lt_div_iff₀ (by linarith)]; linarith
  let L : ℝ → ℝ := fun x ↦ 1 + ν₀ * x - (1 / 4) * μ ^ 2 * (1 + x)
  have hL0 : 0 ≤ L 0 := by dsimp [L]; nlinarith
  have hLr₁ : 0 ≤ L r₁ := by
    have hμr₁ : μ * r₁ = 2 * (1 - r₁) := by
      dsimp [r₁]; field_simp [show μ + 2 ≠ 0 by linarith]; ring
    have hmul : r₁ ^ 2 * L r₁ = 1 - (-ν₀ * r₁ ^ 3 + (3 * m) * r₁ * (1 - r₁ ^ 2)) := by
      have hμ_eq : 3 * m = μ + 1 := by dsimp [μ]; ring
      dsimp [L]
      rw [hμ_eq]
      linear_combination -(1 / 4) * (1 + r₁) * (μ * r₁ + 2 * (1 - r₁)) * hμr₁ +
        (1 - r₁ ^ 2) * hμr₁
    have hcub := lower_boundary_cubic_le_one (by linarith : 0 ≤ m) hr₁_pos.le
    exact nonneg_of_mul_nonneg_right (by dsimp [ν₀] at hmul; linarith) (sq_pos_of_pos hr₁_pos)
  have hL_eq : L r = (1 - r / r₁) * L 0 + (r / r₁) * L r₁ := by
    dsimp [L]; field_simp [hr₁_pos.ne']; ring
  have hLr : 0 ≤ L r := by
    have h1 : 0 ≤ r / r₁ := div_nonneg hr0.le hr₁_pos.le
    have h2 : 0 ≤ 1 - r / r₁ := sub_nonneg.mpr ((div_le_one hr₁_pos).mpr hr_lt.le)
    rw [hL_eq]; nlinarith
  have hdiff :
      1 - (1 - r ^ 2 - ν₀ * r ^ 3 + (1 / 4) * μ ^ 2 * r ^ 2 * (1 + r)) = r ^ 2 * L r := by
    dsimp [L]; ring
  nlinarith [sq_nonneg r]

private lemma lower_boundary_choiKimSugawaR_le_one {m r : ℝ} (hm1 : 1 / 2 ≤ m) (hm2 : m ≤ 1)
    (hr0 : 0 < r) (hr1 : r < 1) (hν₀_pos : 0 < 4 * m ^ 3 - 3 * m) :
    (1 - r ^ 2) *
      choiKimSugawaR ((4 * m ^ 3 - 3 * m) * r ^ 3 / (1 - r ^ 2)) ((3 * m - 1) * r) (-r) ≤ 1 := by
  set μ : ℝ := 3 * m - 1
  set ν₀ : ℝ := 4 * m ^ 3 - 3 * m
  set A : ℝ := ν₀ * r ^ 3 / (1 - r ^ 2)
  set B : ℝ := μ * r
  set C : ℝ := -r
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have hμ_ge : 1 / 2 ≤ μ := by dsimp [μ]; linarith
  have hμ_le : μ ≤ 2 := by dsimp [μ]; linarith
  have hν₀_le1 : ν₀ ≤ 1 := by
    have : 1 - ν₀ = (1 - m) * (2 * m + 1) ^ 2 := by dsimp [ν₀]; ring
    have : 0 ≤ 1 - m := by linarith
    nlinarith [sq_nonneg (2 * m + 1)]
  have hA_pos : 0 < A := div_pos (mul_pos hν₀_pos (pow_pos hr0 3)) h1r
  have hB_pos : 0 < B := by dsimp [B]; positivity
  rw [choiKimSugawaR_def, abs_of_pos hA_pos, abs_of_pos hB_pos, abs_neg, abs_of_pos hr0,
    abs_of_pos (mul_pos hA_pos hB_pos)]
  split_ifs with hR1 hR2
  · exfalso
    have hdiff : r * (B + 4 * A) - A * B =
        r ^ 2 * (μ * (1 - r ^ 2) + (4 - μ) * ν₀ * r ^ 2) / (1 - r ^ 2) := by
      dsimp [A, B]; field_simp [h1r.ne']; ring
    have h4μ : 0 < 4 - μ := by linarith
    have hpos : 0 < r ^ 2 * (μ * (1 - r ^ 2) + (4 - μ) * ν₀ * r ^ 2) / (1 - r ^ 2) := by
      positivity
    linarith
  · have hrew : (1 - r ^ 2) * (-A + B + r) = -ν₀ * r ^ 3 + (3 * m) * r * (1 - r ^ 2) := by
      dsimp [A, B, μ]; field_simp [h1r.ne']; ring
    rw [hrew]; exact lower_boundary_cubic_le_one (by linarith) hr0.le
  · push Not at hR1 hR2
    set D : ℝ := μ + (4 + μ) * ν₀
    set u₀ : ℝ := μ / D
    have hD_pos : 0 < D := by dsimp [D]; positivity
    have hu₀_pos : 0 < u₀ := div_pos (by linarith) hD_pos
    have hu₀_lt : u₀ < r ^ 2 := by
      have hdiff : (1 - r ^ 2) * (A * B - r * (B - 4 * A)) = r ^ 2 * (D * r ^ 2 - μ) := by
        dsimp [A, B, D]; field_simp [h1r.ne']; ring
      have hpos : 0 < r ^ 2 * (D * r ^ 2 - μ) := by nlinarith only [hdiff, h1r, hR2]
      have hDu : 0 < D * r ^ 2 - μ := pos_of_mul_pos_right hpos (sq_nonneg r)
      dsimp [u₀]; rw [div_lt_iff₀ hD_pos]; linarith
    have hr2_lt1 : r ^ 2 < 1 := by nlinarith only [hr0, hr1]
    have hμsq_ge : 4 * ν₀ ≤ μ ^ 2 := by
      have : μ ^ 2 - 4 * ν₀ = (1 - m) * (16 * m ^ 2 + 7 * m + 1) := by dsimp [μ, ν₀]; ring
      have : 0 ≤ 1 - m := by linarith
      have : 0 ≤ (1 - m) * (16 * m ^ 2 + 7 * m + 1) := by positivity
      linarith
    have hrad_nn : 0 ≤ 1 - B ^ 2 / (4 * A * C) := by
      have h4AC : 4 * A * C < 0 := by dsimp [C]; nlinarith only [hA_pos, hr0]
      have : B ^ 2 / (4 * A * C) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg B) h4AC.le
      linarith
    have hlhs_nn : 0 ≤ (1 - r ^ 2) * ((A + r) * Real.sqrt (1 - B ^ 2 / (4 * A * C))) := by
      positivity
    have hsq_eq :
        ((1 - r ^ 2) * ((A + r) * Real.sqrt (1 - B ^ 2 / (4 * A * C)))) ^ 2 =
        (1 - (1 - ν₀) * r ^ 2) ^ 2 * (μ ^ 2 - (μ ^ 2 - 4 * ν₀) * r ^ 2) / (4 * ν₀) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nn]
      dsimp [A, B, C]; field_simp [h1r.ne', hr0.ne', hν₀_pos.ne']; ring
    have hmono :
        (1 - (1 - ν₀) * r ^ 2) ^ 2 * (μ ^ 2 - (μ ^ 2 - 4 * ν₀) * r ^ 2) ≤
        (1 - (1 - ν₀) * u₀) ^ 2 * (μ ^ 2 - (μ ^ 2 - 4 * ν₀) * u₀) := by
      have hf1 : 0 ≤ 1 - (1 - ν₀) * r ^ 2 := by nlinarith only [hr2_lt1, hν₀_pos, hν₀_le1]
      have hf2 : 1 - (1 - ν₀) * r ^ 2 ≤ 1 - (1 - ν₀) * u₀ := by nlinarith only [hu₀_lt, hν₀_le1]
      have hg1 : 0 ≤ μ ^ 2 - (μ ^ 2 - 4 * ν₀) * r ^ 2 := by
        nlinarith only [hr2_lt1, hν₀_pos, hμsq_ge, sq_nonneg μ]
      have hg2 : μ ^ 2 - (μ ^ 2 - 4 * ν₀) * r ^ 2 ≤ μ ^ 2 - (μ ^ 2 - 4 * ν₀) * u₀ := by
        nlinarith only [hu₀_lt, hμsq_ge]
      exact mul_le_mul (pow_le_pow_left₀ hf1 hf2 2) hg2 hg1 (sq_nonneg _)
    set r₀ : ℝ := Real.sqrt u₀
    have hr₀_nn : 0 ≤ r₀ := Real.sqrt_nonneg u₀
    have hr₀_sq : r₀ ^ 2 = u₀ := Real.sq_sqrt hu₀_pos.le
    have hval_u₀ :
        (1 - (1 - ν₀) * u₀) ^ 2 * (μ ^ 2 - (μ ^ 2 - 4 * ν₀) * u₀) / (4 * ν₀) =
        (-ν₀ * r₀ ^ 3 + (3 * m) * r₀ * (1 - r₀ ^ 2)) ^ 2 := by
      have hμ1 : 3 * m = μ + 1 := by dsimp [μ]; ring
      have hr₀_eq : (-ν₀ * r₀ ^ 3 + (3 * m) * r₀ * (1 - r₀ ^ 2)) ^ 2 =
          u₀ * ((1 - u₀) * (μ + 1) - ν₀ * u₀) ^ 2 := by rw [hμ1, ← hr₀_sq]; ring
      rw [hr₀_eq]; dsimp [u₀, D]; field_simp [hD_pos.ne', hν₀_pos.ne']; ring
    have hcub₀ : -ν₀ * r₀ ^ 3 + (3 * m) * r₀ * (1 - r₀ ^ 2) ≤ 1 :=
      lower_boundary_cubic_le_one (by linarith) hr₀_nn
    have hcub₀_nn : 0 ≤ -ν₀ * r₀ ^ 3 + (3 * m) * r₀ * (1 - r₀ ^ 2) := by
      have hμ1 : 3 * m = μ + 1 := by dsimp [μ]; ring
      have hfac : -ν₀ * r₀ ^ 3 + (3 * m) * r₀ * (1 - r₀ ^ 2) =
          r₀ * ((μ + 2) ^ 2 * ν₀ / D) := by
        have h1 : -ν₀ * r₀ ^ 3 + (3 * m) * r₀ * (1 - r₀ ^ 2) =
            r₀ * ((1 - u₀) * (μ + 1) - ν₀ * u₀) := by rw [hμ1, ← hr₀_sq]; ring
        rw [h1]; congr 1; dsimp [u₀, D]; field_simp [hD_pos.ne']; ring
      rw [hfac]; positivity
    have hsq_le1 :
        ((1 - r ^ 2) * ((A + r) * Real.sqrt (1 - B ^ 2 / (4 * A * C)))) ^ 2 ≤ 1 := by
      rw [hsq_eq]
      calc (1 - (1 - ν₀) * r ^ 2) ^ 2 * (μ ^ 2 - (μ ^ 2 - 4 * ν₀) * r ^ 2) / (4 * ν₀)
            ≤ (1 - (1 - ν₀) * u₀) ^ 2 * (μ ^ 2 - (μ ^ 2 - 4 * ν₀) * u₀) / (4 * ν₀) :=
              div_le_div_of_nonneg_right hmono (by positivity)
        _ = (-ν₀ * r₀ ^ 3 + (3 * m) * r₀ * (1 - r₀ ^ 2)) ^ 2 := hval_u₀
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ hcub₀_nn hcub₀ 2
        _ = 1 := one_pow 2
    nlinarith only [hlhs_nn, hsq_le1]

private lemma lower_boundary_choiKimSugawaY_le_one {m r : ℝ} (hm1 : 1 / 2 ≤ m) (hm2 : m ≤ 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    (1 - r ^ 2) *
      choiKimSugawaY ((4 * m ^ 3 - 3 * m) * r ^ 3 / (1 - r ^ 2)) ((3 * m - 1) * r) (-r) ≤ 1 := by
  set μ : ℝ := 3 * m - 1
  set ν₀ : ℝ := 4 * m ^ 3 - 3 * m
  set A : ℝ := ν₀ * r ^ 3 / (1 - r ^ 2)
  set B : ℝ := μ * r
  set C : ℝ := -r
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have hμ_ge : 1 / 2 ≤ μ := by dsimp [μ]; linarith
  have hμ_le : μ ≤ 2 := by dsimp [μ]; linarith
  have hC_abs : |C| = r := by dsimp [C]; rw [abs_neg, abs_of_pos hr0]
  have hB_abs : |B| = μ * r := abs_of_pos (by dsimp [B]; positivity)
  have hAC_mul : (1 - r ^ 2) * (A * C) = -ν₀ * r ^ 4 := by
    dsimp [A, C]; field_simp [h1r.ne']
  rw [choiKimSugawaY_def]
  by_cases hAC : 0 ≤ A * C
  · simp only [hAC, ↓reduceIte]
    have hν₀_le0 : ν₀ ≤ 0 := by nlinarith only [hAC, h1r, hAC_mul, pow_pos hr0 4]
    have hA_abs : |A| = -A := abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hν₀_le0 (pow_nonneg hr0.le 3)) h1r.le)
    split_ifs with h1a
    · rw [hA_abs, hB_abs, hC_abs]
      have hrew : (1 - r ^ 2) * (-A + μ * r + r) = -ν₀ * r ^ 3 + (3 * m) * r * (1 - r ^ 2) := by
        dsimp [A, μ]; field_simp [h1r.ne']; ring
      rw [hrew]; exact lower_boundary_cubic_le_one (by linarith) hr0.le
    · push Not at h1a
      rw [hA_abs, hC_abs]
      rw [hB_abs, hC_abs] at h1a
      have hrew : (1 - r ^ 2) * (1 + -A + B ^ 2 / (4 * (1 - r))) =
          1 - r ^ 2 - ν₀ * r ^ 3 + (1 / 4) * μ ^ 2 * r ^ 2 * (1 + r) := by
        dsimp [A, B]; field_simp [h1r.ne', show 1 - r ≠ 0 by linarith]; ring
      rw [hrew]; exact lower_boundary_affine_le_one hm1 hm2 hr0 h1a
  · simp only [hAC, ↓reduceIte]
    have hν₀_pos : 0 < ν₀ := by
      have hAC_lt : A * C < 0 := lt_of_not_ge hAC
      nlinarith only [hAC_lt, h1r, hAC_mul, pow_pos hr0 4]
    have hA_abs : |A| = A := abs_of_pos (div_pos (mul_pos hν₀_pos (pow_pos hr0 3)) h1r)
    split_ifs with h2a h2b
    · rw [hA_abs, hC_abs]
      have hltB : μ * r < 2 * (1 - r) := by rw [hB_abs, hC_abs] at h2a; exact h2a.2
      have hrew : (1 - r ^ 2) * (1 - A + B ^ 2 / (4 * (1 - r))) =
          1 - r ^ 2 - ν₀ * r ^ 3 + (1 / 4) * μ ^ 2 * r ^ 2 * (1 + r) := by
        dsimp [A, B]; field_simp [h1r.ne', show 1 - r ≠ 0 by linarith]; ring
      rw [hrew]; exact lower_boundary_affine_le_one hm1 hm2 hr0 hltB
    · rw [hA_abs, hC_abs]
      have hrew : (1 - r ^ 2) * (1 + A + B ^ 2 / (4 * (1 + r))) =
          1 - r ^ 2 + ν₀ * r ^ 3 + (1 / 4) * μ ^ 2 * r ^ 2 * (1 - r) := by
        dsimp [A, B]; field_simp [h1r.ne', show 1 + r ≠ 0 by linarith]; ring
      rw [hrew]
      have hν₀_le1 : ν₀ ≤ 1 := by
        have : 1 - ν₀ = (1 - m) * (2 * m + 1) ^ 2 := by dsimp [ν₀]; ring
        have : 0 ≤ 1 - m := by linarith
        nlinarith [sq_nonneg (2 * m + 1)]
      have hid : 1 - (1 - r ^ 2 + ν₀ * r ^ 3 + (1 / 4) * μ ^ 2 * r ^ 2 * (1 - r)) =
          r ^ 2 * ((1 - r) * (1 - μ ^ 2 / 4) + r * (1 - ν₀)) := by ring
      have : 0 ≤ 1 - μ ^ 2 / 4 := by nlinarith
      have : 0 ≤ 1 - r := by linarith
      have : 0 ≤ 1 - ν₀ := by linarith
      have : 0 ≤ r ^ 2 * ((1 - r) * (1 - μ ^ 2 / 4) + r * (1 - ν₀)) := by positivity
      linarith
    · exact lower_boundary_choiKimSugawaR_le_one hm1 hm2 hr0 hr1 hν₀_pos

private lemma prokhorovSzynalPsi_le_one_on_lower_boundary {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    {μ : ℝ} (hμ1 : 1 / 2 ≤ μ) (hμ2 : μ ≤ 2) :
    prokhorovSzynalPsi ω μ ((4 / 27) * (μ + 1) ^ 3 - (μ + 1)) ≤ 1 := by
  set m : ℝ := (μ + 1) / 3
  have hm1 : 1 / 2 ≤ m := by dsimp [m]; linarith
  have hm2 : m ≤ 1 := by dsimp [m]; linarith
  have hμ_eq : μ = 3 * m - 1 := by dsimp [m]; ring
  set ν₀ : ℝ := 4 * m ^ 3 - 3 * m
  have hν₀_eq : (4 / 27) * (μ + 1) ^ 3 - (μ + 1) = ν₀ := by rw [hμ_eq]; dsimp [ν₀]; ring
  rw [hν₀_eq]
  have hν₀_abs : |ν₀| ≤ 1 := by
    rw [abs_le]
    have : ν₀ + 1 = (m + 1) * (2 * m - 1) ^ 2 := by dsimp [ν₀]; ring
    have : 1 - ν₀ = (1 - m) * (2 * m + 1) ^ 2 := by dsimp [ν₀]; ring
    have : 0 ≤ (m + 1) * (2 * m - 1) ^ 2 := by positivity
    have : 0 ≤ 1 - m := by linarith
    have : 0 ≤ (1 - m) * (2 * m + 1) ^ 2 := by positivity
    exact ⟨by linarith, by linarith⟩
  have hc1_le : ‖deriv ω 0‖ ≤ 1 := by
    simpa [dslope_same] using hω.norm_dslope_le_one (mem_ball_self one_pos)
  rcases hc1_le.eq_or_lt with hc1_eq | hc1_lt
  · rw [prokhorovSzynalPsi_of_norm_deriv_eq_one hω hc1_eq μ ν₀]; exact hν₀_abs
  · obtain ⟨r, d₁, d₂, hr0, hr1, hd1, hd2, hpsi⟩ := exists_schur_rotated hω hc1_lt μ ν₀
    rcases hr0.eq_or_lt with rfl | hr_pos
    · rw [hpsi]
      simp only [zero_pow two_ne_zero, sub_zero, ofReal_one, one_mul, ofReal_zero, zero_mul,
        add_zero, zero_pow (by decide : 3 ≠ 0), mul_zero]
      nlinarith [sq_nonneg ‖d₁‖]
    · have h1r : 0 < 1 - r ^ 2 := by nlinarith
      set A : ℝ := ν₀ * r ^ 3 / (1 - r ^ 2)
      set B : ℝ := μ * r
      set C : ℝ := -r
      have hfactor :
          ((1 - r ^ 2 : ℝ) : ℂ) * d₂ - (r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * d₁ ^ 2 +
            (μ : ℂ) * (r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) * d₁ + (ν₀ : ℂ) * (r : ℂ) ^ 3 =
          ((1 - r ^ 2 : ℝ) : ℂ) * (d₂ + ((A : ℂ) + (B : ℂ) * d₁ + (C : ℂ) * d₁ ^ 2)) := by
        have h1rC : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by
          have : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1r.ne'
          simpa using this
        dsimp [A, B, C]; push_cast; field_simp [h1rC]; ring
      have hcks := norm_quad_add_one_sub_norm_sq_le_choiKimSugawaY A B C
        (mem_closedBall_zero_iff.mpr hd1)
      calc prokhorovSzynalPsi ω μ ν₀
            = (1 - r ^ 2) * ‖d₂ + ((A : ℂ) + (B : ℂ) * d₁ + (C : ℂ) * d₁ ^ 2)‖ := by
              rw [hpsi, hfactor, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r.le]
        _ ≤ (1 - r ^ 2) * (‖d₂‖ + ‖(A : ℂ) + (B : ℂ) * d₁ + (C : ℂ) * d₁ ^ 2‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) h1r.le
        _ ≤ (1 - r ^ 2) * (‖(A : ℂ) + (B : ℂ) * d₁ + (C : ℂ) * d₁ ^ 2‖ + 1 - ‖d₁‖ ^ 2) := by
              nlinarith
        _ ≤ (1 - r ^ 2) * choiKimSugawaY A B C := mul_le_mul_of_nonneg_left hcks h1r.le
        _ ≤ 1 := by
              dsimp [A, B, C, ν₀]; rw [hμ_eq]
              exact lower_boundary_choiKimSugawaY_le_one hm1 hm2 hr_pos hr1

private lemma prokhorovSzynalPsi_le_one_of_mem_D2_nonneg {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    {μ ν : ℝ} (hμ1 : 1 / 2 ≤ μ) (hμ2 : μ ≤ 2)
    (hν1 : (4 / 27) * (μ + 1) ^ 3 - (μ + 1) ≤ ν) (hν2 : ν ≤ 1) :
    prokhorovSzynalPsi ω μ ν ≤ 1 := by
  have h01 : prokhorovSzynalPsi ω 0 1 ≤ 1 :=
    prokhorovSzynalPsi_le_one_of_mem_D1 hω (by rw [mem_prokhorovSzynalD1_iff]; norm_num)
  have h21 : prokhorovSzynalPsi ω 2 1 ≤ 1 := by
    simpa using prokhorovSzynalPsi_le_of_mem_D6 hω (μ := 2) (ν := 1)
      (by rw [mem_prokhorovSzynalD6_iff]; norm_num)
  have htop : prokhorovSzynalPsi ω μ 1 ≤ 1 := by
    have hrew : ∀ x : ℝ, prokhorovSzynalPsi ω x 1 =
        ‖(taylorCoeffZero ω 3 + (1 : ℂ) * (taylorCoeffZero ω 1) ^ 3) +
          (x : ℂ) * (taylorCoeffZero ω 1 * taylorCoeffZero ω 2)‖ := fun x ↦ by
      rw [prokhorovSzynalPsi_apply]; congr 1; push_cast; ring
    rw [hrew μ]
    exact norm_affine_le_max (x₁ := 0) (x₂ := 2) (by linarith) hμ2
      (by rwa [← hrew 0]) (by rwa [← hrew 2])
  have hbot : prokhorovSzynalPsi ω μ ((4 / 27) * (μ + 1) ^ 3 - (μ + 1)) ≤ 1 :=
    prokhorovSzynalPsi_le_one_on_lower_boundary hω hμ1 hμ2
  rw [prokhorovSzynalPsi_apply] at hbot htop ⊢
  exact norm_affine_le_max hν1 hν2 hbot htop

/-- Prokhorov–Szynal bound on region $D_2$: $\Psi(\omega) \le 1$. -/
theorem prokhorovSzynalPsi_le_one_of_mem_D2 {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {μ ν : ℝ}
    (hp : (μ, ν) ∈ prokhorovSzynalD2) :
    prokhorovSzynalPsi ω μ ν ≤ 1 := by
  rw [mem_prokhorovSzynalD2_iff] at hp
  rcases le_or_gt 0 μ with hμ | hμ
  · rw [abs_of_nonneg hμ] at hp
    exact prokhorovSzynalPsi_le_one_of_mem_D2_nonneg hω hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  · rw [abs_of_neg hμ] at hp
    rw [← prokhorovSzynalPsi_neg ω μ ν]
    exact prokhorovSzynalPsi_le_one_of_mem_D2_nonneg hω.neg hp.1 hp.2.1 hp.2.2.1 hp.2.2.2

/-! ### 5. Lemma 1 and sharpness witnesses -/

/-- Lemma 1 on $D_1 \cup D_2 \cup \{(2, 1)\}$: $\Psi(\omega) \le 1$. -/
theorem lemma_one_prokhorov_szynal_D1_D2 {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {μ ν : ℝ}
    (hp : (μ, ν) ∈ prokhorovSzynalD1 ∪ prokhorovSzynalD2 ∪ {((2 : ℝ), (1 : ℝ))}) :
    prokhorovSzynalPsi ω μ ν ≤ 1 := by
  rcases hp with (h1 | h2) | hpt
  · exact prokhorovSzynalPsi_le_one_of_mem_D1 hω h1
  · exact prokhorovSzynalPsi_le_one_of_mem_D2 hω h2
  · rw [mem_singleton_iff, Prod.mk.injEq] at hpt
    rcases hpt with ⟨rfl, rfl⟩
    exact prokhorovSzynalPsi_le_one_of_mem_D2 hω two_one_mem_prokhorovSzynalD2

/-- Lemma 1 on $D_6$: $\Psi(\omega) \le |\nu|$. -/
theorem lemma_one_prokhorov_szynal_D6 {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {μ ν : ℝ}
    (hp : (μ, ν) ∈ prokhorovSzynalD6) :
    prokhorovSzynalPsi ω μ ν ≤ |ν| :=
  prokhorovSzynalPsi_le_of_mem_D6 hω hp

/-- **Lemma 1** (`\label{lem-1}`, Prokhorov–Szynal): for every Schwarz map $\omega$ and every
$(\mu, \nu) \in D_1 \cup D_2 \cup \{(2, 1)\} \cup D_6$,
$$\Psi(\omega) = |c_3 + \mu c_1 c_2 + \nu c_1^3| \le \Phi(\mu, \nu).$$ -/
theorem lemma_one_prokhorov_szynal {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {μ ν : ℝ}
    (hp : (μ, ν) ∈ prokhorovSzynalD1 ∪ prokhorovSzynalD2 ∪ {((2 : ℝ), (1 : ℝ))} ∪
      prokhorovSzynalD6) :
    prokhorovSzynalPsi ω μ ν ≤ prokhorovSzynalPhi μ ν := by
  rcases hp with h12 | h6
  · rw [prokhorovSzynalPhi_of_mem_D1_D2 h12]; exact lemma_one_prokhorov_szynal_D1_D2 hω h12
  · rw [prokhorovSzynalPhi_of_mem_D6 h6]; exact lemma_one_prokhorov_szynal_D6 hω h6

/-- Sharpness witness $\omega(z) = z^3$ for Lemma 1 on $D_1 \cup D_2 \cup \{(2, 1)\}$:
`z ↦ z ^ 3` is a Schwarz map with `prokhorovSzynalPsi (fun z ↦ z ^ 3) μ ν = 1`. -/
theorem prokhorovSzynalPsi_pow_three (μ ν : ℝ) :
    IsSchwarzMap (fun z : ℂ ↦ z ^ 3) ∧ prokhorovSzynalPsi (fun z : ℂ ↦ z ^ 3) μ ν = 1 := by
  refine ⟨norm_prokhorovSzynal_pow_three.1, ?_⟩
  rw [prokhorovSzynalPsi_eq_iteratedDeriv]
  have hd1 : deriv (fun z : ℂ ↦ z ^ 3) = fun z ↦ 3 * z ^ 2 := funext fun z ↦ by
    rw [(hasDerivAt_pow 3 z).deriv]; norm_num
  have hd2 : deriv (deriv (fun z : ℂ ↦ z ^ 3)) = fun z ↦ 6 * z := funext fun z ↦ by
    rw [hd1]
    have h : HasDerivAt (fun w : ℂ ↦ 3 * w ^ 2) (3 * ((2 : ℕ) * z ^ (2 - 1))) z :=
      (hasDerivAt_pow 2 z).const_mul 3
    rw [h.deriv]; norm_num; ring
  have hc1 : deriv (fun z : ℂ ↦ z ^ 3) 0 = 0 := by rw [hd1]; norm_num
  have hc2 : iteratedDeriv 2 (fun z : ℂ ↦ z ^ 3) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2]; norm_num
  have hc3 : iteratedDeriv 3 (fun z : ℂ ↦ z ^ 3) 0 = 6 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2]; simp
  rw [hc1, hc2, hc3]; norm_num

/-- Sharpness witness $\omega(z) = z$ for Lemma 1 on $D_6$: `id` is a Schwarz map with
`prokhorovSzynalPsi id μ ν = |ν|`. -/
theorem prokhorovSzynalPsi_id (μ ν : ℝ) :
    IsSchwarzMap id ∧ prokhorovSzynalPsi id μ ν = |ν| := by
  have hid : IsSchwarzMap id := isSchwarzMap_iff.mpr ⟨differentiableOn_id, mapsTo_id _, rfl⟩
  exact ⟨hid, prokhorovSzynalPsi_of_norm_deriv_eq_one hid (by simp) μ ν⟩

/-- Sharpness of **Lemma 1**: for every $(\mu, \nu) \in D_1 \cup D_2 \cup \{(2, 1)\} \cup D_6$,
there exists a Schwarz map $\omega$ attaining $\Psi(\omega) = \Phi(\mu, \nu)$. -/
theorem lemma_one_prokhorov_szynal_sharp {μ ν : ℝ}
    (hp : (μ, ν) ∈ prokhorovSzynalD1 ∪ prokhorovSzynalD2 ∪ {((2 : ℝ), (1 : ℝ))} ∪
      prokhorovSzynalD6) :
    ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧ prokhorovSzynalPsi ω μ ν = prokhorovSzynalPhi μ ν := by
  rcases hp with h12 | h6
  · refine ⟨fun z ↦ z ^ 3, (prokhorovSzynalPsi_pow_three μ ν).1, ?_⟩
    rw [prokhorovSzynalPhi_of_mem_D1_D2 h12, (prokhorovSzynalPsi_pow_three μ ν).2]
  · refine ⟨id, (prokhorovSzynalPsi_id μ ν).1, ?_⟩
    rw [prokhorovSzynalPhi_of_mem_D6 h6, (prokhorovSzynalPsi_id μ ν).2]

/-! ### 6. Parameter-region membership lemmas for Theorems 1–3 -/

/-- Parameter membership for Theorem 1: for $0 \le \alpha < 1$,
$(\frac{2}{3}(4\alpha - 1), \frac{6\alpha^2 - 4\alpha + 1}{3}) \in D_1 \cup D_2$. -/
theorem theorem_one_params_mem_D1_union_D2 {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ((2 / 3) * (4 * α - 1), (6 * α ^ 2 - 4 * α + 1) / 3) ∈
      prokhorovSzynalD1 ∪ prokhorovSzynalD2 := by
  have hν_ge : -1 ≤ (6 * α ^ 2 - 4 * α + 1) / 3 := by nlinarith [sq_nonneg (3 * α - 1)]
  have hν_le : (6 * α ^ 2 - 4 * α + 1) / 3 ≤ 1 := by
    have : 1 - (6 * α ^ 2 - 4 * α + 1) / 3 = (2 / 3) * (1 - α) * (3 * α + 1) := by ring
    nlinarith
  by_cases hmid : 1 / 16 ≤ α ∧ α ≤ 7 / 16
  · left; rw [mem_prokhorovSzynalD1_iff]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hν_ge, hν_le⟩
  · right; rw [mem_prokhorovSzynalD2_iff]
    rcases lt_or_ge α (1 / 16) with hlow | hge
    · rw [abs_of_neg (by linarith : (2 / 3) * (4 * α - 1) < 0)]
      refine ⟨by linarith, by linarith, ?_, hν_le⟩
      set t : ℝ := -((2 / 3) * (4 * α - 1)) + 1
      have ht0 : 0 ≤ t := by dsimp [t]; linarith
      have ht2 : t ≤ 5 / 3 := by dsimp [t]; linarith
      have hcub : (4 / 27) * t ^ 3 - t ≤ 0 := by nlinarith [sq_nonneg t]
      have hν_pos : 0 ≤ (6 * α ^ 2 - 4 * α + 1) / 3 := by nlinarith [sq_nonneg (3 * α - 1)]
      linarith
    · have hhigh : 7 / 16 < α := lt_of_not_ge fun hle ↦ hmid ⟨hge, hle⟩
      rw [abs_of_nonneg (by linarith : 0 ≤ (2 / 3) * (4 * α - 1))]
      refine ⟨by linarith, by linarith, ?_, hν_le⟩
      have hfac :
          (6 * α ^ 2 - 4 * α + 1) / 3 -
            ((4 / 27) * ((2 / 3) * (4 * α - 1) + 1) ^ 3 - ((2 / 3) * (4 * α - 1) + 1)) =
          (1 - α) * (2048 * α ^ 2 + 1358 * α + 482) / 729 := by ring
      have : 0 ≤ 1 - α := by linarith
      have : 0 ≤ (1 - α) * (2048 * α ^ 2 + 1358 * α + 482) / 729 := by positivity
      linarith

/-- Parameter membership for Theorem 2: for $-1/2 \le \alpha < 1$,
$(\alpha + 1, \alpha) \in D_2$. -/
theorem theorem_two_params_mem_D2 {α : ℝ} (hα0 : -1 / 2 ≤ α) (hα1 : α < 1) :
    (α + 1, α) ∈ prokhorovSzynalD2 := by
  rw [mem_prokhorovSzynalD2_iff, abs_of_nonneg (by linarith : 0 ≤ α + 1)]
  refine ⟨by linarith, by linarith, ?_, by linarith⟩
  have hfac :
      α - ((4 / 27) * (α + 1 + 1) ^ 3 - (α + 1 + 1)) =
      2 * (1 - α) * (2 * (α + 1 / 2) ^ 2 + 12 * (α + 1 / 2) + 9 / 2) / 27 := by ring
  have : 0 ≤ 1 - α := by linarith
  have : 0 ≤ α + 1 / 2 := by linarith
  have : 0 ≤ 2 * (1 - α) * (2 * (α + 1 / 2) ^ 2 + 12 * (α + 1 / 2) + 9 / 2) / 27 := by positivity
  linarith

/-- Parameter membership for Theorem 3: for $0 < \alpha \le 1$,
$(2 + \alpha / 2, 1 + \alpha / 2) \in D_6$. -/
theorem theorem_three_params_mem_D6 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (2 + α / 2, 1 + α / 2) ∈ prokhorovSzynalD6 := by
  rw [mem_prokhorovSzynalD6_iff, abs_of_nonneg (by linarith : 0 ≤ 2 + α / 2)]
  exact ⟨by linarith, by linarith, by nlinarith⟩

end Papers.arxiv_2606_03433
