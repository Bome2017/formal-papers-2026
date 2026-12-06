module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, Tomasz Małolepszy, Janusz
   Matkowski, "Perturbations of Cauchy differences", arXiv:2603.19242 (v1),
   https://arxiv.org/abs/2603.19242. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2603_19242.Defs

/-!
# Exponential Cauchy Differences and Levi-Civita Type Perturbations

Formalization of Section 2.2 (`Proposition 4`, `Corollaries 12–13`, `Theorem 2`, and the remarks
after `Corollary 13` and `Theorem 2`, `Cauchy_differences.tex:1121-1425`) of Eszter Gselmann,
Tomasz Małolepszy, and Janusz Matkowski, *Perturbations of Cauchy differences*
(`arXiv:2603.19242v1`), together with the repaired evaluation at `0` in `Corollary 13`
(`Cauchy_differences.tex:1217-1231`, `README.md` Formalization Notes Item 3) and joint non-vacuity
witnesses.
-/

public section

namespace Papers.arxiv_2603_19242

/-! ### Section 2.2, Proposition 4 (`Cauchy_differences.tex:1121-1136`) and Corollaries 12–13 -/

section ExponentialSingleArgument

/-- **Proposition 4 (`Cauchy_differences.tex:1121-1136`)**: Let `(G, ·)` be a monoid and `𝔽` be a
field. If `f, α : G → 𝔽` satisfy `f (x * y) - f x * f y = α (x * y)` for all `x, y : G`, then
there exists an exponential function `m : G → 𝔽` (`IsMulExponential m`) such that
`f x = f 1 * m x` and `α x = f 1 * (1 - f 1) * m x` for all `x : G`. -/
theorem exists_isMulExponential_of_expCauchyDiff_eq_apply_mul {G 𝔽 : Type*} [Monoid G] [Field 𝔽]
    {f α : G → 𝔽} (h : ∀ x y : G, f (x * y) - f x * f y = α (x * y)) :
    ∃ m : G → 𝔽, IsMulExponential m ∧
      (∀ x : G, f x = f 1 * m x) ∧
      (∀ x : G, α x = f 1 * (1 - f 1) * m x) := by
  let ftilde : G → 𝔽 := fun x ↦ f x - α x
  have hftilde : ∀ x y : G, ftilde (x * y) = f x * f y := by
    intro x y
    dsimp [ftilde]
    have hxy := h x y
    linear_combination hxy
  have h1 : ∀ x : G, ftilde x = f 1 * f x := by
    intro x
    have hx := hftilde 1 x
    rwa [one_mul] at hx
  by_cases hf1 : f 1 = 0
  · refine ⟨0, IsMulExponential.zero, fun x ↦ ?_, fun x ↦ ?_⟩
    · have hxx := hftilde x x
      rw [h1 (x * x), hf1, zero_mul] at hxx
      have hfx : f x = 0 := mul_self_eq_zero.mp hxx.symm
      simp [hf1, hfx]
    · have hfx : f x = 0 := by
        have hxx := hftilde x x
        rw [h1 (x * x), hf1, zero_mul] at hxx
        exact mul_self_eq_zero.mp hxx.symm
      have hx := h x 1
      rw [mul_one, hf1, mul_zero, sub_zero, hfx] at hx
      simp [hf1, hx.symm]
  · let m : G → 𝔽 := fun x ↦ f x / f 1
    have hm : IsMulExponential m := by
      intro x y
      dsimp [m]
      have hxy := hftilde x y
      rw [h1 (x * y)] at hxy
      rw [div_mul_div_comm, div_eq_div_iff hf1 (mul_ne_zero hf1 hf1)]
      linear_combination hxy * f 1
    refine ⟨m, hm, fun x ↦ ?_, fun x ↦ ?_⟩
    · dsimp [m]
      rw [mul_div_cancel₀ _ hf1]
    · have hfx : f x = f 1 * m x := by dsimp [m]; rw [mul_div_cancel₀ _ hf1]
      have hft := h1 x
      dsimp [ftilde] at hft
      rw [hfx] at hft
      linear_combination -hft

/-- Converse direction of **Proposition 4 (`Cauchy_differences.tex:1121-1136`)**: If `m : G → 𝔽`
is exponential and `c : 𝔽` is a constant, then `f x = c * m x` and `α x = c * (1 - c) * m x`
satisfy `f (x * y) - f x * f y = α (x * y)` for all `x, y : G`. -/
theorem expCauchyDiff_eq_apply_mul_of_isMulExponential {G 𝔽 : Type*} [Mul G] [CommRing 𝔽]
    {m : G → 𝔽} (hm : IsMulExponential m) (c : 𝔽) (x y : G) :
    (c * m (x * y)) - (c * m x) * (c * m y) = c * (1 - c) * m (x * y) := by
  rw [hm x y]
  ring

/-- **Corollary 12 (`Cauchy_differences.tex:1200-1214`)**: Let `𝔽` be a field (in particular `ℝ`
or `ℂ`). If `f, α : 𝔽ˣ → 𝔽` satisfy `f (x * y) - f x * f y = α (x * y)` for all `x, y : 𝔽ˣ`, then
there exists an exponential function `m : 𝔽ˣ → 𝔽` (`IsMulExponential m`) such that
`f x = f 1 * m x` and `α x = f 1 * (1 - f 1) * m x` for all `x : 𝔽ˣ`. -/
theorem units_expCauchyDiff_eq_apply_mul {𝔽 : Type*} [Field 𝔽] {f α : 𝔽ˣ → 𝔽}
    (h : ∀ x y : 𝔽ˣ, f (x * y) - f x * f y = α (x * y)) :
    ∃ m : 𝔽ˣ → 𝔽, IsMulExponential m ∧
      (∀ x : 𝔽ˣ, f x = f 1 * m x) ∧
      (∀ x : 𝔽ˣ, α x = f 1 * (1 - f 1) * m x) :=
  exists_isMulExponential_of_expCauchyDiff_eq_apply_mul h

/-- **Corollary 13 (`Cauchy_differences.tex:1217-1231`, repaired evaluation at `0`, `README.md`
Formalization Notes Item 3)**: Let `𝔽` be a field (in particular `ℝ` or `ℂ`). If `f, α : 𝔽 → 𝔽`
satisfy `f (x + y) - f x * f y = α (x + y)` for all `x, y : 𝔽`, then there exists an exponential
function `m : 𝔽 → 𝔽` (`∀ x y : 𝔽, m (x + y) = m x * m y`) such that `f x = f 0 * m x` and
`α x = f 0 * (1 - f 0) * m x` for all `x : 𝔽`. -/
theorem field_add_expCauchyDiff_eq_apply_mul {𝔽 : Type*} [Field 𝔽] {f α : 𝔽 → 𝔽}
    (h : ∀ x y : 𝔽, f (x + y) - f x * f y = α (x + y)) :
    ∃ m : 𝔽 → 𝔽, (∀ x y : 𝔽, m (x + y) = m x * m y) ∧
      (∀ x : 𝔽, f x = f 0 * m x) ∧
      (∀ x : 𝔽, α x = f 0 * (1 - f 0) * m x) := by
  let f' : Multiplicative 𝔽 → 𝔽 := fun x ↦ f (Multiplicative.toAdd x)
  let α' : Multiplicative 𝔽 → 𝔽 := fun x ↦ α (Multiplicative.toAdd x)
  obtain ⟨m', hm', hf', hα'⟩ := exists_isMulExponential_of_expCauchyDiff_eq_apply_mul
    (G := Multiplicative 𝔽) (f := f') (α := α') fun x y ↦
      h (Multiplicative.toAdd x) (Multiplicative.toAdd y)
  refine ⟨fun x ↦ m' (Multiplicative.ofAdd x),
    fun x y ↦ hm' (Multiplicative.ofAdd x) (Multiplicative.ofAdd y),
    fun x ↦ hf' (Multiplicative.ofAdd x),
    fun x ↦ hα' (Multiplicative.ofAdd x)⟩

/-- **Counterexample to the unamended statement of Corollary 13 (`Cauchy_differences.tex:1217-1231`,
`README.md` Formalization Notes Item 3)**: On `(ℝ, +)`, `f x = (1 / 2) * Real.exp x` and
`α x = (1 / 4) * Real.exp x` solve `f (x + y) - f x * f y = α (x + y)`, yet there does not exist an
exponential function `m : ℝ → ℝ` satisfying `f x = f 1 * m x` for all `x : ℝ` (since
`f 0 = 1 / 2 ≠ (1 / 2) * Real.exp 1 = f 1`). -/
theorem counterexample_cor12_unamended :
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.exp x
    let α : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * Real.exp x
    (∀ x y : ℝ, f (x + y) - f x * f y = α (x + y)) ∧
    ¬ ∃ m : ℝ → ℝ, (∀ x y : ℝ, m (x + y) = m x * m y) ∧
        (∀ x : ℝ, f x = f 1 * m x) := by
  dsimp only
  refine ⟨fun x y ↦ by rw [Real.exp_add]; ring, ?_⟩
  rintro ⟨m, hm, hf⟩
  have hm0 : m 0 = m 0 * m 0 := by simpa using hm 0 0
  have hf0 : (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.exp 1 * m 0 := by
    simpa [Real.exp_zero] using hf 0
  have hfac : m 0 * (1 - m 0) = 0 := by linear_combination hm0
  rcases mul_eq_zero.mp hfac with h0 | h1
  · rw [h0, mul_zero] at hf0
    norm_num at hf0
  · have hm01 : m 0 = 1 := by linarith
    rw [hm01, mul_one] at hf0
    have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith

private lemma isRegularOn_congr_of_isOpen {f g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : IsRegularOn f U) (hfg : ∀ x ∈ U, g x = f x) : IsRegularOn g U := by
  rcases hf with hc | ⟨x₀, hx₀, hcat⟩ | ⟨E, hEU, hEm, hEpos, hEae⟩ | ⟨V, hVo, hVne, hVU, M, hM⟩
  · exact Or.inl (hc.congr hfg)
  · refine Or.inr (Or.inl ⟨x₀, hx₀, hcat.congr ?_⟩)
    filter_upwards [hU.mem_nhds hx₀] with y hy
    exact (hfg y hy).symm
  · refine Or.inr (Or.inr (Or.inl ⟨E, hEU, hEm, hEpos, hEae.congr ?_⟩))
    filter_upwards [MeasureTheory.ae_restrict_mem₀ hEm] with y hy
    exact (hfg y (hEU hy)).symm
  · exact Or.inr (Or.inr (Or.inr ⟨V, hVo, hVne, hVU, M, fun x hx ↦ by
      rw [hfg x (hVU hx)]; exact hM x hx⟩))

/-- **Remark after Corollary 13 (Multiplicative real regular solutions)**: Let `f, α : ℝ → ℝ`
satisfy `f (x * y) - f x * f y = α (x * y)` for all `x, y ≠ 0`. If `f` is regular on `ℝ \ {0}`,
or if `α` is regular on `ℝ \ {0}` with `f 1 ≠ 0` and `f 1 ≠ 1`, then there exists `m : ℝ → ℝ`
which on `ℝ \ {0}` is identically zero, `|x| ^ μ`, or `Real.sign x * |x| ^ μ` for some `μ : ℝ`,
such that `f x = f 1 * m x` and `α x = f 1 * (1 - f 1) * m x` for all `x ≠ 0`. -/
theorem units_real_regular_expCauchyDiff_eq_apply_mul {f α : ℝ → ℝ}
    (h : ∀ x ≠ (0 : ℝ), ∀ y ≠ (0 : ℝ), f (x * y) - f x * f y = α (x * y))
    (hreg : IsRegularOn f {x : ℝ | x ≠ 0} ∨
      (IsRegularOn α {x : ℝ | x ≠ 0} ∧ f 1 ≠ 0 ∧ f 1 ≠ 1)) :
    ∃ m : ℝ → ℝ,
      ((∀ x ≠ (0 : ℝ), m x = 0) ∨
       (∃ μ : ℝ, ∀ x ≠ (0 : ℝ), m x = |x| ^ μ) ∨
       (∃ μ : ℝ, ∀ x ≠ (0 : ℝ), m x = Real.sign x * |x| ^ μ)) ∧
      (∀ x ≠ (0 : ℝ), f x = f 1 * m x) ∧
      (∀ x ≠ (0 : ℝ), α x = f 1 * (1 - f 1) * m x) := by
  obtain ⟨m', hm', hf', hα'⟩ := units_expCauchyDiff_eq_apply_mul
    (f := fun u : ℝˣ ↦ f u.1) (α := fun u : ℝˣ ↦ α u.1)
    fun u v ↦ h u.1 u.ne_zero v.1 v.ne_zero
  let m₀ : ℝ → ℝ := fun x ↦ if hx : x = 0 then 0 else m' (Units.mk0 x hx)
  have hm₀_eq : ∀ (x : ℝ) (hx : x ≠ 0), m₀ x = m' (Units.mk0 x hx) :=
    fun x hx ↦ dite_eq_right fun h ↦ absurd h hx
  have hm₀_mul : ∀ x ∈ {x : ℝ | x ≠ 0}, ∀ y ∈ {x : ℝ | x ≠ 0}, m₀ (x * y) = m₀ x * m₀ y := by
    intro x hx y hy
    rw [hm₀_eq (x * y) (mul_ne_zero hx hy), hm₀_eq x hx, hm₀_eq y hy]
    have hmk : Units.mk0 (x * y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy :=
      Units.ext rfl
    rw [hmk, hm']
  have hf₀ : ∀ x ≠ (0 : ℝ), f x = f 1 * m₀ x := by
    intro x hx
    simpa [hm₀_eq x hx] using hf' (Units.mk0 x hx)
  have hα₀ : ∀ x ≠ (0 : ℝ), α x = f 1 * (1 - f 1) * m₀ x := by
    intro x hx
    simpa [hm₀_eq x hx] using hα' (Units.mk0 x hx)
  have hex : ∃ m : ℝ → ℝ,
      IsRegularOn m {x : ℝ | x ≠ 0} ∧
      (∀ x ∈ {x : ℝ | x ≠ 0}, ∀ y ∈ {x : ℝ | x ≠ 0}, m (x * y) = m x * m y) ∧
      (∀ x ≠ (0 : ℝ), f x = f 1 * m x) ∧
      (∀ x ≠ (0 : ℝ), α x = f 1 * (1 - f 1) * m x) := by
    by_cases hf1_0 : f 1 = 0
    · refine ⟨0, IsRegularOn.of_continuous continuous_const _, fun _ _ _ _ ↦ by simp,
        fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [hf₀ x hx, hf1_0]; ring
      · rw [hα₀ x hx, hf1_0]; ring
    · by_cases hf1_1 : f 1 = 1
      · refine ⟨m₀, ?_, hm₀_mul, hf₀, hα₀⟩
        rcases hreg with hreg_f | ⟨_, _, hne1⟩
        · refine isRegularOn_congr_of_isOpen isOpen_ne hreg_f fun x hx ↦ ?_
          rw [hf₀ x hx, hf1_1, one_mul]
        · exact absurd hf1_1 hne1
      · refine ⟨m₀, ?_, hm₀_mul, hf₀, hα₀⟩
        rcases hreg with hreg_f | ⟨hreg_α, _, _⟩
        · refine isRegularOn_congr_of_isOpen isOpen_ne
            (hreg_f.const_mul (f 1)⁻¹) fun x hx ↦ ?_
          rw [hf₀ x hx, inv_mul_cancel_left₀ hf1_0]
        · have hc : f 1 * (1 - f 1) ≠ 0 := mul_ne_zero hf1_0 (sub_ne_zero.mpr (Ne.symm hf1_1))
          refine isRegularOn_congr_of_isOpen isOpen_ne
            (hreg_α.const_mul (f 1 * (1 - f 1))⁻¹) fun x hx ↦ ?_
          rw [hα₀ x hx, inv_mul_cancel_left₀ hc]
  obtain ⟨m, hm_reg, hm_mul, hf_eq, hα_eq⟩ := hex
  exact ⟨m, (isRegularOn_mulDomain_exp_iff (Or.inl rfl) hm_mul).mp hm_reg, hf_eq, hα_eq⟩

/-- **Remark after Corollary 13 (Additive real regular solutions)**: Let `f, α : ℝ → ℝ` satisfy
`f (x + y) - f x * f y = α (x + y)` for all `x, y : ℝ`. If `f` is regular on `ℝ`, or if `α` is
regular on `ℝ` with `f 0 ≠ 0` and `f 0 ≠ 1`, then there exists `m : ℝ → ℝ` which is either
identically zero or `fun x ↦ Real.exp (lam * x)` for some `lam : ℝ`, such that
`f x = f 0 * m x` and `α x = f 0 * (1 - f 0) * m x` for all `x : ℝ`. -/
theorem real_add_regular_expCauchyDiff_eq_apply_mul {f α : ℝ → ℝ}
    (h : ∀ x y : ℝ, f (x + y) - f x * f y = α (x + y))
    (hreg : IsRegularOn f Set.univ ∨
      (IsRegularOn α Set.univ ∧ f 0 ≠ 0 ∧ f 0 ≠ 1)) :
    ∃ m : ℝ → ℝ,
      ((∀ x : ℝ, m x = 0) ∨ (∃ lam : ℝ, ∀ x : ℝ, m x = Real.exp (lam * x))) ∧
      (∀ x : ℝ, f x = f 0 * m x) ∧
      (∀ x : ℝ, α x = f 0 * (1 - f 0) * m x) := by
  obtain ⟨m₀, hm₀_add, hf₀, hα₀⟩ := field_add_expCauchyDiff_eq_apply_mul h
  have hex : ∃ m : ℝ → ℝ,
      IsRegularOn m Set.univ ∧
      (∀ x y : ℝ, m (x + y) = m x * m y) ∧
      (∀ x : ℝ, f x = f 0 * m x) ∧
      (∀ x : ℝ, α x = f 0 * (1 - f 0) * m x) := by
    by_cases hf0_0 : f 0 = 0
    · refine ⟨0, IsRegularOn.of_continuous continuous_const _, fun _ _ ↦ by simp,
        fun x ↦ ?_, fun x ↦ ?_⟩
      · rw [hf₀ x, hf0_0]; ring
      · rw [hα₀ x, hf0_0]; ring
    · by_cases hf0_1 : f 0 = 1
      · refine ⟨m₀, ?_, hm₀_add, hf₀, hα₀⟩
        rcases hreg with hreg_f | ⟨_, _, hne1⟩
        · refine isRegularOn_congr_of_isOpen isOpen_univ hreg_f fun x _ ↦ ?_
          rw [hf₀ x, hf0_1, one_mul]
        · exact absurd hf0_1 hne1
      · refine ⟨m₀, ?_, hm₀_add, hf₀, hα₀⟩
        rcases hreg with hreg_f | ⟨hreg_α, _, _⟩
        · refine isRegularOn_congr_of_isOpen isOpen_univ
            (hreg_f.const_mul (f 0)⁻¹) fun x _ ↦ ?_
          rw [hf₀ x, inv_mul_cancel_left₀ hf0_0]
        · have hc : f 0 * (1 - f 0) ≠ 0 := mul_ne_zero hf0_0 (sub_ne_zero.mpr (Ne.symm hf0_1))
          refine isRegularOn_congr_of_isOpen isOpen_univ
            (hreg_α.const_mul (f 0 * (1 - f 0))⁻¹) fun x _ ↦ ?_
          rw [hα₀ x, inv_mul_cancel_left₀ hc]
  obtain ⟨m, hm_reg, hm_add, hf_eq, hα_eq⟩ := hex
  exact ⟨m, (isRegularOn_real_exp_iff hm_add).mp hm_reg, hf_eq, hα_eq⟩

end ExponentialSingleArgument

/-! ### Section 2.2, Theorem 2 (`Cauchy_differences.tex:1249-1287`) and Remarks 3–4 -/

section LeviCivitaPerturbations

private lemma linearIndependent_two_of_ne {G 𝔽 : Type*} [Monoid G] [Field 𝔽] {m₁ m₂ : G → 𝔽}
    (_hm₁ : IsMulExponential m₁) (_hm₂ : IsMulExponential m₂)
    (hm₁_one : m₁ 1 = 1) (hm₂_one : m₂ 1 = 1) (hne : m₁ ≠ m₂) :
    LinearIndependent 𝔽 ![m₁, m₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 := congr_fun hc 1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hm₁_one, hm₂_one, mul_one] at h1
  have hc1 : c 1 = -c 0 := eq_neg_of_add_eq_zero_right h1
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
  have hx := congr_fun hc x₀
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hc1] at hx
  have hfac : c 0 * (m₁ x₀ - m₂ x₀) = 0 := by linear_combination hx
  have hc0 : c 0 = 0 := (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hx₀)
  intro i
  fin_cases i
  · exact hc0
  · simp [hc1, hc0]

private lemma exists_sq_eq_complex (w : ℂ) : ∃ z : ℂ, z ^ 2 = w := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  · refine ⟨Complex.exp (Complex.log w / 2), ?_⟩
    rw [← Complex.exp_nat_mul]
    have h2 : (2 : ℕ) * (Complex.log w / 2) = Complex.log w := by push_cast; ring
    rw [h2, Complex.exp_log hw]

private lemma mul_eq_mul_add_mul_forward {G : Type*} [Group G] {f α : G → ℂ}
    (h : ∀ x y : G, f (x * y) = f x * f y + α x * α y) :
    ∃ (a m m₁ m₂ : G → ℂ) (α₁ α₂ γ₁ γ₂ γ : ℂ),
      IsMulAdditive a ∧ IsMulExponential m ∧ IsMulExponential m₁ ∧ IsMulExponential m₂ ∧
      (((∀ x : G, f x = (γ₁ * a x + γ₂) * m x) ∧
        (∀ x : G, α x = (α₁ * a x + α₂) * m x) ∧
        γ₁ ^ 2 + α₁ ^ 2 = 0 ∧ γ₂ ^ 2 + α₂ ^ 2 = γ₂ ∧ γ₁ * γ₂ + α₁ * α₂ = γ₁) ∨
       (LinearIndependent ℂ ![m₁, m₂] ∧
        (∀ x : G, f x = γ₁ * m₁ x + γ₂ * m₂ x) ∧
        (∀ x : G, α x = α₁ * m₁ x + α₂ * m₂ x) ∧
        γ₁ ^ 2 + α₁ ^ 2 = γ₁ ∧ γ₂ ^ 2 + α₂ ^ 2 = γ₂ ∧ γ₁ * γ₂ + α₁ * α₂ = 0) ∨
       ((∀ x : G, f x = 0 ∧ α x = 0) ∨
        (∃ δ : ℂ, δ ^ 2 = γ * (1 - γ) ∧
         (∀ x : G, f x = γ * m x) ∧ (∀ x : G, α x = δ * m x)))) := by
  by_cases hdep : ∃ c : ℂ, ∀ x : G, α x = c * f x
  · obtain ⟨c, hc⟩ := hdep
    by_cases hf0 : ∀ x : G, f x = 0
    · refine ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, IsMulAdditive.zero, IsMulExponential.zero,
        IsMulExponential.zero, IsMulExponential.zero, Or.inr (Or.inr (Or.inl fun x ↦ ?_))⟩
      exact ⟨hf0 x, by rw [hc x, hf0 x, mul_zero]⟩
    · push Not at hf0
      obtain ⟨x₀, hx₀⟩ := hf0
      have hmul_f : ∀ x y : G, f (x * y) = (1 + c ^ 2) * (f x * f y) := by
        intro x y
        have hxy := h x y
        rw [hc x, hc y] at hxy
        linear_combination hxy
      have h1c : 1 + c ^ 2 ≠ 0 := by
        intro h0
        apply hx₀
        have hx := hmul_f x₀ 1
        rw [mul_one, h0, zero_mul] at hx
        exact hx
      let γ : ℂ := (1 + c ^ 2)⁻¹
      let m : G → ℂ := fun x ↦ (1 + c ^ 2) * f x
      have hm : IsMulExponential m := by
        intro x y
        dsimp [m]
        rw [hmul_f x y]
        ring
      refine ⟨0, m, 0, 0, 0, 0, 0, 0, γ, IsMulAdditive.zero, hm, IsMulExponential.zero,
        IsMulExponential.zero, Or.inr (Or.inr (Or.inr ⟨c * γ, ?_, fun x ↦ ?_, fun x ↦ ?_⟩))⟩
      · dsimp [γ]
        field_simp [h1c]
        ring
      · dsimp [γ, m]
        rw [inv_mul_cancel_left₀ h1c]
      · dsimp [γ, m]
        rw [hc x]
        field_simp [h1c]
  · have hα_ne : ∃ x₁ : G, α x₁ ≠ 0 := by
      by_contra hα0
      push Not at hα0
      exact hdep ⟨0, fun x ↦ by simp [hα0 x]⟩
    obtain ⟨x₁, hx₁⟩ := hα_ne
    have hli : ∀ c₁ c₂ : ℂ, (∀ z : G, c₁ * f z + c₂ * α z = 0) → c₁ = 0 ∧ c₂ = 0 := by
      intro c₁ c₂ hlin
      by_cases hc₂ : c₂ = 0
      · refine ⟨?_, hc₂⟩
        by_contra hc₁
        have hf0 : ∀ x : G, f x = 0 := fun x ↦ by
          have hx := hlin x
          rw [hc₂, zero_mul, add_zero] at hx
          exact (mul_eq_zero.mp hx).resolve_left hc₁
        have hx₁_sq := h x₁ x₁
        rw [hf0 (x₁ * x₁), hf0 x₁, zero_mul, zero_add] at hx₁_sq
        exact hx₁ (mul_self_eq_zero.mp hx₁_sq.symm)
      · exfalso
        apply hdep
        refine ⟨-(c₁ / c₂), fun x ↦ ?_⟩
        have hx := hlin x
        have hdiv := div_mul_cancel₀ c₁ hc₂
        have hmul : c₂ * (α x - -(c₁ / c₂) * f x) = 0 := by
          linear_combination hx + f x * hdiv
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc₂)
    let q : G → ℂ := fun y ↦ (α (x₁ * y) - f x₁ * α y) / α x₁
    have hα_mul : ∀ y z : G, α (y * z) = α y * f z + q y * α z := by
      intro y z
      have hassoc : f ((x₁ * y) * z) = f (x₁ * (y * z)) := by rw [mul_assoc]
      rw [h (x₁ * y) z, h x₁ (y * z), h x₁ y, h y z] at hassoc
      have hdiff : (α x₁ * α y) * f z + (α (x₁ * y) - f x₁ * α y) * α z = α x₁ * α (y * z) := by
        linear_combination hassoc
      dsimp [q]
      rw [div_mul_eq_mul_div, add_div', eq_div_iff hx₁]
      · linear_combination -hdiff
      · exact hx₁
    have hq_mul : ∀ y w : G, q (y * w) = α y * α w + q y * q w := by
      intro y w
      have hlin : ∀ z : G, (α (y * w) - (α y * f w + q y * α w)) * f z +
          (q (y * w) - (α y * α w + q y * q w)) * α z = 0 := by
        intro z
        have hassoc : α ((y * w) * z) = α (y * (w * z)) := by rw [mul_assoc]
        rw [hα_mul (y * w) z, hα_mul y (w * z), h w z, hα_mul w z] at hassoc
        generalize q (y * w) = qyw, q y = qy, q w = qw at hassoc ⊢
        linear_combination hassoc
      exact sub_eq_zero.mp (hli _ _ hlin).2
    have hcomm_pq : ∀ x y : G, (f x - q x) * α y = (f y - q y) * α x := by
      intro x y
      have hlin : ∀ z : G, 0 * f z +
          ((α x * f y + q x * α y) - (α y * f x + q y * α x)) * α z = 0 := by
        intro z
        have hassoc : f ((x * y) * z) = f (x * (y * z)) := by rw [mul_assoc]
        rw [h (x * y) z, h x (y * z), h x y, h y z, hα_mul x y, hα_mul y z] at hassoc
        generalize q x = qx, q y = qy at hassoc ⊢
        linear_combination hassoc
      have h2 := (hli _ _ hlin).2
      linear_combination -h2
    have h1_vals : f 1 = 1 ∧ α 1 = 0 ∧ q 1 = 1 := by
      have hlin : ∀ z : G, (f 1 - 1) * f z + α 1 * α z = 0 := by
        intro z
        have hz := h 1 z
        rw [one_mul] at hz
        linear_combination -hz
      have hlin2 : ∀ z : G, α 1 * f z + (q 1 - 1) * α z = 0 := by
        intro z
        have hz := hα_mul 1 z
        rw [one_mul] at hz
        linear_combination -hz
      exact ⟨sub_eq_zero.mp (hli _ _ hlin).1, (hli _ _ hlin).2, sub_eq_zero.mp (hli _ _ hlin2).2⟩
    by_cases hdisc : ∀ x : G, (f x - q x) ^ 2 + 4 * α x ^ 2 = 0
    · obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = 1 ∧ f x₁ - q x₁ = 2 * s * Complex.I * α x₁ := by
        have hd := hdisc x₁
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        have hfac : ((f x₁ - q x₁) - 2 * Complex.I * α x₁) *
            ((f x₁ - q x₁) + 2 * Complex.I * α x₁) = 0 := by
          linear_combination hd - 4 * α x₁ ^ 2 * hI
        rcases mul_eq_zero.mp hfac with hm | hp
        · exact ⟨1, one_pow 2, by linear_combination hm⟩
        · exact ⟨-1, by norm_num, by linear_combination hp⟩
      have hfq_all : ∀ y : G, f y - q y = 2 * s * Complex.I * α y := by
        intro y
        have hc := hcomm_pq x₁ y
        rw [hs.2] at hc
        have hfac : α x₁ * ((f y - q y) - 2 * s * Complex.I * α y) = 0 := by
          linear_combination -hc
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hx₁)
      let m : G → ℂ := fun y ↦ (f y + q y) / 2
      have hm_exp : IsMulExponential m := by
        intro x y
        have hfxy := h x y
        have hqxy := hq_mul x y
        have hfx : f x = m x + s * Complex.I * α x := by
          have := hfq_all x; dsimp [m]; linear_combination this / 2
        have hqx : q x = m x - s * Complex.I * α x := by
          have := hfq_all x; dsimp [m]; linear_combination -this / 2
        have hfy : f y = m y + s * Complex.I * α y := by
          have := hfq_all y; dsimp [m]; linear_combination this / 2
        have hqy : q y = m y - s * Complex.I * α y := by
          have := hfq_all y; dsimp [m]; linear_combination -this / 2
        rw [hfx, hfy] at hfxy
        rw [hqx, hqy] at hqxy
        dsimp [m]
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        have hs2 : s ^ 2 = 1 := hs.1
        linear_combination (hfxy + hqxy) / 2 +
          (α x * α y * Complex.I ^ 2) * hs2 + (α x * α y) * hI
      have hm1 : m 1 = 1 := by dsimp [m]; rw [h1_vals.1, h1_vals.2.2]; norm_num
      have hm_ne : ∀ y : G, m y ≠ 0 := hm_exp.ne_zero_of_map_one_eq_one hm1
      let a : G → ℂ := fun y ↦ α y / m y
      have ha_add : IsMulAdditive a := by
        intro x y
        dsimp [a]
        rw [hm_exp x y, div_add_div _ _ (hm_ne x) (hm_ne y),
          div_eq_div_iff (mul_ne_zero (hm_ne x) (hm_ne y)) (mul_ne_zero (hm_ne x) (hm_ne y))]
        have hαxy := hα_mul x y
        have hqx : q x = m x - s * Complex.I * α x := by
          have := hfq_all x; dsimp [m]; linear_combination -this / 2
        have hfy : f y = m y + s * Complex.I * α y := by
          have := hfq_all y; dsimp [m]; linear_combination this / 2
        rw [hfy, hqx] at hαxy
        linear_combination hαxy * (m x * m y)
      refine ⟨a, m, 0, 0, 1, 0, s * Complex.I, 1, 0, ha_add, hm_exp, IsMulExponential.zero,
        IsMulExponential.zero, Or.inl ⟨fun x ↦ ?_, fun x ↦ ?_, ?_, ?_, ?_⟩⟩
      · dsimp [a]
        calc
          f x = s * Complex.I * α x + m x := by
            have := hfq_all x; dsimp [m]; linear_combination this / 2
          _ = s * Complex.I * (α x / m x * m x) + m x := by rw [div_mul_cancel₀ _ (hm_ne x)]
          _ = (s * Complex.I * (α x / m x) + 1) * m x := by ring
      · dsimp [a]
        calc
          α x = α x / m x * m x := (div_mul_cancel₀ _ (hm_ne x)).symm
          _ = (1 * (α x / m x) + 0) * m x := by ring
      · linear_combination hs.1 * Complex.I ^ 2 + Complex.I_sq
      · norm_num
      · ring
    · push Not at hdisc
      obtain ⟨x₀, hx₀⟩ := hdisc
      have hb₀ : α x₀ ≠ 0 := by
        intro hb
        apply hx₀
        have hd : f x₀ - q x₀ = 0 := by
          have hc := hcomm_pq x₀ x₁
          rw [hb, mul_zero] at hc
          exact (mul_eq_zero.mp hc).resolve_right hx₁
        rw [hd, hb]; ring
      obtain ⟨Δ, hΔ⟩ := exists_sq_eq_complex ((f x₀ - q x₀) ^ 2 + 4 * α x₀ ^ 2)
      have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hx₀ (by rw [← hΔ, h0]; ring)
      let k : ℂ := (f x₀ - q x₀) / (2 * α x₀)
      let r : ℂ := Δ / (2 * α x₀)
      have hr_ne : r ≠ 0 := div_ne_zero hΔ_ne (mul_ne_zero two_ne_zero hb₀)
      have hr_sq : r ^ 2 = 1 + k ^ 2 := by
        dsimp [r, k]
        field_simp [hb₀]
        linear_combination hΔ
      have hfq_all : ∀ y : G, f y - q y = 2 * k * α y := by
        intro y
        have hc := hcomm_pq x₀ y
        dsimp [k]
        field_simp [hb₀]
        linear_combination hc.symm
      let u : G → ℂ := fun y ↦ (f y + q y) / 2
      have hfu : ∀ y : G, f y = u y + k * α y := fun y ↦ by
        have := hfq_all y; dsimp [u]; linear_combination this / 2
      have hqu : ∀ y : G, q y = u y - k * α y := fun y ↦ by
        have := hfq_all y; dsimp [u]; linear_combination -this / 2
      have hu_mul : ∀ x y : G, u (x * y) = u x * u y + r ^ 2 * (α x * α y) := by
        intro x y
        have hfxy := h x y
        have hqxy := hq_mul x y
        rw [hfu x, hfu y] at hfxy
        rw [hqu x, hqu y] at hqxy
        dsimp [u]
        linear_combination (hfxy + hqxy) / 2 - (α x * α y) * hr_sq
      have hα_u : ∀ x y : G, α (x * y) = u x * α y + α x * u y := by
        intro x y
        have hαxy := hα_mul x y
        rw [hfu y, hqu x] at hαxy
        linear_combination hαxy
      let m₁ : G → ℂ := fun y ↦ u y + r * α y
      let m₂ : G → ℂ := fun y ↦ u y - r * α y
      have hm₁ : IsMulExponential m₁ := fun x y ↦ by
        dsimp [m₁]; rw [hu_mul x y, hα_u x y]; ring
      have hm₂ : IsMulExponential m₂ := fun x y ↦ by
        dsimp [m₂]; rw [hu_mul x y, hα_u x y]; ring
      have hm₁_one : m₁ 1 = 1 := by
        dsimp [m₁, u]; rw [h1_vals.1, h1_vals.2.1, h1_vals.2.2]; norm_num
      have hm₂_one : m₂ 1 = 1 := by
        dsimp [m₂, u]; rw [h1_vals.1, h1_vals.2.1, h1_vals.2.2]; norm_num
      have hm_ne : m₁ ≠ m₂ := by
        intro heq
        have hx := congr_fun heq x₀
        dsimp [m₁, m₂] at hx
        have h0 : 2 * r * α x₀ = 0 := by linear_combination hx
        exact mul_ne_zero (mul_ne_zero two_ne_zero hr_ne) hb₀ h0
      refine ⟨0, 0, m₁, m₂, 1 / (2 * r), -(1 / (2 * r)),
        (1 + k / r) / 2, (1 - k / r) / 2, 0,
        IsMulAdditive.zero, IsMulExponential.zero, hm₁, hm₂,
        Or.inr (Or.inl ⟨linearIndependent_two_of_ne hm₁ hm₂ hm₁_one hm₂_one hm_ne,
          fun x ↦ ?_, fun x ↦ ?_, ?_, ?_, ?_⟩)⟩
      · rw [hfu x]
        dsimp [m₁, m₂]
        field_simp [hr_ne]
        ring
      · dsimp [m₁, m₂]
        field_simp [hr_ne]
        ring
      · generalize hk : k = k', hr : r = r' at hr_ne hr_sq ⊢
        field_simp [hr_ne]
        linear_combination -hr_sq
      · generalize hk : k = k', hr : r = r' at hr_ne hr_sq ⊢
        field_simp [hr_ne]
        linear_combination -hr_sq
      · generalize hk : k = k', hr : r = r' at hr_ne hr_sq ⊢
        field_simp [hr_ne]
        linear_combination hr_sq

/-- **Theorem 2 (`Cauchy_differences.tex:1249-1287`)**: Let `(G, ·)` be a group and `f, α : G → ℂ`.
Then `f (x * y) = f x * f y + α x * α y` holds for all `x, y : G` if and only if there exist an
additive function `a : G → ℂ`, exponential functions `m, m₁, m₂ : G → ℂ`, and complex constants
`α₁, α₂, γ₁, γ₂, γ : ℂ` such that one of:
- **(i)** `f x = (γ₁ * a x + γ₂) * m x` and `α x = (α₁ * a x + α₂) * m x` with
  `γ₁ ^ 2 + α₁ ^ 2 = 0`, `γ₂ ^ 2 + α₂ ^ 2 = γ₂`, `γ₁ * γ₂ + α₁ * α₂ = γ₁`;
- **(ii)** `LinearIndependent ℂ ![m₁, m₂]`, `f x = γ₁ * m₁ x + γ₂ * m₂ x`, and
  `α x = α₁ * m₁ x + α₂ * m₂ x` with `γ₁ ^ 2 + α₁ ^ 2 = γ₁`, `γ₂ ^ 2 + α₂ ^ 2 = γ₂`,
  `γ₁ * γ₂ + α₁ * α₂ = 0`;
- **(iii)** either `f` and `α` are identically zero, or there exists `δ : ℂ` with
  `δ ^ 2 = γ * (1 - γ)` such that `f x = γ * m x` and `α x = δ * m x`. -/
theorem mul_eq_mul_add_mul_iff {G : Type*} [Group G] (f α : G → ℂ) :
    (∀ x y : G, f (x * y) = f x * f y + α x * α y) ↔
      ∃ (a m m₁ m₂ : G → ℂ) (α₁ α₂ γ₁ γ₂ γ : ℂ),
        IsMulAdditive a ∧ IsMulExponential m ∧ IsMulExponential m₁ ∧ IsMulExponential m₂ ∧
        (((∀ x : G, f x = (γ₁ * a x + γ₂) * m x) ∧
          (∀ x : G, α x = (α₁ * a x + α₂) * m x) ∧
          γ₁ ^ 2 + α₁ ^ 2 = 0 ∧ γ₂ ^ 2 + α₂ ^ 2 = γ₂ ∧ γ₁ * γ₂ + α₁ * α₂ = γ₁) ∨
         (LinearIndependent ℂ ![m₁, m₂] ∧
          (∀ x : G, f x = γ₁ * m₁ x + γ₂ * m₂ x) ∧
          (∀ x : G, α x = α₁ * m₁ x + α₂ * m₂ x) ∧
          γ₁ ^ 2 + α₁ ^ 2 = γ₁ ∧ γ₂ ^ 2 + α₂ ^ 2 = γ₂ ∧ γ₁ * γ₂ + α₁ * α₂ = 0) ∨
         ((∀ x : G, f x = 0 ∧ α x = 0) ∨
          (∃ δ : ℂ, δ ^ 2 = γ * (1 - γ) ∧
           (∀ x : G, f x = γ * m x) ∧ (∀ x : G, α x = δ * m x)))) := by
  refine ⟨mul_eq_mul_add_mul_forward, ?_⟩
  rintro ⟨a, m, m₁, m₂, α₁, α₂, γ₁, γ₂, γ, ha, hm, hm₁, hm₂, hcase⟩ x y
  rcases hcase with ⟨hf, hα, e1, e2, e3⟩ | ⟨_, hf, hα, e1, e2, e3⟩ | h0 | ⟨δ, hδ, hf, hα⟩
  · rw [hf (x * y), hf x, hf y, hα x, hα y, ha x y, hm x y]
    linear_combination -(a x * a y * m x * m y) * e1 - (m x * m y) * e2 -
      ((a x + a y) * m x * m y) * e3
  · rw [hf (x * y), hf x, hf y, hα x, hα y, hm₁ x y, hm₂ x y]
    linear_combination -(m₁ x * m₁ y) * e1 - (m₂ x * m₂ y) * e2 -
      (m₁ x * m₂ y + m₂ x * m₁ y) * e3
  · simp [(h0 (x * y)).1, (h0 x).1, (h0 x).2]
  · rw [hf (x * y), hf x, hf y, hα x, hα y, hm x y]
    linear_combination -(m x * m y) * hδ

/-- **Remark 3 (Nondegenerate parameter systems of Theorem 2)**:
1. For `(γ₁, α₁) ≠ (0, 0)`, the system `γ₁ ^ 2 + α₁ ^ 2 = 0`, `γ₂ ^ 2 + α₂ ^ 2 = γ₂`,
   `γ₁ * γ₂ + α₁ * α₂ = γ₁` holds if and only if `α₂ = 0`, `γ₂ = 1`, and
   `γ₁ = Complex.I * α₁ ∨ γ₁ = -Complex.I * α₁`.
2. For `(γ₁, α₁) ≠ (0, 0)` and `(γ₂, α₂) ≠ (0, 0)`, the system `γ₁ ^ 2 + α₁ ^ 2 = γ₁`,
   `γ₂ ^ 2 + α₂ ^ 2 = γ₂`, `γ₁ * γ₂ + α₁ * α₂ = 0` holds if and only if `α₂ = -α₁`,
   `γ₁ + γ₂ = 1`, and `(2 * γ₁ - 1) ^ 2 = 1 - 4 * α₁ ^ 2`. -/
theorem remark3_nondegenerate_systems :
    (∀ α₁ α₂ γ₁ γ₂ : ℂ, (γ₁ ≠ 0 ∨ α₁ ≠ 0) →
      ((γ₁ ^ 2 + α₁ ^ 2 = 0 ∧ γ₂ ^ 2 + α₂ ^ 2 = γ₂ ∧ γ₁ * γ₂ + α₁ * α₂ = γ₁) ↔
        (α₂ = 0 ∧ γ₂ = 1 ∧ (γ₁ = Complex.I * α₁ ∨ γ₁ = -Complex.I * α₁)))) ∧
    (∀ α₁ α₂ γ₁ γ₂ : ℂ, (γ₁ ≠ 0 ∨ α₁ ≠ 0) → (γ₂ ≠ 0 ∨ α₂ ≠ 0) →
      ((γ₁ ^ 2 + α₁ ^ 2 = γ₁ ∧ γ₂ ^ 2 + α₂ ^ 2 = γ₂ ∧ γ₁ * γ₂ + α₁ * α₂ = 0) ↔
        (α₂ = -α₁ ∧ γ₁ + γ₂ = 1 ∧ (2 * γ₁ - 1) ^ 2 = 1 - 4 * α₁ ^ 2))) := by
  refine ⟨fun α₁ α₂ γ₁ γ₂ hne1 ↦ ⟨?_, ?_⟩, fun α₁ α₂ γ₁ γ₂ hne1 hne2 ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨e1, e2, e3⟩
    have hα₁ : α₁ ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero, add_zero] at e1
      rcases hne1 with hγ | hα
      · exact hγ (mul_self_eq_zero.mp (by simpa [sq] using e1))
      · exact hα h0
    have hfact : (γ₁ - Complex.I * α₁) * (γ₁ + Complex.I * α₁) = 0 := by
      calc
        (γ₁ - Complex.I * α₁) * (γ₁ + Complex.I * α₁)
            = γ₁ ^ 2 - Complex.I ^ 2 * α₁ ^ 2 := by ring
        _ = γ₁ ^ 2 + α₁ ^ 2 := by rw [Complex.I_sq]; ring
        _ = 0 := e1
    have hγ₁_cases : γ₁ = Complex.I * α₁ ∨ γ₁ = -Complex.I * α₁ := by
      rcases mul_eq_zero.mp hfact with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (by linear_combination eq_neg_of_add_eq_zero_left h2)
    have hγ₂_one : γ₂ = 1 := by
      rcases hγ₁_cases with hγ₁ | hγ₁
      · have hα₂ : α₂ = -Complex.I * (γ₂ - 1) := by
          have hmul : α₁ * (α₂ + Complex.I * (γ₂ - 1)) = 0 := by
            rw [hγ₁] at e3
            linear_combination e3
          have h0 := (mul_eq_zero.mp hmul).resolve_left hα₁
          linear_combination h0
        have hsq : α₂ ^ 2 = -(γ₂ - 1) ^ 2 := by
          rw [hα₂]
          calc
            (-Complex.I * (γ₂ - 1)) ^ 2 = Complex.I ^ 2 * (γ₂ - 1) ^ 2 := by ring
            _ = -(γ₂ - 1) ^ 2 := by rw [Complex.I_sq]; ring
        rw [hsq] at e2
        linear_combination e2
      · have hα₂ : α₂ = Complex.I * (γ₂ - 1) := by
          have hmul : α₁ * (α₂ - Complex.I * (γ₂ - 1)) = 0 := by
            rw [hγ₁] at e3
            linear_combination e3
          have h0 := (mul_eq_zero.mp hmul).resolve_left hα₁
          linear_combination h0
        have hsq : α₂ ^ 2 = -(γ₂ - 1) ^ 2 := by
          rw [hα₂]
          calc
            (Complex.I * (γ₂ - 1)) ^ 2 = Complex.I ^ 2 * (γ₂ - 1) ^ 2 := by ring
            _ = -(γ₂ - 1) ^ 2 := by rw [Complex.I_sq]; ring
        rw [hsq] at e2
        linear_combination e2
    have hα₂_zero : α₂ = 0 := by
      have hmul : α₁ * α₂ = 0 := by
        rw [hγ₂_one] at e3
        linear_combination e3
      exact (mul_eq_zero.mp hmul).resolve_left hα₁
    exact ⟨hα₂_zero, hγ₂_one, hγ₁_cases⟩
  · rintro ⟨rfl, rfl, hγ₁ | hγ₁⟩
    · refine ⟨?_, by ring, ?_⟩
      · rw [hγ₁]; calc (Complex.I * α₁) ^ 2 + α₁ ^ 2 = (Complex.I ^ 2 + 1) * α₁ ^ 2 := by ring
          _ = 0 := by rw [Complex.I_sq]; ring
      · rw [hγ₁]; ring
    · refine ⟨?_, by ring, ?_⟩
      · rw [hγ₁]; calc (-Complex.I * α₁) ^ 2 + α₁ ^ 2 = (Complex.I ^ 2 + 1) * α₁ ^ 2 := by ring
          _ = 0 := by rw [Complex.I_sq]; ring
      · rw [hγ₁]; ring
  · rintro ⟨e1, e2, e3⟩
    have hprod : γ₁ * γ₂ * (1 - γ₁ - γ₂) = 0 := by
      have h1 : α₁ ^ 2 = γ₁ - γ₁ ^ 2 := by linear_combination e1
      have h2 : α₂ ^ 2 = γ₂ - γ₂ ^ 2 := by linear_combination e2
      have h3 : α₁ * α₂ = -γ₁ * γ₂ := by linear_combination e3
      have hsq : (α₁ * α₂) ^ 2 = (-γ₁ * γ₂) ^ 2 := congr_arg (· ^ 2) h3
      have hsub : (α₁ * α₂) ^ 2 - α₁ ^ 2 * α₂ ^ 2 = 0 := by ring
      rw [hsq, h1, h2] at hsub
      linear_combination -hsub
    have hsum1 : γ₁ + γ₂ = 1 := by
      rcases mul_eq_zero.mp hprod with h12 | hsum
      · rcases mul_eq_zero.mp h12 with hγ₁ | hγ₂
        · exfalso
          rw [hγ₁, zero_pow two_ne_zero, zero_add] at e1
          rcases hne1 with h | h
          · exact h hγ₁
          · exact h (mul_self_eq_zero.mp (by simpa [sq] using e1))
        · exfalso
          rw [hγ₂, zero_pow two_ne_zero, zero_add] at e2
          rcases hne2 with h | h
          · exact h hγ₂
          · exact h (mul_self_eq_zero.mp (by simpa [sq] using e2))
      · linear_combination -hsum
    have hγ₂_eq : γ₂ = 1 - γ₁ := by linear_combination hsum1
    have hα_sq : (α₂ - α₁) * (α₂ + α₁) = 0 := by
      have h2' := e2
      rw [hγ₂_eq] at h2'
      linear_combination h2' - e1
    have hα₂_eq : α₂ = -α₁ := by
      rcases mul_eq_zero.mp hα_sq with hsub | hadd
      · have hα_eq : α₂ = α₁ := sub_eq_zero.mp hsub
        exfalso
        have hα₁_zero : α₁ = 0 := by
          have h2α : 2 * α₁ ^ 2 = 0 := by
            have h3' := e3
            rw [hγ₂_eq, hα_eq] at h3'
            linear_combination e1 + h3'
          exact mul_self_eq_zero.mp
            (by simpa [sq] using (mul_eq_zero.mp h2α).resolve_left two_ne_zero)
        have hγ₁_cases : γ₁ * (γ₁ - 1) = 0 := by
          rw [hα₁_zero, zero_pow two_ne_zero, add_zero] at e1
          linear_combination e1
        rcases mul_eq_zero.mp hγ₁_cases with hγ₁ | hγ₁
        · rcases hne1 with h | h
          · exact h hγ₁
          · exact h hα₁_zero
        · have hγ₂0 : γ₂ = 0 := by rw [hγ₂_eq, sub_eq_zero.mp hγ₁, sub_self]
          have hα₂0 : α₂ = 0 := by rw [hα_eq, hα₁_zero]
          rcases hne2 with h | h
          · exact h hγ₂0
          · exact h hα₂0
      · exact eq_neg_of_add_eq_zero_left hadd
    have hdisc : (2 * γ₁ - 1) ^ 2 = 1 - 4 * α₁ ^ 2 := by
      linear_combination 4 * e1
    exact ⟨hα₂_eq, hsum1, hdisc⟩
  · rintro ⟨rfl, hsum1, hdisc⟩
    have hγ₂_eq : γ₂ = 1 - γ₁ := by linear_combination hsum1
    have e1 : γ₁ ^ 2 + α₁ ^ 2 = γ₁ := by
      have h4 : (4 : ℂ) * (γ₁ ^ 2 + α₁ ^ 2 - γ₁) = 0 := by linear_combination hdisc
      have h0 := (mul_eq_zero.mp h4).resolve_left (by norm_num)
      linear_combination h0
    refine ⟨e1, ?_, ?_⟩
    · rw [hγ₂_eq]; linear_combination e1
    · rw [hγ₂_eq]; linear_combination -e1

/-- **Remark 4 (Real-valued solutions of `f (x * y) = f x * f y + α x * α y`)**: Let `(G, ·)` be
a group and `f, α : G → ℝ`. Then `f (x * y) = f x * f y + α x * α y` holds for all `x, y : G` if
and only if either:
- **(a)** there exist real exponential functions `m₁, m₂ : G → ℝ` (`IsMulExponential m₁` and
  `IsMulExponential m₂`) and real constants `α₀, γ₁, γ₂ : ℝ` with `α₀ ^ 2 ≤ 1 / 4`,
  `γ₁ + γ₂ = 1`, and `(2 * γ₁ - 1) ^ 2 = 1 - 4 * α₀ ^ 2` such that
  `f x = γ₁ * m₁ x + γ₂ * m₂ x` and `α x = α₀ * (m₁ x - m₂ x)` for all `x : G`; or
- **(b)** there exist a real exponential function `m : G → ℝ` (`IsMulExponential m`) and real
  constants `γ, δ : ℝ` with `0 ≤ γ`, `γ ≤ 1`, and `δ ^ 2 = γ * (1 - γ)` such that
  `f x = γ * m x` and `α x = δ * m x` for all `x : G`. -/
theorem remark4_real_mul_eq_mul_add_mul_iff {G : Type*} [Group G] (f α : G → ℝ) :
    (∀ x y : G, f (x * y) = f x * f y + α x * α y) ↔
      (∃ (m₁ m₂ : G → ℝ) (α₀ γ₁ γ₂ : ℝ),
        IsMulExponential m₁ ∧ IsMulExponential m₂ ∧
        α₀ ^ 2 ≤ 1 / 4 ∧ γ₁ + γ₂ = 1 ∧ (2 * γ₁ - 1) ^ 2 = 1 - 4 * α₀ ^ 2 ∧
        (∀ x : G, f x = γ₁ * m₁ x + γ₂ * m₂ x) ∧
        (∀ x : G, α x = α₀ * (m₁ x - m₂ x))) ∨
      (∃ (m : G → ℝ) (γ δ : ℝ),
        IsMulExponential m ∧ 0 ≤ γ ∧ γ ≤ 1 ∧ δ ^ 2 = γ * (1 - γ) ∧
        (∀ x : G, f x = γ * m x) ∧ (∀ x : G, α x = δ * m x)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · let fℂ : G → ℂ := fun x ↦ (f x : ℂ)
    let αℂ : G → ℂ := fun x ↦ (α x : ℂ)
    have hℂ : ∀ x y : G, fℂ (x * y) = fℂ x * fℂ y + αℂ x * αℂ y := fun x y ↦ by
      dsimp [fℂ, αℂ]; exact_mod_cast h x y
    have h_rank1 :
        ∀ (γ₀ δ₀ : ℂ) (m₀ : G → ℂ),
          IsMulExponential m₀ → δ₀ ^ 2 = γ₀ * (1 - γ₀) →
          (∀ x : G, fℂ x = γ₀ * m₀ x) → (∀ x : G, αℂ x = δ₀ * m₀ x) →
          ∃ (m : G → ℝ) (γ δ : ℝ),
            IsMulExponential m ∧ 0 ≤ γ ∧ γ ≤ 1 ∧ δ ^ 2 = γ * (1 - γ) ∧
            (∀ x : G, f x = γ * m x) ∧ (∀ x : G, α x = δ * m x) := by
      intro γ₀ δ₀ m₀ hm₀ hδ₀ hf₀ hα₀
      by_cases hγ₀ : γ₀ = 0
      · have hδ₀0 : δ₀ = 0 := by
          rw [hγ₀, zero_mul] at hδ₀
          exact mul_self_eq_zero.mp (by simpa [sq] using hδ₀)
        refine ⟨1, 0, 0, IsMulExponential.one, le_rfl, zero_le_one, by ring, fun x ↦ ?_, fun x ↦ ?_⟩
        · have hx := hf₀ x; dsimp [fℂ] at hx; rw [hγ₀, zero_mul, Complex.ofReal_eq_zero] at hx
          simp [hx]
        · have hx := hα₀ x; dsimp [αℂ] at hx; rw [hδ₀0, zero_mul, Complex.ofReal_eq_zero] at hx
          simp [hx]
      · rcases hm₀.map_one_eq_zero_or_one with hm0 | hm₀_one
        · refine ⟨1, 0, 0, IsMulExponential.one, le_rfl, zero_le_one, by ring,
            fun x ↦ ?_, fun x ↦ ?_⟩
          · have hx := hf₀ x; dsimp [fℂ] at hx
            rw [hm₀.eq_zero_of_map_one_eq_zero hm0 x, mul_zero, Complex.ofReal_eq_zero] at hx
            simp [hx]
          · have hx := hα₀ x; dsimp [αℂ] at hx
            rw [hm₀.eq_zero_of_map_one_eq_zero hm0 x, mul_zero, Complex.ofReal_eq_zero] at hx
            simp [hx]
        · have hγ_val : γ₀ = (f 1 : ℂ) := by
            have h1 := hf₀ 1; dsimp [fℂ] at h1; rw [hm₀_one, mul_one] at h1; exact h1.symm
          have hδ_val : δ₀ = (α 1 : ℂ) := by
            have h1 := hα₀ 1; dsimp [αℂ] at h1; rw [hm₀_one, mul_one] at h1; exact h1.symm
          have hf1_ne : f 1 ≠ 0 := fun h0 ↦ hγ₀ (by rw [hγ_val, h0, Complex.ofReal_zero])
          have hrel_real : (α 1) ^ 2 = (f 1) * (1 - f 1) := by
            have hℂ' : ((α 1 : ℂ)) ^ 2 = (f 1 : ℂ) * (1 - (f 1 : ℂ)) := by
              rw [← hγ_val, ← hδ_val]; exact hδ₀
            exact_mod_cast hℂ'
          have h1_nonneg : 0 ≤ f 1 * (1 - f 1) := hrel_real ▸ sq_nonneg (α 1)
          have hγ_bounds : 0 ≤ f 1 ∧ f 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
          let mᵣ : G → ℝ := fun x ↦ (m₀ x).re
          have hm_real : ∀ x : G, m₀ x = (mᵣ x : ℂ) := by
            intro x
            have hx := hf₀ x
            dsimp [fℂ] at hx
            rw [hγ_val] at hx
            have him : 0 = f 1 * (m₀ x).im := by
              have := congr_arg Complex.im hx
              simpa using this
            have hmim : (m₀ x).im = 0 := (mul_eq_zero.mp him.symm).resolve_left hf1_ne
            exact Complex.ext rfl (by simp [mᵣ, hmim])
          refine ⟨mᵣ, f 1, α 1, ?_, hγ_bounds.1, hγ_bounds.2, hrel_real, fun x ↦ ?_, fun x ↦ ?_⟩
          · intro x y
            have hxy := hm₀ x y
            rw [hm_real (x * y), hm_real x, hm_real y] at hxy
            exact_mod_cast hxy
          · have hx := hf₀ x; dsimp [fℂ] at hx; rw [hγ_val, hm_real x] at hx; exact_mod_cast hx
          · have hx := hα₀ x; dsimp [αℂ] at hx; rw [hδ_val, hm_real x] at hx; exact_mod_cast hx
    obtain ⟨a, m, m₁, m₂, α₁, α₂, γ₁, γ₂, γ, _, hm, hm₁, hm₂, hcase⟩ :=
      (mul_eq_mul_add_mul_iff fℂ αℂ).mp hℂ
    rcases hcase with ⟨hf, hα, e1, e2, e3⟩ | ⟨hli, hf, hα, e1, e2, e3⟩ | h0 | ⟨δ, hδ, hf, hα⟩
    · by_cases hne1 : γ₁ ≠ 0 ∨ α₁ ≠ 0
      · obtain ⟨rfl, rfl, hγ₁_cases⟩ :=
          (remark3_nondegenerate_systems.1 α₁ α₂ γ₁ γ₂ hne1).mp ⟨e1, e2, e3⟩
        have hα_zero : ∀ x : G, α x = 0 := by
          intro x
          have hIre : Complex.I.re = 0 := Complex.I_re
          have hIim : Complex.I.im = 1 := Complex.I_im
          rcases hγ₁_cases with rfl | rfl
          · have hm_eq : ∀ y : G, m y = (f y : ℂ) - Complex.I * (α y : ℂ) := by
              intro y
              have hfy := hf y; have hαy := hα y
              dsimp [fℂ, αℂ] at hfy hαy
              linear_combination -hfy + Complex.I * hαy
            have hre := congr_arg Complex.re (hm x x)
            rw [hm_eq (x * x), hm_eq x, h x x] at hre
            simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, hIre,
              Complex.ofReal_im, hIim] at hre
            nlinarith
          · have hm_eq : ∀ y : G, m y = (f y : ℂ) + Complex.I * (α y : ℂ) := by
              intro y
              have hfy := hf y; have hαy := hα y
              dsimp [fℂ, αℂ] at hfy hαy
              linear_combination -hfy - Complex.I * hαy
            have hre := congr_arg Complex.re (hm x x)
            rw [hm_eq (x * x), hm_eq x, h x x] at hre
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              hIre, Complex.ofReal_im, hIim] at hre
            nlinarith
        have hf_eq : ∀ x : G, fℂ x = 1 * m x := by
          intro x
          have hfy := hf x; have hαy := hα x
          have hα0 : αℂ x = 0 := by dsimp [αℂ]; simp [hα_zero x]
          rcases hγ₁_cases with rfl | rfl
          · linear_combination hfy - Complex.I * (hαy - hα0)
          · linear_combination hfy + Complex.I * (hαy - hα0)
        exact Or.inr (h_rank1 1 0 m hm (by ring) hf_eq fun x ↦ by dsimp [αℂ]; simp [hα_zero x])
      · push Not at hne1
        rcases hne1 with ⟨rfl, rfl⟩
        have hδ₂ : α₂ ^ 2 = γ₂ * (1 - γ₂) := by linear_combination e2
        exact Or.inr (h_rank1 γ₂ α₂ m hm hδ₂
          (fun x ↦ by simpa using hf x) (fun x ↦ by simpa using hα x))
    · by_cases hne1 : γ₁ ≠ 0 ∨ α₁ ≠ 0
      · by_cases hne2 : γ₂ ≠ 0 ∨ α₂ ≠ 0
        · obtain ⟨rfl, hsum1, hdisc⟩ :=
            (remark3_nondegenerate_systems.2 α₁ α₂ γ₁ γ₂ hne1 hne2).mp ⟨e1, e2, e3⟩
          have hγ₂_eq : γ₂ = 1 - γ₁ := by linear_combination hsum1
          have hα₁_ne : α₁ ≠ 0 := by
            intro h0
            rw [h0, zero_pow two_ne_zero, add_zero] at e1
            rcases hne1 with hγ | hα
            · exact hγ (by
                have hfac : γ₁ * (γ₁ - 1) = 0 := by linear_combination e1
                rcases mul_eq_zero.mp hfac with h0' | h1'
                · exact h0'
                · exfalso
                  have hγ₂0 : γ₂ = 0 := by rw [hγ₂_eq, sub_eq_zero.mp h1', sub_self]
                  rcases hne2 with h | h
                  · exact h hγ₂0
                  · simp [h0] at h)
            · exact hα h0
          let c₁ : ℂ := γ₂ / α₁
          have hm₁_expr : ∀ x : G, m₁ x = fℂ x + c₁ * αℂ x := by
            intro x
            have hmul : α₁ * (m₁ x - (fℂ x + c₁ * αℂ x)) = 0 := by
              have h1 : α₁ * c₁ = γ₂ := mul_div_cancel₀ γ₂ hα₁_ne
              rw [hf x, hα x]
              calc
                α₁ * (m₁ x - (γ₁ * m₁ x + γ₂ * m₂ x + c₁ * (α₁ * m₁ x + -α₁ * m₂ x)))
                    = α₁ * m₁ x * (1 - γ₁ - α₁ * c₁) + (α₁ * c₁ - γ₂) * α₁ * m₂ x := by ring
                _ = α₁ * m₁ x * (1 - γ₁ - γ₂) + (γ₂ - γ₂) * α₁ * m₂ x := by rw [h1]
                _ = 0 := by linear_combination -(α₁ * m₁ x) * hsum1
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hα₁_ne)
          have hc₁_im : c₁.im = 0 := by
            by_contra hc₁_ne
            have hα_zero : ∀ x : G, α x = 0 := by
              intro x
              have him := congr_arg Complex.im (hm₁ x x)
              rw [hm₁_expr (x * x), hm₁_expr x] at him
              simp only [fℂ, αℂ, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
                Complex.ofReal_re, Complex.add_re, Complex.mul_re, zero_add] at him
              have hαxx : α (x * x) = 2 * (f x + c₁.re * α x) * α x := by
                have hfac : c₁.im * (α (x * x) - 2 * (f x + c₁.re * α x) * α x) = 0 := by
                  linear_combination him
                have h0 := (mul_eq_zero.mp hfac).resolve_left hc₁_ne
                linear_combination h0
              have hre := congr_arg Complex.re (hm₁ x x)
              rw [hm₁_expr (x * x), hm₁_expr x] at hre
              dsimp [fℂ, αℂ] at hre
              rw [h x x, hαxx] at hre
              simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
                Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, sub_zero] at hre
              have hsq : (1 + c₁.re ^ 2 + c₁.im ^ 2) * (α x) ^ 2 = 0 := by linear_combination hre
              have hpos : 0 < 1 + c₁.re ^ 2 + c₁.im ^ 2 := by
                nlinarith [sq_nonneg c₁.re, sq_nonneg c₁.im]
              have hαsq : (α x) ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_left (ne_of_gt hpos)
              exact mul_self_eq_zero.mp (by simpa [sq] using hαsq)
            have hm_eq : m₁ = m₂ := by
              funext x
              have hαx := hα x
              dsimp [αℂ] at hαx
              rw [hα_zero x, Complex.ofReal_zero] at hαx
              have hfac : α₁ * (m₁ x - m₂ x) = 0 := by linear_combination -hαx
              exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hα₁_ne)
            have hdep := Fintype.linearIndependent_iff.mp hli ![1, -1] (by
              ext x; simp [Fin.sum_univ_two, hm_eq])
            have h10 : (1 : ℂ) = 0 := by simpa using hdep 0
            exact one_ne_zero h10
          have hc₁_real : c₁ = (c₁.re : ℂ) := Complex.ext rfl (by simp [hc₁_im])
          have hγ₂_c₁ : γ₂ = c₁ * α₁ := (div_mul_cancel₀ γ₂ hα₁_ne).symm
          have hα₁_eq : α₁ * (c₁ ^ 2 + 1) = c₁ := by
            have h4 : (4 : ℂ) * α₁ * (α₁ * (c₁ ^ 2 + 1) - c₁) = 0 := by
              have h1 : γ₁ = 1 - c₁ * α₁ := by
                rw [← hγ₂_c₁]
                linear_combination hγ₂_eq
              rw [h1] at hdisc
              linear_combination hdisc
            have h0 := (mul_eq_zero.mp h4).resolve_left (mul_ne_zero (by norm_num) hα₁_ne)
            linear_combination h0
          have hden_pos : 0 < c₁.re ^ 2 + 1 := by nlinarith [sq_nonneg c₁.re]
          have hα₁_real : α₁ = ((c₁.re / (c₁.re ^ 2 + 1) : ℝ) : ℂ) := by
            have hden_ne : (c₁.re ^ 2 + 1 : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hden_pos
            rw [hc₁_real] at hα₁_eq
            have h1 : α₁ = (c₁.re : ℂ) / ((c₁.re : ℂ) ^ 2 + 1) := eq_div_of_mul_eq hden_ne hα₁_eq
            rw [h1]; push_cast; rfl
          have hα₁_re : α₁.re = c₁.re / (c₁.re ^ 2 + 1) := by
            rw [hα₁_real]; exact Complex.ofReal_re _
          have hγ₂_real : γ₂ = ((c₁.re * α₁.re : ℝ) : ℂ) := by
            rw [hα₁_re, hγ₂_c₁, hc₁_real, hα₁_real]; push_cast; rfl
          have hγ₂_re : γ₂.re = c₁.re * α₁.re := by
            rw [hγ₂_real]; exact Complex.ofReal_re _
          have hγ₁_real : γ₁ = ((1 - γ₂.re : ℝ) : ℂ) := by
            have hγ₁' : γ₁ = 1 - γ₂ := by linear_combination hγ₂_eq
            rw [hγ₂_re, hγ₁', hγ₂_real]; push_cast; ring
          have hγ₁_re : γ₁.re = 1 - γ₂.re := by
            rw [hγ₁_real]; exact Complex.ofReal_re _
          let m₁ᵣ : G → ℝ := fun x ↦ (m₁ x).re
          let m₂ᵣ : G → ℝ := fun x ↦ (m₂ x).re
          have hm₁_real : ∀ x : G, m₁ x = (m₁ᵣ x : ℂ) := by
            intro x
            refine Complex.ext rfl ?_
            rw [hm₁_expr x, hc₁_real]
            simp [fℂ, αℂ, m₁ᵣ]
          have hm₂_real : ∀ x : G, m₂ x = (m₂ᵣ x : ℂ) := by
            intro x
            have hαx := hα x
            have h2 : m₂ x = m₁ x - αℂ x / α₁ := by
              have hmul : α₁ * (m₂ x - (m₁ x - αℂ x / α₁)) = 0 := by
                have hdiv : αℂ x / α₁ = m₁ x - m₂ x := by
                  rw [hαx]
                  field_simp [hα₁_ne]
                  ring
                rw [hdiv]; ring
              exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hα₁_ne)
            have h2' : m₂ x = ((m₁ᵣ x - α x / α₁.re : ℝ) : ℂ) := by
              rw [hα₁_re, h2, hm₁_real x, hα₁_real]
              dsimp [αℂ]
              push_cast
              rfl
            have hm₂_eq : m₂ᵣ x = m₁ᵣ x - α x / α₁.re := by
              have := congr_arg Complex.re h2'
              simpa [m₂ᵣ] using this
            rw [h2', hm₂_eq]
          have hdisc_real : (2 * γ₁.re - 1) ^ 2 = 1 - 4 * α₁.re ^ 2 := by
            have hℂ' := hdisc
            rw [hγ₁_real, hα₁_real] at hℂ'
            rw [hγ₁_re, hα₁_re]
            exact_mod_cast hℂ'
          refine Or.inl ⟨m₁ᵣ, m₂ᵣ, α₁.re, γ₁.re, γ₂.re, ?_, ?_,
            by nlinarith [sq_nonneg (2 * γ₁.re - 1)],
            by have := congr_arg Complex.re hsum1; simpa using this,
            hdisc_real, fun x ↦ ?_, fun x ↦ ?_⟩
          · intro x y
            have hxy := hm₁ x y
            rw [hm₁_real (x * y), hm₁_real x, hm₁_real y] at hxy
            exact_mod_cast hxy
          · intro x y
            have hxy := hm₂ x y
            rw [hm₂_real (x * y), hm₂_real x, hm₂_real y] at hxy
            exact_mod_cast hxy
          · have hfx := hf x; dsimp [fℂ] at hfx
            rw [hγ₁_real, hγ₂_real, hm₁_real x, hm₂_real x] at hfx
            rw [hγ₁_re, hγ₂_re]; exact_mod_cast hfx
          · have hαx := hα x; dsimp [αℂ] at hαx
            rw [hα₁_real, hm₁_real x, hm₂_real x] at hαx
            rw [hα₁_re]
            have hα_real : α x = (c₁.re / (c₁.re ^ 2 + 1)) * m₁ᵣ x +
                -(c₁.re / (c₁.re ^ 2 + 1)) * m₂ᵣ x := by exact_mod_cast hαx
            linear_combination hα_real
        · push Not at hne2
          rcases hne2 with ⟨rfl, rfl⟩
          have hδ₁ : α₁ ^ 2 = γ₁ * (1 - γ₁) := by linear_combination e1
          exact Or.inr (h_rank1 γ₁ α₁ m₁ hm₁ hδ₁
            (fun x ↦ by simpa using hf x) (fun x ↦ by simpa using hα x))
      · push Not at hne1
        rcases hne1 with ⟨rfl, rfl⟩
        have hδ₂ : α₂ ^ 2 = γ₂ * (1 - γ₂) := by linear_combination e2
        exact Or.inr (h_rank1 γ₂ α₂ m₂ hm₂ hδ₂
          (fun x ↦ by simpa using hf x) (fun x ↦ by simpa using hα x))
    · refine Or.inr ⟨1, 0, 0, IsMulExponential.one, le_rfl, zero_le_one, by ring,
        fun x ↦ ?_, fun x ↦ ?_⟩
      · have := (h0 x).1; simp [fℂ] at this; simp [this]
      · have := (h0 x).2; simp [αℂ] at this; simp [this]
    · exact Or.inr (h_rank1 γ δ m hm hδ hf hα)
  · rintro (⟨m₁, m₂, α₀, γ₁, γ₂, hm₁, hm₂, _, hsum1, hdisc, hf, hα⟩ |
      ⟨m, γ, δ, hm, _, _, hδ, hf, hα⟩) x y
    · have hγ₂ : γ₂ = 1 - γ₁ := by linear_combination hsum1
      have e1 : γ₁ ^ 2 + α₀ ^ 2 = γ₁ := by
        have h4 : (4 : ℝ) * (γ₁ ^ 2 + α₀ ^ 2 - γ₁) = 0 := by linear_combination hdisc
        have h0 := (mul_eq_zero.mp h4).resolve_left (by norm_num)
        linear_combination h0
      have e2 : γ₂ ^ 2 + α₀ ^ 2 = γ₂ := by rw [hγ₂]; linear_combination e1
      have e3 : γ₁ * γ₂ - α₀ ^ 2 = 0 := by rw [hγ₂]; linear_combination -e1
      rw [hf (x * y), hf x, hf y, hα x, hα y, hm₁ x y, hm₂ x y]
      linear_combination -(m₁ x * m₁ y) * e1 - (m₂ x * m₂ y) * e2 -
        (m₁ x * m₂ y + m₂ x * m₁ y) * e3
    · rw [hf (x * y), hf x, hf y, hα x, hα y, hm x y]
      linear_combination -(m x * m y) * hδ

end LeviCivitaPerturbations

/-! ### Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- **Joint non-vacuity witness for Theorem 2 (`mul_eq_mul_add_mul_iff`) — Branch (i)**:
On `G = Multiplicative ℝ` (representing `(ℝ, +)`), the functions
`f x = (Complex.I * x + 1) * Complex.exp x` and `α x = x * Complex.exp x` satisfy
`f (x + y) = f x * f y + α x * α y` with `α` non-vanishing and `f` non-exponential. -/
theorem nonvacuity_witness_thm2_complex_branch_i :
    ∃ (f α : Multiplicative ℝ → ℂ),
      (∀ x y : Multiplicative ℝ, f (x * y) = f x * f y + α x * α y) ∧
      α (Multiplicative.ofAdd 1) ≠ 0 ∧ f (Multiplicative.ofAdd 1) ≠ Complex.exp 1 := by
  let f : Multiplicative ℝ → ℂ := fun x ↦
    (Complex.I * ((Multiplicative.toAdd x : ℝ) : ℂ) + 1) *
      Complex.exp ((Multiplicative.toAdd x : ℝ) : ℂ)
  let α : Multiplicative ℝ → ℂ := fun x ↦
    ((Multiplicative.toAdd x : ℝ) : ℂ) * Complex.exp ((Multiplicative.toAdd x : ℝ) : ℂ)
  refine ⟨f, α, fun x y ↦ ?_, ?_, ?_⟩
  · dsimp [f, α]
    rw [Complex.ofReal_add, Complex.exp_add]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      (Complex.I * (((Multiplicative.toAdd x : ℝ) : ℂ) + ((Multiplicative.toAdd y : ℝ) : ℂ)) + 1) *
          (Complex.exp ((Multiplicative.toAdd x : ℝ) : ℂ) *
            Complex.exp ((Multiplicative.toAdd y : ℝ) : ℂ))
          = ((Complex.I * ((Multiplicative.toAdd x : ℝ) : ℂ) + 1) *
              (Complex.I * ((Multiplicative.toAdd y : ℝ) : ℂ) + 1) +
              ((Multiplicative.toAdd x : ℝ) : ℂ) * ((Multiplicative.toAdd y : ℝ) : ℂ) -
              (Complex.I ^ 2 + 1) * ((Multiplicative.toAdd x : ℝ) : ℂ) *
                ((Multiplicative.toAdd y : ℝ) : ℂ)) *
            Complex.exp ((Multiplicative.toAdd x : ℝ) : ℂ) *
            Complex.exp ((Multiplicative.toAdd y : ℝ) : ℂ) := by ring
      _ = (Complex.I * ((Multiplicative.toAdd x : ℝ) : ℂ) + 1) *
            Complex.exp ((Multiplicative.toAdd x : ℝ) : ℂ) *
            ((Complex.I * ((Multiplicative.toAdd y : ℝ) : ℂ) + 1) *
              Complex.exp ((Multiplicative.toAdd y : ℝ) : ℂ)) +
          ((Multiplicative.toAdd x : ℝ) : ℂ) * Complex.exp ((Multiplicative.toAdd x : ℝ) : ℂ) *
            (((Multiplicative.toAdd y : ℝ) : ℂ) *
              Complex.exp ((Multiplicative.toAdd y : ℝ) : ℂ)) := by
          rw [hI]; ring
  · dsimp [α]
    simp [Complex.exp_ne_zero]
  · dsimp [f]
    simp only [mul_one]
    intro h
    have h1 : Complex.I * Complex.exp 1 = 0 := by linear_combination h
    exact absurd ((mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero) (Complex.exp_ne_zero 1)

/-- **Joint non-vacuity witness for Theorem 2 / Remark 4 (`remark4_real_mul_eq_mul_add_mul_iff`)
— Branch (a)**:
On `G = Multiplicative ℝ` (representing `(ℝ, +)`), the real hyperbolic pair
`f x = (1 / 2) * (Real.exp x + Real.exp (-x))` and
`α x = (1 / 2) * (Real.exp x - Real.exp (-x))` satisfies `f (x + y) = f x * f y + α x * α y`
with `α` non-vanishing (`α 1 ≠ 0`). -/
theorem nonvacuity_witness_thm2_real_branch_a :
    ∃ (f α : Multiplicative ℝ → ℝ),
      (∀ x y : Multiplicative ℝ, f (x * y) = f x * f y + α x * α y) ∧
      α (Multiplicative.ofAdd 1) ≠ 0 := by
  let f : Multiplicative ℝ → ℝ := fun x ↦
    (1 / 2) * (Real.exp (Multiplicative.toAdd x) + Real.exp (-Multiplicative.toAdd x))
  let α : Multiplicative ℝ → ℝ := fun x ↦
    (1 / 2) * (Real.exp (Multiplicative.toAdd x) - Real.exp (-Multiplicative.toAdd x))
  refine ⟨f, α, fun x y ↦ ?_, ?_⟩
  · dsimp [f, α]
    rw [neg_add_rev, Real.exp_add, Real.exp_add]
    ring
  · dsimp [α]
    simp only [mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero,
      false_or, sub_eq_zero]
    intro h
    have hlt := Real.exp_strictMono (by norm_num : (-1 : ℝ) < 1)
    linarith

end NonVacuity

end Papers.arxiv_2603_19242
