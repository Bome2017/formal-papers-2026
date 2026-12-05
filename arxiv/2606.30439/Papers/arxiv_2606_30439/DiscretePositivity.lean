module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, Thi Kim Quy Ngo, Benjamin
   Wacker, "On a Generalized Compartment Model for Ethanol Metabolism in the Human Body",
   arXiv:2606.30439, https://arxiv.org/abs/2606.30439. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30439.Basic

/-!
# Discrete-Time Biological Relevance, Monotonicity, and Linear Sandwich Bounds

Formalization of the admissible step-size condition, quotient-rate step factorization, biological
relevance and monotonicity, and linear sandwich bounds for the forward-Euler discrete ethanol
metabolism model of Manh Tuan Hoang, Thi Kim Quy Ngo, and Benjamin Wacker (`arXiv:2606.30439`).

## Main declarations

- `IsAdmissibleStepSize`, `isAdmissibleStepSize_def`, `isAdmissibleStepSize_iff`,
  `IsAdmissibleStepSize.mono_sublevel`, `isAdmissibleStepSize_of_global_bound`,
  `exists_isAdmissibleStepSize`: step-size admissibility and coefficient bounds.
- `discreteEthanolStep_zero_eq_factor`, `discreteEthanolStep_one_eq_factor`,
  `discreteEthanolStep_two_eq_quotientRate`: quotient-rate step factorization.
- `discreteEthanolStep_mem_nonnegOrthant`, `discreteEthanolStep_mem_ethanolSublevel`,
  `discrete_iterate_mem_ethanolSublevel`, `discrete_iterate_mem_nonnegOrthant`,
  `discrete_iterate_zero_eq`, `antitone_discrete_iterate_zero`,
  `antitone_discrete_iterate_totalEthanol`, `discrete_biological_relevance`,
  `discrete_iterate_mem_nonnegOrthant_of_global_bound`: discrete positivity, sublevel invariance,
  monotonicity, and global-bound specialization.
- `mul_quotientRateMin_le_and_le_mul_quotientRateMax`, `michaelisMentenRate_linear_sandwich`,
  `michaelisMentenRate_lt_mul_quotientRateMin`, `discrete_biological_relevance_michaelisMenten`:
  linear sandwich bounds on `[0, S₀]`, Michaelis–Menten specialization, and domain sharpness.

## Source correspondence

- Source file: `HoangMT_July2026_Updated.tex` (`arXiv:2606.30439`).
- Section 3: `\eqref{eq:DE2}` (`IsAdmissibleStepSize`), `\eqref{eq:DE7}`
  (`discreteEthanolStep_{zero,one}_eq_factor`, `discreteEthanolStep_two_eq_quotientRate`),
  Lemma 3.1 (`\label{Lemma1}`, lines 421–479: `discrete_biological_relevance` and its supporting
  lemmas), and Remark 3.4 (lines 640–646: `mul_quotientRateMin_le_and_le_mul_quotientRateMax`,
  `michaelisMentenRate_linear_sandwich`).

## Formalization Notes

Section 3, Remark 3.4 (lines 640–646) of `arXiv:2606.30439` writes `m * C ≤ f C ≤ M * C` for all
`C ≥ 0` from `\eqref{eq:DE3}`–`\eqref{eq:DE3a}`, where `m` and `M` are extrema of `g` on `[0, S₀]`.
The sandwich holds on `C ∈ [0, S₀]` (`mul_quotientRateMin_le_and_le_mul_quotientRateMax`), whereas
for `michaelisMentenRate c d` (`c, d > 0`) the lower bound fails strictly for every `C > S₀`
(`michaelisMentenRate_lt_mul_quotientRateMin`).
-/

@[expose] public section

open Real Set

namespace Papers.arxiv_2606_30439

/-! ## Admissible Step-Size Condition and Quotient-Rate Extrema Monotonicity -/

section AdmissibleStepSize

/-- Monotonicity of `quotientRateMax f f' S` in the compact interval upper bound `S ≥ 0`. -/
theorem quotientRateMax_mono {f : ℝ → ℝ} {f' S₁ S₀ : ℝ} (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0) (hS₁ : 0 ≤ S₁) (hS : S₁ ≤ S₀) :
    quotientRateMax f f' S₁ ≤ quotientRateMax f f' S₀ := by
  rcases (isGreatest_quotientRateMax hf hdf hS₁).1 with ⟨c, hc, hce⟩
  rw [← hce]; exact quotientRate_le_quotientRateMax hf hdf ⟨hc.1, hc.2.trans hS⟩

/-- Any uniform upper bound `M` on `quotientRate f f'` over `[0, ∞)` bounds
`quotientRateMax f f' S₀` for every `0 ≤ S₀`. -/
theorem quotientRateMax_le_of_forall_le {f : ℝ → ℝ} {f' S₀ M : ℝ} (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0) (hS₀ : 0 ≤ S₀)
    (hM : ∀ C ≥ 0, quotientRate f f' C ≤ M) : quotientRateMax f f' S₀ ≤ M := by
  rcases (isGreatest_quotientRateMax hf hdf hS₀).1 with ⟨c, hc, hce⟩
  rw [← hce]; exact hM c hc.1

/-- Admissible forward-Euler step-size condition on `[0, S₀]`:
`0 < Δt ∧ Δt ≤ min (1 / a) (1 / (b + quotientRateMax f f' S₀))`. -/
def IsAdmissibleStepSize (a b : ℝ) (f : ℝ → ℝ) (f' S₀ Δt : ℝ) : Prop :=
  0 < Δt ∧ Δt ≤ min (1 / a) (1 / (b + quotientRateMax f f' S₀))

/-- Defining equality for `IsAdmissibleStepSize`. -/
theorem isAdmissibleStepSize_def (a b : ℝ) (f : ℝ → ℝ) (f' S₀ Δt : ℝ) :
    IsAdmissibleStepSize a b f f' S₀ Δt =
      (0 < Δt ∧ Δt ≤ min (1 / a) (1 / (b + quotientRateMax f f' S₀))) := rfl

/-- Unfolding characterization of `IsAdmissibleStepSize`. -/
@[simp, grind =]
theorem isAdmissibleStepSize_iff {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ} :
    IsAdmissibleStepSize a b f f' S₀ Δt ↔
      0 < Δt ∧ Δt ≤ min (1 / a) (1 / (b + quotientRateMax f f' S₀)) := Iff.rfl

/-- An admissible step size is strictly positive. -/
theorem IsAdmissibleStepSize.pos {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) : 0 < Δt := hΔt.1

/-- An admissible step size satisfies `Δt ≤ 1 / a`. -/
theorem IsAdmissibleStepSize.le_inv_a {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) : Δt ≤ 1 / a :=
  hΔt.2.trans (min_le_left _ _)

/-- An admissible step size satisfies `Δt ≤ 1 / (b + quotientRateMax f f' S₀)`. -/
theorem IsAdmissibleStepSize.le_inv_b_add_max {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) : Δt ≤ 1 / (b + quotientRateMax f f' S₀) :=
  hΔt.2.trans (min_le_right _ _)

/-- For `0 < a`, an admissible step size satisfies `0 ≤ 1 - a * Δt`. -/
theorem IsAdmissibleStepSize.one_sub_a_mul_nonneg {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) (ha : 0 < a) : 0 ≤ 1 - a * Δt := by
  linarith [(le_div_iff₀ ha).mp hΔt.le_inv_a]

/-- For `0 < a`, an admissible step size satisfies `1 - a * Δt < 1`. -/
theorem IsAdmissibleStepSize.one_sub_a_mul_lt_one {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) (ha : 0 < a) : 1 - a * Δt < 1 := by
  linarith [mul_pos ha hΔt.pos]

/-- For `0 < b` and `0 ≤ S₀`, an admissible step size satisfies
`0 ≤ 1 - (b + quotientRateMax f f' S₀) * Δt`. -/
theorem IsAdmissibleStepSize.one_sub_b_add_max_mul_nonneg {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0) (hS₀ : 0 ≤ S₀) :
    0 ≤ 1 - (b + quotientRateMax f f' S₀) * Δt := by
  have hbM := add_pos_of_pos_of_nonneg hb (quotientRateMax_nonneg hf hdf hS₀)
  linarith [(le_div_iff₀ hbM).mp hΔt.le_inv_b_add_max]

/-- For `0 < b` and `0 ≤ S₀`, an admissible step size satisfies `0 ≤ 1 - b * Δt`. -/
theorem IsAdmissibleStepSize.one_sub_b_mul_nonneg {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0) (hS₀ : 0 ≤ S₀) : 0 ≤ 1 - b * Δt := by
  have hM := mul_nonneg (quotientRateMax_nonneg hf hdf hS₀) hΔt.pos.le
  linarith [hΔt.one_sub_b_add_max_mul_nonneg hb hf hdf hS₀]

/-- For `0 < b` and `C ∈ Set.Icc 0 S₀`, an admissible step size satisfies
`0 ≤ 1 - b * Δt - quotientRate f f' C * Δt`. -/
theorem IsAdmissibleStepSize.one_sub_b_sub_quotientRate_nonneg {a b : ℝ} {f : ℝ → ℝ}
    {f' S₀ Δt C : ℝ} (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) (hb : 0 < b)
    (hf : IsMetabolismRate f) (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hC : C ∈ Set.Icc 0 S₀) : 0 ≤ 1 - b * Δt - quotientRate f f' C * Δt := by
  have hM := hΔt.one_sub_b_add_max_mul_nonneg hb hf hdf (hC.1.trans hC.2)
  have hgM := mul_le_mul_of_nonneg_right (quotientRate_le_quotientRateMax hf hdf hC) hΔt.pos.le
  linarith

/-- Step-size admissibility on `S₀` transfers to any smaller sublevel `0 ≤ S₁ ≤ S₀`. -/
theorem IsAdmissibleStepSize.mono_sublevel {a b : ℝ} {f : ℝ → ℝ} {f' S₁ S₀ Δt : ℝ}
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0) (hS₁ : 0 ≤ S₁) (hS : S₁ ≤ S₀) :
    IsAdmissibleStepSize a b f f' S₁ Δt := by
  refine ⟨hΔt.pos, le_min hΔt.le_inv_a ?_⟩
  have hbM₁ := add_pos_of_pos_of_nonneg hb (quotientRateMax_nonneg hf hdf hS₁)
  exact hΔt.le_inv_b_add_max.trans
    (one_div_le_one_div_of_le hbM₁ (add_le_add le_rfl (quotientRateMax_mono hf hdf hS₁ hS)))

/-- A global upper bound `M` on `quotientRate f f'` over `[0, ∞)` yields `IsAdmissibleStepSize`
for every `0 ≤ S₀` whenever `0 < Δt ≤ min (1 / a) (1 / (b + M))`. -/
theorem isAdmissibleStepSize_of_global_bound {a b : ℝ} {f : ℝ → ℝ} {f' S₀ M Δt : ℝ}
    (hb : 0 < b) (hf : IsMetabolismRate f) (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hS₀ : 0 ≤ S₀) (hM : ∀ C ≥ 0, quotientRate f f' C ≤ M)
    (hΔt_pos : 0 < Δt) (hΔt_le : Δt ≤ min (1 / a) (1 / (b + M))) :
    IsAdmissibleStepSize a b f f' S₀ Δt := by
  refine ⟨hΔt_pos, le_min (hΔt_le.trans (min_le_left _ _)) ?_⟩
  have hbM₀ := add_pos_of_pos_of_nonneg hb (quotientRateMax_nonneg hf hdf hS₀)
  have hle := add_le_add (le_refl b) (quotientRateMax_le_of_forall_le hf hdf hS₀ hM)
  exact (hΔt_le.trans (min_le_right _ _)).trans (one_div_le_one_div_of_le hbM₀ hle)

/-- For positive transfer rates `a, b > 0` and any `0 ≤ S₀`, an admissible step size exists. -/
theorem exists_isAdmissibleStepSize {a b : ℝ} {f : ℝ → ℝ} {f' S₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0) (hS₀ : 0 ≤ S₀) :
    ∃ Δt : ℝ, IsAdmissibleStepSize a b f f' S₀ Δt :=
  ⟨min (1 / a) (1 / (b + quotientRateMax f f' S₀)),
    lt_min (one_div_pos.mpr ha)
      (one_div_pos.mpr (add_pos_of_pos_of_nonneg hb (quotientRateMax_nonneg hf hdf hS₀))),
    le_rfl⟩

end AdmissibleStepSize

/-! ## Quotient-Rate Factorization of the Discrete Step Map -/

section QuotientStepRewrite

/-- Factored gastrointestinal update: `A_{n+1} = (1 - a * Δt) * A_n`. -/
theorem discreteEthanolStep_zero_eq_factor (a b Δt : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    discreteEthanolStep a b Δt f x 0 = (1 - a * Δt) * x 0 := by
  rw [discreteEthanolStep_apply_zero]; ring

/-- Factored blood-system update:
`B_{n+1} = (1 - b * Δt) * B_n + b * Δt * C_n + a * Δt * A_n`. -/
theorem discreteEthanolStep_one_eq_factor (a b Δt : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    discreteEthanolStep a b Δt f x 1 = (1 - b * Δt) * x 1 + b * Δt * x 2 + a * Δt * x 0 := by
  rw [discreteEthanolStep_apply_one]; ring

/-- Quotient-rate factored liver update:
`C_{n+1} = (1 - b * Δt - quotientRate f f' C_n * Δt) * C_n + b * Δt * B_n` when `f 0 = 0`. -/
theorem discreteEthanolStep_two_eq_quotientRate (a b Δt : ℝ) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (f' : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    discreteEthanolStep a b Δt f x 2 =
      (1 - b * Δt - quotientRate f f' (x 2) * Δt) * x 2 + b * Δt * x 1 := by
  rw [discreteEthanolStep_apply_two, ← mul_quotientRate hf0 f' (x 2)]; ring

end QuotientStepRewrite

/-! ## One-Step and Iterated Positivity, Sublevel Invariance, and Monotonicity -/

section BiologicalRelevance

/-- One-step positivity: under `IsAdmissibleStepSize`, `discreteEthanolStep` maps
`ethanolSublevel S₀` into `ODE.nonnegOrthant (Fin 3)`. -/
theorem discreteEthanolStep_mem_nonnegOrthant {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) (hx : x ∈ ethanolSublevel S₀) :
    discreteEthanolStep a b Δt f x ∈ ODE.nonnegOrthant (Fin 3) := by
  have hx_nn : ∀ i : Fin 3, 0 ≤ x i := ODE.mem_nonnegOrthant_iff.mp hx.1
  have hS₀ : 0 ≤ S₀ := (totalEthanol_nonneg hx.1).trans hx.2
  have hx2_mem : x 2 ∈ Set.Icc 0 S₀ := ⟨hx_nn 2, (coord_le_totalEthanol hx.1 2).trans hx.2⟩
  have h1a := hΔt.one_sub_a_mul_nonneg ha
  have h1b := hΔt.one_sub_b_mul_nonneg hb hf hdf hS₀
  have h1c := hΔt.one_sub_b_sub_quotientRate_nonneg hb hf hdf hx2_mem
  rw [ODE.mem_nonnegOrthant_iff]; intro i; fin_cases i
  · change 0 ≤ discreteEthanolStep a b Δt f x 0
    rw [discreteEthanolStep_zero_eq_factor]; exact mul_nonneg h1a (hx_nn 0)
  · change 0 ≤ discreteEthanolStep a b Δt f x 1
    rw [discreteEthanolStep_one_eq_factor]
    exact add_nonneg
      (add_nonneg (mul_nonneg h1b (hx_nn 1)) (mul_nonneg (mul_nonneg hb.le hΔt.pos.le) (hx_nn 2)))
      (mul_nonneg (mul_nonneg ha.le hΔt.pos.le) (hx_nn 0))
  · change 0 ≤ discreteEthanolStep a b Δt f x 2
    rw [discreteEthanolStep_two_eq_quotientRate a b Δt hf.map_zero f']
    exact add_nonneg (mul_nonneg h1c (hx_nn 2)) (mul_nonneg (mul_nonneg hb.le hΔt.pos.le) (hx_nn 1))

/-- One-step monotonicity of gastrointestinal ethanol: `A_{n+1} ≤ A_n` for `0 ≤ a`, `0 ≤ Δt`,
and `x ∈ ODE.nonnegOrthant (Fin 3)`. -/
theorem discreteEthanolStep_zero_le {a b Δt : ℝ} {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (ha : 0 ≤ a) (hΔt : 0 ≤ Δt) (hx : x ∈ ODE.nonnegOrthant (Fin 3)) :
    discreteEthanolStep a b Δt f x 0 ≤ x 0 := by
  rw [discreteEthanolStep_apply_zero]
  linarith [mul_nonneg (mul_nonneg ha hΔt) (ODE.mem_nonnegOrthant_iff.mp hx 0)]

/-- One-step monotonicity of total body ethanol: `totalEthanol (x_{n+1}) ≤ totalEthanol x_n` for
`0 ≤ Δt`, `IsMetabolismRate f`, and `x ∈ ODE.nonnegOrthant (Fin 3)`. -/
theorem totalEthanol_discreteEthanolStep_le {a b Δt : ℝ} {f : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hΔt : 0 ≤ Δt) (hf : IsMetabolismRate f)
    (hx : x ∈ ODE.nonnegOrthant (Fin 3)) :
    totalEthanol (discreteEthanolStep a b Δt f x) ≤ totalEthanol x := by
  rw [totalEthanol_discreteEthanolStep]
  linarith [mul_nonneg hΔt (hf.nonneg (ODE.mem_nonnegOrthant_iff.mp hx 2))]

/-- Forward invariance of `ethanolSublevel S₀` under `discreteEthanolStep`. -/
theorem discreteEthanolStep_mem_ethanolSublevel {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) (hx : x ∈ ethanolSublevel S₀) :
    discreteEthanolStep a b Δt f x ∈ ethanolSublevel S₀ :=
  ⟨discreteEthanolStep_mem_nonnegOrthant ha hb hf hdf hΔt hx,
    (totalEthanol_discreteEthanolStep_le hΔt.pos.le hf hx.1).trans hx.2⟩

/-- Iterated forward invariance of `ethanolSublevel S₀` along every discrete orbit. -/
theorem discrete_iterate_mem_ethanolSublevel {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) (hx₀ : x₀ ∈ ethanolSublevel S₀) :
    ∀ n : ℕ, (discreteEthanolStep a b Δt f)^[n] x₀ ∈ ethanolSublevel S₀ := by
  intro n; induction n with
  | zero => simpa only [Function.iterate_zero_apply] using hx₀
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact discreteEthanolStep_mem_ethanolSublevel ha hb hf hdf hΔt ih

/-- Iterated positivity: every discrete iterate starting in `ethanolSublevel S₀` remains in
`ODE.nonnegOrthant (Fin 3)`. -/
theorem discrete_iterate_mem_nonnegOrthant {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) (hx₀ : x₀ ∈ ethanolSublevel S₀) :
    ∀ n : ℕ, (discreteEthanolStep a b Δt f)^[n] x₀ ∈ ODE.nonnegOrthant (Fin 3) :=
  fun n ↦ (discrete_iterate_mem_ethanolSublevel ha hb hf hdf hΔt hx₀ n).1

/-- Every coordinate of every discrete iterate starting in `ethanolSublevel S₀` lies in
`Set.Icc 0 S₀`. -/
theorem discrete_iterate_coord_mem_Icc {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) (hx₀ : x₀ ∈ ethanolSublevel S₀)
    (n : ℕ) (i : Fin 3) : ((discreteEthanolStep a b Δt f)^[n] x₀) i ∈ Set.Icc 0 S₀ :=
  ethanolSublevel_subset_boxCube S₀ (discrete_iterate_mem_ethanolSublevel ha hb hf hdf hΔt hx₀ n) i

/-- Closed-form geometric formula `A_n = (1 - a * Δt) ^ n * A_0` for gastrointestinal ethanol. -/
theorem discrete_iterate_zero_eq (a b Δt : ℝ) (f : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    ((discreteEthanolStep a b Δt f)^[n] x₀) 0 = (1 - a * Δt) ^ n * x₀ 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', discreteEthanolStep_zero_eq_factor, ih, ← mul_assoc,
      ← pow_succ']

/-- Under `IsAdmissibleStepSize`, the gastrointestinal ethanol sequence `n ↦ (x_n) 0` is
`Antitone` for every initial state in `ODE.nonnegOrthant (Fin 3)`. -/
theorem antitone_discrete_iterate_zero {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (ha : 0 < a) (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt)
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) :
    Antitone (fun n : ℕ ↦ ((discreteEthanolStep a b Δt f)^[n] x₀) 0) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [discrete_iterate_zero_eq, discrete_iterate_zero_eq, pow_succ', mul_assoc]
    have hnn : 0 ≤ (1 - a * Δt) ^ n * x₀ 0 :=
      mul_nonneg (pow_nonneg (hΔt.one_sub_a_mul_nonneg ha) n) (ODE.mem_nonnegOrthant_iff.mp hx₀ 0)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hΔt.one_sub_a_mul_lt_one ha).le hnn

/-- Under `IsAdmissibleStepSize`, the total ethanol sequence `n ↦ totalEthanol x_n` is
`Antitone` for every initial state in `ethanolSublevel S₀`. -/
theorem antitone_discrete_iterate_totalEthanol {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) (hx₀ : x₀ ∈ ethanolSublevel S₀) :
    Antitone (fun n : ℕ ↦ totalEthanol ((discreteEthanolStep a b Δt f)^[n] x₀)) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact totalEthanol_discreteEthanolStep_le hΔt.pos.le hf
      (discrete_iterate_mem_nonnegOrthant ha hb hf hdf hΔt hx₀ n)

/-- **Discrete-time biological relevance**: for `0 < a`, `0 < b`, `IsMetabolismRate f`,
`HasDerivWithinAt f f' (Set.Ici 0) 0`, and `IsAdmissibleStepSize a b f f' S₀ Δt`, every discrete
trajectory starting in `ethanolSublevel S₀` stays in `ODE.nonnegOrthant (Fin 3)` for all `n : ℕ`,
with `A_n` and `totalEthanol x_n` nonincreasing. -/
theorem discrete_biological_relevance {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) (hx₀ : x₀ ∈ ethanolSublevel S₀) :
    (∀ n : ℕ, (discreteEthanolStep a b Δt f)^[n] x₀ ∈ ODE.nonnegOrthant (Fin 3)) ∧
      Antitone (fun n : ℕ ↦ ((discreteEthanolStep a b Δt f)^[n] x₀) 0) ∧
      Antitone (fun n : ℕ ↦ totalEthanol ((discreteEthanolStep a b Δt f)^[n] x₀)) :=
  ⟨discrete_iterate_mem_nonnegOrthant ha hb hf hdf hΔt hx₀,
    antitone_discrete_iterate_zero ha hΔt hx₀.1,
    antitone_discrete_iterate_totalEthanol ha hb hf hdf hΔt hx₀⟩

/-- Global-bound discrete biological relevance: for `0 < a`, `0 < b`, `IsMetabolismRate f`, and
`HasDerivWithinAt f f' (Set.Ici 0) 0`, if `quotientRate f f'` is uniformly bounded above by `M` on
`[0, ∞)` and `0 < Δt ≤ min (1 / a) (1 / (b + M))`, then `Δt` is admissible at
`S₀ = totalEthanol x₀`, all iterates stay in `ODE.nonnegOrthant (Fin 3)`, and `A_n` and
`totalEthanol x_n` are `Antitone`. -/
theorem discrete_iterate_mem_nonnegOrthant_of_global_bound {a b : ℝ} {f : ℝ → ℝ} {f' M Δt : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0) (hM : ∀ C ≥ 0, quotientRate f f' C ≤ M)
    (hΔt_pos : 0 < Δt) (hΔt_le : Δt ≤ min (1 / a) (1 / (b + M)))
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) :
    IsAdmissibleStepSize a b f f' (totalEthanol x₀) Δt ∧
      (∀ n : ℕ, (discreteEthanolStep a b Δt f)^[n] x₀ ∈ ODE.nonnegOrthant (Fin 3)) ∧
      Antitone (fun n : ℕ ↦ ((discreteEthanolStep a b Δt f)^[n] x₀) 0) ∧
      Antitone (fun n : ℕ ↦ totalEthanol ((discreteEthanolStep a b Δt f)^[n] x₀)) := by
  have hΔt : IsAdmissibleStepSize a b f f' (totalEthanol x₀) Δt :=
    isAdmissibleStepSize_of_global_bound hb hf hdf (totalEthanol_nonneg hx₀) hM hΔt_pos hΔt_le
  exact ⟨hΔt, discrete_biological_relevance ha hb hf hdf hΔt ⟨hx₀, le_rfl⟩⟩

end BiologicalRelevance

/-! ## Linear Sandwich Bounds and Michaelis–Menten Specialization -/

section LinearSandwich

/-- **Compact-interval linear sandwich**: for `IsMetabolismRate f`,
`HasDerivWithinAt f f' (Set.Ici 0) 0`, and `C ∈ Set.Icc 0 S₀`,
`quotientRateMin f f' S₀ * C ≤ f C ≤ quotientRateMax f f' S₀ * C`. -/
theorem mul_quotientRateMin_le_and_le_mul_quotientRateMax {f : ℝ → ℝ} {f' S₀ C : ℝ}
    (hf : IsMetabolismRate f) (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hC : C ∈ Set.Icc 0 S₀) :
    quotientRateMin f f' S₀ * C ≤ f C ∧ f C ≤ quotientRateMax f f' S₀ * C := by
  rw [← mul_quotientRate hf.map_zero f' C, mul_comm C]
  exact ⟨mul_le_mul_of_nonneg_right (quotientRateMin_le_quotientRate hf hdf hC) hC.1,
    mul_le_mul_of_nonneg_right (quotientRate_le_quotientRateMax hf hdf hC) hC.1⟩

/-- Exact quotient rate formula `quotientRate (michaelisMentenRate c d) (c / d) C = c / (d + C)`. -/
theorem quotientRate_michaelisMentenRate (c d C : ℝ) :
    quotientRate (michaelisMentenRate c d) (c / d) C = c / (d + C) := by
  by_cases hC : C = 0
  · simp [hC]
  · rw [quotientRate_of_ne_zero _ _ hC, michaelisMentenRate_def, div_right_comm,
      mul_div_cancel_right₀ c hC]

/-- Exact maximum `quotientRateMax (michaelisMentenRate c d) (c / d) S₀ = c / d`. -/
theorem quotientRateMax_michaelisMentenRate {c d S₀ : ℝ} (hc : 0 < c) (hd : 0 < d) (hS₀ : 0 ≤ S₀) :
    quotientRateMax (michaelisMentenRate c d) (c / d) S₀ = c / d := by
  have hf := isMetabolismRate_michaelisMentenRate hc hd
  have hdf : HasDerivWithinAt (michaelisMentenRate c d) (c / d) (Set.Ici 0) 0 :=
    (hasDerivAt_michaelisMentenRate_zero hd.ne').hasDerivWithinAt
  exact le_antisymm
    (quotientRateMax_le_of_forall_le hf hdf hS₀ fun C hC ↦ by
      rw [quotientRate_michaelisMentenRate]
      exact div_le_div_of_nonneg_left hc.le hd (le_add_of_nonneg_right hC))
    (deriv_zero_mem_Icc_quotientRateMin_max hf hdf hS₀).2

/-- Exact minimum `quotientRateMin (michaelisMentenRate c d) (c / d) S₀ = c / (d + S₀)`. -/
theorem quotientRateMin_michaelisMentenRate {c d S₀ : ℝ} (hc : 0 < c) (hd : 0 < d) (hS₀ : 0 ≤ S₀) :
    quotientRateMin (michaelisMentenRate c d) (c / d) S₀ = c / (d + S₀) := by
  have hf := isMetabolismRate_michaelisMentenRate hc hd
  have hdf : HasDerivWithinAt (michaelisMentenRate c d) (c / d) (Set.Ici 0) 0 :=
    (hasDerivAt_michaelisMentenRate_zero hd.ne').hasDerivWithinAt
  refine le_antisymm ?_ ?_
  · exact (quotientRateMin_le_quotientRate hf hdf ⟨hS₀, le_rfl⟩).trans_eq
      (quotientRate_michaelisMentenRate c d S₀)
  · rcases (isLeast_quotientRateMin hf hdf hS₀).1 with ⟨C, hC, hCe⟩
    rw [← hCe, quotientRate_michaelisMentenRate]
    exact div_le_div_of_nonneg_left hc.le (add_pos_of_pos_of_nonneg hd hC.1)
      (add_le_add le_rfl hC.2)

/-- Linear sandwich specialization for `michaelisMentenRate c d` on `Set.Icc 0 S₀`. -/
theorem michaelisMentenRate_linear_sandwich {c d S₀ C : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hC : C ∈ Set.Icc 0 S₀) :
    c / (d + S₀) * C ≤ michaelisMentenRate c d C ∧ michaelisMentenRate c d C ≤ c / d * C := by
  have hsand := mul_quotientRateMin_le_and_le_mul_quotientRateMax
    (isMetabolismRate_michaelisMentenRate hc hd)
    (hasDerivAt_michaelisMentenRate_zero hd.ne').hasDerivWithinAt hC
  rwa [quotientRateMin_michaelisMentenRate hc hd (hC.1.trans hC.2),
    quotientRateMax_michaelisMentenRate hc hd (hC.1.trans hC.2)] at hsand

/-- Sharpness of the compact interval `[0, S₀]` in the linear sandwich: for
`michaelisMentenRate c d` (`0 < c`, `0 < d`) and every `C > S₀ ≥ 0`,
`michaelisMentenRate c d C < quotientRateMin (michaelisMentenRate c d) (c / d) S₀ * C`. -/
theorem michaelisMentenRate_lt_mul_quotientRateMin {c d S₀ C : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hS₀ : 0 ≤ S₀) (hC : S₀ < C) :
    michaelisMentenRate c d C < quotientRateMin (michaelisMentenRate c d) (c / d) S₀ * C := by
  rw [quotientRateMin_michaelisMentenRate hc hd hS₀, michaelisMentenRate_def,
    show c * C / (d + C) = c / (d + C) * C by ring]
  exact mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_left hc (add_pos_of_pos_of_nonneg hd hS₀) (by linarith)) (hS₀.trans_lt hC)

/-- Concrete biological-relevance specialization for the Michaelis–Menten model (`0 < a, b, c, d`):
every `0 < Δt ≤ min (1 / a) (1 / (b + c / d))` preserves `ODE.nonnegOrthant (Fin 3)` and
monotonicity of `A_n` and `totalEthanol x_n` for all orthant initial states. -/
theorem discrete_biological_relevance_michaelisMenten {a b c d Δt : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hΔt_pos : 0 < Δt) (hΔt_le : Δt ≤ min (1 / a) (1 / (b + c / d)))
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) :
    IsAdmissibleStepSize a b (michaelisMentenRate c d) (c / d) (totalEthanol x₀) Δt ∧
      (∀ n : ℕ, (discreteEthanolStep a b Δt (michaelisMentenRate c d))^[n] x₀ ∈
        ODE.nonnegOrthant (Fin 3)) ∧
      Antitone (fun n : ℕ ↦ ((discreteEthanolStep a b Δt (michaelisMentenRate c d))^[n] x₀) 0) ∧
      Antitone (fun n : ℕ ↦
        totalEthanol ((discreteEthanolStep a b Δt (michaelisMentenRate c d))^[n] x₀)) :=
  discrete_iterate_mem_nonnegOrthant_of_global_bound ha hb
    (isMetabolismRate_michaelisMentenRate hc hd)
    (hasDerivAt_michaelisMentenRate_zero hd.ne').hasDerivWithinAt
    (fun C hC ↦ by
      rw [quotientRate_michaelisMentenRate]
      exact div_le_div_of_nonneg_left hc.le hd (le_add_of_nonneg_right hC))
    hΔt_pos hΔt_le hx₀

end LinearSandwich

end Papers.arxiv_2606_30439
