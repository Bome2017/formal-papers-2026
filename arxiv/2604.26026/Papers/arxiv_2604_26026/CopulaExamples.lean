module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Arab, Milto Hadjikyriakou, Paulo
   Eduardo Oliveira, "Stochastic Ordering of Dependent Systems under Transformation Models and
   Archimedean Copulas", arXiv:2604.26026, https://arxiv.org/abs/2604.26026. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SchurOstrowski
public import PaperLib.Probability.Copula.Archimedean.AmhMultivariate
public import PaperLib.Probability.Copula.Archimedean.Clayton
public import PaperLib.Probability.Copula.Archimedean.FrankMultivariate
public import PaperLib.Probability.Copula.Archimedean.Gumbel
public import Papers.arxiv_2604_26026.ParallelAndSeries

/-!
# Section 2 Copula Ordering Examples, Schur–Ostrowski Criterion, and Table 2 Identities

Formalization of Section 2 (`notations.tex:75-185`) and Table 2 (`applications.tex:10-47`) of
Arab, Hadjikyriakou, and Oliveira (`arXiv:2604.26026`):

1. **Lemma `cop` (`notations.tex:75-79`)**: concordance ordering of `n`-dimensional Archimedean
   copulas from super-additivity of `φ₂ ∘ ψ₁` (`archimedeanCopula_le_of_superadditive`,
   `archimedeanCopula_apply_le_of_superadditive`).
2. **Example 1 (`notations.tex:81-111`)**: explicit composition formulas, super-additivity on
   `[0, ∞)`, and ordering `C_{indep} ≤ C_{ψ₂}` for Clayton (`γ₂ > 0`), Frank (`γ₂ > 0`), Gumbel
   (`γ₂ ≥ 1`), and Ali–Mikhail–Haq (`γ₂ ∈ (0, 1)`).
3. **Example `ex:fams` (`notations.tex:113-153`)**: same-family composition formulas,
   super-additivity, and parameter monotonicity `C_{ψ₁} ≤ C_{ψ₂}` for Clayton (`0 < γ₁ ≤ γ₂`),
   Frank (`γ₁ ≤ γ₂`, `γ₁ ≠ 0`, `γ₂ ≠ 0`, plus `0 < γ₁ ≤ γ₂`), Gumbel (`1 ≤ γ₁ ≤ γ₂`), and AMH
   (`0 ≤ γ₁ ≤ γ₂ < 1`).
4. **Theorem `MO1` (`notations.tex:174-185`)**: Marshall–Olkin Schur–Ostrowski criteria for `C¹`
   functions on `J^n` (`schurConvex_iff_symmetric_and_ostrowski`,
   `schurConcave_iff_symmetric_and_ostrowski`).
5. **Table 2 (`tab:Arch-fs`, `applications.tex:10-47`)**: verified closed-form identities for
   `deriv ψ`, `deriv ψ (archimedeanInv ψ u)`, and `genRatioK ψ t = -ψ(t) / ψ'(t)` for
   Independence, Clayton (positive and full-range), Frank, Gumbel, and AMH.
-/

public section

namespace Papers.arxiv_2604_26026

open Majorization ProbabilityTheory Set

/-! ### 1. Lemma `cop`: Archimedean Copula Concordance Ordering (`notations.tex:75-79`) -/

section LemmaCop

/-- **Lemma `cop` (`notations.tex:75-79`, Li–Fang Lemma A.1)**: if `φ₂ ∘ ψ₁` is super-additive on
`[0, ∞)`, then `C_{ψ₁} ≤ C_{ψ₂}` in the multivariate concordance order. -/
theorem archimedeanCopula_le_of_superadditive {n : ℕ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ ψ₁)) :
    MultivariateCopula.ofArchimedean n ψ₁ hψ₁ ≤ MultivariateCopula.ofArchimedean n ψ₂ hψ₂ :=
  MultivariateCopula.ofArchimedean_le_of_superadditive hψ₁ hψ₂ hsup

/-- Pointwise form of **Lemma `cop` (`notations.tex:75-79`)**:
`C_{ψ₁}(u) ≤ C_{ψ₂}(u)` for every `u ∈ [0, 1]^n`. -/
theorem archimedeanCopula_apply_le_of_superadditive {n : ℕ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ ψ₁)) (u : Fin n → unitInterval) :
    MultivariateCopula.ofArchimedean n ψ₁ hψ₁ u ≤ MultivariateCopula.ofArchimedean n ψ₂ hψ₂ u :=
  archimedeanCopula_le_of_superadditive hψ₁ hψ₂ hsup u

end LemmaCop

/-! ### 2. Example 1: Independence vs. Clayton, Frank, Gumbel, and AMH (`notations.tex:81-111`) -/

section ExampleIndep

private lemma expLaplaceGen_mem_Ioc {t : ℝ} (ht : 0 ≤ t) :
    expLaplaceGen t ∈ Ioc (0 : ℝ) 1 := by
  rw [Set.mem_Ioc, expLaplaceGen_apply]
  exact ⟨Real.exp_pos (-t), Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩

/-- Example 1(1) (`notations.tex:84-88`): `(φ_{Cl(γ₂)} ∘ ψ_{indep})(t) = (e^{γ₂ t} - 1) / γ₂`
for `γ₂ > 0` and `t ≥ 0`. -/
theorem indep_clayton_comp_eq {γ₂ t : ℝ} (hγ₂ : 0 < γ₂) (ht : 0 ≤ t) :
    (archimedeanInv (claytonGen γ₂) ∘ expLaplaceGen) t = (Real.exp (γ₂ * t) - 1) / γ₂ := by
  rw [Function.comp_apply, archimedeanInv_claytonGen hγ₂ (expLaplaceGen_mem_Ioc ht),
    expLaplaceGen_apply, ← Real.exp_mul, show -t * -γ₂ = γ₂ * t by ring]

/-- Example 1(1) (`notations.tex:84-88`): `φ_{Cl(γ₂)} ∘ ψ_{indep}` is super-additive (`γ₂ > 0`). -/
theorem indep_clayton_superadditive {γ₂ : ℝ} (hγ₂ : 0 < γ₂) :
    IsSuperadditiveOnIci (archimedeanInv (claytonGen γ₂) ∘ expLaplaceGen) :=
  isSuperadditiveOnIci_archimedeanInv_claytonGen_comp_expLaplaceGen hγ₂

/-- Example 1(1) (`notations.tex:84-88`): `C_{indep} ≤ C_{Cl(γ₂)}` for `n ≥ 2` and `γ₂ > 0`. -/
theorem indep_le_clayton {n : ℕ} (hn : 2 ≤ n) {γ₂ : ℝ} (hγ₂ : 0 < γ₂) :
    MultivariateCopula.ofArchimedean n expLaplaceGen (isArchimedeanGenerator_expLaplaceGen hn) ≤
      MultivariateCopula.ofArchimedean n (claytonGen γ₂)
        (isArchimedeanGenerator_claytonGen hn hγ₂) :=
  MultivariateCopula.ofArchimedean_expLaplaceGen_le_claytonGen hn hγ₂

/-- Example 1(2) (`notations.tex:89-95`): for `γ₂ > 0` and `t ≥ 0`,
`(φ_{Fr(γ₂)} ∘ ψ_{indep})(t) = -log ((e^{-γ₂ e^{-t}} - 1) / (e^{-γ₂} - 1))`. -/
theorem indep_frank_comp_eq {γ₂ t : ℝ} (hγ₂ : 0 < γ₂) (ht : 0 ≤ t) :
    (archimedeanInv (frankGen γ₂) ∘ expLaplaceGen) t =
      -Real.log ((Real.exp (-γ₂ * Real.exp (-t)) - 1) / (Real.exp (-γ₂) - 1)) := by
  rw [Function.comp_apply,
    archimedeanInv_frankGen hγ₂.ne' (isArchimedeanGenerator_frankGen (d := 2) le_rfl hγ₂)
      (expLaplaceGen_mem_Ioc ht), expLaplaceGen_apply]

/-- Example 1(2) (`notations.tex:89-95`): `φ_{Fr(γ₂)} ∘ ψ_{indep}` is super-additive (`γ₂ > 0`). -/
theorem indep_frank_superadditive {γ₂ : ℝ} (hγ₂ : 0 < γ₂) :
    IsSuperadditiveOnIci (archimedeanInv (frankGen γ₂) ∘ expLaplaceGen) :=
  isSuperadditiveOnIci_archimedeanInv_frankGen_comp_expLaplaceGen hγ₂

/-- Example 1(2) (`notations.tex:89-95`): `C_{indep} ≤ C_{Fr(γ₂)}` for `n ≥ 2` and `γ₂ > 0`. -/
theorem indep_le_frank {n : ℕ} (hn : 2 ≤ n) {γ₂ : ℝ} (hγ₂ : 0 < γ₂) :
    MultivariateCopula.ofArchimedean n expLaplaceGen (isArchimedeanGenerator_expLaplaceGen hn) ≤
      MultivariateCopula.ofArchimedean n (frankGen γ₂)
        (isArchimedeanGenerator_frankGen hn hγ₂) :=
  MultivariateCopula.ofArchimedean_expLaplaceGen_le_frankGen hn hγ₂

/-- Example 1(3) (`notations.tex:96-100`): `(φ_{Gu(γ₂)} ∘ ψ_{indep})(t) = t ^ γ₂` (`γ₂ ≥ 1`). -/
theorem indep_gumbel_comp_eq {γ₂ t : ℝ} (hγ₂ : 1 ≤ γ₂) (ht : 0 ≤ t) :
    (archimedeanInv (gumbelGen γ₂) ∘ expLaplaceGen) t = t ^ γ₂ := by
  rw [Function.comp_apply, archimedeanInv_gumbelGen hγ₂ (expLaplaceGen_mem_Ioc ht),
    expLaplaceGen_apply, Real.log_exp, neg_neg]

/-- Example 1(3) (`notations.tex:96-100`): `φ_{Gu(γ₂)} ∘ ψ_{indep}` is super-additive (`γ₂ ≥ 1`). -/
theorem indep_gumbel_superadditive {γ₂ : ℝ} (hγ₂ : 1 ≤ γ₂) :
    IsSuperadditiveOnIci (archimedeanInv (gumbelGen γ₂) ∘ expLaplaceGen) :=
  isSuperadditiveOnIci_archimedeanInv_gumbelGen_comp_expLaplaceGen hγ₂

/-- Example 1(3) (`notations.tex:96-100`): `C_{indep} ≤ C_{Gu(γ₂)}` for `n ≥ 2` and `γ₂ ≥ 1`. -/
theorem indep_le_gumbel {n : ℕ} (hn : 2 ≤ n) {γ₂ : ℝ} (hγ₂ : 1 ≤ γ₂) :
    MultivariateCopula.ofArchimedean n expLaplaceGen (isArchimedeanGenerator_expLaplaceGen hn) ≤
      MultivariateCopula.ofArchimedean n (gumbelGen γ₂)
        (isArchimedeanGenerator_gumbelGen hn hγ₂) :=
  MultivariateCopula.ofArchimedean_expLaplaceGen_le_gumbelGen hn hγ₂

/-- Example 1(4) (`notations.tex:101-110`):
`(φ_{AMH(γ₂)} ∘ ψ_{indep})(t) = log ((1 - γ₂) * e^t + γ₂)` for `γ₂ ∈ (0, 1)` and `t ≥ 0`. -/
theorem indep_amh_comp_eq {γ₂ t : ℝ} (hγ₂ : γ₂ ∈ Ioo (0 : ℝ) 1) (ht : 0 ≤ t) :
    (archimedeanInv (amhGen γ₂) ∘ expLaplaceGen) t = Real.log ((1 - γ₂) * Real.exp t + γ₂) := by
  have hγ₂_mem : γ₂ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hγ₂.1], hγ₂.2⟩
  have hgen := isArchimedeanGenerator_amhGen (d := 2) le_rfl hγ₂.1.le hγ₂.2
  rw [Function.comp_apply, archimedeanInv_amhGen hγ₂_mem hgen (expLaplaceGen_mem_Ioc ht),
    expLaplaceGen_apply]
  congr 1
  have hexp_ne : Real.exp (-t) ≠ 0 := (Real.exp_pos (-t)).ne'
  have hmul : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  field_simp [hexp_ne]
  linear_combination -(1 - γ₂) * hmul

/-- Example 1(4) (`notations.tex:101-110`): `φ_{AMH(γ₂)} ∘ ψ_{indep}` is super-additive. -/
theorem indep_amh_superadditive {γ₂ : ℝ} (hγ₂ : γ₂ ∈ Ioo (0 : ℝ) 1) :
    IsSuperadditiveOnIci (archimedeanInv (amhGen γ₂) ∘ expLaplaceGen) :=
  isSuperadditiveOnIci_archimedeanInv_amhGen_comp_expLaplaceGen hγ₂.1.le hγ₂.2

/-- Example 1(4) (`notations.tex:101-110`): `C_{indep} ≤ C_{AMH(γ₂)}` for `γ₂ ∈ (0, 1)`. -/
theorem indep_le_amh {n : ℕ} (hn : 2 ≤ n) {γ₂ : ℝ} (hγ₂ : γ₂ ∈ Ioo (0 : ℝ) 1) :
    MultivariateCopula.ofArchimedean n expLaplaceGen (isArchimedeanGenerator_expLaplaceGen hn) ≤
      MultivariateCopula.ofArchimedean n (amhGen γ₂)
        (isArchimedeanGenerator_amhGen hn hγ₂.1.le hγ₂.2) :=
  MultivariateCopula.ofArchimedean_expLaplaceGen_le_amhGen hn hγ₂.1.le hγ₂.2

end ExampleIndep

/-! ### 3. Example `ex:fams`: Same-Family Super-Additivity & Ordering (`notations.tex:113-153`) -/

section ExampleFamilies

/-- Example `ex:fams`(1) (`notations.tex:118-120`):
`(φ_{Cl(γ₂)} ∘ ψ_{Cl(γ₁)})(t) = ((1 + γ₁ t)^{γ₂ / γ₁} - 1) / γ₂` for `γ₁, γ₂ > 0`, `t ≥ 0`. -/
theorem clayton_clayton_comp_eq {γ₁ γ₂ t : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (ht : 0 ≤ t) :
    (archimedeanInv (claytonGen γ₂) ∘ claytonGen γ₁) t =
      ((1 + γ₁ * t) ^ (γ₂ / γ₁) - 1) / γ₂ := by
  have hgen₁ := isArchimedeanGenerator_claytonGen (d := 2) le_rfl hγ₁
  have harg : 0 < 1 + γ₁ * t := by nlinarith
  have hu : claytonGen γ₁ t ∈ Ioc (0 : ℝ) 1 :=
    ⟨by rw [claytonGen_apply]; exact Real.rpow_pos_of_pos harg _, hgen₁.apply_le_one ht⟩
  rw [Function.comp_apply, archimedeanInv_claytonGen hγ₂ hu, claytonGen_apply,
    ← Real.rpow_mul harg.le, show (-1 / γ₁) * (-γ₂) = γ₂ / γ₁ by field_simp [hγ₁.ne']]

/-- Example `ex:fams`(1) (`notations.tex:118-120`): `φ_{Cl(γ₂)} ∘ ψ_{Cl(γ₁)}` is super-additive. -/
theorem clayton_clayton_superadditive {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) :
    IsSuperadditiveOnIci (archimedeanInv (claytonGen γ₂) ∘ claytonGen γ₁) :=
  isSuperadditiveOnIci_archimedeanInv_claytonGen_comp_claytonGen hγ₁ hγ₁₂

/-- Example `ex:fams`(1) (`notations.tex:118-120`): `C_{Cl(γ₁)} ≤ C_{Cl(γ₂)}` (`0 < γ₁ ≤ γ₂`). -/
theorem clayton_le_clayton {n : ℕ} (hn : 2 ≤ n) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) :
    MultivariateCopula.ofArchimedean n (claytonGen γ₁)
        (isArchimedeanGenerator_claytonGen hn hγ₁) ≤
      MultivariateCopula.ofArchimedean n (claytonGen γ₂)
        (isArchimedeanGenerator_claytonGen hn (hγ₁.trans_le hγ₁₂)) :=
  MultivariateCopula.ofArchimedean_claytonGen_le_of_le hn hγ₁ hγ₁₂

private lemma frankArg_pos {γ t : ℝ} (ht : 0 ≤ t) :
    0 < Real.exp (-t) * (Real.exp (-γ) - 1) + 1 := by
  have he_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have he_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hg_pos : 0 < Real.exp (-γ) := Real.exp_pos (-γ)
  nlinarith

private lemma frankGen_eq_log_add_one (γ t : ℝ) :
    frankGen γ t = -(1 / γ) * Real.log (Real.exp (-t) * (Real.exp (-γ) - 1) + 1) := by
  rw [frankGen_apply]; congr 2; ring

private lemma frankGen_pos_of_nonneg {γ t : ℝ} (hγ : γ ≠ 0) (ht : 0 ≤ t) :
    0 < frankGen γ t := by
  rw [frankGen_eq_log_add_one]
  have hinner := frankArg_pos (γ := γ) ht
  have he_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  rcases hγ.lt_or_gt with hγ_neg | hγ_pos
  · have hg : 1 < Real.exp (-γ) := Real.one_lt_exp_iff.mpr (neg_pos.mpr hγ_neg)
    exact mul_pos (by rw [neg_pos]; exact one_div_neg.mpr hγ_neg) (Real.log_pos (by nlinarith))
  · have hg : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ_pos)
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hγ_pos))
      (Real.log_neg hinner (by nlinarith))

/-- Example `ex:fams`(2) (`notations.tex:121-127`):
`(φ_{Fr(γ₂)} ∘ ψ_{Fr(γ₁)})(t) = -log (((e^{-t}(e^{-γ₁} - 1) + 1)^{γ₂ / γ₁} - 1) / (e^{-γ₂} - 1))`
for nonzero Frank generators and `t ≥ 0`. -/
theorem frank_frank_comp_eq {d₁ d₂ : ℕ} {γ₁ γ₂ t : ℝ} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (hgen₁ : IsArchimedeanGenerator d₁ (frankGen γ₁))
    (hgen₂ : IsArchimedeanGenerator d₂ (frankGen γ₂)) (ht : 0 ≤ t) :
    (archimedeanInv (frankGen γ₂) ∘ frankGen γ₁) t =
      -Real.log (((Real.exp (-t) * (Real.exp (-γ₁) - 1) + 1) ^ (γ₂ / γ₁) - 1) /
        (Real.exp (-γ₂) - 1)) := by
  have hu : frankGen γ₁ t ∈ Ioc (0 : ℝ) 1 :=
    ⟨frankGen_pos_of_nonneg hγ₁ ht, hgen₁.apply_le_one ht⟩
  have hinner : 0 < Real.exp (-t) * (Real.exp (-γ₁) - 1) + 1 := frankArg_pos ht
  rw [Function.comp_apply, archimedeanInv_frankGen hγ₂ hgen₂ hu, frankGen_eq_log_add_one]
  congr 3
  rw [Real.rpow_def_of_pos hinner]
  congr 1
  field_simp [hγ₁]

/-- Example `ex:fams`(2) (`notations.tex:121-127`): `φ_{Fr(γ₂)} ∘ ψ_{Fr(γ₁)}` is super-additive. -/
theorem frank_frank_superadditive {d₁ d₂ : ℕ} {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (hγ₁₂ : γ₁ ≤ γ₂) (hgen₁ : IsArchimedeanGenerator d₁ (frankGen γ₁))
    (hgen₂ : IsArchimedeanGenerator d₂ (frankGen γ₂)) :
    IsSuperadditiveOnIci (archimedeanInv (frankGen γ₂) ∘ frankGen γ₁) :=
  isSuperadditiveOnIci_archimedeanInv_frankGen_comp_frankGen hγ₁ hγ₂ hγ₁₂ hgen₁ hgen₂

/-- Example `ex:fams`(2) (`notations.tex:121-127`): `C_{Fr(γ₁)} ≤ C_{Fr(γ₂)}` for `γ₁ ≤ γ₂`. -/
theorem frank_le_frank {n : ℕ} {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) (hγ₁₂ : γ₁ ≤ γ₂)
    (hgen₁ : IsArchimedeanGenerator n (frankGen γ₁))
    (hgen₂ : IsArchimedeanGenerator n (frankGen γ₂)) :
    MultivariateCopula.ofArchimedean n (frankGen γ₁) hgen₁ ≤
      MultivariateCopula.ofArchimedean n (frankGen γ₂) hgen₂ :=
  MultivariateCopula.ofArchimedean_frankGen_le_of_le hγ₁ hγ₂ hγ₁₂ hgen₁ hgen₂

/-- Positive-parameter specialization of `frank_frank_superadditive` for `0 < γ₁ ≤ γ₂`. -/
theorem frank_frank_superadditive_of_pos {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) :
    IsSuperadditiveOnIci (archimedeanInv (frankGen γ₂) ∘ frankGen γ₁) :=
  frank_frank_superadditive hγ₁.ne' (hγ₁.trans_le hγ₁₂).ne' hγ₁₂
    (isArchimedeanGenerator_frankGen (d := 2) le_rfl hγ₁)
    (isArchimedeanGenerator_frankGen (d := 2) le_rfl (hγ₁.trans_le hγ₁₂))

/-- Positive-parameter specialization of `frank_le_frank`: `C_{Fr(γ₁)} ≤ C_{Fr(γ₂)}`. -/
theorem frank_le_frank_of_pos {n : ℕ} (hn : 2 ≤ n) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) :
    MultivariateCopula.ofArchimedean n (frankGen γ₁)
        (isArchimedeanGenerator_frankGen hn hγ₁) ≤
      MultivariateCopula.ofArchimedean n (frankGen γ₂)
        (isArchimedeanGenerator_frankGen hn (hγ₁.trans_le hγ₁₂)) :=
  frank_le_frank hγ₁.ne' (hγ₁.trans_le hγ₁₂).ne' hγ₁₂
    (isArchimedeanGenerator_frankGen hn hγ₁)
    (isArchimedeanGenerator_frankGen hn (hγ₁.trans_le hγ₁₂))

/-- Example `ex:fams`(3) (`notations.tex:128-130`):
`(φ_{Gu(γ₂)} ∘ ψ_{Gu(γ₁)})(t) = t ^ (γ₂ / γ₁)` for `γ₁, γ₂ ≥ 1` and `t ≥ 0`. -/
theorem gumbel_gumbel_comp_eq {γ₁ γ₂ t : ℝ} (hγ₁ : 1 ≤ γ₁) (hγ₂ : 1 ≤ γ₂) (ht : 0 ≤ t) :
    (archimedeanInv (gumbelGen γ₂) ∘ gumbelGen γ₁) t = t ^ (γ₂ / γ₁) := by
  have hgen₁ := isArchimedeanGenerator_gumbelGen (d := 2) le_rfl hγ₁
  have hu : gumbelGen γ₁ t ∈ Ioc (0 : ℝ) 1 :=
    ⟨by rw [gumbelGen_apply]; exact Real.exp_pos _, hgen₁.apply_le_one ht⟩
  rw [Function.comp_apply, archimedeanInv_gumbelGen hγ₂ hu, gumbelGen_apply, Real.log_exp,
    neg_neg, ← Real.rpow_mul ht, show 1 / γ₁ * γ₂ = γ₂ / γ₁ by ring]

/-- Example `ex:fams`(3) (`notations.tex:128-130`): `φ_{Gu(γ₂)} ∘ ψ_{Gu(γ₁)}` is super-additive. -/
theorem gumbel_gumbel_superadditive {γ₁ γ₂ : ℝ} (hγ₁ : 1 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂) :
    IsSuperadditiveOnIci (archimedeanInv (gumbelGen γ₂) ∘ gumbelGen γ₁) :=
  isSuperadditiveOnIci_archimedeanInv_gumbelGen_comp_gumbelGen hγ₁ hγ₁₂

/-- Example `ex:fams`(3) (`notations.tex:128-130`): `C_{Gu(γ₁)} ≤ C_{Gu(γ₂)}` (`1 ≤ γ₁ ≤ γ₂`). -/
theorem gumbel_le_gumbel {n : ℕ} (hn : 2 ≤ n) {γ₁ γ₂ : ℝ} (hγ₁ : 1 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂) :
    MultivariateCopula.ofArchimedean n (gumbelGen γ₁)
        (isArchimedeanGenerator_gumbelGen hn hγ₁) ≤
      MultivariateCopula.ofArchimedean n (gumbelGen γ₂)
        (isArchimedeanGenerator_gumbelGen hn (hγ₁.trans hγ₁₂)) :=
  MultivariateCopula.ofArchimedean_gumbelGen_le_of_le hn hγ₁ hγ₁₂

/-- Example `ex:fams`(4) (`notations.tex:131-152`):
`(φ_{AMH(γ₂)} ∘ ψ_{AMH(γ₁)})(t) = log (((1 - γ₂) / (1 - γ₁)) * e^t + (γ₂ - γ₁) / (1 - γ₁))`
for `0 ≤ γ₁ ≤ γ₂ < 1` and `t ≥ 0`. -/
theorem amh_amh_comp_eq {γ₁ γ₂ t : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ₂ : γ₂ < 1)
    (ht : 0 ≤ t) :
    (archimedeanInv (amhGen γ₂) ∘ amhGen γ₁) t =
      Real.log (((1 - γ₂) / (1 - γ₁)) * Real.exp t + (γ₂ - γ₁) / (1 - γ₁)) := by
  have hγ₁1 : γ₁ < 1 := hγ₁₂.trans_lt hγ₂
  have hγ₂0 : 0 ≤ γ₂ := hγ₁.trans hγ₁₂
  have hgen₁ := isArchimedeanGenerator_amhGen (d := 2) le_rfl hγ₁ hγ₁1
  have hgen₂ := isArchimedeanGenerator_amhGen (d := 2) le_rfl hγ₂0 hγ₂
  have hγ₂_mem : γ₂ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hγ₂⟩
  have hden_pos : 0 < Real.exp t - γ₁ := by linarith [Real.one_le_exp ht]
  have hu : amhGen γ₁ t ∈ Ioc (0 : ℝ) 1 :=
    ⟨by rw [amhGen_apply]; exact div_pos (sub_pos.mpr hγ₁1) hden_pos, hgen₁.apply_le_one ht⟩
  rw [Function.comp_apply, archimedeanInv_amhGen hγ₂_mem hgen₂ hu, amhGen_apply]
  congr 1
  have h1g₁ : 1 - γ₁ ≠ 0 := (sub_pos.mpr hγ₁1).ne'
  field_simp [h1g₁, hden_pos.ne']
  ring

/-- Example `ex:fams`(4) (`notations.tex:131-152`): AMH composite `φ₂ ∘ ψ₁` is super-additive. -/
theorem amh_amh_superadditive {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ₂ : γ₂ < 1) :
    IsSuperadditiveOnIci (archimedeanInv (amhGen γ₂) ∘ amhGen γ₁) :=
  isSuperadditiveOnIci_archimedeanInv_amhGen_comp_amhGen hγ₁ hγ₁₂ hγ₂

/-- Example `ex:fams`(4) (`notations.tex:131-152`): `C_{AMH(γ₁)} ≤ C_{AMH(γ₂)}`. -/
theorem amh_le_amh {n : ℕ} (hn : 2 ≤ n) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂)
    (hγ₂ : γ₂ < 1) :
    MultivariateCopula.ofArchimedean n (amhGen γ₁)
        (isArchimedeanGenerator_amhGen hn hγ₁ (hγ₁₂.trans_lt hγ₂)) ≤
      MultivariateCopula.ofArchimedean n (amhGen γ₂)
        (isArchimedeanGenerator_amhGen hn (hγ₁.trans hγ₁₂) hγ₂) :=
  MultivariateCopula.ofArchimedean_amhGen_le_of_le hn hγ₁ hγ₁₂ hγ₂

end ExampleFamilies

/-! ### 4. Theorem `MO1`: Marshall–Olkin Schur–Ostrowski Criterion (`notations.tex:174-185`) -/

section TheoremMO1

/-- **Theorem `MO1` (`notations.tex:174-185`, Marshall–Olkin Theorem 3.A.4, Schur-convex case)**:
a `C¹` function `h` on an open interval product `J^n` is Schur-convex iff `h` is symmetric on
`J^n` and `0 ≤ (α_i - α_j) * (∂h/∂α_i (α) - ∂h/∂α_j (α))` for all `i ≠ j` and `α ∈ J^n`. -/
theorem schurConvex_iff_symmetric_and_ostrowski {n : ℕ} {J : Set ℝ} (hJ_open : IsOpen J)
    (hJ_conv : Convex ℝ J) {h : (Fin n → ℝ) → ℝ}
    (hcd : ContDiffOn ℝ 1 h (Set.pi Set.univ fun _ : Fin n ↦ J)) :
    IsSchurConvexOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ↔
      IsSymmetricOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ∧
        ∀ i j : Fin n, i ≠ j → ∀ α ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
          0 ≤ (α i - α j) * (coordDeriv h i α - coordDeriv h j α) :=
  Majorization.isSchurConvexOn_pi_iff_of_contDiffOn hJ_open hJ_conv hcd

/-- **Theorem `MO1` (`notations.tex:174-185`, Marshall–Olkin Theorem 3.A.4, Schur-concave case)**:
a `C¹` function `h` on an open interval product `J^n` is Schur-concave iff `h` is symmetric on
`J^n` and `(α_i - α_j) * (∂h/∂α_i (α) - ∂h/∂α_j (α)) ≤ 0` for all `i ≠ j` and `α ∈ J^n`. -/
theorem schurConcave_iff_symmetric_and_ostrowski {n : ℕ} {J : Set ℝ} (hJ_open : IsOpen J)
    (hJ_conv : Convex ℝ J) {h : (Fin n → ℝ) → ℝ}
    (hcd : ContDiffOn ℝ 1 h (Set.pi Set.univ fun _ : Fin n ↦ J)) :
    IsSchurConcaveOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ↔
      IsSymmetricOn (Set.pi Set.univ fun _ : Fin n ↦ J) h ∧
        ∀ i j : Fin n, i ≠ j → ∀ α ∈ Set.pi Set.univ (fun _ : Fin n ↦ J),
          (α i - α j) * (coordDeriv h i α - coordDeriv h j α) ≤ 0 :=
  Majorization.isSchurConcaveOn_pi_iff_of_contDiffOn hJ_open hJ_conv hcd

end TheoremMO1

/-! ### 5. Table 2 (`tab:Arch-fs`): Verified Auxiliary Identities (`applications.tex:10-47`) -/

section Table2

/-- Table 2, Independence (`applications.tex:20`, sign corrected): `ψ'(t) = -e^{-t}`. -/
theorem table2_indep_deriv (t : ℝ) : deriv expLaplaceGen t = -Real.exp (-t) :=
  deriv_expLaplaceGen t

/-- Table 2, Independence (`applications.tex:21`): `ψ'(φ(u)) = -u` for `u ∈ (0, 1)`. -/
theorem table2_indep_deriv_inv {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    deriv expLaplaceGen (archimedeanInv expLaplaceGen u) = -u :=
  deriv_expLaplaceGen_archimedeanInv hu

/-- Table 2, Independence (`applications.tex:22`): `K(t) = 1`. -/
theorem table2_indep_genRatioK (t : ℝ) : genRatioK expLaplaceGen t = 1 := by
  rw [genRatioK_apply]; exact neg_expLaplaceGen_div_deriv t

/-- Table 2, Clayton positive (`applications.tex:25`): `ψ'(t) = -(1 + γ t)^{-(γ + 1) / γ}`. -/
theorem table2_clayton_deriv {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    deriv (claytonGen γ) t = -(1 + γ * t) ^ (-(γ + 1) / γ) :=
  deriv_claytonGen hγ ht

/-- Table 2, Clayton positive (`applications.tex:26`): `ψ'(φ(u)) = -u^{γ + 1}`. -/
theorem table2_clayton_deriv_inv {γ u : ℝ} (hγ : 0 < γ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    deriv (claytonGen γ) (archimedeanInv (claytonGen γ) u) = -(u ^ (γ + 1)) :=
  deriv_claytonGen_archimedeanInv hγ hu

/-- Table 2, Clayton positive (`applications.tex:27`): `K(t) = 1 + γ t`. -/
theorem table2_clayton_genRatioK {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    genRatioK (claytonGen γ) t = 1 + γ * t := by
  rw [genRatioK_apply]; exact neg_claytonGen_div_deriv hγ ht

/-- Table 2, Clayton full range (`applications.tex:25`): `ψ'(t) = -(1 + γ t)^{-(γ + 1) / γ}`. -/
theorem table2_claytonMultivariate_deriv {γ t : ℝ} (hγ : γ ≠ 0) (harg : 0 < 1 + γ * t) :
    deriv (claytonMultivariateGen γ) t = -(1 + γ * t) ^ (-(γ + 1) / γ) :=
  (hasDerivAt_claytonMultivariateGen_of_pos_arg hγ harg).deriv

/-- Table 2, Clayton full range (`applications.tex:26`): `ψ'(φ(u)) = -u^{γ + 1}` for `γ ≥ -1`. -/
theorem table2_claytonMultivariate_deriv_inv {γ u : ℝ} (hγ : γ ≠ 0) (hγ_ge : -1 ≤ γ)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    deriv (claytonMultivariateGen γ) (archimedeanInv (claytonMultivariateGen γ) u) =
      -(u ^ (γ + 1)) :=
  deriv_claytonMultivariateGen_archimedeanInv hγ hγ_ge hu

/-- Table 2, Clayton full range (`applications.tex:27`): `K(t) = 1 + γ t`. -/
theorem table2_claytonMultivariate_genRatioK {γ t : ℝ} (hγ : γ ≠ 0) (harg : 0 < 1 + γ * t) :
    genRatioK (claytonMultivariateGen γ) t = 1 + γ * t := by
  rw [genRatioK_apply]; exact neg_claytonMultivariateGen_div_deriv hγ harg

/-- Table 2, Frank (`applications.tex:30`, sign corrected):
`ψ'(t) = (1 / γ) * (e^{-t}(e^{-γ} - 1)) / (e^{-t}(e^{-γ} - 1) + 1)` for `t > 0`. -/
theorem table2_frank_deriv {γ t : ℝ} (ht : 0 < t) :
    deriv (frankGen γ) t =
      (1 / γ) * (Real.exp (-t) * (Real.exp (-γ) - 1)) /
        (Real.exp (-t) * (Real.exp (-γ) - 1) + 1) :=
  deriv_frankGen_Ioi γ ht

/-- Table 2, Frank (`applications.tex:31`): `ψ'(φ(u)) = (1 / γ) * (1 - e^{γ u})`. -/
theorem table2_frank_deriv_inv {d : ℕ} {γ u : ℝ} (hγ : γ ≠ 0)
    (hgen : IsArchimedeanGenerator d (frankGen γ)) (hu : u ∈ Ioo (0 : ℝ) 1) :
    deriv (frankGen γ) (archimedeanInv (frankGen γ) u) = (1 / γ) * (1 - Real.exp (γ * u)) :=
  deriv_frankGen_archimedeanInv hγ hgen hu

/-- Table 2, Frank (`applications.tex:33`, fraction and sign corrected):
`K(t) = ((e^{-t}(e^{-γ} - 1) + 1) / (e^{-t}(e^{-γ} - 1))) * log (e^{-t}(e^{-γ} - 1) + 1)`. -/
theorem table2_frank_genRatioK {γ t : ℝ} (hγ : γ ≠ 0) (ht : 0 < t) :
    genRatioK (frankGen γ) t =
      (Real.exp (-t) * (Real.exp (-γ) - 1) + 1) / (Real.exp (-t) * (Real.exp (-γ) - 1)) *
        Real.log (Real.exp (-t) * (Real.exp (-γ) - 1) + 1) := by
  rw [genRatioK_apply]; exact neg_frankGen_div_deriv hγ ht

/-- Table 2, Gumbel (`applications.tex:37`):
`ψ'(t) = -(1 / γ) * t^{(1 - γ) / γ} * exp(-t^{1 / γ})` for `γ ≥ 1`, `t > 0`. -/
theorem table2_gumbel_deriv {γ t : ℝ} (hγ : 1 ≤ γ) (ht : 0 < t) :
    deriv (gumbelGen γ) t = -(1 / γ) * t ^ ((1 - γ) / γ) * Real.exp (-(t ^ (1 / γ))) :=
  deriv_gumbelGen hγ ht

/-- Table 2, Gumbel (`applications.tex:38`): `ψ'(φ(u)) = -(u / γ) * (-log u)^{1 - γ}`. -/
theorem table2_gumbel_deriv_inv {γ u : ℝ} (hγ : 1 ≤ γ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    deriv (gumbelGen γ) (archimedeanInv (gumbelGen γ) u) =
      -(u / γ) * (-Real.log u) ^ (1 - γ) :=
  deriv_gumbelGen_archimedeanInv hγ hu

/-- Table 2, Gumbel (`applications.tex:39`): `K(t) = γ * t^{(γ - 1) / γ}`. -/
theorem table2_gumbel_genRatioK {γ t : ℝ} (hγ : 1 ≤ γ) (ht : 0 < t) :
    genRatioK (gumbelGen γ) t = γ * t ^ ((γ - 1) / γ) := by
  rw [genRatioK_apply]; exact neg_gumbelGen_div_deriv hγ ht

/-- Table 2, Ali–Mikhail–Haq (`applications.tex:42`): `ψ'(t) = -(1 - γ) * e^t / (e^t - γ)^2`. -/
theorem table2_amh_deriv {γ t : ℝ} (hγ : γ < 1) (ht : 0 < t) :
    deriv (amhGen γ) t = -(1 - γ) * Real.exp t / (Real.exp t - γ) ^ 2 :=
  deriv_amhGen hγ ht

/-- Table 2, Ali–Mikhail–Haq (`applications.tex:43`):
`ψ'(φ(u)) = -(u * (1 - γ + γ * u) / (1 - γ))` for `γ ∈ (-1, 1)`, `u ∈ (0, 1)`. -/
theorem table2_amh_deriv_inv {d : ℕ} {γ u : ℝ} (hγ : γ ∈ Ioo (-1 : ℝ) 1)
    (hgen : IsArchimedeanGenerator d (amhGen γ)) (hu : u ∈ Ioo (0 : ℝ) 1) :
    deriv (amhGen γ) (archimedeanInv (amhGen γ) u) = -(u * (1 - γ + γ * u) / (1 - γ)) :=
  deriv_amhGen_archimedeanInv hγ hgen hu

/-- Table 2, Ali–Mikhail–Haq (`applications.tex:44`): `K(t) = 1 - γ * e^{-t}`. -/
theorem table2_amh_genRatioK {γ t : ℝ} (hγ : γ < 1) (ht : 0 < t) :
    genRatioK (amhGen γ) t = 1 - γ * Real.exp (-t) := by
  rw [genRatioK_apply]; exact neg_amhGen_div_deriv hγ ht

end Table2

end Papers.arxiv_2604_26026
