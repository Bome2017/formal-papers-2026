module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, Hiroshi Yanagihara, "Bohr phenomenon for certain integral operators and transforms in
   complex Banach spaces", arXiv:2603.16369, https://arxiv.org/abs/2603.16369. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Analytic.Binomial
import Mathlib.Analysis.PSeries

/-!
# Bohr Radii, Root Characterizations, Quadratic Majorants, and Möbius Sharpness Bounds

Scalar real-analytic theory of the four operator Bohr radii studied in Vasudevarao Allu, Raju
Biswas, Rajib Mandal, and Hiroshi Yanagihara, *Bohr phenomenon for certain integral operators and
transforms in complex Banach spaces* (`arXiv:2603.16369`):

1. **Cesàro Bohr radius** (`cesaroRootFunc`, `cesaroBohrRadius`): unique existence
   in $(0, 1)$, sign trichotomy on $(0, R]$ vs. $(R, 1)$, tight numerical enclosure
   $0.5335 < R < 0.5336$, quadratic majorant bound `cesaroQuadMajorant_le`, and Möbius
   sharpness excess `exists_cesaroMoebius_gt` with series identity
   `cesaroMoebiusSeries_eq` and `exists_cesaroMoebiusSeries_gt`.
2. **Bernardi Bohr radius** (`bernardiRootFunc`, `bernardiBohrRadius`): unique
   existence in $(0, 1)$ for $\beta > -m$, sign characterizations, quadratic majorant bound
   `bernardiQuadMajorant_le`, Möbius sharpness excess `exists_bernardiMoebius_gt`,
   and strict radius extension `exists_bernardi_zeroLead_gt` for vanishing leading term.
3. **Discrete Fourier transform Bohr radius $1/3$**: quadratic majorant bound
   `dftQuadMajorant_le` on $[0, 1/3]$ and Möbius sharpness excess
   `exists_dftMoebius_gt` on $(1/3, 1)$.
4. **$\beta$-Cesàro Bohr radius** (`betaCesaroRootFunc`, `betaCesaroBohrRadius`):
   integral identity `betaCesaroRootFunc_eq_integral` for $\beta > 0$, $\beta \ne 1$,
   unique existence in $(1/3, 1)$ (`one_third_lt_betaCesaroBohrRadius`), sign
   characterizations, quadratic majorant bound `betaCesaroQuadMajorant_le`, and Möbius
   sharpness excess `exists_betaCesaroMoebius_gt`.

## Main declarations

- `cesaroRootFunc`, `existsUnique_cesaroBohrRadius`, `cesaroBohrRadius`,
  `cesaroBohrRadius_mem_Ioo`, `cesaroBohrRadius_spec`,
  `cesaroBohrRadius_unique`, `cesaroRootFunc_nonneg_of_mem_Ioc`,
  `cesaroRootFunc_neg_of_mem_Ioo`, `cesaroBohrRadius_bounds`,
  `cesaroQuadMajorant_le`, `cesaroMoebiusSeries_eq`,
  `exists_cesaroMoebius_gt`, `exists_cesaroMoebiusSeries_gt`
- `bernardiRootFunc`, `existsUnique_bernardiBohrRadius`,
  `bernardiBohrRadius`, `bernardiBohrRadius_mem_Ioo`,
  `bernardiBohrRadius_spec`, `bernardiBohrRadius_unique`,
  `bernardiRootFunc_nonneg_of_mem_Icc`, `bernardiRootFunc_neg_of_mem_Ioo`,
  `bernardiQuadMajorant_le`, `exists_bernardiMoebius_gt`,
  `exists_bernardi_zeroLead_gt`
- `dftQuadMajorant_le`, `exists_dftMoebius_gt`
- `betaCesaroRootFunc`, `betaCesaroRootFunc_eq_integral`,
  `existsUnique_betaCesaroBohrRadius`, `betaCesaroBohrRadius`,
  `betaCesaroBohrRadius_mem_Ioo`, `one_third_lt_betaCesaroBohrRadius`,
  `betaCesaroBohrRadius_spec`, `betaCesaroBohrRadius_unique`,
  `betaCesaroRootFunc_nonneg_of_mem_Ioc`, `betaCesaroRootFunc_neg_of_mem_Ioo`,
  `betaCesaroQuadMajorant_le`, `exists_betaCesaroMoebius_gt`

## Source correspondence

- `P13_Allu_Biswas_Mandal_Yanagihara.tex`:
  - Cesàro root equation, majorant $G(x, r)$, and Möbius sharpness.
  - Bernardi root equation, majorant $G_2(x, r)$, and Möbius sharpness.
  - Discrete Fourier transform majorant $G_4(x, r)$ and Möbius sharpness.
  - $\beta$-Cesàro identities, root equation, majorant $G_6(x, r)$, and Möbius sharpness.

## Formalization Notes

- Formalization note on `\label{Th2}`: sharpness of $R(\beta)$ uses the family
  $t^m (\lambda - t)/(1 - \lambda t)$ with nonzero degree-$m$ term ($\lambda \in (0, 1)$). When the
  degree-$m$ homogeneous term vanishes ($x = 0$), the tail inequality holds on $[0, r_1]$ for some
  $r_1 \in (R(\beta), 1)$, established in `exists_bernardi_zeroLead_gt`.
-/

public section

namespace Papers.arxiv_2603_16369

/-! ### Shared private helpers -/

private lemma sum_Icc_one_sub {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, f (m - k) = ∑ j ∈ Finset.range m, f j := by
  refine Finset.sum_nbij' (fun k ↦ m - k) (fun j ↦ m - j) ?_ ?_ ?_ ?_ ?_ <;> simp <;> omega

private lemma exists_mem_Ioo_add_one_add_mul_pos {g : ℝ → ℝ} {c : ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (hpos : 0 < c + 2 * g 1) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, 0 < c + (1 + lam) * g lam := by
  let F : ℝ → ℝ := fun lam ↦ c + (1 + lam) * g lam
  have hF : ContinuousOn F (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.add ((continuousOn_const.add continuousOn_id).mul hg)
  have hF1 : 0 < F 1 := by dsimp [F]; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hF 1 ⟨zero_le_one, le_rfl⟩ (F 1) hF1
  let lam : ℝ := max (1 / 2) (1 - δ / 2)
  have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have hdist : dist lam 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith [hlam.2])]
    linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]
  have hclose := hball lam ⟨hlam.1.le, hlam.2.le⟩ hdist
  rw [Real.dist_eq, abs_lt] at hclose
  exact ⟨lam, hlam, by dsimp [F] at hclose ⊢; linarith⟩

private lemma hasSum_inv_mul_succ :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * (n + 2 : ℕ))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n ↦ by positivity]
  have hsum : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * (n + 2 : ℕ))) =
        1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
    have hcongr : (∑ n ∈ Finset.range N, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * (n + 2 : ℕ))) =
        ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
      push_cast; field_simp; ring
    rw [hcongr, Finset.sum_range_sub' (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) N]
    norm_num
  simp_rw [hsum]
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-! ### 1. Cesàro Bohr radius -/

/-- Auxiliary root function $G_1(r) = 3(1 - r)\log\frac{1}{1 - r} - 2r$ whose unique root in
$(0, 1)$ is the Cesàro Bohr radius. -/
noncomputable def cesaroRootFunc (r : ℝ) : ℝ :=
  3 * (1 - r) * Real.log (1 / (1 - r)) - 2 * r

/-- Definitional equality for `cesaroRootFunc`. -/
theorem cesaroRootFunc_def :
    cesaroRootFunc = fun r ↦ 3 * (1 - r) * Real.log (1 / (1 - r)) - 2 * r :=
  by rfl

@[simp, grind =]
theorem cesaroRootFunc_apply (r : ℝ) :
    cesaroRootFunc r = 3 * (1 - r) * Real.log (1 / (1 - r)) - 2 * r :=
  by rfl

private noncomputable def cesaroQuotient (r : ℝ) : ℝ :=
  1 - 3 * ∑' n : ℕ, r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (n + 2 : ℕ))

private lemma summable_cesaroQuotientTerm {r : ℝ} (hr : |r| ≤ 1) :
    Summable (fun n : ℕ ↦ r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (n + 2 : ℕ))) := by
  refine Summable.of_norm_bounded hasSum_inv_mul_succ.summable fun n ↦ ?_
  have hden : 0 < (((n + 1 : ℕ) : ℝ) * (n + 2 : ℕ)) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hden]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg r) hr) hden.le

private lemma hasSum_pow_succ_div_add_two {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n : ℝ) + 2))
      ((1 / x) * Real.log (1 / (1 - x)) - 1) := by
  have h1 := Real.hasSum_pow_div_log_of_abs_lt_one hx
  have hshift : HasSum (fun n : ℕ ↦ x ^ (n + 2) / ((n + 1 : ℕ) + 1 : ℝ))
      (-Real.log (1 - x) - x) := by
    have h0 := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ x ^ (n + 1) / ((n : ℝ) + 1))).mpr h1
    simpa [Finset.sum_range_one] using h0
  have hval : (1 / x) * (-Real.log (1 - x) - x) = (1 / x) * Real.log (1 / (1 - x)) - 1 := by
    rw [one_div (1 - x), Real.log_inv]; field_simp [hx0]
  rw [← hval]
  refine (hshift.mul_left (1 / x)).congr_fun fun n ↦ ?_
  have hpow : x ^ (n + 2) = x * x ^ (n + 1) := by ring
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hn11 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
  push_cast; rw [hpow]; field_simp [hx0]; ring

private lemma cesaroRootFunc_eq_mul_cesaroQuotient {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    cesaroRootFunc r = r * cesaroQuotient r := by
  have hr0 : r ≠ 0 := hr.1.ne'
  have habs : |r| < 1 := by rw [abs_of_pos hr.1]; exact hr.2
  have h1 : HasSum (fun n : ℕ ↦ r ^ (n + 1) / ((n : ℝ) + 1)) (Real.log (1 / (1 - r))) := by
    rw [one_div, Real.log_inv]
    exact Real.hasSum_pow_div_log_of_abs_lt_one habs
  have h2 := hasSum_pow_succ_div_add_two hr0 habs
  have hdiff : HasSum (fun n : ℕ ↦ r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (n + 2 : ℕ)))
      (Real.log (1 / (1 - r)) - ((1 / r) * Real.log (1 / (1 - r)) - 1)) := by
    refine (h1.sub h2).congr_fun fun n ↦ ?_
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    push_cast; field_simp; ring
  rw [cesaroRootFunc_apply, cesaroQuotient, hdiff.tsum_eq]
  field_simp [hr0]; ring

private lemma continuousOn_cesaroQuotient : ContinuousOn cesaroQuotient (Set.Icc (0 : ℝ) 1) := by
  refine continuousOn_const.sub (continuousOn_const.mul ?_)
  refine continuousOn_tsum (fun n ↦ by fun_prop) hasSum_inv_mul_succ.summable fun n r hr ↦ ?_
  have hden : 0 < (((n + 1 : ℕ) : ℝ) * (n + 2 : ℕ)) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg hr.1 _), abs_of_pos hden]
  exact div_le_div_of_nonneg_right (pow_le_one₀ hr.1 hr.2) hden.le

private lemma strictAntiOn_cesaroQuotient : StrictAntiOn cesaroQuotient (Set.Icc (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  dsimp [cesaroQuotient]
  have hs₁ := summable_cesaroQuotientTerm (by rw [abs_of_nonneg hr₁.1]; exact hr₁.2)
  have hs₂ := summable_cesaroQuotientTerm (by rw [abs_of_nonneg hr₂.1]; exact hr₂.2)
  have htsum := Summable.tsum_lt_tsum (i := 0)
    (fun n ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hr₁.1 hlt.le _) (by positivity))
    (by simpa using div_lt_div_of_pos_right hlt (by norm_num : (0 : ℝ) < (1 : ℕ) * (2 : ℕ)))
    hs₁ hs₂
  linarith

private lemma cesaroQuotient_zero : cesaroQuotient 0 = 1 := by simp [cesaroQuotient]

private lemma cesaroQuotient_one : cesaroQuotient 1 = -2 := by
  have h := hasSum_inv_mul_succ.tsum_eq
  simp only [cesaroQuotient, one_pow]; linarith

/-- There exists a unique $r \in (0, 1)$ satisfying $3(1 - r)\log\frac{1}{1 - r} - 2r = 0$. -/
theorem existsUnique_cesaroBohrRadius :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ cesaroRootFunc r = 0 := by
  have hivt : (0 : ℝ) ∈ Set.Icc (cesaroQuotient 1) (cesaroQuotient 0) := by
    rw [cesaroQuotient_one, cesaroQuotient_zero]; norm_num
  obtain ⟨R, hR_Icc, hR_zero⟩ :=
    intermediate_value_Icc' zero_le_one continuousOn_cesaroQuotient hivt
  have hR0 : R ≠ 0 := fun h0 ↦ by rw [h0, cesaroQuotient_zero] at hR_zero; norm_num at hR_zero
  have hR1 : R ≠ 1 := fun h1 ↦ by rw [h1, cesaroQuotient_one] at hR_zero; norm_num at hR_zero
  have hR_Ioo : R ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hR_Icc.1 hR0.symm, lt_of_le_of_ne hR_Icc.2 hR1⟩
  refine ⟨R, ⟨hR_Ioo, by rw [cesaroRootFunc_eq_mul_cesaroQuotient hR_Ioo, hR_zero, mul_zero]⟩, ?_⟩
  rintro r ⟨hr_Ioo, hr_root⟩
  rw [cesaroRootFunc_eq_mul_cesaroQuotient hr_Ioo, mul_eq_zero] at hr_root
  exact strictAntiOn_cesaroQuotient.injOn ⟨hr_Ioo.1.le, hr_Ioo.2.le⟩ hR_Icc
    ((hr_root.resolve_left hr_Ioo.1.ne').trans hR_zero.symm)

/-- The Cesàro Bohr radius $R \in (0, 1)$, defined as the unique root of
$3(1 - r)\log\frac{1}{1 - r} - 2r = 0$ in $(0, 1)$. -/
noncomputable def cesaroBohrRadius : ℝ :=
  existsUnique_cesaroBohrRadius.choose

/-- Definitional equality for `cesaroBohrRadius`. -/
theorem cesaroBohrRadius_def :
    cesaroBohrRadius = existsUnique_cesaroBohrRadius.choose :=
  by rfl

/-- The Cesàro Bohr radius lies in the open unit interval $(0, 1)$. -/
theorem cesaroBohrRadius_mem_Ioo : cesaroBohrRadius ∈ Set.Ioo (0 : ℝ) 1 :=
  existsUnique_cesaroBohrRadius.choose_spec.1.1

/-- The Cesàro Bohr radius satisfies $3(1 - R)\log\frac{1}{1 - R} - 2R = 0$. -/
theorem cesaroBohrRadius_spec : cesaroRootFunc cesaroBohrRadius = 0 :=
  existsUnique_cesaroBohrRadius.choose_spec.1.2

/-- Any root of `cesaroRootFunc` in $(0, 1)$ coincides with `cesaroBohrRadius`. -/
theorem cesaroBohrRadius_unique {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : cesaroRootFunc r = 0) : r = cesaroBohrRadius :=
  existsUnique_cesaroBohrRadius.choose_spec.2 r ⟨hr, hroot⟩

private lemma cesaroQuotient_cesaroBohrRadius : cesaroQuotient cesaroBohrRadius = 0 := by
  have h := cesaroBohrRadius_spec
  rw [cesaroRootFunc_eq_mul_cesaroQuotient cesaroBohrRadius_mem_Ioo, mul_eq_zero] at h
  exact h.resolve_left cesaroBohrRadius_mem_Ioo.1.ne'

/-- On $(0, R]$, the Cesàro root function $3(1 - r)\log\frac{1}{1 - r} - 2r$ is nonnegative. -/
theorem cesaroRootFunc_nonneg_of_mem_Ioc {r : ℝ} (hr : r ∈ Set.Ioc 0 cesaroBohrRadius) :
    0 ≤ cesaroRootFunc r := by
  have hR := cesaroBohrRadius_mem_Ioo
  have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, lt_of_le_of_lt hr.2 hR.2⟩
  rw [cesaroRootFunc_eq_mul_cesaroQuotient hr_Ioo]
  refine mul_nonneg hr.1.le ?_
  rw [← cesaroQuotient_cesaroBohrRadius]
  exact strictAntiOn_cesaroQuotient.antitoneOn ⟨hr.1.le, hr_Ioo.2.le⟩ ⟨hR.1.le, hR.2.le⟩ hr.2

/-- On $(R, 1)$, the Cesàro root function $3(1 - r)\log\frac{1}{1 - r} - 2r$ is strictly
negative. -/
theorem cesaroRootFunc_neg_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo cesaroBohrRadius 1) :
    cesaroRootFunc r < 0 := by
  have hR := cesaroBohrRadius_mem_Ioo
  have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hR.1 hr.1, hr.2⟩
  rw [cesaroRootFunc_eq_mul_cesaroQuotient hr_Ioo]
  refine mul_neg_of_pos_of_neg hr_Ioo.1 ?_
  rw [← cesaroQuotient_cesaroBohrRadius]
  exact strictAntiOn_cesaroQuotient ⟨hR.1.le, hR.2.le⟩ ⟨hr_Ioo.1.le, hr.2.le⟩ hr.1

/-- Tight numerical enclosure $0.5335 < R < 0.5336$ for the Cesàro Bohr radius. -/
theorem cesaroBohrRadius_bounds : 0.5335 < cesaroBohrRadius ∧ cesaroBohrRadius < 0.5336 := by
  constructor
  · by_contra! hle
    have hpos : 0 < cesaroRootFunc 0.5335 := by
      let x : ℝ := 0.5335 / (2 - 0.5335)
      have hlo := Real.sum_range_le_log_div (x := x) (by positivity) (by dsimp [x]; norm_num) 6
      have hdiv : (1 + x) / (1 - x) = 1 / (1 - (0.5335 : ℝ)) := by dsimp [x]; norm_num
      rw [hdiv] at hlo
      have hnum : 0 < 3 * (1 - (0.5335 : ℝ)) *
          (2 * ∑ i ∈ Finset.range 6, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) - 2 * 0.5335 := by
        dsimp [x]; norm_num [Finset.sum_range_succ]
      rw [cesaroRootFunc_apply]; linarith
    rcases lt_or_eq_of_le hle with hlt | heq
    · linarith [cesaroRootFunc_neg_of_mem_Ioo ⟨hlt, by norm_num⟩]
    · rw [← heq, cesaroBohrRadius_spec] at hpos; exact lt_irrefl 0 hpos
  · by_contra! hge
    have hneg : cesaroRootFunc 0.5336 < 0 := by
      let x : ℝ := 0.5336 / (2 - 0.5336)
      have hhi := Real.log_div_le_sum_range_add (x := x) (by positivity) (by dsimp [x]; norm_num) 6
      have hdiv : (1 + x) / (1 - x) = 1 / (1 - (0.5336 : ℝ)) := by dsimp [x]; norm_num
      rw [hdiv] at hhi
      have hnum : 3 * (1 - (0.5336 : ℝ)) *
          (2 * ((∑ i ∈ Finset.range 6, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) +
            x ^ (2 * 6 + 1) / (1 - x ^ 2))) - 2 * 0.5336 < 0 := by
        dsimp [x]; norm_num [Finset.sum_range_succ]
      rw [cesaroRootFunc_apply]; linarith
    linarith [cesaroRootFunc_nonneg_of_mem_Ioc ⟨by norm_num, hge⟩]

/-- Quadratic majorant inequality for the Cesàro operator: for $x \in [0, 1]$ and
$r \in (0, R]$, the concave quadratic $G(x, r)$ does not exceed $\frac{1}{r}\log\frac{1}{1 - r}$. -/
theorem cesaroQuadMajorant_le {x r : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Ioc 0 cesaroBohrRadius) :
    (x / r) * Real.log (1 / (1 - r)) +
        (1 - x ^ 2) * (1 / (1 - r) - (1 / r) * Real.log (1 / (1 - r))) ≤
      (1 / r) * Real.log (1 / (1 - r)) := by
  have hr0 : 0 < r := hr.1
  have hr1 : 0 < 1 - r := by linarith [hr.2, cesaroBohrRadius_mem_Ioo.2]
  have hM : 0 ≤ 1 / (1 - r) - (1 / r) * Real.log (1 / (1 - r)) := by
    have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hr1)
    have h2 : (1 / r) * Real.log (1 / (1 - r)) ≤ (1 / r) * (1 / (1 - r) - 1) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (1 / r) * (1 / (1 - r) - 1) = 1 / (1 - r) := by field_simp [hr0.ne', hr1.ne']; ring
    linarith
  have hle2 : (1 + x) * (1 / (1 - r) - (1 / r) * Real.log (1 / (1 - r))) ≤
      2 * (1 / (1 - r) - (1 / r) * Real.log (1 / (1 - r))) :=
    mul_le_mul_of_nonneg_right (by linarith [hx.2]) hM
  have hdiv : 0 ≤ cesaroRootFunc r / (r * (1 - r)) :=
    div_nonneg (cesaroRootFunc_nonneg_of_mem_Ioc hr) (mul_nonneg hr0.le hr1.le)
  have hid : (1 / r) * Real.log (1 / (1 - r)) -
      2 * (1 / (1 - r) - (1 / r) * Real.log (1 / (1 - r))) =
      cesaroRootFunc r / (r * (1 - r)) := by
    rw [cesaroRootFunc_apply]; field_simp [hr0.ne', hr1.ne']; ring
  have hprod : 0 ≤ (1 - x) * ((1 / r) * Real.log (1 / (1 - r)) -
      (1 + x) * (1 / (1 - r) - (1 / r) * Real.log (1 / (1 - r)))) :=
    mul_nonneg (by linarith [hx.2]) (by linarith)
  linarith [show (1 / r) * Real.log (1 / (1 - r)) -
      ((x / r) * Real.log (1 / (1 - r)) +
        (1 - x ^ 2) * (1 / (1 - r) - (1 / r) * Real.log (1 / (1 - r)))) =
      (1 - x) * ((1 / r) * Real.log (1 / (1 - r)) -
        (1 + x) * (1 / (1 - r) - (1 / r) * Real.log (1 / (1 - r)))) by ring]

/-- Closed-form logarithmic evaluation of the Cesàro majorant series for the Möbius extremal map
$(\lambda - t)/(1 - \lambda t)$ with $r, \lambda \in (0, 1)$. -/
theorem cesaroMoebiusSeries_eq {r lam : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' n : ℕ, lam * r ^ n / (n + 1 : ℝ)) +
        ∑' n : ℕ, (1 / (n + 2 : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (n + 1), r ^ (n + 1) * lam ^ (n + 1 - k) * (1 - lam ^ 2) =
      (lam / r) * Real.log (1 / (1 - r)) +
        (1 + lam) * ((1 / r) * Real.log (1 / (1 - r)) - 1 -
          ((1 / (lam * r)) * Real.log (1 / (1 - lam * r)) - 1)) := by
  have hr0 : r ≠ 0 := hr.1.ne'
  have habs_r : |r| < 1 := by rw [abs_of_pos hr.1]; exact hr.2
  have hlr_pos : 0 < lam * r := mul_pos hlam.1 hr.1
  have habs_lr : |lam * r| < 1 := by
    rw [abs_of_pos hlr_pos]; nlinarith [hr.1, hr.2, hlam.1, hlam.2]
  have hlead : HasSum (fun n : ℕ ↦ lam * r ^ n / (n + 1 : ℝ))
      ((lam / r) * Real.log (1 / (1 - r))) := by
    have hval : (lam / r) * (-Real.log (1 - r)) = (lam / r) * Real.log (1 / (1 - r)) := by
      rw [one_div, Real.log_inv, mul_neg]
    rw [← hval]
    refine ((Real.hasSum_pow_div_log_of_abs_lt_one habs_r).mul_left (lam / r)).congr_fun fun n ↦ ?_
    rw [pow_succ']; field_simp [hr0]
  have htail_r := hasSum_pow_succ_div_add_two hr0 habs_r
  have htail_lr := hasSum_pow_succ_div_add_two hlr_pos.ne' habs_lr
  have htail : HasSum
      (fun n : ℕ ↦ (1 / (n + 2 : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (n + 1), r ^ (n + 1) * lam ^ (n + 1 - k) * (1 - lam ^ 2))
      ((1 + lam) * ((1 / r) * Real.log (1 / (1 - r)) - 1 -
        ((1 / (lam * r)) * Real.log (1 / (1 - lam * r)) - 1))) := by
    refine ((htail_r.sub htail_lr).mul_left (1 + lam)).congr_fun fun n ↦ ?_
    rw [sum_Icc_one_sub (fun j ↦ r ^ (n + 1) * lam ^ j * (1 - lam ^ 2)) (n + 1),
      ← Finset.sum_mul, ← Finset.mul_sum]
    have hgeom : (∑ j ∈ Finset.range (n + 1), lam ^ j) * (1 - lam ^ 2) =
        (1 - lam ^ (n + 1)) * (1 + lam) := by
      calc (∑ j ∈ Finset.range (n + 1), lam ^ j) * (1 - lam ^ 2)
          = ((∑ j ∈ Finset.range (n + 1), lam ^ j) * (1 - lam)) * (1 + lam) := by ring
        _ = (1 - lam ^ (n + 1)) * (1 + lam) := by rw [geom_sum_mul_neg]
    rw [mul_assoc (r ^ (n + 1)), hgeom, mul_pow]; ring
  rw [hlead.tsum_eq, htail.tsum_eq]

/-- Sharpness of the Cesàro Bohr radius: for every $r \in (R, 1)$, there exists $\lambda \in (0, 1)$
for which the Möbius extremal value strictly exceeds $\frac{1}{r}\log\frac{1}{1 - r}$. -/
theorem exists_cesaroMoebius_gt {r : ℝ} (hr : r ∈ Set.Ioo cesaroBohrRadius 1) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      (1 / r) * Real.log (1 / (1 - r)) <
        (lam / r) * Real.log (1 / (1 - r)) +
          (1 + lam) * ((1 / r) * Real.log (1 / (1 - r)) - 1 -
            ((1 / (lam * r)) * Real.log (1 / (1 - lam * r)) - 1)) := by
  have hr0 : 0 < r := lt_trans cesaroBohrRadius_mem_Ioo.1 hr.1
  have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
  have habs_r : |r| < 1 := by rw [abs_of_pos hr0]; exact hr.2
  let g : ℝ → ℝ := fun lam ↦
    ∑' n : ℕ, r ^ (n + 1) / (n + 2 : ℝ) * ∑ j ∈ Finset.range (n + 1), lam ^ j
  have hdom : Summable (fun n : ℕ ↦ r ^ (n + 1)) := by
    simpa [pow_succ'] using (summable_geometric_of_lt_one hr0.le hr.2).mul_left r
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_tsum (fun n ↦ by fun_prop) hdom fun n lam hlam ↦ ?_
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (n + 1), lam ^ j :=
      Finset.sum_nonneg fun j _ ↦ pow_nonneg hlam.1 j
    have hsum_le : (∑ j ∈ Finset.range (n + 1), lam ^ j) ≤ (n : ℝ) + 1 := by
      simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.range (n + 1)) ↦
        pow_le_one₀ hlam.1 hlam.2
    have hterm_nonneg : 0 ≤ r ^ (n + 1) / (n + 2 : ℝ) * ∑ j ∈ Finset.range (n + 1), lam ^ j :=
      mul_nonneg (div_nonneg (pow_nonneg hr0.le _) (by positivity)) hsum_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg, div_mul_eq_mul_div]
    refine div_le_of_le_mul₀ (by positivity) (pow_nonneg hr0.le _) ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr0.le _)
  have hg1 : g 1 = 1 / (1 - r) - (1 / r) * Real.log (1 / (1 - r)) := by
    have hgeom : HasSum (fun n : ℕ ↦ r ^ (n + 1)) (r / (1 - r)) := by
      simpa [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr0.le hr.2).mul_left r
    have hlog := hasSum_pow_succ_div_add_two hr0.ne' habs_r
    have hg1_sum : HasSum (fun n : ℕ ↦ r ^ (n + 1) / (n + 2 : ℝ) *
        ∑ j ∈ Finset.range (n + 1), (1 : ℝ) ^ j)
        (r / (1 - r) - ((1 / r) * Real.log (1 / (1 - r)) - 1)) := by
      refine (hgeom.sub hlog).congr_fun fun n ↦ ?_
      have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast; field_simp; ring
    dsimp [g]; rw [hg1_sum.tsum_eq]; field_simp [hr1.ne']; ring
  have hpos1 : 0 < -(1 / r) * Real.log (1 / (1 - r)) + 2 * g 1 := by
    rw [hg1]
    have hid : -(1 / r) * Real.log (1 / (1 - r)) +
        2 * (1 / (1 - r) - (1 / r) * Real.log (1 / (1 - r))) =
        -cesaroRootFunc r / (r * (1 - r)) := by
      rw [cesaroRootFunc_apply]; field_simp [hr0.ne', hr1.ne']; ring
    rw [hid]
    exact div_pos (neg_pos.mpr (cesaroRootFunc_neg_of_mem_Ioo hr)) (mul_pos hr0 hr1)
  obtain ⟨lam, hlam, hlam_pos⟩ := exists_mem_Ioo_add_one_add_mul_pos hg_cont hpos1
  refine ⟨lam, hlam, ?_⟩
  have hlr_pos : 0 < lam * r := mul_pos hlam.1 hr0
  have habs_lr : |lam * r| < 1 := by
    rw [abs_of_pos hlr_pos]; nlinarith [hr0, hr.2, hlam.1, hlam.2]
  have hg_lam : (1 - lam) * g lam =
      (1 / r) * Real.log (1 / (1 - r)) - 1 -
        ((1 / (lam * r)) * Real.log (1 / (1 - lam * r)) - 1) := by
    have hsub : HasSum
        (fun n : ℕ ↦ (1 - lam) * (r ^ (n + 1) / (n + 2 : ℝ) *
          ∑ j ∈ Finset.range (n + 1), lam ^ j))
        ((1 / r) * Real.log (1 / (1 - r)) - 1 -
          ((1 / (lam * r)) * Real.log (1 / (1 - lam * r)) - 1)) := by
      refine ((hasSum_pow_succ_div_add_two hr0.ne' habs_r).sub
        (hasSum_pow_succ_div_add_two hlr_pos.ne' habs_lr)).congr_fun fun n ↦ ?_
      have hgeom := geom_sum_mul_neg lam (n + 1)
      rw [mul_pow]
      calc (1 - lam) * (r ^ (n + 1) / (n + 2 : ℝ) * ∑ j ∈ Finset.range (n + 1), lam ^ j)
          = r ^ (n + 1) / (n + 2 : ℝ) * ((∑ j ∈ Finset.range (n + 1), lam ^ j) * (1 - lam)) := by
            ring
        _ = r ^ (n + 1) / (n + 2 : ℝ) - lam ^ (n + 1) * r ^ (n + 1) / (n + 2 : ℝ) := by
            rw [hgeom]; ring
    dsimp [g]; rw [← tsum_mul_left, hsub.tsum_eq]
  have hprod : 0 < (1 - lam) * (-(1 / r) * Real.log (1 / (1 - r)) + (1 + lam) * g lam) :=
    mul_pos (sub_pos.mpr hlam.2) hlam_pos
  rw [← hg_lam]
  linarith [show (lam / r) * Real.log (1 / (1 - r)) + (1 + lam) * ((1 - lam) * g lam) -
      (1 / r) * Real.log (1 / (1 - r)) =
      (1 - lam) * (-(1 / r) * Real.log (1 / (1 - r)) + (1 + lam) * g lam) by ring]

/-- Series formulation of Cesàro Bohr-radius sharpness for $r \in (R, 1)$. -/
theorem exists_cesaroMoebiusSeries_gt {r : ℝ} (hr : r ∈ Set.Ioo cesaroBohrRadius 1) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      (1 / r) * Real.log (1 / (1 - r)) <
        (∑' n : ℕ, lam * r ^ n / (n + 1 : ℝ)) +
          ∑' n : ℕ, (1 / (n + 2 : ℝ)) *
            ∑ k ∈ Finset.Icc 1 (n + 1), r ^ (n + 1) * lam ^ (n + 1 - k) * (1 - lam ^ 2) := by
  obtain ⟨lam, hlam, hgt⟩ := exists_cesaroMoebius_gt hr
  refine ⟨lam, hlam, ?_⟩
  rwa [cesaroMoebiusSeries_eq ⟨lt_trans cesaroBohrRadius_mem_Ioo.1 hr.1, hr.2⟩ hlam]

/-! ### 2. Bernardi Bohr radius -/

/-- Auxiliary root function
$G_3(r) = \frac{1}{\beta + m} - 2 \sum_{k=0}^\infty \frac{r^{k+1}}{\beta + m + k + 1}$ whose unique
root in $(0, 1)$ (for $\beta > -m$) is the Bernardi Bohr radius. -/
noncomputable def bernardiRootFunc (m : ℕ) (β r : ℝ) : ℝ :=
  1 / (β + (m : ℝ)) - 2 * ∑' k : ℕ, r ^ (k + 1) / (β + (m + k + 1 : ℕ))

/-- Definitional equality for `bernardiRootFunc`. -/
theorem bernardiRootFunc_def (m : ℕ) (β : ℝ) :
    bernardiRootFunc m β =
      fun r ↦ 1 / (β + (m : ℝ)) - 2 * ∑' k : ℕ, r ^ (k + 1) / (β + (m + k + 1 : ℕ)) :=
  by rfl

@[simp, grind =]
theorem bernardiRootFunc_apply (m : ℕ) (β r : ℝ) :
    bernardiRootFunc m β r =
      1 / (β + (m : ℝ)) - 2 * ∑' k : ℕ, r ^ (k + 1) / (β + (m + k + 1 : ℕ)) :=
  by rfl

private lemma bernardi_denom_gt_one {m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β) (k : ℕ) :
    1 < β + (m + k + 1 : ℕ) := by
  push_cast; linarith [show (0 : ℝ) ≤ k by positivity]

private lemma summable_bernardiSeries {m : ℕ} {β r : ℝ} (hβ : -(m : ℝ) < β) (hr : |r| < 1) :
    Summable (fun k : ℕ ↦ r ^ (k + 1) / (β + (m + k + 1 : ℕ))) := by
  have hgeom : Summable (fun k : ℕ ↦ |r| ^ (k + 1)) := by
    simpa [pow_succ'] using (summable_geometric_of_lt_one (abs_nonneg r) hr).mul_left |r|
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  have hden := bernardi_denom_gt_one hβ k
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (lt_trans zero_lt_one hden)]
  exact div_le_self (pow_nonneg (abs_nonneg r) _) hden.le

private lemma continuousOn_bernardiSeries {m : ℕ} {β R₀ : ℝ} (hβ : -(m : ℝ) < β)
    (hR₀ : R₀ ∈ Set.Ico (0 : ℝ) 1) :
    ContinuousOn (fun r : ℝ ↦ ∑' k : ℕ, r ^ (k + 1) / (β + (m + k + 1 : ℕ)))
      (Set.Icc (0 : ℝ) R₀) := by
  have hgeom : Summable (fun k : ℕ ↦ R₀ ^ (k + 1)) := by
    simpa [pow_succ'] using (summable_geometric_of_lt_one hR₀.1 hR₀.2).mul_left R₀
  refine continuousOn_tsum (fun k ↦ by fun_prop) hgeom fun k r hr ↦ ?_
  have hden := bernardi_denom_gt_one hβ k
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg hr.1 _),
    abs_of_pos (lt_trans zero_lt_one hden)]
  exact le_trans (div_le_self (pow_nonneg hr.1 _) hden.le) (pow_le_pow_left₀ hr.1 hr.2 _)

private lemma strictAntiOn_bernardiRootFunc {m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β) :
    StrictAntiOn (bernardiRootFunc m β) (Set.Ico (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [bernardiRootFunc_apply, bernardiRootFunc_apply]
  have hs₁ := summable_bernardiSeries hβ (by rw [abs_of_nonneg hr₁.1]; exact hr₁.2)
  have hs₂ := summable_bernardiSeries hβ (by rw [abs_of_nonneg hr₂.1]; exact hr₂.2)
  have htsum : (∑' k : ℕ, r₁ ^ (k + 1) / (β + (m + k + 1 : ℕ))) <
      ∑' k : ℕ, r₂ ^ (k + 1) / (β + (m + k + 1 : ℕ)) := by
    refine Summable.tsum_lt_tsum (i := 0) (fun k ↦ ?_) ?_ hs₁ hs₂
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hr₁.1 hlt.le _)
        (lt_trans zero_lt_one (bernardi_denom_gt_one hβ k)).le
    · simpa using div_lt_div_of_pos_right hlt (lt_trans zero_lt_one (bernardi_denom_gt_one hβ 0))
  linarith

private lemma not_summable_bernardi_one {m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β) :
    ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / (β + (m + k + 1 : ℕ))) := by
  intro hs
  let C : ℕ := Nat.ceil (β + (m : ℝ) + 1)
  have hshift : Summable (fun k : ℕ ↦ ((k + C : ℕ) : ℝ)⁻¹) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hs
    have hden : 0 < β + (m + k + 1 : ℕ) := lt_trans zero_lt_one (bernardi_denom_gt_one hβ k)
    rw [← one_div]
    exact one_div_le_one_div_of_le hden (by push_cast; linarith [Nat.le_ceil (β + (m : ℝ) + 1)])
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff C).mp hshift)

/-- For every integer $m \ge 0$ and real $\beta > -m$, there exists a unique $r \in (0, 1)$
satisfying $\frac{1}{\beta + m} - 2 \sum_{k=0}^\infty \frac{r^{k+1}}{\beta + m + k + 1} = 0$. -/
theorem existsUnique_bernardiBohrRadius (m : ℕ) {β : ℝ} (hβ : -(m : ℝ) < β) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ bernardiRootFunc m β r = 0 := by
  have hβm : 0 < β + (m : ℝ) := by linarith
  have hdiv : Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (1 : ℝ) / (β + (m + k + 1 : ℕ)))
      Filter.atTop Filter.atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦
      div_nonneg zero_le_one (lt_trans zero_lt_one (bernardi_denom_gt_one hβ k)).le).mp
      (not_summable_bernardi_one hβ)
  obtain ⟨N, hN⟩ := (hdiv.eventually_gt_atTop (1 / (β + (m : ℝ)))).exists
  let P : ℝ → ℝ := fun r ↦ ∑ k ∈ Finset.range N, r ^ (k + 1) / (β + (m + k + 1 : ℕ))
  have hP_cont : Continuous P := by fun_prop
  have hP1 : 1 / (2 * (β + (m : ℝ))) < P 1 := by
    have hhalf : 1 / (2 * (β + (m : ℝ))) < 1 / (β + (m : ℝ)) :=
      one_div_lt_one_div_of_lt hβm (by linarith)
    have hP1_eq : P 1 = ∑ k ∈ Finset.range N, (1 : ℝ) / (β + (m + k + 1 : ℕ)) := by simp [P]
    linarith
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuous_iff.mp hP_cont 1 (P 1 - 1 / (2 * (β + (m : ℝ)))) (sub_pos.mpr hP1)
  let r₀ : ℝ := max (1 / 2) (1 - δ / 2)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr₀_lt : r₀ < 1 := max_lt (by norm_num) (by linarith)
  have hdist : dist r₀ 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]
  have hPr₀ : 1 / (2 * (β + (m : ℝ))) < P r₀ := by
    have hc := hball r₀ hdist; rw [Real.dist_eq, abs_lt] at hc; linarith
  have htsum_ge : P r₀ ≤ ∑' k : ℕ, r₀ ^ (k + 1) / (β + (m + k + 1 : ℕ)) :=
    (summable_bernardiSeries hβ (by rw [abs_of_pos hr₀_pos]; exact hr₀_lt)).sum_le_tsum
      (Finset.range N) fun k _ ↦
        div_nonneg (pow_nonneg hr₀_pos.le _) (lt_trans zero_lt_one (bernardi_denom_gt_one hβ k)).le
  have hroot_r₀ : bernardiRootFunc m β r₀ < 0 := by
    rw [bernardiRootFunc_apply]
    have h2 : 2 * (1 / (2 * (β + (m : ℝ)))) = 1 / (β + (m : ℝ)) := by field_simp [hβm.ne']
    linarith
  have hroot_zero : bernardiRootFunc m β 0 = 1 / (β + (m : ℝ)) := by simp [bernardiRootFunc_apply]
  have hcont_r₀ : ContinuousOn (bernardiRootFunc m β) (Set.Icc (0 : ℝ) r₀) :=
    continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_bernardiSeries hβ ⟨hr₀_pos.le, hr₀_lt⟩))
  obtain ⟨R, hR_Icc, hR_zero⟩ := intermediate_value_Icc' hr₀_pos.le hcont_r₀
    ⟨hroot_r₀.le, by rw [hroot_zero]; positivity⟩
  have hR0 : R ≠ 0 := fun h0 ↦ by
    rw [h0, hroot_zero] at hR_zero; exact (one_div_pos.mpr hβm).ne' hR_zero
  have hR_r₀ : R ≠ r₀ := fun h1 ↦ hroot_r₀.ne (h1 ▸ hR_zero)
  have hR_Ioo : R ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hR_Icc.1 hR0.symm, lt_trans (lt_of_le_of_ne hR_Icc.2 hR_r₀) hr₀_lt⟩
  refine ⟨R, ⟨hR_Ioo, hR_zero⟩, fun r ⟨hr_Ioo, hr_root⟩ ↦ ?_⟩
  exact (strictAntiOn_bernardiRootFunc hβ).injOn ⟨hr_Ioo.1.le, hr_Ioo.2⟩ ⟨hR_Ioo.1.le, hR_Ioo.2⟩
    (hr_root.trans hR_zero.symm)

/-- The Bernardi Bohr radius $R(\beta) \in (0, 1)$ for $\beta > -m$ (and $0$ outside that
domain). -/
noncomputable def bernardiBohrRadius (m : ℕ) (β : ℝ) : ℝ :=
  if h : -(m : ℝ) < β then (existsUnique_bernardiBohrRadius m h).choose else 0

/-- Definitional equality for `bernardiBohrRadius`. -/
theorem bernardiBohrRadius_def (m : ℕ) (β : ℝ) :
    bernardiBohrRadius m β =
      if h : -(m : ℝ) < β then (existsUnique_bernardiBohrRadius m h).choose else 0 :=
  by rfl

/-- For $\beta > -m$, the Bernardi Bohr radius lies in $(0, 1)$. -/
theorem bernardiBohrRadius_mem_Ioo {m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β) :
    bernardiBohrRadius m β ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [bernardiBohrRadius_def, hβ, ↓reduceDIte]
  exact (existsUnique_bernardiBohrRadius m hβ).choose_spec.1.1

/-- For $\beta > -m$, `bernardiBohrRadius m β` is a root of `bernardiRootFunc`. -/
theorem bernardiBohrRadius_spec {m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β) :
    bernardiRootFunc m β (bernardiBohrRadius m β) = 0 := by
  simp only [bernardiBohrRadius_def, hβ, ↓reduceDIte]
  exact (existsUnique_bernardiBohrRadius m hβ).choose_spec.1.2

/-- Uniqueness of the Bernardi Bohr radius in $(0, 1)$ for $\beta > -m$. -/
theorem bernardiBohrRadius_unique {m : ℕ} {β r : ℝ} (hβ : -(m : ℝ) < β)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hroot : bernardiRootFunc m β r = 0) :
    r = bernardiBohrRadius m β := by
  simp only [bernardiBohrRadius_def, hβ, ↓reduceDIte]
  exact (existsUnique_bernardiBohrRadius m hβ).choose_spec.2 r ⟨hr, hroot⟩

/-- On $[0, R(\beta)]$, the Bernardi root function is nonnegative for $\beta > -m$. -/
theorem bernardiRootFunc_nonneg_of_mem_Icc {m : ℕ} {β r : ℝ} (hβ : -(m : ℝ) < β)
    (hr : r ∈ Set.Icc 0 (bernardiBohrRadius m β)) :
    0 ≤ bernardiRootFunc m β r := by
  have hR := bernardiBohrRadius_mem_Ioo hβ
  rw [← bernardiBohrRadius_spec hβ]
  exact (strictAntiOn_bernardiRootFunc hβ).antitoneOn
    ⟨hr.1, lt_of_le_of_lt hr.2 hR.2⟩ ⟨hR.1.le, hR.2⟩ hr.2

/-- On $(R(\beta), 1)$, the Bernardi root function is strictly negative for $\beta > -m$. -/
theorem bernardiRootFunc_neg_of_mem_Ioo {m : ℕ} {β r : ℝ} (hβ : -(m : ℝ) < β)
    (hr : r ∈ Set.Ioo (bernardiBohrRadius m β) 1) :
    bernardiRootFunc m β r < 0 := by
  have hR := bernardiBohrRadius_mem_Ioo hβ
  rw [← bernardiBohrRadius_spec hβ]
  exact strictAntiOn_bernardiRootFunc hβ ⟨hR.1.le, hR.2⟩ ⟨(lt_trans hR.1 hr.1).le, hr.2⟩ hr.1

/-- Quadratic majorant inequality for the Bernardi integral operator: for $\beta > -m$,
$x \in [0, 1]$, and $r \in [0, R(\beta)]$, the majorant $G_2(x, r)$ does not exceed
$\frac{r^m}{m + \beta}$. -/
theorem bernardiQuadMajorant_le {m : ℕ} {β x r : ℝ} (hβ : -(m : ℝ) < β)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc 0 (bernardiBohrRadius m β)) :
    x * r ^ m / (β + (m : ℝ)) +
        (1 - x ^ 2) * ∑' k : ℕ, r ^ (m + k + 1) / (β + (m + k + 1 : ℕ)) ≤
      r ^ m / ((m : ℝ) + β) := by
  have hS_factor : (∑' k : ℕ, r ^ (m + k + 1) / (β + (m + k + 1 : ℕ))) =
      r ^ m * ∑' k : ℕ, r ^ (k + 1) / (β + (m + k + 1 : ℕ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [Nat.add_assoc, pow_add, mul_div_assoc]
  have hS_nonneg : 0 ≤ ∑' k : ℕ, r ^ (k + 1) / (β + (m + k + 1 : ℕ)) :=
    tsum_nonneg fun k ↦
      div_nonneg (pow_nonneg hr.1 _) (lt_trans zero_lt_one (bernardi_denom_gt_one hβ k)).le
  have hroot := bernardiRootFunc_nonneg_of_mem_Icc hβ hr
  rw [bernardiRootFunc_apply] at hroot
  have hle2 : (1 + x) * (∑' k : ℕ, r ^ (k + 1) / (β + (m + k + 1 : ℕ))) ≤
      2 * ∑' k : ℕ, r ^ (k + 1) / (β + (m + k + 1 : ℕ)) :=
    mul_le_mul_of_nonneg_right (by linarith [hx.2]) hS_nonneg
  have hprod : 0 ≤ (1 - x) * r ^ m *
      (1 / (β + (m : ℝ)) - (1 + x) * ∑' k : ℕ, r ^ (k + 1) / (β + (m + k + 1 : ℕ))) :=
    mul_nonneg (mul_nonneg (by linarith [hx.2]) (pow_nonneg hr.1 m)) (by linarith)
  rw [hS_factor, show r ^ m / ((m : ℝ) + β) = r ^ m / (β + (m : ℝ)) by ring]
  linarith [show r ^ m / (β + (m : ℝ)) -
      (x * r ^ m / (β + (m : ℝ)) +
        (1 - x ^ 2) * (r ^ m * ∑' k : ℕ, r ^ (k + 1) / (β + (m + k + 1 : ℕ)))) =
      (1 - x) * r ^ m *
        (1 / (β + (m : ℝ)) - (1 + x) * ∑' k : ℕ, r ^ (k + 1) / (β + (m + k + 1 : ℕ))) by ring]

/-- Sharpness of the Bernardi Bohr radius: for $\beta > -m$ and every $r \in (R(\beta), 1)$,
there exists $\lambda \in (0, 1)$ for which the Möbius extremal series strictly exceeds
$\frac{r^m}{m + \beta}$. -/
theorem exists_bernardiMoebius_gt {m : ℕ} {β r : ℝ} (hβ : -(m : ℝ) < β)
    (hr : r ∈ Set.Ioo (bernardiBohrRadius m β) 1) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      r ^ m / ((m : ℝ) + β) <
        lam * r ^ m / (β + (m : ℝ)) +
          (1 - lam ^ 2) * ∑' k : ℕ, lam ^ k * r ^ (m + k + 1) / (β + (m + k + 1 : ℕ)) := by
  have hr0 : 0 < r := lt_trans (bernardiBohrRadius_mem_Ioo hβ).1 hr.1
  let g : ℝ → ℝ := fun lam ↦ ∑' k : ℕ, lam ^ k * r ^ (k + 1) / (β + (m + k + 1 : ℕ))
  have hdom : Summable (fun k : ℕ ↦ r ^ (k + 1)) := by
    simpa [pow_succ'] using (summable_geometric_of_lt_one hr0.le hr.2).mul_left r
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_tsum (fun k ↦ by fun_prop) hdom fun k lam hlam ↦ ?_
    have hden := bernardi_denom_gt_one hβ k
    have hnum_nonneg : 0 ≤ lam ^ k * r ^ (k + 1) :=
      mul_nonneg (pow_nonneg hlam.1 _) (pow_nonneg hr0.le _)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hnum_nonneg,
      abs_of_pos (lt_trans zero_lt_one hden)]
    exact le_trans (div_le_self hnum_nonneg hden.le)
      (mul_le_of_le_one_left (pow_nonneg hr0.le _) (pow_le_one₀ hlam.1 hlam.2))
  have hpos1 : 0 < -1 / (β + (m : ℝ)) + 2 * g 1 := by
    have hg1 : -1 / (β + (m : ℝ)) + 2 * g 1 = -bernardiRootFunc m β r := by
      dsimp only [g]; simp only [one_pow, one_mul, bernardiRootFunc_apply]; ring
    rw [hg1]; exact neg_pos.mpr (bernardiRootFunc_neg_of_mem_Ioo hβ hr)
  obtain ⟨lam, hlam, hlam_pos⟩ := exists_mem_Ioo_add_one_add_mul_pos hg_cont hpos1
  refine ⟨lam, hlam, ?_⟩
  have hfactor : (∑' k : ℕ, lam ^ k * r ^ (m + k + 1) / (β + (m + k + 1 : ℕ))) =
      r ^ m * g lam := by
    dsimp [g]; rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [Nat.add_assoc, pow_add]; ring
  have hprod : 0 < (1 - lam) * r ^ m * (-1 / (β + (m : ℝ)) + (1 + lam) * g lam) :=
    mul_pos (mul_pos (sub_pos.mpr hlam.2) (pow_pos hr0 m)) hlam_pos
  rw [hfactor, show r ^ m / ((m : ℝ) + β) = r ^ m / (β + (m : ℝ)) by ring]
  linarith [show lam * r ^ m / (β + (m : ℝ)) + (1 - lam ^ 2) * (r ^ m * g lam) -
      r ^ m / (β + (m : ℝ)) =
      (1 - lam) * r ^ m * (-1 / (β + (m : ℝ)) + (1 + lam) * g lam) by ring]

/-- When the leading degree-$m$ term vanishes, the Bernardi tail inequality
$\sum_{k=0}^\infty \frac{r^{m+k+1}}{\beta + m + k + 1} \le \frac{r^m}{m + \beta}$ holds on
$[0, r_1]$ for some $r_1 \in (R(\beta), 1)$ strictly exceeding `bernardiBohrRadius`. -/
theorem exists_bernardi_zeroLead_gt {m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β) :
    ∃ r₁ ∈ Set.Ioo (bernardiBohrRadius m β) 1,
      ∀ r ∈ Set.Icc (0 : ℝ) r₁,
        ∑' k : ℕ, r ^ (m + k + 1) / (β + (m + k + 1 : ℕ)) ≤ r ^ m / ((m : ℝ) + β) := by
  have hβm : 0 < β + (m : ℝ) := by linarith
  let R := bernardiBohrRadius m β
  have hR : R ∈ Set.Ioo (0 : ℝ) 1 := bernardiBohrRadius_mem_Ioo hβ
  let R₀ : ℝ := (R + 1) / 2
  have hR_lt_R₀ : R < R₀ := by dsimp [R₀]; linarith [hR.2]
  have hR₀ : R₀ ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> dsimp [R₀] <;> linarith [hR.1, hR.2]
  let S : ℝ → ℝ := fun r ↦ ∑' k : ℕ, r ^ (k + 1) / (β + (m + k + 1 : ℕ))
  have hS_cont : ContinuousOn S (Set.Icc (0 : ℝ) R₀) := continuousOn_bernardiSeries hβ hR₀
  have hSR : S R = 1 / (2 * (β + (m : ℝ))) := by
    have hspec := bernardiBohrRadius_spec hβ
    rw [bernardiRootFunc_apply] at hspec
    have h2 : 2 * S R = 1 / (β + (m : ℝ)) := by dsimp [S, R]; linarith
    calc S R = (2 * S R) / 2 := by ring
      _ = (1 / (β + (m : ℝ))) / 2 := by rw [h2]
      _ = 1 / (2 * (β + (m : ℝ))) := by field_simp [hβm.ne']
  have hgap : 0 < 1 / (β + (m : ℝ)) - S R := by
    rw [hSR]; linarith [one_div_lt_one_div_of_lt hβm (by linarith : β + m < 2 * (β + m))]
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousOn_iff.mp hS_cont R ⟨hR.1.le, hR_lt_R₀.le⟩ (1 / (β + (m : ℝ)) - S R) hgap
  let r₁ : ℝ := min R₀ (R + δ / 2)
  have hR_lt_r₁ : R < r₁ := lt_min hR_lt_R₀ (by linarith)
  have hr₁_le_R₀ : r₁ ≤ R₀ := min_le_left _ _
  have hr₁_lt_one : r₁ < 1 := lt_of_le_of_lt hr₁_le_R₀ hR₀.2
  have hdist : dist r₁ R < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hR_lt_r₁)]
    linarith [min_le_right R₀ (R + δ / 2)]
  have hSr₁ : S r₁ ≤ 1 / (β + (m : ℝ)) := by
    have hc := hball r₁ ⟨(lt_trans hR.1 hR_lt_r₁).le, hr₁_le_R₀⟩ hdist
    rw [Real.dist_eq, abs_lt] at hc; linarith
  refine ⟨r₁, ⟨hR_lt_r₁, hr₁_lt_one⟩, fun r hr ↦ ?_⟩
  have hr_abs : |r| < 1 := by rw [abs_of_nonneg hr.1]; exact lt_of_le_of_lt hr.2 hr₁_lt_one
  have hr₁_abs : |r₁| < 1 := by rw [abs_of_pos (lt_trans hR.1 hR_lt_r₁)]; exact hr₁_lt_one
  have hSr_le : S r ≤ S r₁ := Summable.tsum_le_tsum
    (fun k ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hr.1 hr.2 _)
      (lt_trans zero_lt_one (bernardi_denom_gt_one hβ k)).le)
    (summable_bernardiSeries hβ hr_abs) (summable_bernardiSeries hβ hr₁_abs)
  have hfactor : (∑' k : ℕ, r ^ (m + k + 1) / (β + (m + k + 1 : ℕ))) = r ^ m * S r := by
    dsimp [S]; rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [Nat.add_assoc, pow_add, mul_div_assoc]
  rw [hfactor]
  calc r ^ m * S r ≤ r ^ m * (1 / (β + (m : ℝ))) :=
        mul_le_mul_of_nonneg_left (le_trans hSr_le hSr₁) (pow_nonneg hr.1 m)
    _ = r ^ m / ((m : ℝ) + β) := by ring

/-! ### 3. Discrete Fourier transform Bohr radius ($1/3$) -/

/-- Quadratic majorant inequality for the discrete Fourier transform: for $x \in [0, 1]$ and
$r \in [0, 1/3]$, the concave quadratic $G_4(x, r)$ does not exceed $\frac{1}{1 - r}$. -/
theorem dftQuadMajorant_le {x r : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc 0 (1 / 3)) :
    x / (1 - r) + (1 - x ^ 2) * (r / (1 - r) ^ 2) ≤ 1 / (1 - r) := by
  have hr1 : 0 < 1 - r := by linarith [hr.2]
  have hquot : 0 ≤ (1 - x) * (1 - (2 + x) * r) / (1 - r) ^ 2 :=
    div_nonneg (mul_nonneg (by linarith [hx.2]) (by nlinarith [hx.1, hx.2, hr.1, hr.2]))
      (sq_nonneg _)
  have hid : 1 / (1 - r) - (x / (1 - r) + (1 - x ^ 2) * (r / (1 - r) ^ 2)) =
      (1 - x) * (1 - (2 + x) * r) / (1 - r) ^ 2 := by field_simp [hr1.ne']; ring
  linarith

/-- Sharpness of the discrete Fourier transform Bohr radius $1/3$: for every $r \in (1/3, 1)$,
there exists $\lambda \in (0, 1)$ for which the Möbius extremal series strictly exceeds
$\frac{1}{1 - r}$. -/
theorem exists_dftMoebius_gt {r : ℝ} (hr : r ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      1 / (1 - r) <
        (∑' n : ℕ, lam * r ^ n) +
          ∑' n : ℕ, ∑ k ∈ Finset.Icc 1 (n + 1),
            r ^ (n + 1) * lam ^ (n + 1 - k) * (1 - lam ^ 2) := by
  have hr0 : 0 < r := by linarith [hr.1]
  have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
  let lam : ℝ := (1 + r) / (4 * r)
  have hlam0 : 0 < lam := by dsimp [lam]; positivity
  have hlam1 : lam < 1 := by dsimp [lam]; rw [div_lt_one (by positivity)]; linarith [hr.1]
  have hlr_lt : lam * r < 1 := by nlinarith [hr0, hr.2, hlam0, hlam1]
  have hlr1 : 0 < 1 - lam * r := sub_pos.mpr hlr_lt
  have hlead : HasSum (fun n : ℕ ↦ lam * r ^ n) (lam / (1 - r)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr0.le hr.2).mul_left lam
  have hgeom_r : HasSum (fun n : ℕ ↦ r ^ (n + 1)) (r / (1 - r)) := by
    simpa [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr0.le hr.2).mul_left r
  have hgeom_lr : HasSum (fun n : ℕ ↦ (lam * r) ^ (n + 1)) (lam * r / (1 - lam * r)) := by
    simpa [pow_succ', div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one (mul_nonneg hlam0.le hr0.le) hlr_lt).mul_left (lam * r)
  have htail : HasSum
      (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 (n + 1), r ^ (n + 1) * lam ^ (n + 1 - k) * (1 - lam ^ 2))
      ((1 + lam) * (r / (1 - r) - lam * r / (1 - lam * r))) := by
    refine ((hgeom_r.sub hgeom_lr).mul_left (1 + lam)).congr_fun fun n ↦ ?_
    rw [sum_Icc_one_sub (fun j ↦ r ^ (n + 1) * lam ^ j * (1 - lam ^ 2)) (n + 1),
      ← Finset.sum_mul, ← Finset.mul_sum]
    have hgeom : (∑ j ∈ Finset.range (n + 1), lam ^ j) * (1 - lam ^ 2) =
        (1 - lam ^ (n + 1)) * (1 + lam) := by
      calc (∑ j ∈ Finset.range (n + 1), lam ^ j) * (1 - lam ^ 2)
          = ((∑ j ∈ Finset.range (n + 1), lam ^ j) * (1 - lam)) * (1 + lam) := by ring
        _ = (1 - lam ^ (n + 1)) * (1 + lam) := by rw [geom_sum_mul_neg]
    rw [mul_assoc (r ^ (n + 1)), hgeom, mul_pow]; ring
  refine ⟨lam, ⟨hlam0, hlam1⟩, ?_⟩
  rw [hlead.tsum_eq, htail.tsum_eq]
  have hexcess : (1 + 2 * lam) * r - 1 = (3 * r - 1) / 2 := by
    dsimp [lam]; field_simp [hr0.ne']; ring
  have hpos : 0 < (1 - lam) * ((1 + 2 * lam) * r - 1) / ((1 - r) * (1 - lam * r)) := by
    rw [hexcess]
    exact div_pos (mul_pos (sub_pos.mpr hlam1) (by linarith [hr.1])) (mul_pos hr1 hlr1)
  have hid : lam / (1 - r) + (1 + lam) * (r / (1 - r) - lam * r / (1 - lam * r)) - 1 / (1 - r) =
      (1 - lam) * ((1 + 2 * lam) * r - 1) / ((1 - r) * (1 - lam * r)) := by
    field_simp [hr1.ne', hlr1.ne']; ring
  linarith

/-! ### 4. $\beta$-Cesàro Bohr radius -/

/-- Auxiliary root function
$\frac{3(1 - (1 - r)^{1 - \beta})}{1 - \beta} - \frac{2((1 - r)^{-\beta} - 1)}{\beta}$ whose
unique root in $(0, 1)$ (for $\beta > 0$, $\beta \ne 1$) is the $\beta$-Cesàro Bohr radius. -/
noncomputable def betaCesaroRootFunc (β r : ℝ) : ℝ :=
  3 * (1 - (1 - r) ^ (1 - β)) / (1 - β) - 2 * ((1 - r) ^ (-β) - 1) / β

/-- Definitional equality for `betaCesaroRootFunc`. -/
theorem betaCesaroRootFunc_def (β : ℝ) :
    betaCesaroRootFunc β =
      fun r ↦ 3 * (1 - (1 - r) ^ (1 - β)) / (1 - β) - 2 * ((1 - r) ^ (-β) - 1) / β :=
  by rfl

@[simp, grind =]
theorem betaCesaroRootFunc_apply (β r : ℝ) :
    betaCesaroRootFunc β r =
      3 * (1 - (1 - r) ^ (1 - β)) / (1 - β) - 2 * ((1 - r) ^ (-β) - 1) / β :=
  by rfl

private lemma hasDerivAt_one_sub_rpow_div_one_sub {β t : ℝ} (hβ1 : β ≠ 1) (ht : t < 1) :
    HasDerivAt (fun x : ℝ ↦ (1 - (1 - x) ^ (1 - β)) / (1 - β)) (1 / (1 - t) ^ β) t := by
  have ht1 : 0 < 1 - t := sub_pos.mpr ht
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hd2 := hd1.rpow_const (Or.inl ht1.ne') (p := 1 - β)
  refine (hd2.const_sub 1 |>.div_const (1 - β)).congr_deriv ?_
  have hrpow : (1 - t) ^ (1 - β - 1) = 1 / (1 - t) ^ β := by
    rw [show 1 - β - 1 = -β by ring, Real.rpow_neg ht1.le, inv_eq_one_div]
  rw [hrpow]; field_simp [h1β]

private lemma hasDerivAt_rpow_neg_sub_one_div {β t : ℝ} (hβ : 0 < β) (ht : t < 1) :
    HasDerivAt (fun x : ℝ ↦ ((1 - x) ^ (-β) - 1) / β) (1 / (1 - t) ^ (β + 1)) t := by
  have ht1 : 0 < 1 - t := sub_pos.mpr ht
  have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hd2 := hd1.rpow_const (Or.inl ht1.ne') (p := -β)
  refine ((hd2.sub_const 1).div_const β).congr_deriv ?_
  have hrpow : (1 - t) ^ (-β - 1) = 1 / (1 - t) ^ (β + 1) := by
    rw [show -β - 1 = -(β + 1) by ring, Real.rpow_neg ht1.le, inv_eq_one_div]
  rw [hrpow]; field_simp [hβ.ne']

private lemma hasDerivAt_betaCesaroRootFunc {β t : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1) (ht : t < 1) :
    HasDerivAt (betaCesaroRootFunc β) ((1 - 3 * t) / (1 - t) ^ (β + 1)) t := by
  have ht1 : 0 < 1 - t := sub_pos.mpr ht
  have hdA := (hasDerivAt_one_sub_rpow_div_one_sub hβ1 ht).const_mul 3
  have hdB := (hasDerivAt_rpow_neg_sub_one_div hβ ht).const_mul 2
  have hd : HasDerivAt (betaCesaroRootFunc β)
      (3 * (1 / (1 - t) ^ β) - 2 * (1 / (1 - t) ^ (β + 1))) t := by
    refine (hdA.fun_sub hdB).congr_of_eventuallyEq ?_
    filter_upwards with x
    rw [betaCesaroRootFunc_apply]; ring
  refine hd.congr_deriv ?_
  have hpow : (1 - t) ^ (β + 1) = (1 - t) ^ β * (1 - t) := by
    rw [Real.rpow_add ht1, Real.rpow_one]
  have hp1 : (1 - t) ^ β ≠ 0 := (Real.rpow_pos_of_pos ht1 β).ne'
  rw [hpow]; field_simp [hp1, ht1.ne']; ring

private lemma betaCesaroRootFunc_zero (β : ℝ) : betaCesaroRootFunc β 0 = 0 := by
  simp [betaCesaroRootFunc_apply]

/-- Integral representation of `betaCesaroRootFunc`: for $\beta > 0$, $\beta \ne 1$, and
$r \in [0, 1)$, we have
$\mathrm{betaCesaroRootFunc}(\beta, r) = \int_0^r \frac{1 - 3t}{(1 - t)^{\beta + 1}}\,dt$. -/
theorem betaCesaroRootFunc_eq_integral {β r : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    betaCesaroRootFunc β r = ∫ t in (0 : ℝ)..r, (1 - 3 * t) / (1 - t) ^ (β + 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - 3 * t) / (1 - t) ^ (β + 1)) (Set.uIcc 0 r) := by
    rw [Set.uIcc_of_le hr.1]
    refine (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div
      ((continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
        Or.inl (sub_pos.mpr (lt_of_le_of_lt ht.2 hr.2)).ne')
      fun t ht ↦ (Real.rpow_pos_of_pos (sub_pos.mpr (lt_of_le_of_lt ht.2 hr.2)) (β + 1)).ne'
  have hderiv : ∀ t ∈ Set.uIcc 0 r,
      HasDerivAt (betaCesaroRootFunc β) ((1 - 3 * t) / (1 - t) ^ (β + 1)) t := by
    rw [Set.uIcc_of_le hr.1]
    exact fun t ht ↦ hasDerivAt_betaCesaroRootFunc hβ hβ1 (lt_of_le_of_lt ht.2 hr.2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    betaCesaroRootFunc_zero, sub_zero]

private lemma strictMonoOn_betaCesaroRootFunc_Icc {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1) :
    StrictMonoOn (betaCesaroRootFunc β) (Set.Icc (0 : ℝ) (1 / 3)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (1 / 3))
    (f' := fun t ↦ (1 - 3 * t) / (1 - t) ^ (β + 1)) ?_ ?_ ?_
  · intro t ht
    exact (hasDerivAt_betaCesaroRootFunc hβ hβ1
      (by linarith [ht.2])).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact (hasDerivAt_betaCesaroRootFunc hβ hβ1 (by linarith [ht.2])).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact div_pos (by linarith [ht.2]) (Real.rpow_pos_of_pos (by linarith [ht.2]) (β + 1))

private lemma strictAntiOn_betaCesaroRootFunc_Ico {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1) :
    StrictAntiOn (betaCesaroRootFunc β) (Set.Ico (1 / 3 : ℝ) 1) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico (1 / 3) 1)
    (f' := fun t ↦ (1 - 3 * t) / (1 - t) ^ (β + 1)) ?_ ?_ ?_
  · exact fun t ht ↦ (hasDerivAt_betaCesaroRootFunc hβ hβ1 ht.2).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ico] at ht
    exact (hasDerivAt_betaCesaroRootFunc hβ hβ1 ht.2).hasDerivWithinAt
  · intro t ht
    rw [interior_Ico] at ht
    exact div_neg_of_neg_of_pos (by linarith [ht.1])
      (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) (β + 1))

/-- For every $\beta > 0$ with $\beta \ne 1$, there exists a unique $r \in (0, 1)$ satisfying
$\frac{3(1 - (1 - r)^{1 - \beta})}{1 - \beta} - \frac{2((1 - r)^{-\beta} - 1)}{\beta} = 0$. -/
theorem existsUnique_betaCesaroBohrRadius {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ betaCesaroRootFunc β r = 0 := by
  have hpos_le_third : ∀ r ∈ Set.Ioc (0 : ℝ) (1 / 3), 0 < betaCesaroRootFunc β r := fun r hr ↦ by
    rw [← betaCesaroRootFunc_zero β]
    exact strictMonoOn_betaCesaroRootFunc_Icc hβ hβ1 ⟨le_rfl, by norm_num⟩ ⟨hr.1.le, hr.2⟩ hr.1
  have hpos_third : 0 < betaCesaroRootFunc β (1 / 3) :=
    hpos_le_third (1 / 3) ⟨by norm_num, le_rfl⟩
  have hsub : Filter.Tendsto (fun r : ℝ ↦ 1 - r) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    simpa using (continuous_sub_left (1 : ℝ)).continuousWithinAt.tendsto_nhdsWithin
      (s := Set.Iio 1) (t := Set.Ioi 0) (x := 1) fun r hr ↦ sub_pos.2 hr
  have htop : Filter.Tendsto (fun r : ℝ ↦ (1 - r) ^ (-β)) (nhdsWithin 1 (Set.Iio 1))
      Filter.atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 hβ)).comp hsub
  let M : ℝ := (1 / 3 : ℝ) ^ (-β) + β * (|betaCesaroRootFunc β (2 / 3)| + 1)
  obtain ⟨r₀, hr₀_gt, hr₀_mem⟩ := ((htop.eventually_gt_atTop M).and
    (Ioo_mem_nhdsLT (by norm_num : (2 / 3 : ℝ) < 1))).exists
  have h23_le : (2 / 3 : ℝ) ≤ r₀ := hr₀_mem.1.le
  have hcont_f : ContinuousOn (fun t : ℝ ↦ (1 - 3 * t) / (1 - t) ^ (β + 1)) (Set.Icc 0 r₀) := by
    refine (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div
      ((continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
        Or.inl (sub_pos.mpr (lt_of_le_of_lt ht.2 hr₀_mem.2)).ne')
      fun t ht ↦ (Real.rpow_pos_of_pos (sub_pos.mpr (lt_of_le_of_lt ht.2 hr₀_mem.2)) (β + 1)).ne'
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ (1 - 3 * t) / (1 - t) ^ (β + 1))
      MeasureTheory.volume (2 / 3) r₀ :=
    (hcont_f.mono (Set.Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc h23_le
  have hint_split : betaCesaroRootFunc β r₀ =
      betaCesaroRootFunc β (2 / 3) +
        ∫ t in (2 / 3 : ℝ)..r₀, (1 - 3 * t) / (1 - t) ^ (β + 1) := by
    rw [betaCesaroRootFunc_eq_integral hβ hβ1 ⟨by linarith [hr₀_mem.1], hr₀_mem.2⟩,
      betaCesaroRootFunc_eq_integral hβ hβ1 ⟨by norm_num, by norm_num⟩]
    have hi1 := (hcont_f.mono (Set.Icc_subset_Icc_right h23_le)).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) (by norm_num)
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have htail_int : ∫ t in (2 / 3 : ℝ)..r₀, (1 - 3 * t) / (1 - t) ^ (β + 1) ≤
      ((1 / 3 : ℝ) ^ (-β) - (1 - r₀) ^ (-β)) / β := by
    have hcont_g : ContinuousOn (fun t : ℝ ↦ -(1 / (1 - t) ^ (β + 1))) (Set.Icc (2 / 3) r₀) :=
      ContinuousOn.neg (continuousOn_const.div
        ((continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
          Or.inl (sub_pos.mpr (lt_of_le_of_lt ht.2 hr₀_mem.2)).ne')
        fun t ht ↦ (Real.rpow_pos_of_pos (sub_pos.mpr (lt_of_le_of_lt ht.2 hr₀_mem.2)) (β + 1)).ne')
    have hle_int : ∫ t in (2 / 3 : ℝ)..r₀, (1 - 3 * t) / (1 - t) ^ (β + 1) ≤
        ∫ t in (2 / 3 : ℝ)..r₀, -(1 / (1 - t) ^ (β + 1)) := by
      refine intervalIntegral.integral_mono_on h23_le hi2
        (hcont_g.intervalIntegrable_of_Icc h23_le) fun t ht ↦ ?_
      rw [neg_div']
      exact div_le_div_of_nonneg_right (by linarith [ht.1])
        (Real.rpow_pos_of_pos (sub_pos.mpr (lt_of_le_of_lt ht.2 hr₀_mem.2)) (β + 1)).le
    have hftc : ∫ t in (2 / 3 : ℝ)..r₀, -(1 / (1 - t) ^ (β + 1)) =
        ((1 / 3 : ℝ) ^ (-β) - (1 - r₀) ^ (-β)) / β := by
      have hderiv_g : ∀ t ∈ Set.uIcc (2 / 3) r₀,
          HasDerivAt (fun x : ℝ ↦ -(((1 - x) ^ (-β) - 1) / β)) (-(1 / (1 - t) ^ (β + 1))) t := by
        rw [Set.uIcc_of_le h23_le]
        exact fun t ht ↦ (hasDerivAt_rpow_neg_sub_one_div hβ (lt_of_le_of_lt ht.2 hr₀_mem.2)).neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_g
        (hcont_g.mono (by rw [Set.uIcc_of_le h23_le])).intervalIntegrable,
        show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num]
      ring
    exact hle_int.trans_eq hftc
  have hneg_r₀ : betaCesaroRootFunc β r₀ < 0 := by
    have hdiv_lt : ((1 / 3 : ℝ) ^ (-β) - (1 - r₀) ^ (-β)) / β <
        -(|betaCesaroRootFunc β (2 / 3)| + 1) := by
      rw [div_lt_iff₀ hβ]; dsimp only [M] at hr₀_gt; linarith
    linarith [hint_split, htail_int, le_abs_self (betaCesaroRootFunc β (2 / 3))]
  have hcont_root : ContinuousOn (betaCesaroRootFunc β) (Set.Icc (1 / 3) r₀) := fun t ht ↦
    (hasDerivAt_betaCesaroRootFunc hβ hβ1
      (lt_of_le_of_lt ht.2 hr₀_mem.2)).continuousAt.continuousWithinAt
  obtain ⟨R, hR_Icc, hR_zero⟩ := intermediate_value_Icc' (by linarith [h23_le]) hcont_root
    ⟨hneg_r₀.le, hpos_third.le⟩
  have hR_gt_third : 1 / 3 < R := lt_of_le_of_ne hR_Icc.1 fun h ↦ hpos_third.ne' (h ▸ hR_zero)
  have hR_lt_r₀ : R < r₀ := lt_of_le_of_ne hR_Icc.2 fun h ↦ hneg_r₀.ne (h ▸ hR_zero)
  have hR_Ioo : R ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, lt_trans hR_lt_r₀ hr₀_mem.2⟩
  refine ⟨R, ⟨hR_Ioo, hR_zero⟩, fun r ⟨hr_Ioo, hr_root⟩ ↦ ?_⟩
  have hr_gt_third : 1 / 3 < r := by
    by_contra! hle; exact (hpos_le_third r ⟨hr_Ioo.1, hle⟩).ne' hr_root
  exact (strictAntiOn_betaCesaroRootFunc_Ico hβ hβ1).injOn
    ⟨hr_gt_third.le, hr_Ioo.2⟩ ⟨hR_gt_third.le, hR_Ioo.2⟩ (hr_root.trans hR_zero.symm)

/-- The $\beta$-Cesàro Bohr radius $R_\beta \in (0, 1)$ for $\beta > 0$, $\beta \ne 1$ (and $0$
outside that parameter domain). -/
noncomputable def betaCesaroBohrRadius (β : ℝ) : ℝ :=
  if h : 0 < β ∧ β ≠ 1 then (existsUnique_betaCesaroBohrRadius h.1 h.2).choose else 0

/-- Definitional equality for `betaCesaroBohrRadius`. -/
theorem betaCesaroBohrRadius_def (β : ℝ) :
    betaCesaroBohrRadius β =
      if h : 0 < β ∧ β ≠ 1 then (existsUnique_betaCesaroBohrRadius h.1 h.2).choose else 0 :=
  by rfl

/-- For $\beta > 0$ with $\beta \ne 1$, the $\beta$-Cesàro Bohr radius lies in $(0, 1)$. -/
theorem betaCesaroBohrRadius_mem_Ioo {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1) :
    betaCesaroBohrRadius β ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [betaCesaroBohrRadius_def, dite_eq_left_of_eq_true (eq_true ⟨hβ, hβ1⟩)]
  exact (existsUnique_betaCesaroBohrRadius hβ hβ1).choose_spec.1.1

/-- For $\beta > 0$ with $\beta \ne 1$, `betaCesaroBohrRadius β` is a root of
`betaCesaroRootFunc β`. -/
theorem betaCesaroBohrRadius_spec {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1) :
    betaCesaroRootFunc β (betaCesaroBohrRadius β) = 0 := by
  rw [betaCesaroBohrRadius_def, dite_eq_left_of_eq_true (eq_true ⟨hβ, hβ1⟩)]
  exact (existsUnique_betaCesaroBohrRadius hβ hβ1).choose_spec.1.2

/-- For $\beta > 0$ with $\beta \ne 1$, the $\beta$-Cesàro Bohr radius strictly exceeds $1/3$. -/
theorem one_third_lt_betaCesaroBohrRadius {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1) :
    1 / 3 < betaCesaroBohrRadius β := by
  by_contra! hle
  have hR := betaCesaroBohrRadius_mem_Ioo hβ hβ1
  have hpos : 0 < betaCesaroRootFunc β (betaCesaroBohrRadius β) := by
    rw [← betaCesaroRootFunc_zero β]
    exact strictMonoOn_betaCesaroRootFunc_Icc hβ hβ1 ⟨le_rfl, by norm_num⟩ ⟨hR.1.le, hle⟩ hR.1
  exact hpos.ne' (betaCesaroBohrRadius_spec hβ hβ1)

/-- Uniqueness of the $\beta$-Cesàro Bohr radius in $(0, 1)$ for $\beta > 0$, $\beta \ne 1$. -/
theorem betaCesaroBohrRadius_unique {β r : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hroot : betaCesaroRootFunc β r = 0) :
    r = betaCesaroBohrRadius β := by
  rw [betaCesaroBohrRadius_def, dite_eq_left_of_eq_true (eq_true ⟨hβ, hβ1⟩)]
  exact (existsUnique_betaCesaroBohrRadius hβ hβ1).choose_spec.2 r ⟨hr, hroot⟩

/-- On $(0, R_\beta]$, the $\beta$-Cesàro root function is nonnegative for $\beta > 0$,
$\beta \ne 1$. -/
theorem betaCesaroRootFunc_nonneg_of_mem_Ioc {β r : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1)
    (hr : r ∈ Set.Ioc 0 (betaCesaroBohrRadius β)) :
    0 ≤ betaCesaroRootFunc β r := by
  rcases le_or_gt r (1 / 3) with hle | hgt
  · rw [← betaCesaroRootFunc_zero β]
    exact (strictMonoOn_betaCesaroRootFunc_Icc hβ hβ1 ⟨le_rfl, by norm_num⟩ ⟨hr.1.le, hle⟩ hr.1).le
  · have hR := betaCesaroBohrRadius_mem_Ioo hβ hβ1
    have hR3 := one_third_lt_betaCesaroBohrRadius hβ hβ1
    rw [← betaCesaroBohrRadius_spec hβ hβ1]
    exact (strictAntiOn_betaCesaroRootFunc_Ico hβ hβ1).antitoneOn
      ⟨hgt.le, lt_of_le_of_lt hr.2 hR.2⟩ ⟨hR3.le, hR.2⟩ hr.2

/-- On $(R_\beta, 1)$, the $\beta$-Cesàro root function is strictly negative for $\beta > 0$,
$\beta \ne 1$. -/
theorem betaCesaroRootFunc_neg_of_mem_Ioo {β r : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1)
    (hr : r ∈ Set.Ioo (betaCesaroBohrRadius β) 1) :
    betaCesaroRootFunc β r < 0 := by
  have hR := betaCesaroBohrRadius_mem_Ioo hβ hβ1
  have hR3 := one_third_lt_betaCesaroBohrRadius hβ hβ1
  rw [← betaCesaroBohrRadius_spec hβ hβ1]
  exact strictAntiOn_betaCesaroRootFunc_Ico hβ hβ1
    ⟨hR3.le, hR.2⟩ ⟨(lt_trans hR3 hr.1).le, hr.2⟩ hr.1

private lemma betaCesaro_sub_nonneg {β r : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    0 ≤ ((1 - r) ^ (-β) - 1) / β - (1 - (1 - r) ^ (1 - β)) / (1 - β) := by
  let D : ℝ → ℝ := fun x ↦ ((1 - x) ^ (-β) - 1) / β - (1 - (1 - x) ^ (1 - β)) / (1 - β)
  have hD_deriv : ∀ t ∈ Set.Icc (0 : ℝ) r, HasDerivAt D (t / (1 - t) ^ (β + 1)) t := fun t ht ↦ by
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hr.2
    have hsub1 : 0 < 1 - t := sub_pos.mpr ht1
    refine ((hasDerivAt_rpow_neg_sub_one_div hβ ht1).sub
      (hasDerivAt_one_sub_rpow_div_one_sub hβ1 ht1)).congr_deriv ?_
    have hpow : (1 - t) ^ (β + 1) = (1 - t) ^ β * (1 - t) := by
      rw [Real.rpow_add hsub1, Real.rpow_one]
    have hp1 : (1 - t) ^ β ≠ 0 := (Real.rpow_pos_of_pos hsub1 β).ne'
    rw [hpow]; field_simp [hp1, hsub1.ne']; ring
  have hmono : MonotoneOn D (Set.Icc (0 : ℝ) r) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 r)
      (fun t ht ↦ (hD_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hD_deriv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    exact div_nonneg ht.1.le
      (Real.rpow_pos_of_pos (sub_pos.mpr (lt_of_lt_of_le ht.2 hr.2.le)) (β + 1)).le
  simpa [D] using hmono ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩ hr.1

/-- Quadratic majorant inequality for the $\beta$-Cesàro operator: for $\beta > 0$, $\beta \ne 1$,
$x \in [0, 1]$, and $r \in (0, R_\beta]$, the concave quadratic $G_6(x, r)$ does not exceed
$\frac{1}{r}\frac{1 - (1 - r)^{1 - \beta}}{1 - \beta}$. -/
theorem betaCesaroQuadMajorant_le {β x r : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Ioc 0 (betaCesaroBohrRadius β)) :
    (1 / r) * ((x ^ 2 + x - 1) * (1 - (1 - r) ^ (1 - β)) / (1 - β) +
        (1 - x ^ 2) * ((1 - r) ^ (-β) - 1) / β) ≤
      (1 / r) * ((1 - (1 - r) ^ (1 - β)) / (1 - β)) := by
  have hr0 : 0 < r := hr.1
  have hr_Ico : r ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨hr.1.le, lt_of_le_of_lt hr.2 (betaCesaroBohrRadius_mem_Ioo hβ hβ1).2⟩
  let A : ℝ := (1 - (1 - r) ^ (1 - β)) / (1 - β)
  let B : ℝ := ((1 - r) ^ (-β) - 1) / β
  have hBA : 0 ≤ B - A := betaCesaro_sub_nonneg hβ hβ1 hr_Ico
  have hroot : 0 ≤ 3 * A - 2 * B := by
    have h := betaCesaroRootFunc_nonneg_of_mem_Ioc hβ hβ1 hr
    have heq : 3 * A - 2 * B = betaCesaroRootFunc β r := by
      dsimp only [A, B]; rw [betaCesaroRootFunc_apply]; ring
    linarith
  have hprod : 0 ≤ ((1 - x) / r) * ((3 * A - 2 * B) + (1 - x) * (B - A)) :=
    mul_nonneg (div_nonneg (by linarith [hx.2]) hr0.le)
      (add_nonneg hroot (mul_nonneg (by linarith [hx.2]) hBA))
  have hid : (1 / r) * A -
      (1 / r) * ((x ^ 2 + x - 1) * (1 - (1 - r) ^ (1 - β)) / (1 - β) +
        (1 - x ^ 2) * ((1 - r) ^ (-β) - 1) / β) =
      ((1 - x) / r) * ((3 * A - 2 * B) + (1 - x) * (B - A)) := by
    dsimp [A, B]; field_simp [hr0.ne']; ring
  dsimp [A] at hid; linarith

private lemma sum_range_multichoose_real (β : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), Ring.multichoose β j) = Ring.multichoose (β + 1) n := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, add_comm, ← Ring.multichoose_succ_succ]

private lemma succ_mul_multichoose_eq (x : ℝ) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * Ring.multichoose x (m + 1) = x * Ring.multichoose (x + 1) m := by
  have hfac : ((m.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  refine mul_left_cancel₀ hfac ?_
  have h1 : (((m + 1).factorial : ℕ) : ℝ) * Ring.multichoose x (m + 1) =
      (ascPochhammer ℝ (m + 1)).eval x := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer x (m + 1)
    rwa [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  have h2 : ((m.factorial : ℕ) : ℝ) * Ring.multichoose (x + 1) m =
      (ascPochhammer ℝ m).eval (x + 1) := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (x + 1) m
    rwa [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  calc ((m.factorial : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * Ring.multichoose x (m + 1))
      = (((m + 1).factorial : ℕ) : ℝ) * Ring.multichoose x (m + 1) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; ring
    _ = (ascPochhammer ℝ (m + 1)).eval x := h1
    _ = x * (ascPochhammer ℝ m).eval (x + 1) := by simp [ascPochhammer_succ_left]
    _ = ((m.factorial : ℕ) : ℝ) * (x * Ring.multichoose (x + 1) m) := by rw [← h2]; ring

private lemma multichoose_pos_of_pos {β : ℝ} (hβ : 0 < β) (j : ℕ) :
    0 < Ring.multichoose β j := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer β j
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  have hpos : 0 < ((j.factorial : ℕ) : ℝ) * Ring.multichoose β j := by
    rw [h]; exact ascPochhammer_pos j β hβ
  exact pos_of_mul_pos_right hpos (by positivity)

private lemma hasSum_multichoose_div_succ_lead {β r : ℝ} (hβ1 : β ≠ 1)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun m : ℕ ↦ Ring.multichoose β m / (m + 1 : ℝ) * r ^ (m + 1))
      ((1 - (1 - r) ^ (1 - β)) / (1 - β)) := by
  have habs : |r| < 1 := by rw [abs_of_pos hr.1]; exact hr.2
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  have h0 := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := β - 1) habs
  have hshift : HasSum (fun m : ℕ ↦ Ring.multichoose (β - 1) (m + 1) * r ^ (m + 1))
      (1 / (1 - r) ^ (β - 1) - 1) := by
    have hs := (hasSum_nat_add_iff' 1
      (f := fun m : ℕ ↦ Ring.multichoose (β - 1) m * r ^ m)).mpr h0
    simpa [Finset.sum_range_one, one_div] using hs
  have hval : (-1 / (1 - β)) * (1 / (1 - r) ^ (β - 1) - 1) =
      (1 - (1 - r) ^ (1 - β)) / (1 - β) := by
    have hrpow : 1 / (1 - r) ^ (β - 1) = (1 - r) ^ (1 - β) := by
      rw [one_div, ← Real.rpow_neg (sub_pos.mpr hr.2).le, show -(β - 1) = 1 - β by ring]
    rw [hrpow]; field_simp [h1β]; ring
  rw [← hval]
  refine (hshift.mul_left (-1 / (1 - β))).congr_fun fun m ↦ ?_
  have habs_id := succ_mul_multichoose_eq (β - 1) m
  rw [sub_add_cancel] at habs_id
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hmc : Ring.multichoose β m / ((m : ℝ) + 1) =
      (-1 / (1 - β)) * Ring.multichoose (β - 1) (m + 1) := by
    push_cast at habs_id; field_simp [h1β, hm1]; linarith
  rw [hmc]; ring

private lemma hasSum_multichoose_div_succ_tail {β r : ℝ} (hβ : 0 < β)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun m : ℕ ↦ Ring.multichoose (β + 1) m / (m + 1 : ℝ) * r ^ (m + 1))
      (((1 - r) ^ (-β) - 1) / β) := by
  have habs : |r| < 1 := by rw [abs_of_pos hr.1]; exact hr.2
  have h0 := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := β) habs
  have hshift : HasSum (fun m : ℕ ↦ Ring.multichoose β (m + 1) * r ^ (m + 1))
      (1 / (1 - r) ^ β - 1) := by
    have hs := (hasSum_nat_add_iff' 1 (f := fun m : ℕ ↦ Ring.multichoose β m * r ^ m)).mpr h0
    simpa [Finset.sum_range_one, one_div] using hs
  have hval : (1 / β) * (1 / (1 - r) ^ β - 1) = ((1 - r) ^ (-β) - 1) / β := by
    rw [one_div ((1 - r) ^ β), ← Real.rpow_neg (sub_pos.mpr hr.2).le]
    field_simp [hβ.ne']
  rw [← hval]
  refine (hshift.mul_left (1 / β)).congr_fun fun m ↦ ?_
  have habs_id := succ_mul_multichoose_eq β m
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hmc : Ring.multichoose (β + 1) m / ((m : ℝ) + 1) =
      (1 / β) * Ring.multichoose β (m + 1) := by
    push_cast at habs_id; field_simp [hβ.ne', hm1]; linarith
  rw [hmc]; ring

/-- Sharpness of the $\beta$-Cesàro Bohr radius: for $\beta > 0$, $\beta \ne 1$, and every
$r \in (R_\beta, 1)$, there exists $\lambda \in (0, 1)$ for which the Möbius extremal series
strictly exceeds $\frac{1}{r}\frac{1 - (1 - r)^{1 - \beta}}{1 - \beta}$. -/
theorem exists_betaCesaroMoebius_gt {β r : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1)
    (hr : r ∈ Set.Ioo (betaCesaroBohrRadius β) 1) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      (1 / r) * ((1 - (1 - r) ^ (1 - β)) / (1 - β)) <
        (lam / r) * ((1 - (1 - r) ^ (1 - β)) / (1 - β)) +
          (1 - lam ^ 2) * ∑' n : ℕ, r ^ (n + 1) / (n + 2 : ℝ) *
            ∑ k ∈ Finset.Icc 1 (n + 1), Ring.multichoose β (n + 1 - k) * lam ^ (k - 1) := by
  have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_trans (betaCesaroBohrRadius_mem_Ioo hβ hβ1).1 hr.1, hr.2⟩
  have hr0 : 0 < r := hr_Ioo.1
  have habs_r : |r| < 1 := by rw [abs_of_pos hr0]; exact hr.2
  let g : ℝ → ℝ := fun lam ↦
    ∑' n : ℕ, r ^ (n + 1) / (n + 2 : ℝ) *
      ∑ k ∈ Finset.Icc 1 (n + 1), Ring.multichoose β (n + 1 - k) * lam ^ (k - 1)
  have hdom : Summable (fun n : ℕ ↦ r * (Ring.multichoose (β + 1) n * r ^ n)) :=
    (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := β + 1) habs_r).summable.mul_left r
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_tsum (fun n ↦ by fun_prop) hdom fun n lam hlam ↦ ?_
    have hinner_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 (n + 1),
        Ring.multichoose β (n + 1 - k) * lam ^ (k - 1) :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (multichoose_pos_of_pos hβ _).le (pow_nonneg hlam.1 _)
    have hinner_le : (∑ k ∈ Finset.Icc 1 (n + 1),
        Ring.multichoose β (n + 1 - k) * lam ^ (k - 1)) ≤ Ring.multichoose (β + 1) n := by
      calc (∑ k ∈ Finset.Icc 1 (n + 1), Ring.multichoose β (n + 1 - k) * lam ^ (k - 1))
          ≤ ∑ k ∈ Finset.Icc 1 (n + 1), Ring.multichoose β (n + 1 - k) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right
              (multichoose_pos_of_pos hβ _).le (pow_le_one₀ hlam.1 hlam.2)
        _ = Ring.multichoose (β + 1) n := by
            rw [sum_Icc_one_sub (Ring.multichoose β) (n + 1), sum_range_multichoose_real]
    have hterm_nonneg : 0 ≤ r ^ (n + 1) / (n + 2 : ℝ) *
        ∑ k ∈ Finset.Icc 1 (n + 1), Ring.multichoose β (n + 1 - k) * lam ^ (k - 1) :=
      mul_nonneg (div_nonneg (pow_nonneg hr0.le _) (by positivity)) hinner_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg]
    calc r ^ (n + 1) / (n + 2 : ℝ) *
          ∑ k ∈ Finset.Icc 1 (n + 1), Ring.multichoose β (n + 1 - k) * lam ^ (k - 1)
        ≤ r ^ (n + 1) * Ring.multichoose (β + 1) n :=
          mul_le_mul (div_le_self (pow_nonneg hr0.le _) (by linarith))
            hinner_le hinner_nonneg (pow_nonneg hr0.le _)
      _ = r * (Ring.multichoose (β + 1) n * r ^ n) := by rw [pow_succ']; ring
  let A : ℝ := (1 - (1 - r) ^ (1 - β)) / (1 - β)
  let B : ℝ := ((1 - r) ^ (-β) - 1) / β
  have hg1 : g 1 = (B - A) / r := by
    have hdiff := (hasSum_multichoose_div_succ_tail hβ hr_Ioo).sub
      (hasSum_multichoose_div_succ_lead hβ1 hr_Ioo)
    have hshift : HasSum
        (fun n : ℕ ↦ Ring.multichoose (β + 1) (n + 1) / ((n + 1 : ℕ) + 1 : ℝ) * r ^ (n + 1 + 1) -
          Ring.multichoose β (n + 1) / ((n + 1 : ℕ) + 1 : ℝ) * r ^ (n + 1 + 1))
        (B - A) := by
      have hs := (hasSum_nat_add_iff' 1 (f := fun m : ℕ ↦
        Ring.multichoose (β + 1) m / (m + 1 : ℝ) * r ^ (m + 1) -
          Ring.multichoose β m / (m + 1 : ℝ) * r ^ (m + 1))).mpr hdiff
      simpa [Finset.sum_range_one, A, B] using hs
    have hg1_sum : HasSum
        (fun n : ℕ ↦ r ^ (n + 1) / (n + 2 : ℝ) *
          ∑ k ∈ Finset.Icc 1 (n + 1), Ring.multichoose β (n + 1 - k) * (1 : ℝ) ^ (k - 1))
        ((1 / r) * (B - A)) := by
      refine (hshift.mul_left (1 / r)).congr_fun fun n ↦ ?_
      have hreidx : (∑ k ∈ Finset.Icc 1 (n + 1),
          Ring.multichoose β (n + 1 - k) * (1 : ℝ) ^ (k - 1)) =
          Ring.multichoose (β + 1) n := by
        simp only [one_pow, mul_one]
        rw [sum_Icc_one_sub (Ring.multichoose β) (n + 1), sum_range_multichoose_real]
      have hrec : Ring.multichoose (β + 1) (n + 1) - Ring.multichoose β (n + 1) =
          Ring.multichoose (β + 1) n := by linarith [Ring.multichoose_succ_succ β n]
      have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
      have hn11 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
      rw [hreidx, ← hrec, pow_succ r (n + 1)]
      push_cast; field_simp [hr0.ne']; ring
    dsimp [g]; rw [hg1_sum.tsum_eq]; ring
  have hpos1 : 0 < -(1 / r) * A + 2 * g 1 := by
    rw [hg1]
    have hid : -(1 / r) * A + 2 * ((B - A) / r) = -betaCesaroRootFunc β r / r := by
      rw [betaCesaroRootFunc_apply]; dsimp [A, B]; field_simp [hr0.ne']; ring
    rw [hid]; exact div_pos (neg_pos.mpr (betaCesaroRootFunc_neg_of_mem_Ioo hβ hβ1 hr)) hr0
  obtain ⟨lam, hlam, hlam_pos⟩ := exists_mem_Ioo_add_one_add_mul_pos hg_cont hpos1
  refine ⟨lam, hlam, ?_⟩
  have hprod : 0 < (1 - lam) * (-(1 / r) * A + (1 + lam) * g lam) :=
    mul_pos (sub_pos.mpr hlam.2) hlam_pos
  have hid : (lam / r) * A + (1 - lam ^ 2) * g lam - (1 / r) * A =
      (1 - lam) * (-(1 / r) * A + (1 + lam) * g lam) := by ring
  dsimp [A, g] at hid hprod; linarith

end Papers.arxiv_2603_16369
