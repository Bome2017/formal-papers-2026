module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Engelund Mathiasen, Jian Qian,
   Nikita Zhivotovskiy, "An Optimal Agnostic PAC Algorithm", arXiv:2608.06363 (v1),
   https://arxiv.org/abs/2608.06363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06363.ThresholdERM

import PaperLib.Probability.EmpiricalProcess.Bousquet
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Threshold Class Validation via Local Rademacher Complexity

Formalization of the agnostic excess-risk validation bound for threshold classifiers from
Section 3.3 of *An Optimal Agnostic PAC Algorithm*
(`arXiv:2608.06363v1`), via variance-shell peeling, localized Rademacher complexity bounds
from `Papers.arxiv_2608_06363.ThresholdERM`, and Bousquet's empirical concentration inequality.

## Main declarations

- `Papers.arxiv_2608_06363.measureReal_binaryRisk_thresholdValidation_le`: high-probability
  agnostic excess-risk validation bound for any measurable
  empirical risk minimizer over `thresholdClass p`.
- `Papers.arxiv_2608_06363.measureReal_binaryRisk_valThresholdERM_le`: instantiation of
  `measureReal_binaryRisk_thresholdValidation_le` on the deterministic finite-candidate
  validation ERM `Papers.arxiv_2608_06363.valThresholdERM`.

## Source correspondence

Corresponds to Section 3.3 (, lines 1138–1241) of
`main.tex` (`arXiv:2608.06363v1`).

## Formalization Notes

None.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2608_06363

public section

/-! ### Shell Peeling, Bousquet Concentration, and Validation Bounds -/

section ShellPeelingAndMain

private lemma abs_mul_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : |b| ≤ 1) :
    |a * b| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg ha0]; exact (mul_le_of_le_one_left (abs_nonneg b) ha1).trans hb

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  refine Real.sqrt_le_sqrt ?_; rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private def optRatToWithTop : Option ℚ → WithTop ℝ
  | none => ⊤
  | some q => (q : ℝ)

private lemma topThreshRule_optRatToWithTop {𝒳 : Type*} (p : 𝒳 → ℝ) (a : Option ℚ) :
    topThreshRule p (optRatToWithTop a) = ratThresholdRule p a := by
  cases a with
  | none => rw [optRatToWithTop, topThreshRule_def, ratThresholdRule_none]
  | some q => rw [optRatToWithTop, topThreshRule_def, ratThresholdRule_some]

private def peeledPhi {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ))
    (p : 𝒳 → ℝ) (hStar : 𝒳 → ℤˣ) (r₀ : ℝ) (a : Option ℚ) (z : 𝒳 × ℤˣ) : ℝ :=
  let α := r₀ / max (P.real {z : 𝒳 × ℤˣ | ratThresholdRule p a z.1 ≠ hStar z.1}) r₀
  α * excessDiff hStar (ratThresholdRule p a) z -
    ∫ z', α * excessDiff hStar (ratThresholdRule p a) z' ∂P

private lemma peeledPhi_meas {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ))
    {p : 𝒳 → ℝ} (hp : Measurable p) {hStar : 𝒳 → ℤˣ} (hhStar : Measurable hStar)
    (r₀ : ℝ) (a : Option ℚ) : Measurable (peeledPhi P p hStar r₀ a) :=
  (measurable_const.mul (measurable_excessDiff hhStar (measurable_ratThresholdRule hp a))).sub
    measurable_const

private lemma peeledPhi_abs_le_two {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ))
    [IsProbabilityMeasure P] (p : 𝒳 → ℝ) (hp : Measurable p)
    {hStar : 𝒳 → ℤˣ} (hhStar : Measurable hStar) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (a : Option ℚ) (z : 𝒳 × ℤˣ) : |peeledPhi P p hStar r₀ a z| ≤ 2 := by
  dsimp only [peeledPhi]
  set α := r₀ / max (P.real {z : 𝒳 × ℤˣ | ratThresholdRule p a z.1 ≠ hStar z.1}) r₀
  have hα0 : 0 ≤ α := (div_pos hr₀ (lt_of_lt_of_le hr₀ (le_max_right _ _))).le
  have hα1 : α ≤ 1 := (div_le_one (lt_of_lt_of_le hr₀ (le_max_right _ _))).mpr (le_max_right _ _)
  have h1 : |α * excessDiff hStar (ratThresholdRule p a) z| ≤ 1 :=
    abs_mul_le_one hα0 hα1 (abs_excessDiff_le_one hStar _ z)
  have hint_abs : Integrable (fun z' ↦ |α * excessDiff hStar (ratThresholdRule p a) z'|) P :=
    Integrable.of_bound (continuous_abs.measurable.comp (measurable_const.mul
      (measurable_excessDiff hhStar (measurable_ratThresholdRule hp a)))).aestronglyMeasurable
      1 (ae_of_all P fun z' ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact abs_mul_le_one hα0 hα1 (abs_excessDiff_le_one hStar _ z'))
  have h2 : |∫ z', α * excessDiff hStar (ratThresholdRule p a) z' ∂P| ≤ 1 :=
    abs_integral_le_integral_abs.trans ((integral_mono hint_abs (integrable_const 1) fun z' ↦
      abs_mul_le_one hα0 hα1 (abs_excessDiff_le_one hStar _ z')).trans_eq (by simp))
  exact (abs_sub _ _).trans (by linarith)

private lemma exists_shell_of_gt_of_le_pow {r₀ v : ℝ} (hlt : r₀ < v)
    {M : ℕ} (hle : v ≤ r₀ * (2 : ℝ) ^ M) :
    ∃ j ∈ Finset.Icc 1 M, r₀ * (2 : ℝ) ^ (j - 1) < v ∧ v ≤ r₀ * (2 : ℝ) ^ j := by
  induction M with
  | zero => rw [pow_zero, mul_one] at hle; linarith
  | @succ m ih =>
    rcases le_or_gt v (r₀ * (2 : ℝ) ^ m) with hle_m | hgt_m
    · obtain ⟨j, hj, h1, h2⟩ := ih hle_m
      exact ⟨j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans
        (Nat.le_succ m)⟩, h1, h2⟩
    · exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simpa using hgt_m, hle⟩

private lemma sqrt_two_pow_eq (j : ℕ) : √((2 : ℝ) ^ j) = (√2) ^ j := by
  induction j with
  | zero => simp
  | @succ n ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private lemma sum_shell_geom_le (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ (j - 1) * (√2) ^ j ≤ 2 + 2 * √2 := by
  let u : ℕ → ℝ := fun j ↦ (2 + 2 * √2) * (√2 / 2) ^ j
  have htel : ∀ j : ℕ, 1 ≤ j →
      (1 / 2 : ℝ) ^ (j - 1) * (√2) ^ j = u (j - 1) - u j := fun j hj ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp only [Nat.succ_sub_one, u]
    have hcoef : (2 + 2 * √2) * (1 - √2 / 2) = √2 := by
      have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      linear_combination -hsq
    rw [one_div, inv_pow, pow_succ', div_pow, div_pow]
    calc (2 ^ m)⁻¹ * (√2 * √2 ^ m) = √2 * (√2 ^ m / 2 ^ m) := by ring
      _ = ((2 + 2 * √2) * (1 - √2 / 2)) * (√2 ^ m / 2 ^ m) := by rw [hcoef]
      _ = (2 + 2 * √2) * (√2 ^ m / 2 ^ m) - (2 + 2 * √2) * (√2 ^ (m + 1) / 2 ^ (m + 1)) := by
          rw [pow_succ (√2) m, pow_succ (2 : ℝ) m]; ring
  have hind : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ (j - 1) * (√2) ^ j = u 0 - u n := by
    intro n; induction n with
    | zero => simp
    | @succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, htel (m + 1) (by omega)]
      simp only [Nat.add_sub_cancel]; ring
  rw [hind M]
  have hu0 : u 0 = 2 + 2 * √2 := by simp [u]
  have huM_nn : 0 ≤ u M := by dsimp [u]; positivity
  linarith

private lemma measurable_finset_sup' {Ω β : Type*} [MeasurableSpace Ω]
    (F : Finset β) (hF : F.Nonempty) (f : β → Ω → ℝ) (hf : ∀ b ∈ F, Measurable (f b)) :
    Measurable (fun ω ↦ F.sup' hF (fun b ↦ f b ω)) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact absurd hF Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · have heq : (fun ω ↦ (insert a s).sup' hF (fun b ↦ f b ω)) =
          fun ω ↦ max (f a ω) (s.sup' hs (fun b ↦ f b ω)) := by
        ext ω; exact Finset.sup'_insert hs _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hs fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma peeled_shell_rad_bound {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P] (p : 𝒳 → ℝ) (hp : Measurable p)
    {hStar : 𝒳 → ℤˣ} (hhStar_meas : Measurable hStar) (θStar : WithTop ℝ)
    (hθStar : topThreshRule p θStar = hStar) {k : ℕ} (hk : 1 ≤ k)
    (G : Finset (Option ℚ)) (ℱ : Finset ((𝒳 × ℤˣ) → ℝ))
    (hℱ_eq : (ℱ : Set ((𝒳 × ℤˣ) → ℝ)) =
      (fun θ ↦ excessDiff hStar (topThreshRule p θ)) ''
        ((insert θStar (G.image optRatToWithTop) : Finset (WithTop ℝ)) : Set (WithTop ℝ)))
    {s : ℝ} (hs : 0 ≤ s)
    (hG : ∀ a ∈ G, P.real {z : 𝒳 × ℤˣ | ratThresholdRule p a z.1 ≠ hStar z.1} ≤ s) :
    (∀ g ∈ ℱ, Measurable g) ∧ (∀ g ∈ ℱ, Integrable g P) ∧
      (∀ S : Fin k → 𝒳 × ℤˣ, 0 ≤ (k : ℝ) * empiricalSupExcess P (ℱ : Set ((𝒳 × ℤˣ) → ℝ)) S) ∧
      (∫ S : Fin k → 𝒳 × ℤˣ, (k : ℝ) * empiricalSupExcess P (ℱ : Set ((𝒳 × ℤˣ) → ℝ)) S
        ∂(Measure.pi fun _ : Fin k ↦ P) ≤ 56 * √((k : ℝ) * s)) := by
  classical
  have hkne : NeZero k := ⟨by omega⟩
  have h0_mem : (0 : (𝒳 × ℤˣ) → ℝ) ∈ ℱ := by
    rw [← Finset.mem_coe, hℱ_eq]
    exact ⟨θStar, Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
      by ext z; dsimp only; rw [hθStar, excessDiff_self]; rfl⟩
  have hℱ_ne : ℱ.Nonempty := ⟨0, h0_mem⟩
  have hmℱ : ∀ g ∈ ℱ, Measurable g := fun g hg ↦ by
    rw [← Finset.mem_coe, hℱ_eq] at hg; obtain ⟨θ, _, rfl⟩ := hg
    exact measurable_excessDiff hhStar_meas (measurable_topThreshRule hp θ)
  have hiℱ : ∀ g ∈ ℱ, Integrable g P := fun g hg ↦ by
    rw [← Finset.mem_coe, hℱ_eq] at hg; obtain ⟨θ, _, rfl⟩ := hg
    exact integrable_excessDiff P hhStar_meas (measurable_topThreshRule hp θ)
  have hSup_nn : ∀ S : Fin k → 𝒳 × ℤˣ,
      0 ≤ (k : ℝ) * empiricalSupExcess P (ℱ : Set ((𝒳 × ℤˣ) → ℝ)) S := fun S ↦
    mul_nonneg (Nat.cast_nonneg k) (by
      rw [empiricalSupExcess_coe_finset_eq_sup' P hℱ_ne]
      exact le_trans (by simp)
        (Finset.le_sup' (fun g ↦ empiricalExpectation S g - ∫ z, g z ∂P) h0_mem))
  refine ⟨hmℱ, hiℱ, hSup_nn, ?_⟩
  rw [integral_const_mul]
  have hsym := integral_empiricalSupExcess_finset_le (κ := Fin k) P hℱ_ne hmℱ hiℱ
  have hrad := populationRademacherComplexity_excessDiff_le P p hp hhStar_meas hk
    (insert θStar (G.image optRatToWithTop)) (Finset.insert_nonempty _ _) hs (fun θ hθ ↦ by
      rcases Finset.mem_insert.mp hθ with rfl | hmem
      · simp [hθStar, excessDiff_self, hs]
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hmem
        rw [topThreshRule_optRatToWithTop,
          integral_excessDiff_sq P hhStar_meas (measurable_ratThresholdRule hp a)]
        exact hG a ha)
  have hk_pos : (0 : ℝ) < k := by positivity
  have hsq : (k : ℝ) * √(s / k) = √((k : ℝ) * s) := by
    rw [← Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg (s / k))),
      mul_pow, Real.sq_sqrt (div_nonneg hs hk_pos.le),
      show (k : ℝ) ^ 2 * (s / k) = (k : ℝ) * s by field_simp]
  calc (k : ℝ) * ∫ S, empiricalSupExcess P (ℱ : Set ((𝒳 × ℤˣ) → ℝ)) S
        ∂(Measure.pi fun _ : Fin k ↦ P)
      ≤ (k : ℝ) * (2 * populationRademacherComplexity (Fin k) P
          (ℱ : Set ((𝒳 × ℤˣ) → ℝ))) := mul_le_mul_of_nonneg_left hsym (Nat.cast_nonneg k)
    _ ≤ (k : ℝ) * (2 * (28 * √(s / k))) := by
        rw [hℱ_eq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad zero_le_two)
          (Nat.cast_nonneg k)
    _ = 56 * ((k : ℝ) * √(s / k)) := by ring
    _ = 56 * √((k : ℝ) * s) := by rw [hsq]

private lemma peeled_shell_finset_bound {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P] (p : 𝒳 → ℝ) (hp : Measurable p)
    {hStar : 𝒳 → ℤˣ} (hhStar_meas : Measurable hStar) (θStar : WithTop ℝ)
    (hθStar : topThreshRule p θStar = hStar) {k : ℕ} (hk : 1 ≤ k)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (F : Finset (Option ℚ)) (hF : F.Nonempty) :
    ∫ S : Fin k → 𝒳 × ℤˣ, F.sup' hF (fun a ↦ ∑ i : Fin k, peeledPhi P p hStar r₀ a (S i))
      ∂(Measure.pi fun _ : Fin k ↦ P) ≤ 56 * (3 + 2 * √2) * √((k : ℝ) * r₀) := by
  classical
  have hkne : NeZero k := ⟨by omega⟩
  let v : Option ℚ → ℝ := fun a ↦ P.real {z : 𝒳 × ℤˣ | ratThresholdRule p a z.1 ≠ hStar z.1}
  let α : Option ℚ → ℝ := fun a ↦ r₀ / max (v a) r₀
  have hα_pos : ∀ a, 0 < α a := fun a ↦ div_pos hr₀ (lt_of_lt_of_le hr₀ (le_max_right _ _))
  have hα_le_one : ∀ a, α a ≤ 1 := fun a ↦
    (div_le_one (lt_of_lt_of_le hr₀ (le_max_right _ _))).mpr (le_max_right _ _)
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (1 / r₀) one_lt_two
  have hM_ge : 1 ≤ r₀ * (2 : ℝ) ^ M := ((div_lt_iff₀' hr₀).mp hM).le
  let F₀ : Finset (Option ℚ) := F.filter (fun a ↦ v a ≤ r₀)
  let Fj : ℕ → Finset (Option ℚ) := fun j ↦
    F.filter (fun a ↦ r₀ * (2 : ℝ) ^ (j - 1) < v a ∧ v a ≤ r₀ * (2 : ℝ) ^ j)
  let makeClass : Finset (Option ℚ) → Finset ((𝒳 × ℤˣ) → ℝ) := fun G ↦
    (insert θStar (G.image optRatToWithTop)).image
      (fun θ ↦ excessDiff hStar (topThreshRule p θ))
  have hmake_coe : ∀ G : Finset (Option ℚ), (makeClass G : Set ((𝒳 × ℤˣ) → ℝ)) =
      (fun θ ↦ excessDiff hStar (topThreshRule p θ)) ''
        ((insert θStar (G.image optRatToWithTop) : Finset (WithTop ℝ)) : Set (WithTop ℝ)) :=
    fun G ↦ by simp [makeClass]
  have h0_mem : ∀ G : Finset (Option ℚ), 0 ∈ makeClass G := fun G ↦ Finset.mem_image.mpr
    ⟨θStar, Finset.mem_insert_self _ _, by ext z; rw [hθStar, excessDiff_self]; rfl⟩
  have hSup_nn : ∀ G : Finset (Option ℚ), ∀ S : Fin k → 𝒳 × ℤˣ,
      0 ≤ (k : ℝ) * empiricalSupExcess P (makeClass G : Set ((𝒳 × ℤˣ) → ℝ)) S := fun G S ↦
    mul_nonneg (Nat.cast_nonneg k) (by
      rw [empiricalSupExcess_coe_finset_eq_sup' P ⟨0, h0_mem G⟩]
      exact le_trans (by simp)
        (Finset.le_sup' (fun g ↦ empiricalExpectation S g - ∫ z, g z ∂P) (h0_mem G)))
  have hrad0 := peeled_shell_rad_bound P p hp hhStar_meas θStar hθStar hk F₀ (makeClass F₀)
    (hmake_coe F₀) hr₀.le (fun a ha ↦ (Finset.mem_filter.mp ha).2)
  have hradj : ∀ j : ℕ, _ := fun j ↦
    peeled_shell_rad_bound P p hp hhStar_meas θStar hθStar hk
      (Fj j) (makeClass (Fj j)) (hmake_coe (Fj j)) (by positivity : 0 ≤ r₀ * (2 : ℝ) ^ j)
      (fun a ha ↦ (Finset.mem_filter.mp ha).2.2)
  have hpt_shell : ∀ (G : Finset (Option ℚ)) {c : ℝ}
      (hα_c : ∀ a ∈ G, α a ≤ c) (a : Option ℚ) (ha : a ∈ G) (S : Fin k → 𝒳 × ℤˣ),
      ∑ i : Fin k, peeledPhi P p hStar r₀ a (S i) ≤
        c * ((k : ℝ) * empiricalSupExcess P (makeClass G : Set ((𝒳 × ℤˣ) → ℝ)) S) := by
    intro G c hα_c a ha S
    let g : (𝒳 × ℤˣ) → ℝ := excessDiff hStar (ratThresholdRule p a)
    have hg_mem : g ∈ makeClass G := Finset.mem_image.mpr
      ⟨optRatToWithTop a, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha),
        by rw [topThreshRule_optRatToWithTop]⟩
    have hsum_eq : ∑ i : Fin k, peeledPhi P p hStar r₀ a (S i) =
        α a * ((k : ℝ) * (empiricalExpectation S g - ∫ z, g z ∂P)) := by
      simp_rw [show ∀ z, peeledPhi P p hStar r₀ a z = α a * g z - ∫ z', α a * g z' ∂P from
          fun _ ↦ rfl,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        integral_const_mul, ← Finset.mul_sum, empiricalExpectation_def, Fintype.card_fin]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hle_sup : (k : ℝ) * (empiricalExpectation S g - ∫ z, g z ∂P) ≤
        (k : ℝ) * empiricalSupExcess P (makeClass G : Set ((𝒳 × ℤˣ) → ℝ)) S := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
      rw [empiricalSupExcess_coe_finset_eq_sup' P ⟨0, h0_mem G⟩]
      exact Finset.le_sup' (fun f ↦ empiricalExpectation S f - ∫ z, f z ∂P) hg_mem
    rw [hsum_eq]
    exact (mul_le_mul_of_nonneg_left hle_sup (hα_pos a).le).trans
      (mul_le_mul_of_nonneg_right (hα_c a ha) (hSup_nn G S))
  have hpt_F : ∀ S : Fin k → 𝒳 × ℤˣ,
      F.sup' hF (fun a ↦ ∑ i : Fin k, peeledPhi P p hStar r₀ a (S i)) ≤
        (k : ℝ) * empiricalSupExcess P (makeClass F₀ : Set ((𝒳 × ℤˣ) → ℝ)) S +
        ∑ j ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ (j - 1) *
          ((k : ℝ) * empiricalSupExcess P (makeClass (Fj j) : Set ((𝒳 × ℤˣ) → ℝ)) S) := by
    intro S; refine Finset.sup'_le hF _ fun a ha ↦ ?_
    have hva_le : v a ≤ r₀ * (2 : ℝ) ^ M := (measureReal_le_one : v a ≤ 1).trans hM_ge
    rcases le_or_gt (v a) r₀ with hva0 | hva0
    · have h1 := hpt_shell F₀ (fun b _ ↦ hα_le_one b) a (Finset.mem_filter.mpr ⟨ha, hva0⟩) S
      rw [one_mul] at h1
      exact h1.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (by positivity) (hSup_nn (Fj j) S)))
    · obtain ⟨j, hj, hj_gt, hj_le⟩ := exists_shell_of_gt_of_le_pow hva0 hva_le
      have hα_shell : ∀ b ∈ Fj j, α b ≤ (1 / 2 : ℝ) ^ (j - 1) := fun b hb ↦ by
        have hb_gt : r₀ * (2 : ℝ) ^ (j - 1) < v b := (Finset.mem_filter.mp hb).2.1
        have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (j - 1) := one_le_pow₀ (by norm_num)
        have hrb : r₀ < v b := by nlinarith
        dsimp only [α]; rw [max_eq_left hrb.le, div_le_iff₀ (hr₀.trans hrb), one_div, inv_pow]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (j - 1) := by positivity
        calc r₀ = (r₀ * (2 : ℝ) ^ (j - 1)) * ((2 : ℝ) ^ (j - 1))⁻¹ :=
              (mul_inv_cancel_right₀ h2pos.ne' r₀).symm
          _ ≤ ((2 : ℝ) ^ (j - 1))⁻¹ * v b := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left hb_gt.le (inv_nonneg.mpr h2pos.le)
      exact (hpt_shell (Fj j) hα_shell a (Finset.mem_filter.mpr ⟨ha, hj_gt, hj_le⟩) S).trans
        (le_add_of_nonneg_of_le (hSup_nn F₀ S) (Finset.single_le_sum
          (f := fun m ↦ (1 / 2 : ℝ) ^ (m - 1) *
            ((k : ℝ) * empiricalSupExcess P (makeClass (Fj m) : Set ((𝒳 × ℤˣ) → ℝ)) S))
          (fun m _ ↦ mul_nonneg (by positivity) (hSup_nn (Fj m) S)) hj))
  have hint_F : Integrable
      (fun S : Fin k → 𝒳 × ℤˣ ↦ F.sup' hF (fun a ↦ ∑ i : Fin k, peeledPhi P p hStar r₀ a (S i)))
      (Measure.pi fun _ : Fin k ↦ P) := by
    refine Integrable.of_bound (measurable_finset_sup' F hF _ fun a _ ↦
      Finset.measurable_sum Finset.univ fun i _ ↦
        (peeledPhi_meas P hp hhStar_meas r₀ a).comp (measurable_pi_apply i)).aestronglyMeasurable
      ((k : ℝ) * 2) (ae_of_all _ fun S ↦ ?_)
    obtain ⟨a₀, _, heq⟩ := Finset.exists_mem_eq_sup' hF
      (fun a ↦ ∑ i : Fin k, peeledPhi P p hStar r₀ a (S i))
    rw [Real.norm_eq_abs, heq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
      peeledPhi_abs_le_two P p hp hhStar_meas hr₀ a₀ (S i)).trans (by simp))
  have hint0 :=
    (integrable_empiricalSupExcess_finset (κ := Fin k) P hrad0.1 hrad0.2.1).const_mul (k : ℝ)
  have hintj : ∀ j, Integrable (fun S : Fin k → 𝒳 × ℤˣ ↦ (1 / 2 : ℝ) ^ (j - 1) *
      ((k : ℝ) * empiricalSupExcess P (makeClass (Fj j) : Set ((𝒳 × ℤˣ) → ℝ)) S))
      (Measure.pi fun _ : Fin k ↦ P) := fun j ↦
    ((integrable_empiricalSupExcess_finset (κ := Fin k) P (hradj j).1 (hradj j).2.1).const_mul
      (k : ℝ)).const_mul _
  have hsum_int : Integrable (fun S : Fin k → 𝒳 × ℤˣ ↦
      ∑ j ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ (j - 1) *
        ((k : ℝ) * empiricalSupExcess P (makeClass (Fj j) : Set ((𝒳 × ℤˣ) → ℝ)) S))
      (Measure.pi fun _ : Fin k ↦ P) := integrable_finsetSum _ fun j _ ↦ hintj j
  have hmono := integral_mono hint_F (hint0.add hsum_int) hpt_F
  rw [Pi.add_def, integral_add hint0 hsum_int, integral_finsetSum _ fun j _ ↦ hintj j] at hmono
  have hj_le : ∀ j ∈ Finset.Icc 1 M,
      ∫ S, (1 / 2 : ℝ) ^ (j - 1) *
        ((k : ℝ) * empiricalSupExcess P (makeClass (Fj j) : Set ((𝒳 × ℤˣ) → ℝ)) S)
        ∂(Measure.pi fun _ : Fin k ↦ P) ≤
      56 * √((k : ℝ) * r₀) * ((1 / 2 : ℝ) ^ (j - 1) * (√2) ^ j) := fun j _ ↦ by
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hradj j).2.2.2 (by positivity)).trans_eq ?_
    rw [show (k : ℝ) * (r₀ * (2 : ℝ) ^ j) = ((k : ℝ) * r₀) * (2 : ℝ) ^ j by ring,
      Real.sqrt_mul (by positivity), sqrt_two_pow_eq]; ring
  have hsum_le : ∑ j ∈ Finset.Icc 1 M,
      ∫ S, (1 / 2 : ℝ) ^ (j - 1) *
        ((k : ℝ) * empiricalSupExcess P (makeClass (Fj j) : Set ((𝒳 × ℤˣ) → ℝ)) S)
        ∂(Measure.pi fun _ : Fin k ↦ P) ≤ 56 * √((k : ℝ) * r₀) * (2 + 2 * √2) := by
    refine (Finset.sum_le_sum hj_le).trans ?_
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_shell_geom_le M) (by positivity)
  linarith [hrad0.2.2.2]

private lemma integral_iSup_sum_peeled_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P] (p : 𝒳 → ℝ) (hp : Measurable p)
    {hStar : 𝒳 → ℤˣ} (hhStar_mem : hStar ∈ thresholdClass p) {k : ℕ} (hk : 1 ≤ k)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∫ S : Fin k → 𝒳 × ℤˣ, (⨆ a : Option ℚ, ∑ i : Fin k, peeledPhi P p hStar r₀ a (S i))
      ∂(Measure.pi fun _ : Fin k ↦ P) ≤ 56 * (3 + 2 * √2) * √((k : ℝ) * r₀) := by
  classical
  have hhStar_meas : Measurable hStar := measurable_of_mem_thresholdClass hp hhStar_mem
  obtain ⟨θStar, hθStar⟩ := exists_topThreshRule_eq p hhStar_mem
  obtain ⟨e, he⟩ := exists_surjective_nat (Option ℚ)
  let F : ℕ → Finset (Option ℚ) := fun m ↦ (Finset.range (m + 1)).image e
  have hF_ne : ∀ m, (F m).Nonempty := fun m ↦
    ⟨e 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), rfl⟩⟩
  have hF_mono : Monotone F := fun _ _ h ↦ Finset.image_subset_image (Finset.range_mono (by omega))
  let g : Option ℚ → (Fin k → 𝒳 × ℤˣ) → ℝ := fun a S ↦
    ∑ i : Fin k, peeledPhi P p hStar r₀ a (S i)
  let Zm : ℕ → (Fin k → 𝒳 × ℤˣ) → ℝ := fun m S ↦ (F m).sup' (hF_ne m) (fun a ↦ g a S)
  let Z : (Fin k → 𝒳 × ℤˣ) → ℝ := fun S ↦ ⨆ a : Option ℚ, g a S
  have hsum_bdd : ∀ (S : Fin k → 𝒳 × ℤˣ) (a : Option ℚ), |g a S| ≤ (k : ℝ) * 2 :=
    fun S a ↦ (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
      peeledPhi_abs_le_two P p hp hhStar_meas hr₀ a (S i)).trans (by simp))
  have hZ_bdd : ∀ S : Fin k → 𝒳 × ℤˣ, BddAbove (range fun a : Option ℚ ↦ g a S) :=
    fun S ↦ ⟨(k : ℝ) * 2, by rintro _ ⟨a, rfl⟩; exact (le_abs_self _).trans (hsum_bdd S a)⟩
  have hZm_le : ∀ (S : Fin k → 𝒳 × ℤˣ) (m : ℕ), Zm m S ≤ Z S :=
    fun S m ↦ Finset.sup'_le _ _ fun a _ ↦ le_ciSup (hZ_bdd S) a
  have hZm_tendsto : ∀ S : Fin k → 𝒳 × ℤˣ, Tendsto (fun m ↦ Zm m S) atTop (nhds (Z S)) :=
    fun S ↦ by
      have hbdd : BddAbove (range fun n : ℕ ↦ Zm n S) :=
        ⟨Z S, by rintro _ ⟨n, rfl⟩; exact hZm_le S n⟩
      have hsup : ⨆ m, Zm m S = Z S := le_antisymm (ciSup_le fun m ↦ hZm_le S m)
        (ciSup_le fun a ↦ by
          obtain ⟨m, rfl⟩ := he a
          exact (Finset.le_sup' (fun b ↦ g b S) (Finset.mem_image.mpr
            ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), rfl⟩)).trans (le_ciSup hbdd m))
      rw [← hsup]
      exact tendsto_atTop_ciSup (fun _ _ h ↦ Finset.sup'_mono _ (hF_mono h) _) hbdd
  have hZm_meas : ∀ m, Measurable (Zm m) := fun m ↦
    measurable_finset_sup' (F m) (hF_ne m) g fun a _ ↦
      Finset.measurable_sum Finset.univ fun i _ ↦
        (peeledPhi_meas P hp hhStar_meas r₀ a).comp (measurable_pi_apply i)
  have hZm_abs : ∀ (m : ℕ) (S : Fin k → 𝒳 × ℤˣ), |Zm m S| ≤ (k : ℝ) * 2 := fun m S ↦ by
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' (hF_ne m) (fun a ↦ g a S)
    change |(F m).sup' (hF_ne m) (fun a ↦ g a S)| ≤ (k : ℝ) * 2
    rw [ha₀]; exact hsum_bdd S a₀
  have htend_int : Tendsto (fun m ↦ ∫ S, Zm m S ∂(Measure.pi fun _ : Fin k ↦ P)) atTop
      (nhds (∫ S, Z S ∂(Measure.pi fun _ : Fin k ↦ P))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (k : ℝ) * 2)
      (fun m ↦ (hZm_meas m).aestronglyMeasurable) (integrable_const _)
      (fun m ↦ ae_of_all _ fun S ↦ by rw [Real.norm_eq_abs]; exact hZm_abs m S)
      (ae_of_all _ hZm_tendsto)
  exact le_of_tendsto htend_int (Eventually.of_forall fun m ↦
    peeled_shell_finset_bound P p hp hhStar_meas θStar hθStar hk hr₀ (F m) (hF_ne m))

private lemma two_point_four_eight_lt_log_twelve : (2.48 : ℝ) < Real.log 12 := by
  rw [show (12 : ℝ) = 3 * 2 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast; linarith [Real.log_three_gt_d9, Real.log_two_gt_d9]

private lemma bousquet_exp_tail_le {σsq EZ V b δ : ℝ} (hσ_nn : 0 ≤ σsq) (hEZ_nn : 0 ≤ EZ)
    (hσV : σsq + 4 * EZ ≤ V) (hb_pos : 0 < b) (hδ0 : 0 < δ) (hb_eq : b = Real.log (12 / δ)) :
    let t : ℝ := √(2 * V * b) + (4 / 3) * b
    Real.exp (-(t ^ 2 / (2 * (σsq + 2 * 2 * EZ) + (2 / 3) * 2 * t))) ≤ δ := by
  intro t
  have hV_nn : 0 ≤ V := by linarith
  have ht_pos : 0 < t := by positivity
  have hexp_b : Real.exp (-b) ≤ δ := by
    rw [hb_eq, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0), inv_div]; linarith
  refine (Real.exp_le_exp.mpr (neg_le_neg ?_)).trans hexp_b
  rw [le_div_iff₀ (by positivity : 0 < 2 * (σsq + 2 * 2 * EZ) + (2 / 3) * 2 * t)]
  have hden_le : 2 * (σsq + 2 * 2 * EZ) + (2 / 3) * 2 * t ≤ 2 * V + (4 / 3) * t := by linarith
  have ht_sq : (2 * V + (4 / 3) * t) * b ≤ t ^ 2 := by
    let s : ℝ := √(2 * V * b)
    have hs_sq : s ^ 2 = 2 * V * b := Real.sq_sqrt (by positivity)
    have ht_eq : t = s + (4 / 3) * b := rfl
    rw [ht_eq]; nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * V * b)) hb_pos.le]
  exact (mul_le_mul_of_nonneg_left hden_le hb_pos.le).trans (by linarith [ht_sq])

private lemma msup_kr₀_and_rate_bounds {k : ℕ} (hk : 1 ≤ k) {L b EZ : ℝ}
    (hL_nn : 0 ≤ L) (hb_gt : (2.48 : ℝ) < b)
    (hEZ_le : EZ ≤ 56 * (3 + 2 * √2) * √((k : ℝ) * (4 * L + 200000 * b / k))) :
    let r₀ : ℝ := 4 * L + 200000 * b / k
    let Msup : ℝ := EZ + (√(2 * ((k : ℝ) * r₀ + 4 * EZ) * b) + (4 / 3) * b)
    Msup ≤ (1 / 2) * ((k : ℝ) * r₀) ∧ Msup ≤ 223000 * ((k : ℝ) * √(L * b / k) + b) := by
  intro r₀ Msup
  have hb_pos : 0 < b := by linarith
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkr₀_eq : (k : ℝ) * r₀ = 4 * ((k : ℝ) * L) + 200000 * b := by dsimp [r₀]; field_simp
  have hkr₀_gt : (496000 : ℝ) < (k : ℝ) * r₀ := by nlinarith [mul_nonneg (Nat.cast_nonneg k) hL_nn]
  have hEZ_336 : EZ ≤ 336 * √((k : ℝ) * r₀) := hEZ_le.trans (mul_le_mul_of_nonneg_right
    (by linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)])
    (Real.sqrt_nonneg _))
  have hEZ_ratio : EZ ≤ 0.48 * ((k : ℝ) * r₀) := by
    have h1 : (336 : ℝ) ≤ 0.48 * √((k : ℝ) * r₀) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 336),
        ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 0.48 * √((k : ℝ) * r₀))]
      refine Real.sqrt_le_sqrt ?_; rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
    calc EZ ≤ 336 * √((k : ℝ) * r₀) := hEZ_336
      _ ≤ (0.48 * √((k : ℝ) * r₀)) * √((k : ℝ) * r₀) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = 0.48 * ((k : ℝ) * r₀) := by rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
  have hb_ratio : b ≤ (k : ℝ) * r₀ / 200000 := by linarith [mul_nonneg (Nat.cast_nonneg k) hL_nn]
  refine ⟨?_, ?_⟩
  · have hrad_le : √(2 * ((k : ℝ) * r₀ + 4 * EZ) * b) ≤ 0.01 * ((k : ℝ) * r₀) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 0.01 * ((k : ℝ) * r₀))]
      refine Real.sqrt_le_sqrt ?_
      have hV_le : (k : ℝ) * r₀ + 4 * EZ ≤ 2.92 * ((k : ℝ) * r₀) := by linarith
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hV_le zero_le_two) hb_ratio hb_pos.le
        (by positivity)).trans (by nlinarith [sq_nonneg ((k : ℝ) * r₀)])
    dsimp only [Msup]; linarith
  · have hdiv : (k : ℝ) ^ 2 * (L * b / k) = (k : ℝ) * L * b := by field_simp
    have hsqrt_kL : √((k : ℝ) * L) ≤ (k : ℝ) * √(L * b / k) := by
      rw [← Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg (L * b / k)))]
      refine Real.sqrt_le_sqrt ?_; rw [mul_pow, Real.sq_sqrt (by positivity), hdiv]
      nlinarith [mul_nonneg (Nat.cast_nonneg k) hL_nn]
    have hsqrt_b : √(200000 * b) ≤ 450 * b := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 450 * b)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hsqrt_kr₀ : √((k : ℝ) * r₀) ≤ 2 * (k : ℝ) * √(L * b / k) + 450 * b := by
      rw [hkr₀_eq]
      refine (sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)).trans ?_
      rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 from by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      linarith
    have hrad_le : √(2 * ((k : ℝ) * r₀ + 4 * EZ) * b) ≤
        5 * (k : ℝ) * √(L * b / k) + 1100 * b := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 5 * (k : ℝ) * √(L * b / k) + 1100 * b)]
      refine Real.sqrt_le_sqrt ?_
      have hmul : 2 * ((k : ℝ) * r₀ + 4 * EZ) * b ≤
          24 * ((k : ℝ) * L * b) + 1200000 * b ^ 2 := by
        calc 2 * ((k : ℝ) * r₀ + 4 * EZ) * b
            ≤ 6 * ((k : ℝ) * r₀) * b := by nlinarith [hb_pos.le]
          _ = 24 * ((k : ℝ) * L * b) + 1200000 * b ^ 2 := by rw [hkr₀_eq]; ring
      have hsq_rt : (5 * (k : ℝ) * √(L * b / k)) ^ 2 = 25 * ((k : ℝ) * L * b) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← hdiv]; ring
      have hadd := add_sq (5 * (k : ℝ) * √(L * b / k)) (1100 * b)
      rw [hsq_rt, show (1100 * b) ^ 2 = 1210000 * b ^ 2 by ring] at hadd
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hL_nn) hb_pos.le,
        mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg (L * b / k)), sq_nonneg b]
    dsimp only [Msup]; linarith [mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg (L * b / k))]

private lemma thresholdClass_limit_ineq {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P] (p : 𝒳 → ℝ) (hp_meas : Measurable p)
    {hStar : 𝒳 → ℤˣ} (hhStar_meas : Measurable hStar) {k : ℕ} (S : Fin k → 𝒳 × ℤˣ)
    {r₀ Msup : ℝ} (hr₀_pos : 0 < r₀)
    (hrat_ineq : ∀ a : Option ℚ,
      (r₀ / max (P.real {z : 𝒳 × ℤˣ | ratThresholdRule p a z.1 ≠ hStar z.1}) r₀) *
        (binaryRisk P (ratThresholdRule p a) - binaryRisk P hStar +
          (k : ℝ)⁻¹ * ∑ i : Fin k, excessDiff hStar (ratThresholdRule p a) (S i)) ≤ Msup / k)
    {h : 𝒳 → ℤˣ} (hh : h ∈ thresholdClass p) :
    (r₀ / max (P.real {z : 𝒳 × ℤˣ | h z.1 ≠ hStar z.1}) r₀) *
      (binaryRisk P h - binaryRisk P hStar +
        (k : ℝ)⁻¹ * ∑ i : Fin k, excessDiff hStar h (S i)) ≤ Msup / k := by
  obtain ⟨a, ha⟩ := exists_seq_ratThresholdRule_tendsto p hh
  have hm_a : ∀ n, Measurable (ratThresholdRule p (a n)) := fun n ↦
    measurable_ratThresholdRule hp_meas (a n)
  have hh_meas : Measurable h := measurable_of_mem_thresholdClass hp_meas hh
  have hrisk_tendsto : Tendsto (fun n ↦ binaryRisk P (ratThresholdRule p (a n))) atTop
      (nhds (binaryRisk P h)) := by
    simp_rw [fun n ↦ binaryRisk_eq_integral P (hm_a n), binaryRisk_eq_integral P hh_meas]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (Measurable.ite (measurableSet_units_int_ne ((hm_a n).comp measurable_fst)
        measurable_snd) measurable_const measurable_const).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ ae_of_all P fun z ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
      (ae_of_all P fun z ↦ tendsto_const_nhds.congr' ((ha z.1).mono fun n hn ↦ by
        by_cases hzx : h z.1 = z.2 <;> simp [hn, hzx]))
  have hv_tendsto : Tendsto
      (fun n ↦ P.real {z : 𝒳 × ℤˣ | ratThresholdRule p (a n) z.1 ≠ hStar z.1}) atTop
      (nhds (P.real {z : 𝒳 × ℤˣ | h z.1 ≠ hStar z.1})) := by
    simp_rw [← integral_excessDiff_sq P hhStar_meas (hm_a _),
      ← integral_excessDiff_sq P hhStar_meas hh_meas]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ((measurable_excessDiff hhStar_meas (hm_a n)).pow_const 2).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ ae_of_all P fun z ↦ by
        rw [Real.norm_eq_abs, excessDiff_sq_eq]; split_ifs <;> norm_num)
      (ae_of_all P fun z ↦ tendsto_const_nhds.congr' ((ha z.1).mono fun n hn ↦ by
        simp [excessDiff_def, hn]))
  have hα_tendsto : Tendsto
      (fun n ↦ r₀ / max (P.real {z : 𝒳 × ℤˣ | ratThresholdRule p (a n) z.1 ≠ hStar z.1}) r₀)
      atTop (nhds (r₀ / max (P.real {z : 𝒳 × ℤˣ | h z.1 ≠ hStar z.1}) r₀)) :=
    (continuous_const.div (continuous_id.max continuous_const) fun x ↦
      (lt_of_lt_of_le hr₀_pos (le_max_right x r₀)).ne').continuousAt.tendsto.comp hv_tendsto
  have hemp_tendsto : Tendsto
      (fun n ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, excessDiff hStar (ratThresholdRule p (a n)) (S i))
      atTop (nhds ((k : ℝ)⁻¹ * ∑ i : Fin k, excessDiff hStar h (S i))) :=
    tendsto_const_nhds.congr'
      ((eventually_all.mpr fun i : Fin k ↦ ha (S i).1).mono fun n hn ↦ by
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [excessDiff_def, hn i])
  exact le_of_tendsto (hα_tendsto.mul ((hrisk_tendsto.sub tendsto_const_nhds).add hemp_tendsto))
    (Eventually.of_forall fun n ↦ hrat_ineq (a n))

private lemma integral_peeledPhi_sq_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P] (p : 𝒳 → ℝ) (hp_meas : Measurable p)
    {hStar : 𝒳 → ℤˣ} (hhStar_meas : Measurable hStar) {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (a : Option ℚ) : ∫ z, peeledPhi P p hStar r₀ a z ^ 2 ∂P ≤ r₀ := by
  let v : ℝ := P.real {z : 𝒳 × ℤˣ | ratThresholdRule p a z.1 ≠ hStar z.1}
  let α : ℝ := r₀ / max v r₀
  have hα_pos : 0 < α := div_pos hr₀_pos (lt_of_lt_of_le hr₀_pos (le_max_right _ _))
  have hα_le_one : α ≤ 1 := (div_le_one (lt_of_lt_of_le hr₀_pos (le_max_right _ _))).mpr
    (le_max_right _ _)
  let g : (𝒳 × ℤˣ) → ℝ := fun z ↦ α * excessDiff hStar (ratThresholdRule p a) z
  have hg_int : Integrable g P :=
    (integrable_excessDiff P hhStar_meas (measurable_ratThresholdRule hp_meas a)).const_mul _
  have hg2_int : Integrable (fun z ↦ g z ^ 2) P :=
    Integrable.of_bound ((measurable_const.mul (measurable_excessDiff hhStar_meas
      (measurable_ratThresholdRule hp_meas a))).pow_const 2).aestronglyMeasurable 1
      (ae_of_all P fun z ↦ by
        have h1 : |g z| ≤ 1 := abs_mul_le_one hα_pos.le hα_le_one (abs_excessDiff_le_one hStar _ z)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]; nlinarith [abs_nonneg (g z)])
  let m : ℝ := ∫ z, g z ∂P
  have hexp : ∫ z, peeledPhi P p hStar r₀ a z ^ 2 ∂P = ∫ z, g z ^ 2 ∂P - m ^ 2 := by
    have hfun : (fun z ↦ peeledPhi P p hStar r₀ a z ^ 2) =
        fun z ↦ (g z ^ 2 - 2 * m * g z) + m ^ 2 := by
      ext z; dsimp [peeledPhi, g, m]; ring
    have hsub_int : Integrable (fun z ↦ g z ^ 2 - 2 * m * g z) P :=
      hg2_int.sub (hg_int.const_mul (2 * m))
    rw [hfun, integral_add hsub_int (integrable_const (m ^ 2)),
      integral_sub hg2_int (hg_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change ∫ z, g z ^ 2 ∂P - 2 * m * m + m ^ 2 = ∫ z, g z ^ 2 ∂P - m ^ 2; ring
  have hsq_le : ∫ z, g z ^ 2 ∂P ≤ r₀ := by
    dsimp [g]
    simp_rw [mul_pow, integral_const_mul,
      integral_excessDiff_sq P hhStar_meas (measurable_ratThresholdRule hp_meas a)]
    change α ^ 2 * v ≤ r₀
    rcases le_or_gt v r₀ with hva | hva
    · rw [show α = 1 from by dsimp [α]; rw [max_eq_right hva, div_self hr₀_pos.ne'],
        one_pow, one_mul]
      exact hva
    · have hv_pos : 0 < v := hr₀_pos.trans hva
      rw [show α = r₀ / v from by dsimp [α]; rw [max_eq_left hva.le],
        div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hv_pos)]
      nlinarith [mul_pos hr₀_pos hv_pos]
  linarith [sq_nonneg m]

private lemma peeled_event_implies_risk_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P] (p : 𝒳 → ℝ) (hp_meas : Measurable p)
    {hStar : 𝒳 → ℤˣ} (hhStar_mem : hStar ∈ thresholdClass p) {k : ℕ} (hk : 1 ≤ k)
    (S : Fin k → 𝒳 × ℤˣ) (hHat : (Fin k → 𝒳 × ℤˣ) → 𝒳 → ℤˣ)
    (hhHat_mem : ∀ S, hHat S ∈ thresholdClass p)
    (hhHat_erm : ∀ S, ∀ h ∈ thresholdClass p, empBinaryRisk S (hHat S) ≤ empBinaryRisk S h)
    {b Msup : ℝ} (hb_pos : 0 < b)
    (hMsup_half : Msup ≤ (1 / 2) * ((k : ℝ) * (4 * binaryRisk P hStar + 200000 * b / k)))
    (hMsup_bound : Msup ≤ 223000 * ((k : ℝ) * √(binaryRisk P hStar * b / k) + b))
    (hsup_le : (⨆ a : Option ℚ, ∑ i : Fin k,
      peeledPhi P p hStar (4 * binaryRisk P hStar + 200000 * b / k) a (S i)) ≤ Msup) :
    binaryRisk P (hHat S) ≤ binaryRisk P hStar +
      223000 * (√(binaryRisk P hStar * b / k) + b / k) := by
  have hhStar_meas : Measurable hStar := measurable_of_mem_thresholdClass hp_meas hhStar_mem
  have hk_pos : (0 : ℝ) < k := by positivity
  let L : ℝ := binaryRisk P hStar
  have hL_nn : 0 ≤ L := binaryRisk_nonneg P hStar
  let r₀ : ℝ := 4 * L + 200000 * b / k
  have hr₀_pos : 0 < r₀ := by positivity
  let φ : Option ℚ → (𝒳 × ℤˣ) → ℝ := peeledPhi P p hStar r₀
  have hsum_bdd : ∀ a : Option ℚ, |∑ i : Fin k, φ a (S i)| ≤ (k : ℝ) * 2 := fun a ↦
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
      peeledPhi_abs_le_two P p hp_meas hhStar_meas hr₀_pos a (S i)).trans (by simp))
  have hrat_ineq : ∀ a : Option ℚ,
      (r₀ / max (P.real {z : 𝒳 × ℤˣ | ratThresholdRule p a z.1 ≠ hStar z.1}) r₀) *
        (binaryRisk P (ratThresholdRule p a) - L +
          (k : ℝ)⁻¹ * ∑ i : Fin k, excessDiff hStar (ratThresholdRule p a) (S i)) ≤ Msup / k := by
    intro a
    have hci : ∑ i : Fin k, φ a (S i) ≤ Msup := (le_ciSup
      ⟨(k : ℝ) * 2, by rintro _ ⟨c, rfl⟩; exact (le_abs_self _).trans (hsum_bdd c)⟩ a).trans hsup_le
    have hid : ∑ i : Fin k, φ a (S i) =
        (r₀ / max (P.real {z : 𝒳 × ℤˣ | ratThresholdRule p a z.1 ≠ hStar z.1}) r₀) *
          (∑ i : Fin k, excessDiff hStar (ratThresholdRule p a) (S i) -
            (k : ℝ) * (L - binaryRisk P (ratThresholdRule p a))) := by
      simp_rw [show ∀ z, φ a z =
          (r₀ / max (P.real {z : 𝒳 × ℤˣ | ratThresholdRule p a z.1 ≠ hStar z.1}) r₀) *
            excessDiff hStar (ratThresholdRule p a) z -
          ∫ z', (r₀ / max (P.real {z : 𝒳 × ℤˣ | ratThresholdRule p a z.1 ≠ hStar z.1}) r₀) *
            excessDiff hStar (ratThresholdRule p a) z' ∂P from fun _ ↦ rfl,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        integral_const_mul,
        integral_excessDiff P hhStar_meas (measurable_ratThresholdRule hp_meas a),
        ← Finset.mul_sum]
      ring
    rw [hid] at hci; rw [le_div_iff₀ hk_pos]
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    calc _ * (binaryRisk P (ratThresholdRule p a) - L +
          (k : ℝ)⁻¹ * ∑ i : Fin k, excessDiff hStar (ratThresholdRule p a) (S i)) * (k : ℝ)
        = _ * (∑ i : Fin k, excessDiff hStar (ratThresholdRule p a) (S i) -
            (k : ℝ) * (L - binaryRisk P (ratThresholdRule p a))) := by field_simp; ring
      _ ≤ Msup := hci
  let hS := hHat S
  let vhS : ℝ := P.real {z : 𝒳 × ℤˣ | hS z.1 ≠ hStar z.1}
  let αhS : ℝ := r₀ / max vhS r₀
  have hαhS_pos : 0 < αhS := div_pos hr₀_pos (lt_of_lt_of_le hr₀_pos (le_max_right _ _))
  have herm_nn : 0 ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, excessDiff hStar hS (S i) := by
    rw [sum_excessDiff_eq]
    have herm := hhHat_erm S hStar hhStar_mem
    rw [empBinaryRisk_eq_mul_empErrCount, empBinaryRisk_eq_mul_empErrCount] at herm
    exact mul_nonneg (inv_nonneg.mpr hk_pos.le)
      (sub_nonneg.mpr (le_of_mul_le_mul_left herm (inv_pos.mpr hk_pos)))
  have hineq : αhS * (binaryRisk P hS - L) ≤ Msup / k := by
    have h1 := thresholdClass_limit_ineq P p hp_meas hhStar_meas S hr₀_pos hrat_ineq (hhHat_mem S)
    have h2 : 0 ≤ αhS * ((k : ℝ)⁻¹ * ∑ i : Fin k, excessDiff hStar hS (S i)) :=
      mul_nonneg hαhS_pos.le herm_nn
    dsimp only [αhS, vhS, L] at h1 ⊢; linarith
  have hvhS_le : vhS ≤ r₀ := by
    by_contra hgt
    have hlt : r₀ < vhS := lt_of_not_ge hgt
    rw [show αhS = r₀ / vhS from by dsimp [αhS]; rw [max_eq_left hlt.le]] at hineq
    have hdiff_le : binaryRisk P hS - L ≤ (1 / 2) * vhS := by
      have h1 : binaryRisk P hS - L ≤ vhS * (Msup / ((k : ℝ) * r₀)) := by
        have hmul := mul_le_mul_of_nonneg_left hineq (div_pos (hr₀_pos.trans hlt) hr₀_pos).le
        have hvh_ne : vhS ≠ 0 := (hr₀_pos.trans hlt).ne'
        rwa [show (vhS / r₀) * ((r₀ / vhS) * (binaryRisk P hS - L)) = binaryRisk P hS - L by
            field_simp,
          show (vhS / r₀) * (Msup / k) = vhS * (Msup / ((k : ℝ) * r₀)) by field_simp] at hmul
      exact h1.trans ((mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr hMsup_half)
        measureReal_nonneg).trans_eq (mul_comm _ _))
    have hvhS_add : vhS ≤ (binaryRisk P hS - L) + 2 * L := by
      have h1 := measureReal_disagree_le_add P hStar hS
      dsimp only [vhS, L]; linarith
    have h4L_r₀ : 4 * L ≤ r₀ := by dsimp only [r₀]; exact le_add_of_nonneg_right (by positivity)
    linarith
  rw [show αhS = 1 from by dsimp [αhS]; rw [max_eq_right hvhS_le, div_self hr₀_pos.ne'],
    one_mul] at hineq
  have hM_k : Msup / k ≤ 223000 * (√(L * b / k) + b / k) := by
    rw [div_le_iff₀ hk_pos]
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    calc Msup ≤ 223000 * ((k : ℝ) * √(L * b / k) + b) := hMsup_bound
      _ = 223000 * (√(L * b / k) + b / k) * (k : ℝ) := by field_simp
  change binaryRisk P hS ≤ L + 223000 * (√(L * b / k) + b / k); linarith

private theorem measureReal_binaryRisk_thresholdValidation_fixed_le
    {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P]
    (p : 𝒳 → ℝ) (hp_meas : Measurable p) {k : ℕ} (hk : 1 ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin k → Ω → 𝒳 × ℤˣ) (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, μ.map (Z i) = P)
    (hHat : (Fin k → 𝒳 × ℤˣ) → 𝒳 → ℤˣ) (hhHat_mem : ∀ S, hHat S ∈ thresholdClass p)
    (hhHat_erm : ∀ S, ∀ h ∈ thresholdClass p, empBinaryRisk S (hHat S) ≤ empBinaryRisk S h)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {hStar : 𝒳 → ℤˣ} (hhStar_mem : hStar ∈ thresholdClass p) :
    1 - δ ≤ μ.real {ω | binaryRisk P (hHat (fun i ↦ Z i ω)) ≤
      binaryRisk P hStar + 223000 * (√(binaryRisk P hStar * Real.log (12 / δ) / k) +
        Real.log (12 / δ) / k)} := by
  have hhStar_meas : Measurable hStar := measurable_of_mem_thresholdClass hp_meas hhStar_mem
  let b : ℝ := Real.log (12 / δ)
  have hb_gt : (2.48 : ℝ) < b := two_point_four_eight_lt_log_twelve.trans
    (Real.log_lt_log (by norm_num) ((lt_div_iff₀ hδ0).mpr (by linarith)))
  have hb_pos : 0 < b := by linarith
  let L : ℝ := binaryRisk P hStar
  let r₀ : ℝ := 4 * L + 200000 * b / k
  have hL_nn : 0 ≤ L := binaryRisk_nonneg P hStar
  have hr₀_pos : 0 < r₀ := by positivity
  let φ : Option ℚ → (𝒳 × ℤˣ) → ℝ := peeledPhi P p hStar r₀
  have hφ_meas : ∀ a, Measurable (φ a) := fun a ↦ peeledPhi_meas P hp_meas hhStar_meas r₀ a
  have hφ_bdd : ∀ a z, |φ a z| ≤ 2 := fun a z ↦
    peeledPhi_abs_le_two P p hp_meas hhStar_meas hr₀_pos a z
  have hφ_mean : ∀ a i, ∫ ω, φ a (Z i ω) ∂μ = 0 := fun a i ↦ by
    rw [← integral_map (hZ_meas i).aemeasurable (hφ_meas a).aestronglyMeasurable, hZ_law i]
    dsimp only [φ, peeledPhi]
    rw [integral_sub ((integrable_excessDiff P hhStar_meas
        (measurable_ratThresholdRule hp_meas a)).const_mul _) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self]
  let Zsup : Ω → ℝ := fun ω ↦ ⨆ a : Option ℚ, ∑ i : Fin k, φ a (Z i ω)
  let σsq : ℝ := ⨆ a : Option ℚ, ∑ i : Fin k, ∫ ω, (φ a (Z i ω)) ^ 2 ∂μ
  have hσ_le : σsq ≤ (k : ℝ) * r₀ := by
    refine ciSup_le fun a ↦ (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      ((Finset.sum_const r₀).trans (by simp [nsmul_eq_mul]))
    rw [← integral_map (hZ_meas i).aemeasurable ((hφ_meas a).pow_const 2).aestronglyMeasurable,
      hZ_law i]
    exact integral_peeledPhi_sq_le P p hp_meas hhStar_meas hr₀_pos a
  let Φ : Ω → (Fin k → 𝒳 × ℤˣ) := fun ω i ↦ Z i ω
  have hmp : MeasurePreserving Φ μ (Measure.pi fun _ : Fin k ↦ P) :=
    ⟨measurable_pi_iff.mpr hZ_meas, by simpa [Φ, hZ_law] using
      (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hZ_meas i).aemeasurable)).mp hZ_indep⟩
  have hZpi_meas :
      Measurable (fun S : Fin k → 𝒳 × ℤˣ ↦ ⨆ a : Option ℚ, ∑ i : Fin k, φ a (S i)) :=
    Measurable.iSup fun a ↦ Finset.measurable_sum Finset.univ fun i _ ↦
      (hφ_meas a).comp (measurable_pi_apply i)
  have hEZ_eq : ∫ ω, Zsup ω ∂μ =
      ∫ S : Fin k → 𝒳 × ℤˣ, (⨆ a : Option ℚ, ∑ i : Fin k, φ a (S i))
        ∂(Measure.pi fun _ : Fin k ↦ P) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hZpi_meas.aestronglyMeasurable]
  have hEZ_le : ∫ ω, Zsup ω ∂μ ≤ 56 * (3 + 2 * √2) * √((k : ℝ) * r₀) :=
    hEZ_eq ▸ integral_iSup_sum_peeled_le P p hp_meas hhStar_mem hk hr₀_pos
  have ⟨hEZ_nn, hσ_nn⟩ := integral_iSup_sum_nonneg_and_var_nonneg hZ_meas hφ_meas hφ_bdd hφ_mean
  let V : ℝ := (k : ℝ) * r₀ + 4 * ∫ ω, Zsup ω ∂μ
  let t : ℝ := √(2 * V * b) + (4 / 3) * b
  have htail_le : μ.real {ω | ∫ ω', Zsup ω' ∂μ + t ≤ Zsup ω} ≤ δ :=
    (measureReal_iSup_sum_ge_le_bousquet hZ_meas hZ_indep hφ_meas (by norm_num : (0 : ℝ) ≤ 2)
      hφ_bdd hφ_mean (by positivity : 0 ≤ t)).trans
      (bousquet_exp_tail_le hσ_nn hEZ_nn (by dsimp [V]; linarith) hb_pos hδ0 rfl)
  let Msup : ℝ := ∫ ω', Zsup ω' ∂μ + t
  obtain ⟨hMsup_half, hMsup_bound⟩ := msup_kr₀_and_rate_bounds hk hL_nn hb_gt hEZ_le
  have hcompl : 1 - δ ≤ μ.real {ω | Zsup ω ≤ Msup} := by
    have hun := (probReal_univ (μ := μ)).symm.le.trans ((measureReal_mono (fun ω _ ↦
      (le_total (Zsup ω) Msup).elim Or.inl Or.inr :
      Set.univ ⊆ {ω | Zsup ω ≤ Msup} ∪ {ω | Msup ≤ Zsup ω})).trans (measureReal_union_le _ _))
    linarith
  exact hcompl.trans (measureReal_mono fun ω hω ↦
    peeled_event_implies_risk_le P p hp_meas hhStar_mem hk (fun i ↦ Z i ω) hHat hhHat_mem
      hhHat_erm hb_pos hMsup_half hMsup_bound hω)

/-- **Threshold class validation bound**:
for any measurable $p : \mathcal{X} \to \mathbb{R}$, i.i.d.\ validation sample
$Z_1, \ldots, Z_k$ ($k \ge 1$) with common law $P$, measurable empirical risk minimizer
$\widehat{h}$ over $\mathcal{T}_p$, and confidence parameter $\delta \in (0, 1)$, with probability
at least $1 - \delta$,
$$L(\widehat{h}) \le \inf_{h \in \mathcal{T}_p} L(h) + 223000 \left(\sqrt{\frac{\inf_{h \in
\mathcal{T}_p} L(h)\,\log(12/\delta)}{k}} + \frac{\log(12/\delta)}{k}\right).$$ -/
theorem measureReal_binaryRisk_thresholdValidation_le
    {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P]
    (p : 𝒳 → ℝ) (hp_meas : Measurable p)
    {k : ℕ} (hk : 1 ≤ k) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin k → Ω → 𝒳 × ℤˣ) (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, μ.map (Z i) = P)
    (hHat : (Fin k → 𝒳 × ℤˣ) → 𝒳 → ℤˣ) (hhHat_mem : ∀ S, hHat S ∈ thresholdClass p)
    (hhHat_erm : ∀ S, ∀ h ∈ thresholdClass p, empBinaryRisk S (hHat S) ≤ empBinaryRisk S h)
    (hhHat_meas : Measurable (Function.uncurry hHat))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | binaryRisk P (hHat (fun i ↦ Z i ω)) ≤
      sInf (binaryRisk P '' thresholdClass p) +
        223000 * (√(sInf (binaryRisk P '' thresholdClass p) * Real.log (12 / δ) / k) +
          Real.log (12 / δ) / k)} := by
  classical
  let L_inf : ℝ := sInf (binaryRisk P '' thresholdClass p)
  by_cases hatt : ∃ hStar ∈ thresholdClass p, binaryRisk P hStar = L_inf
  · obtain ⟨hStar, hhStar_mem, hhStar_eq⟩ := hatt
    have hfixed := measureReal_binaryRisk_thresholdValidation_fixed_le P p hp_meas hk μ Z
      hZ_meas hZ_indep hZ_law hHat hhHat_mem hhHat_erm hδ0 hδ1 hhStar_mem
    rwa [hhStar_eq] at hfixed
  · push Not at hatt
    have hne : (binaryRisk P '' thresholdClass p).Nonempty :=
      ⟨binaryRisk P constNegRule, constNegRule, constNegRule_mem_thresholdClass p, rfl⟩
    have hbdd : BddBelow (binaryRisk P '' thresholdClass p) :=
      ⟨0, by rintro _ ⟨g, _, rfl⟩; exact binaryRisk_nonneg P g⟩
    have hle_inf : ∀ h ∈ thresholdClass p, L_inf ≤ binaryRisk P h := fun h hh ↦
      csInf_le hbdd ⟨h, hh, rfl⟩
    have hlt_inf : ∀ h ∈ thresholdClass p, L_inf < binaryRisk P h := fun h hh ↦
      lt_of_le_of_ne (hle_inf h hh) (hatt h hh).symm
    have hex0 : ∃ h ∈ thresholdClass p, binaryRisk P h < L_inf + (1 : ℝ) := by
      obtain ⟨_, ⟨h, hh, hy_eq⟩, hy⟩ :=
        exists_lt_of_csInf_lt hne (lt_add_of_pos_right L_inf zero_lt_one)
      subst hy_eq; exact ⟨h, hh, hy⟩
    have hex_step : ∀ (r : ℝ), L_inf < r → ∀ m : ℕ,
        ∃ h ∈ thresholdClass p, binaryRisk P h < min r (L_inf + (1 : ℝ) / ((m : ℝ) + 2)) := by
      intro r hr m
      have hlt_min : L_inf < min r (L_inf + (1 : ℝ) / ((m : ℝ) + 2)) :=
        lt_min hr (lt_add_of_pos_right L_inf (by positivity))
      obtain ⟨y, ⟨h, hh, hy_eq⟩, hy⟩ := exists_lt_of_csInf_lt hne hlt_min
      subst hy_eq; exact ⟨h, hh, hy⟩
    let hSeq : ℕ → {h : 𝒳 → ℤˣ // h ∈ thresholdClass p} := Nat.rec
      ⟨Classical.choose hex0, (Classical.choose_spec hex0).1⟩ (fun m prev ↦
        ⟨Classical.choose (hex_step (binaryRisk P prev.1) (hlt_inf prev.1 prev.2) m),
          (Classical.choose_spec (hex_step (binaryRisk P prev.1) (hlt_inf prev.1 prev.2) m)).1⟩)
    have hSeq_anti :
        ∀ m : ℕ, binaryRisk P (hSeq (m + 1)).1 ≤ binaryRisk P (hSeq m).1 := fun m ↦
      ((Classical.choose_spec
        (hex_step (binaryRisk P (hSeq m).1) (hlt_inf _ (hSeq m).2) m)).2.trans_le
        (min_le_left _ _)).le
    have hSeq_ub : ∀ m : ℕ, binaryRisk P (hSeq m).1 ≤ L_inf + (1 : ℝ) / ((m : ℝ) + 1) :=
      fun m ↦ by
        cases m with
        | zero =>
          have h0 : binaryRisk P (hSeq 0).1 < L_inf + (1 : ℝ) := (Classical.choose_spec hex0).2
          simpa using h0.le
        | succ m =>
          have h1 := ((Classical.choose_spec
            (hex_step (binaryRisk P (hSeq m).1) (hlt_inf _ (hSeq m).2) m)).2.trans_le
            (min_le_right _ _)).le
          change binaryRisk P (hSeq (m + 1)).1 ≤ L_inf + (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)
          convert h1 using 2; push_cast; ring
    have hdiv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hSeq_tendsto : Tendsto (fun m : ℕ ↦ binaryRisk P (hSeq m).1) atTop (nhds L_inf) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := L_inf)).add hdiv)
        (fun m ↦ hle_inf _ (hSeq m).2) hSeq_ub
    let b : ℝ := Real.log (12 / δ)
    let bound : ℝ → ℝ := fun r ↦ r + 223000 * (√(r * b / k) + b / k)
    have hb_nn : 0 ≤ b := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
    have hbound_mono : Monotone bound := fun r₁ r₂ hr ↦ by
      have hsqrt_mono : √(r₁ * b / k) ≤ √(r₂ * b / k) := Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr hb_nn) (Nat.cast_nonneg k))
      dsimp only [bound]; linarith
    have hbound_cont : Continuous bound := continuous_id.add (continuous_const.mul
      (((continuous_id.mul continuous_const).div_const _).sqrt.add continuous_const))
    let f : Ω → ℝ := fun ω ↦ binaryRisk P (hHat (fun i ↦ Z i ω))
    have hf_meas : Measurable f :=
      (measurable_binaryRisk_comp P hHat hhHat_meas).comp (measurable_pi_iff.mpr hZ_meas)
    let B : ℕ → Set Ω := fun m ↦ {ω | f ω ≤ bound (binaryRisk P (hSeq m).1)}
    have hB_inter : (⋂ m : ℕ, B m) = {ω | f ω ≤ bound L_inf} := by
      ext ω; simp only [Set.mem_iInter, B, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ge_of_tendsto (hbound_cont.continuousAt.tendsto.comp hSeq_tendsto)
        (Eventually.of_forall h), fun h m ↦ h.trans (hbound_mono (hle_inf _ (hSeq m).2))⟩
    have hμ_tendsto :
        Tendsto (fun m : ℕ ↦ μ.real (B m)) atTop (nhds (μ.real (⋂ m : ℕ, B m))) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
        (tendsto_measure_iInter_atTop (fun m ↦ (measurableSet_le hf_meas
          measurable_const).nullMeasurableSet)
          (antitone_nat_of_succ_le fun m ω hω ↦ hω.trans (hbound_mono (hSeq_anti m)))
          ⟨0, measure_ne_top μ _⟩)
    rw [hB_inter] at hμ_tendsto
    exact ge_of_tendsto hμ_tendsto (Eventually.of_forall fun m ↦
      measureReal_binaryRisk_thresholdValidation_fixed_le P p hp_meas hk μ Z
        hZ_meas hZ_indep hZ_law hHat hhHat_mem hhHat_erm hδ0 hδ1 (hSeq m).2)

/-- Instantiation of `measureReal_binaryRisk_thresholdValidation_le` on the deterministic
finite-candidate validation ERM `valThresholdERM p`. -/
theorem measureReal_binaryRisk_valThresholdERM_le
    {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P]
    (p : 𝒳 → ℝ) (hp_meas : Measurable p) (hp_range : ∀ x, p x ∈ Set.Icc (-1 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin k → Ω → 𝒳 × ℤˣ) (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, μ.map (Z i) = P)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | binaryRisk P (valThresholdERM p (fun i ↦ Z i ω)) ≤
      sInf (binaryRisk P '' thresholdClass p) +
        223000 * (√(sInf (binaryRisk P '' thresholdClass p) * Real.log (12 / δ) / k) +
          Real.log (12 / δ) / k)} :=
  measureReal_binaryRisk_thresholdValidation_le P p hp_meas hk μ Z hZ_meas hZ_indep
    hZ_law (valThresholdERM p) (valThresholdERM_mem_thresholdClass p hp_range)
    (empBinaryRisk_valThresholdERM_le p) (measurable_uncurry_valThresholdERM hp_meas k) δ hδ0 hδ1

end ShellPeelingAndMain

end

end Papers.arxiv_2608_06363
