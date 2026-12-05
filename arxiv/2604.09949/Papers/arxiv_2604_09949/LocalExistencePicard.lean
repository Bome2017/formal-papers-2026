module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov, "Vorticity-Response
   Blowup in Axisymmetric Models", arXiv:2604.09949, https://arxiv.org/abs/2604.09949. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09949.LocalExistenceSetup

/-!
# Picard Iteration and Higher-Derivative Convergence for Local Parabolic Existence

Establishes the invariant `W^{1,1} \cap W^{1,\infty}` ball, geometric `L^1` contraction, and
all-order spatial-derivative uniform bounds and summable consecutive differences for the clamped
unit-viscosity Picard sequence on a lifespan `\delta(B_0) > 0` depending only on the initial
`W^{1,1} \cap W^{1,\infty}` norm `B_0`, supporting `Papers.arxiv_2604_09949.LocalExistence`.

## Source correspondence

* Source: `arXiv:2604.09949` (`main.tex`), supporting the standard 1D parabolic well-posedness and
  continuation restart used in Section 4 and Appendix A.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_09949

open Filter MeasureTheory Set Topology
open scoped Interval NNReal ENNReal

section PicardConvergence

private lemma velOf_bdd_of_inStripBall {δ R : ℝ} {aPos aNeg : ℝ → ℝ → ℝ}
    (hball : InStripBall δ R aPos aNeg) {t : ℝ} (ht : t ∈ Icc 0 δ) (y : ℝ) :
    |velOf aPos aNeg t y| ≤ 2 * R := by
  have hb := (inStripBall_iff δ R aPos aNeg).mp hball t ht
  rw [velOf_apply]
  calc |∫ z in (0 : ℝ)..y, (aPos t z + aNeg t z)|
      ≤ ∫ z, |aPos t z + aNeg t z| :=
        abs_intervalIntegral_zero_le_integral_abs (hb.2.1.1.add hb.2.2.1.1) y
    _ ≤ ∫ z, (|aPos t z| + |aNeg t z|) :=
        integral_mono (hb.2.1.1.add hb.2.2.1.1).abs (hb.2.1.1.abs.add hb.2.2.1.1.abs)
          fun z ↦ abs_add_le _ _
    _ = (∫ z, |aPos t z|) + ∫ z, |aNeg t z| := integral_add hb.2.1.1.abs hb.2.2.1.1.abs
    _ ≤ R + R := add_le_add hb.2.1.2 hb.2.2.1.2
    _ = 2 * R := by ring

private lemma velOf_diff_of_inStripBall {δ R d : ℝ} {aPos₁ aNeg₁ aPos₀ aNeg₀ : ℝ → ℝ → ℝ}
    (hp₁ : IsStripSmooth δ aPos₁) (hn₁ : IsStripSmooth δ aNeg₁)
    (hp₀ : IsStripSmooth δ aPos₀) (hn₀ : IsStripSmooth δ aNeg₀)
    (hball₁ : InStripBall δ R aPos₁ aNeg₁) (hball₀ : InStripBall δ R aPos₀ aNeg₀)
    {t : ℝ} (ht : t ∈ Icc 0 δ)
    (hdP : ∫ z, |aPos₁ t z - aPos₀ t z| ≤ d) (hdN : ∫ z, |aNeg₁ t z - aNeg₀ t z| ≤ d) (y : ℝ) :
    |velOf aPos₁ aNeg₁ t y - velOf aPos₀ aNeg₀ t y| ≤ 2 * d := by
  have hb₀ := (inStripBall_iff δ R aPos₀ aNeg₀).mp hball₀ t ht
  have hb₁ := (inStripBall_iff δ R aPos₁ aNeg₁).mp hball₁ t ht
  have hsub_eq : velOf aPos₁ aNeg₁ t y - velOf aPos₀ aNeg₀ t y =
      ∫ z in (0 : ℝ)..y, ((aPos₁ t z - aPos₀ t z) + (aNeg₁ t z - aNeg₀ t z)) := by
    rw [velOf_apply, velOf_apply,
      ← intervalIntegral.integral_sub (f := fun z ↦ aPos₁ t z + aNeg₁ t z)
        (g := fun z ↦ aPos₀ t z + aNeg₀ t z)
        ((((isStripSmooth_iff δ _).mp hp₁).1 t ht).continuous.add
          (((isStripSmooth_iff δ _).mp hn₁).1 t ht).continuous |>.intervalIntegrable 0 y)
        ((((isStripSmooth_iff δ _).mp hp₀).1 t ht).continuous.add
          (((isStripSmooth_iff δ _).mp hn₀).1 t ht).continuous |>.intervalIntegrable 0 y)]
    exact intervalIntegral.integral_congr fun z _ ↦ by ring
  rw [hsub_eq]
  have hiP := hb₁.2.1.1.sub hb₀.2.1.1
  have hiN := hb₁.2.2.1.1.sub hb₀.2.2.1.1
  calc |∫ z in (0 : ℝ)..y, ((aPos₁ t z - aPos₀ t z) + (aNeg₁ t z - aNeg₀ t z))|
      ≤ ∫ z, |(aPos₁ t z - aPos₀ t z) + (aNeg₁ t z - aNeg₀ t z)| :=
        abs_intervalIntegral_zero_le_integral_abs (hiP.add hiN) y
    _ ≤ ∫ z, (|aPos₁ t z - aPos₀ t z| + |aNeg₁ t z - aNeg₀ t z|) :=
        integral_mono (hiP.add hiN).abs (hiP.abs.add hiN.abs) fun z ↦ abs_add_le _ _
    _ = (∫ z, |aPos₁ t z - aPos₀ t z|) + ∫ z, |aNeg₁ t z - aNeg₀ t z| :=
        integral_add hiP.abs hiN.abs
    _ ≤ d + d := add_le_add hdP hdN
    _ = 2 * d := by ring

private lemma picardForcing_isStripSmooth_of_inStripBall {δ R : ℝ} (hδ : 0 ≤ δ) (β : ℝ)
    {aPos aNeg a : ℝ → ℝ → ℝ} (hp : IsStripSmooth δ aPos) (hn : IsStripSmooth δ aNeg)
    (ha : IsStripSmooth δ a) (hball : InStripBall δ R aPos aNeg) :
    IsStripSmooth δ (picardForcing β a (velOf aPos aNeg)) :=
  isStripSmooth_picardForcing hδ β hp hn ha fun t ht ↦ by
    have hb := (inStripBall_iff δ R aPos aNeg).mp hball t ht
    exact ⟨hb.2.1.1, hb.2.1.2, hb.2.2.1.1, hb.2.2.1.2⟩

private lemma isStripSmooth_const_time {δ : ℝ} {g : ℝ → ℝ}
    (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g) (hg_bdd : ∀ k, ∃ C, ∀ x, |iteratedDeriv k g x| ≤ C) :
    IsStripSmooth δ (fun _ ↦ g) := by
  rw [isStripSmooth_iff]
  exact ⟨fun _ _ ↦ hg_cd,
    fun k ↦ ((hg_cd.continuous_iteratedDeriv k (by simp)).comp continuous_snd).continuousOn,
    fun k ↦ by obtain ⟨C, hC⟩ := hg_bdd k; exact ⟨C, fun _ _ x ↦ hC x⟩⟩

private lemma integral_abs_sub_le_two_mul {R : ℝ} {u v : ℝ → ℝ}
    (hu : Integrable u) (huR : ∫ x, |u x| ≤ R) (hv : Integrable v) (hvR : ∫ x, |v x| ≤ R) :
    ∫ x, |u x - v x| ≤ 2 * R := by
  calc ∫ x, |u x - v x|
      ≤ ∫ x, (|u x| + |v x|) :=
        integral_mono (hu.sub hv).abs (hu.abs.add hv.abs) fun x ↦ abs_sub _ _
    _ = (∫ x, |u x|) + ∫ x, |v x| := integral_add hu.abs hv.abs
    _ ≤ R + R := add_le_add huR hvR
    _ = 2 * R := by ring

private lemma abs_mul_sub_mul_le {u₁ u₀ v₁ v₀ Mu Mv Du Dv : ℝ}
    (hu : |u₁| ≤ Mu) (hv : |v₀| ≤ Mv) (hdu : |u₁ - u₀| ≤ Du) (hdv : |v₁ - v₀| ≤ Dv)
    (hMu : 0 ≤ Mu) : |u₁ * v₁ - u₀ * v₀| ≤ Mu * Dv + Du * Mv := by
  rw [show u₁ * v₁ - u₀ * v₀ = u₁ * (v₁ - v₀) + (u₁ - u₀) * v₀ by ring]
  exact (abs_add_le _ _).trans (add_le_add
    (by rw [abs_mul]; exact mul_le_mul hu hdv (abs_nonneg _) hMu)
    (by rw [abs_mul]; exact mul_le_mul hdu hv (abs_nonneg _) ((abs_nonneg _).trans hdu)))

private lemma picard_higher_deriv_step {C₁ R δ β : ℝ} {aPos₀ aNeg₀ : ℝ → ℝ}
    {aP aN : ℕ → ℝ → ℝ → ℝ}
    (hC₁ : ∀ τ : ℝ, 0 < τ → ∫ z : ℝ, |deriv (TauCeti.heatKernel τ) z| ≤ C₁ * τ ^ (-1 / 2 : ℝ))
    (hC₁_nonneg : 0 ≤ C₁) (hR_pos : 0 < R) (hδ_nonneg : 0 ≤ δ) (hβ : |β| ≤ 1)
    (hp0_cd : ContDiff ℝ (⊤ : ℕ∞) aPos₀) (hn0_cd : ContDiff ℝ (⊤ : ℕ∞) aNeg₀)
    (h0_bdd : ∀ k : ℕ, ∃ C : ℝ, ∀ x : ℝ,
      |iteratedDeriv k aPos₀ x| ≤ C ∧ |iteratedDeriv k aNeg₀ x| ≤ C)
    (hStepA_ball : ∀ n, IsStripSmooth δ (aP n) ∧ IsStripSmooth δ (aN n) ∧
      InStripBall δ R (aP n) (aN n))
    (haP0 : ∀ t x, aP 0 t x = aPos₀ x) (haN0 : ∀ t x, aN 0 t x = aNeg₀ x)
    (haP_succ : ∀ n t x, aP (n + 1) t x = TauCeti.heatCauchyPotential aPos₀ t x +
      TauCeti.heatDuhamelPotential
        (clampTime hδ_nonneg (picardForcing β (aP n) (velOf (aP n) (aN n)))) t x)
    (haN_succ : ∀ n t x, aN (n + 1) t x = TauCeti.heatCauchyPotential aNeg₀ t x +
      TauCeti.heatDuhamelPotential
        (clampTime hδ_nonneg (picardForcing β (aN n) (velOf (aP n) (aN n)))) t x)
    (hStepA_contr : ∀ n : ℕ, ∀ t ∈ Icc 0 δ,
      (∀ x, |aP (n + 1) t x - aP n t x| ≤ (1 / 2 : ℝ) ^ n * (2 * R) ∧
        |aN (n + 1) t x - aN n t x| ≤ (1 / 2 : ℝ) ^ n * (2 * R)) ∧
      (∫ x, |aP (n + 1) t x - aP n t x|) ≤ (1 / 2 : ℝ) ^ n * (2 * R) ∧
      (∫ x, |aN (n + 1) t x - aN n t x|) ≤ (1 / 2 : ℝ) ^ n * (2 * R) ∧
      (∀ x, |deriv (aP (n + 1) t) x - deriv (aP n t) x| ≤ (1 / 2 : ℝ) ^ n * (2 * R) ∧
        |deriv (aN (n + 1) t) x - deriv (aN n t) x| ≤ (1 / 2 : ℝ) ^ n * (2 * R)) ∧
      (∫ x, |deriv (aP (n + 1) t) x - deriv (aP n t) x|) ≤ (1 / 2 : ℝ) ^ n * (2 * R) ∧
      (∫ x, |deriv (aN (n + 1) t) x - deriv (aN n t) x|) ≤ (1 / 2 : ℝ) ^ n * (2 * R)) :
    ∀ k : ℕ, ∃ (Mk : ℝ) (Dk : ℕ → ℝ), 0 ≤ Mk ∧ (∀ n, 0 ≤ Dk n) ∧ Summable Dk ∧
      (∀ n, ∀ t ∈ Icc 0 δ, ∀ x,
        |iteratedDeriv k (aP n t) x| ≤ Mk ∧ |iteratedDeriv k (aN n t) x| ≤ Mk) ∧
      (∀ n, ∀ t ∈ Icc 0 δ, ∀ x,
        |iteratedDeriv k (aP (n + 1) t) x - iteratedDeriv k (aP n t) x| ≤ Dk n ∧
        |iteratedDeriv k (aN (n + 1) t) x - iteratedDeriv k (aN n t) x| ≤ Dk n) := by
  have h0p_bdd : ∀ j, ∃ C, ∀ x, |iteratedDeriv j aPos₀ x| ≤ C := fun j ↦
    ⟨(h0_bdd j).choose, fun x ↦ ((h0_bdd j).choose_spec x).1⟩
  have h0n_bdd : ∀ j, ∃ C, ∀ x, |iteratedDeriv j aNeg₀ x| ≤ C := fun j ↦
    ⟨(h0_bdd j).choose, fun x ↦ ((h0_bdd j).choose_spec x).2⟩
  have hVn_bdd : ∀ n, ∀ t ∈ Icc 0 δ, ∀ y, |velOf (aP n) (aN n) t y| ≤ 2 * R := fun n t ht y ↦
    velOf_bdd_of_inStripBall (hStepA_ball n).2.2 ht y
  set dL1 : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n * (2 * R)
  have hdL1_0 : ∀ n, 0 ≤ dL1 n := fun _ ↦ by positivity
  have hdL1_S : Summable dL1 := summable_geometric_two.mul_right (2 * R)
  have hVn_diff : ∀ n, ∀ t ∈ Icc 0 δ, ∀ y,
      |velOf (aP (n + 1)) (aN (n + 1)) t y - velOf (aP n) (aN n) t y| ≤ 2 * dL1 n :=
    fun n t ht y ↦ velOf_diff_of_inStripBall (hStepA_ball (n + 1)).1 (hStepA_ball (n + 1)).2.1
      (hStepA_ball n).1 (hStepA_ball n).2.1 (hStepA_ball (n + 1)).2.2 (hStepA_ball n).2.2 ht
      (hStepA_contr n t ht).2.1 (hStepA_contr n t ht).2.2.1 y
  have hfPn_sm : ∀ n, IsStripSmooth δ (picardForcing β (aP n) (velOf (aP n) (aN n))) := fun n ↦
    picardForcing_isStripSmooth_of_inStripBall hδ_nonneg β
      (hStepA_ball n).1 (hStepA_ball n).2.1 (hStepA_ball n).1 (hStepA_ball n).2.2
  have hfNn_sm : ∀ n, IsStripSmooth δ (picardForcing β (aN n) (velOf (aP n) (aN n))) := fun n ↦
    picardForcing_isStripSmooth_of_inStripBall hδ_nonneg β
      (hStepA_ball n).1 (hStepA_ball n).2.1 (hStepA_ball n).2.1 (hStepA_ball n).2.2
  set lam : ℝ := (12 * C₁ * R + 1) ^ 2
  have hlam_pos : 0 < lam := by positivity
  have hsqrt_lam : Real.sqrt lam = 12 * C₁ * R + 1 := Real.sqrt_sq (by positivity)
  have hlam_half : C₁ * (2 * R) * (3 / Real.sqrt lam) ≤ 1 / 2 := by
    rw [hsqrt_lam, show C₁ * (2 * R) * (3 / (12 * C₁ * R + 1)) = (6 * C₁ * R) / (12 * C₁ * R + 1)
      by ring, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      refine ⟨R, dL1, hR_pos.le, hdL1_0, hdL1_S,
        fun n t ht x ↦ by
          simpa [iteratedDeriv_zero] using
            ((inStripBall_iff δ R _ _).mp (hStepA_ball n).2.2 t ht).1 x,
        fun n t ht x ↦ by
          dsimp only [dL1]; simpa [iteratedDeriv_zero] using (hStepA_contr n t ht).1 x⟩
    | succ m =>
      have hih' : ∀ r : ℕ, ∃ (Mr : ℝ) (Dr : ℕ → ℝ), 0 ≤ Mr ∧ (∀ n, 0 ≤ Dr n) ∧ Summable Dr ∧
          (r ≤ m → ∀ n, ∀ t ∈ Icc 0 δ, ∀ x,
            |iteratedDeriv r (aP n t) x| ≤ Mr ∧ |iteratedDeriv r (aN n t) x| ≤ Mr) ∧
          (r ≤ m → ∀ n, ∀ t ∈ Icc 0 δ, ∀ x,
            |iteratedDeriv r (aP (n + 1) t) x - iteratedDeriv r (aP n t) x| ≤ Dr n ∧
            |iteratedDeriv r (aN (n + 1) t) x - iteratedDeriv r (aN n t) x| ≤ Dr n) := by
        intro r
        by_cases hr : r ≤ m
        · obtain ⟨Mr, Dr, hMr, hDr0, hDrS, hM, hD⟩ := ih r (Nat.lt_succ_of_le hr)
          exact ⟨Mr, Dr, hMr, hDr0, hDrS, fun _ ↦ hM, fun _ ↦ hD⟩
        · exact ⟨0, fun _ ↦ 0, le_rfl, fun _ ↦ le_rfl, summable_zero,
            fun h ↦ (hr h).elim, fun h ↦ (hr h).elim⟩
      choose M_low D_low hM_low0 hD_low0 hD_lowS hM_low hD_low using hih'
      let B_low : ℝ := (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * M_low i * M_low (m - i)) +
        ∑ j ∈ Finset.range m, (m.choose (j + 1) : ℝ) * (2 * M_low j) * M_low (m - j)
      have hB_low0 : 0 ≤ B_low :=
        add_nonneg (Finset.sum_nonneg fun i _ ↦
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM_low0 i)) (hM_low0 (m - i)))
          (Finset.sum_nonneg fun j _ ↦
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (hM_low0 j)))
              (hM_low0 (m - j)))
      let b_low : ℕ → ℝ := fun n ↦
        (∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * (M_low i * D_low (m - i) n + D_low i n * M_low (m - i))) +
        ∑ j ∈ Finset.range m, (m.choose (j + 1) : ℝ) *
          (2 * M_low j * D_low (m - j) n + 2 * D_low j n * M_low (m - j))
      have hb_low0 : ∀ n, 0 ≤ b_low n := fun n ↦
        add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
            (add_nonneg (mul_nonneg (hM_low0 i) (hD_low0 (m - i) n))
              (mul_nonneg (hD_low0 i n) (hM_low0 (m - i)))))
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _)
            (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hM_low0 j)) (hD_low0 (m - j) n))
              (mul_nonneg (mul_nonneg (by norm_num) (hD_low0 j n)) (hM_low0 (m - j)))))
      have hb_lowS : Summable b_low :=
        Summable.add (summable_sum fun i _ ↦
            (((hD_lowS (m - i)).mul_left _).add ((hD_lowS i).mul_right _)).mul_left _)
          (summable_sum fun j _ ↦ (((hD_lowS (m - j)).mul_left _).add
            (((hD_lowS j).mul_left _).mul_right _)).mul_left _)
      have hlow_bdd : ∀ n, ∀ t ∈ Icc 0 δ, ∀ x,
          |lowerForcing β m (aP n) (aN n) (aP n) t x| ≤ B_low ∧
          |lowerForcing β m (aP n) (aN n) (aN n) t x| ≤ B_low := by
        have hgen : ∀ (n : ℕ) (a : ℝ → ℝ → ℝ),
            (∀ r ≤ m, ∀ t ∈ Icc 0 δ, ∀ x, |iteratedDeriv r (a t) x| ≤ M_low r) →
            ∀ t ∈ Icc 0 δ, ∀ x, |lowerForcing β m (aP n) (aN n) a t x| ≤ B_low := by
          intro n a ha t ht x; rw [lowerForcing_def]
          have h1 : |∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * iteratedDeriv i (a t) x * iteratedDeriv (m - i) (a t) x| ≤
              ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * M_low i * M_low (m - i) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (ha i him t ht x) (Nat.cast_nonneg _))
              (ha (m - i) (Nat.sub_le m i) t ht x) (abs_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (hM_low0 i))
          have h2 : |β * ∑ j ∈ Finset.range m, (m.choose (j + 1) : ℝ) *
              (iteratedDeriv j (aP n t) x + iteratedDeriv j (aN n t) x) *
              iteratedDeriv (m - j) (a t) x| ≤
              ∑ j ∈ Finset.range m, (m.choose (j + 1) : ℝ) * (2 * M_low j) * M_low (m - j) := by
            rw [abs_mul]
            refine (mul_le_of_le_one_left (abs_nonneg _) hβ).trans
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_))
            have hjm : j ≤ m := (Finset.mem_range.mp hj).le
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hs : |iteratedDeriv j (aP n t) x + iteratedDeriv j (aN n t) x| ≤ 2 * M_low j := by
              linarith [abs_add_le (iteratedDeriv j (aP n t) x) (iteratedDeriv j (aN n t) x),
                (hM_low j hjm n t ht x).1, (hM_low j hjm n t ht x).2]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
              (ha (m - j) (Nat.sub_le m j) t ht x) (abs_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (hM_low0 j)))
          exact (abs_sub _ _).trans (add_le_add h1 h2)
        intro n t ht x
        exact ⟨hgen n (aP n) (fun r hr t' ht' x' ↦ (hM_low r hr n t' ht' x').1) t ht x,
          hgen n (aN n) (fun r hr t' ht' x' ↦ (hM_low r hr n t' ht' x').2) t ht x⟩
      have hlow_diff : ∀ n, ∀ t ∈ Icc 0 δ, ∀ x,
          |lowerForcing β m (aP (n + 1)) (aN (n + 1)) (aP (n + 1)) t x -
              lowerForcing β m (aP n) (aN n) (aP n) t x| ≤ b_low n ∧
          |lowerForcing β m (aP (n + 1)) (aN (n + 1)) (aN (n + 1)) t x -
              lowerForcing β m (aP n) (aN n) (aN n) t x| ≤ b_low n := by
        have hgen : ∀ (n : ℕ) (a₁ a₀ : ℝ → ℝ → ℝ),
            (∀ r ≤ m, ∀ t ∈ Icc 0 δ, ∀ x, |iteratedDeriv r (a₁ t) x| ≤ M_low r ∧
              |iteratedDeriv r (a₀ t) x| ≤ M_low r) →
            (∀ r ≤ m, ∀ t ∈ Icc 0 δ, ∀ x,
              |iteratedDeriv r (a₁ t) x - iteratedDeriv r (a₀ t) x| ≤ D_low r n) →
            ∀ t ∈ Icc 0 δ, ∀ x,
              |lowerForcing β m (aP (n + 1)) (aN (n + 1)) a₁ t x -
                  lowerForcing β m (aP n) (aN n) a₀ t x| ≤ b_low n := by
          intro n a₁ a₀ haM haD t ht x; simp only [lowerForcing_def]
          rw [show ∀ p₁ q₁ p₀ q₀ : ℝ,
            (p₁ - β * q₁) - (p₀ - β * q₀) = (p₁ - p₀) - β * (q₁ - q₀) from fun _ _ _ _ ↦ by ring]
          have h1 : |(∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * iteratedDeriv i (a₁ t) x * iteratedDeriv (m - i) (a₁ t) x) -
              ∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * iteratedDeriv i (a₀ t) x * iteratedDeriv (m - i) (a₀ t) x| ≤
              ∑ i ∈ Finset.range (m + 1),
                (m.choose i : ℝ) * (M_low i * D_low (m - i) n + D_low i n * M_low (m - i)) := by
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [show ∀ c u₁ v₁ u₀ v₀ : ℝ, c * u₁ * v₁ - c * u₀ * v₀ = c * (u₁ * v₁ - u₀ * v₀) by
              intros; ring, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (abs_mul_sub_mul_le (haM i him t ht x).1
              (haM (m - i) (Nat.sub_le m i) t ht x).2 (haD i him t ht x)
              (haD (m - i) (Nat.sub_le m i) t ht x) (hM_low0 i)) (Nat.cast_nonneg _)
          have h2 : |β * ((∑ j ∈ Finset.range m, (m.choose (j + 1) : ℝ) *
              (iteratedDeriv j (aP (n + 1) t) x + iteratedDeriv j (aN (n + 1) t) x) *
                iteratedDeriv (m - j) (a₁ t) x) -
              ∑ j ∈ Finset.range m, (m.choose (j + 1) : ℝ) *
              (iteratedDeriv j (aP n t) x + iteratedDeriv j (aN n t) x) *
                iteratedDeriv (m - j) (a₀ t) x)| ≤
              ∑ j ∈ Finset.range m, (m.choose (j + 1) : ℝ) *
                (2 * M_low j * D_low (m - j) n + 2 * D_low j n * M_low (m - j)) := by
            rw [abs_mul, ← Finset.sum_sub_distrib]
            refine (mul_le_of_le_one_left (abs_nonneg _) hβ).trans
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_))
            have hjm : j ≤ m := (Finset.mem_range.mp hj).le
            rw [show ∀ c u₁ v₁ u₀ v₀ : ℝ, c * u₁ * v₁ - c * u₀ * v₀ = c * (u₁ * v₁ - u₀ * v₀) by
              intros; ring, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hsu : |iteratedDeriv j (aP (n + 1) t) x + iteratedDeriv j (aN (n + 1) t) x| ≤
                2 * M_low j := by
              linarith [abs_add_le (iteratedDeriv j (aP (n + 1) t) x)
                  (iteratedDeriv j (aN (n + 1) t) x),
                (hM_low j hjm (n + 1) t ht x).1, (hM_low j hjm (n + 1) t ht x).2]
            have hsdu : |(iteratedDeriv j (aP (n + 1) t) x + iteratedDeriv j (aN (n + 1) t) x) -
                (iteratedDeriv j (aP n t) x + iteratedDeriv j (aN n t) x)| ≤ 2 * D_low j n := by
              rw [show ∀ p1 n1 p0 n0 : ℝ, (p1 + n1) - (p0 + n0) = (p1 - p0) + (n1 - n0) by
                intros; ring]
              linarith [abs_add_le
                  (iteratedDeriv j (aP (n + 1) t) x - iteratedDeriv j (aP n t) x)
                  (iteratedDeriv j (aN (n + 1) t) x - iteratedDeriv j (aN n t) x),
                (hD_low j hjm n t ht x).1, (hD_low j hjm n t ht x).2]
            exact mul_le_mul_of_nonneg_left (abs_mul_sub_mul_le hsu
              (haM (m - j) (Nat.sub_le m j) t ht x).2 hsdu
              (haD (m - j) (Nat.sub_le m j) t ht x) (by linarith [hM_low0 j])) (Nat.cast_nonneg _)
          exact (abs_sub _ _).trans (add_le_add h1 h2)
        intro n t ht x
        exact ⟨hgen n (aP (n + 1)) (aP n)
            (fun r hr t' ht' x' ↦ ⟨(hM_low r hr (n + 1) t' ht' x').1, (hM_low r hr n t' ht' x').1⟩)
            (fun r hr t' ht' x' ↦ (hD_low r hr n t' ht' x').1) t ht x,
          hgen n (aN (n + 1)) (aN n)
            (fun r hr t' ht' x' ↦ ⟨(hM_low r hr (n + 1) t' ht' x').2, (hM_low r hr n t' ht' x').2⟩)
            (fun r hr t' ht' x' ↦ (hD_low r hr n t' ht' x').2) t ht x⟩
      obtain ⟨C0_raw, hC0_raw⟩ := h0_bdd (m + 1)
      set C0 : ℝ := max C0_raw 0
      have hC0 : ∀ x, |iteratedDeriv (m + 1) aPos₀ x| ≤ C0 ∧ |iteratedDeriv (m + 1) aNeg₀ x| ≤ C0 :=
        fun x ↦ ⟨(hC0_raw x).1.trans (le_max_left _ _), (hC0_raw x).2.trans (le_max_left _ _)⟩
      set U : ℝ := 2 * (C0 + 2 * C₁ * B_low * Real.sqrt δ)
      have hU0 : 0 ≤ U := by positivity
      have hU_exp : ∀ n, ∀ t ∈ Icc 0 δ, ∀ x,
          |iteratedDeriv (m + 1) (aP n t) x| ≤ U * Real.exp (lam * t) ∧
          |iteratedDeriv (m + 1) (aN n t) x| ≤ U * Real.exp (lam * t) := by
        intro n; induction n with
        | zero =>
          intro t ht x
          have hexp1 : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (mul_nonneg hlam_pos.le ht.1)
          have hC0_le : C0 ≤ U * Real.exp (lam * t) := by
            have h1 : C0 ≤ U := by
              dsimp only [U]; linarith [show 0 ≤ 2 * C₁ * B_low * Real.sqrt δ by positivity]
            calc C0 ≤ U := h1
              _ = U * 1 := (mul_one U).symm
              _ ≤ U * Real.exp (lam * t) := mul_le_mul (le_refl U) hexp1 zero_le_one hU0
          rw [funext (haP0 t), funext (haN0 t)]
          exact ⟨(hC0 x).1.trans hC0_le, (hC0 x).2.trans hC0_le⟩
        | succ n ihn =>
          have hch_U : ∀ {g₀ : ℝ → ℝ} {a_u : ℝ → ℝ → ℝ},
              ContDiff ℝ (⊤ : ℕ∞) g₀ → (∀ j, ∃ C, ∀ x, |iteratedDeriv j g₀ x| ≤ C) →
              (∀ x, |iteratedDeriv (m + 1) g₀ x| ≤ C0) → IsStripSmooth δ a_u →
              IsStripSmooth δ (picardForcing β a_u (velOf (aP n) (aN n))) →
              (∀ s ∈ Icc 0 δ, ∀ y, |iteratedDeriv (m + 1) (a_u s) y| ≤ U * Real.exp (lam * s)) →
              (∀ s ∈ Icc 0 δ, ∀ y, |lowerForcing β m (aP n) (aN n) a_u s y| ≤ B_low) →
              ∀ {w : ℝ → ℝ → ℝ},
              (∀ t x, w t x = TauCeti.heatCauchyPotential g₀ t x + TauCeti.heatDuhamelPotential
                (clampTime hδ_nonneg (picardForcing β a_u (velOf (aP n) (aN n)))) t x) →
              ∀ t ∈ Icc 0 δ, ∀ x, |iteratedDeriv (m + 1) (w t) x| ≤ U * Real.exp (lam * t) := by
            intro g₀ a_u hg₀_cd hg₀_bdd hg₀_C0 ha_sm hf_sm ha_U hlow_u w hw_eq t ht x
            rw [show w t = fun y ↦ TauCeti.heatCauchyPotential g₀ t y + TauCeti.heatDuhamelPotential
                (clampTime hδ_nonneg (picardForcing β a_u (velOf (aP n) (aN n)))) t y from
              funext (hw_eq t), congrFun (iteratedDeriv_succ_heatCauchy_add_duhamel hδ_nonneg hg₀_cd
              hg₀_bdd hf_sm m ht) x]
            have h1 : |TauCeti.heatCauchyPotential (iteratedDeriv (m + 1) g₀) t x| ≤ C0 := by
              simpa [Real.norm_eq_abs] using TauCeti.norm_heatCauchyPotential_le (E := ℝ)
                (g := iteratedDeriv (m + 1) g₀) (M := C0)
                (fun y ↦ by rw [Real.norm_eq_abs]; exact hg₀_C0 y) t x
            have hfp := clampTime_isStripSmooth_props hδ_nonneg hf_sm
            obtain ⟨M_fm, hM_fm⟩ := hfp.2.2 m
            have hfm_exp : ∀ s ∈ Ioo 0 t, ∀ y, |iteratedDeriv m
                (clampTime hδ_nonneg (picardForcing β a_u (velOf (aP n) (aN n))) s) y| ≤
                (2 * R * U) * Real.exp (lam * s) + B_low := fun s hs y ↦ by
              have hs_mem : s ∈ Icc 0 δ := ⟨hs.1.le, hs.2.le.trans ht.2⟩
              have hcl : clampTime hδ_nonneg (picardForcing β a_u (velOf (aP n) (aN n))) s =
                  picardForcing β a_u (velOf (aP n) (aN n)) s :=
                funext fun z ↦ clampTime_eq_of_mem hδ_nonneg _ hs_mem z
              rw [hcl, iteratedDeriv_picardForcing_eq
                (((isStripSmooth_iff δ _).mp (hStepA_ball n).1).1 s hs_mem)
                (((isStripSmooth_iff δ _).mp (hStepA_ball n).2.1).1 s hs_mem)
                (((isStripSmooth_iff δ _).mp ha_sm).1 s hs_mem) m y]
              have hβV : |β| * |velOf (aP n) (aN n) s y| ≤ 2 * R :=
                (mul_le_mul hβ (hVn_bdd n s hs_mem y) (abs_nonneg _) zero_le_one).trans
                  (one_mul _).le
              have ht1 : |-(β * velOf (aP n) (aN n) s y * iteratedDeriv (m + 1) (a_u s) y)| ≤
                  (2 * R * U) * Real.exp (lam * s) := by
                rw [abs_neg, abs_mul, abs_mul]
                exact (mul_le_mul hβV (ha_U s hs_mem y) (abs_nonneg _) (by positivity)).trans
                  (by ring_nf; rfl)
              exact (abs_add_le _ _).trans (add_le_add ht1 (hlow_u s hs_mem y))
            have h2 := abs_deriv_heatDuhamelPotential_le_exp hC₁ hC₁_nonneg (by positivity)
              hB_low0 hlam_pos ht.1 (hfp.2.1 m) hM_fm hfm_exp x
            have hA_le : C₁ * (2 * R * U) * (3 / Real.sqrt lam) * Real.exp (lam * t) ≤
                (1 / 2 : ℝ) * U * Real.exp (lam * t) := by
              rw [show C₁ * (2 * R * U) * (3 / Real.sqrt lam) * Real.exp (lam * t) =
                (C₁ * (2 * R) * (3 / Real.sqrt lam)) * (U * Real.exp (lam * t)) by ring]
              have := mul_le_mul_of_nonneg_right hlam_half (show 0 ≤ U * Real.exp (lam * t) by
                positivity)
              linarith
            have hB_le : 2 * C₁ * B_low * Real.sqrt t ≤ 2 * C₁ * B_low * Real.sqrt δ :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) (by positivity)
            have hexp1 : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (mul_nonneg hlam_pos.le ht.1)
            have hC0B : C0 + 2 * C₁ * B_low * Real.sqrt δ ≤
                (1 / 2 : ℝ) * U * Real.exp (lam * t) := by
              rw [show C0 + 2 * C₁ * B_low * Real.sqrt δ = (1 / 2 : ℝ) * U by dsimp only [U]; ring]
              nlinarith
            linarith [(abs_add_le _ _).trans (add_le_add h1 h2)]
          intro t ht x
          exact ⟨hch_U hp0_cd h0p_bdd (fun y ↦ (hC0 y).1) (hStepA_ball n).1 (hfPn_sm n)
              (fun s hs y ↦ (ihn s hs y).1) (fun s hs y ↦ (hlow_bdd n s hs y).1)
              (haP_succ n) t ht x,
            hch_U hn0_cd h0n_bdd (fun y ↦ (hC0 y).2) (hStepA_ball n).2.1 (hfNn_sm n)
              (fun s hs y ↦ (ihn s hs y).2) (fun s hs y ↦ (hlow_bdd n s hs y).2)
              (haN_succ n) t ht x⟩
      set M_succ : ℝ := U * Real.exp (lam * δ)
      have hM_succ0 : 0 ≤ M_succ := by positivity
      have hM_succ : ∀ n, ∀ t ∈ Icc 0 δ, ∀ x, |iteratedDeriv (m + 1) (aP n t) x| ≤ M_succ ∧
          |iteratedDeriv (m + 1) (aN n t) x| ≤ M_succ := fun n t ht x ↦ by
        have hU_le : U * Real.exp (lam * t) ≤ M_succ := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam_pos.le)) hU0
        exact ⟨(hU_exp n t ht x).1.trans hU_le, (hU_exp n t ht x).2.trans hU_le⟩
      let b_step : ℕ → ℝ := fun n ↦ 2 * C₁ * (2 * M_succ * dL1 n + b_low n) * Real.sqrt δ
      have hb_step0 : ∀ n, 0 ≤ b_step n := fun n ↦ by
        dsimp only [b_step]; have := hdL1_0 n; have := hb_low0 n; positivity
      have hb_stepS : Summable b_step :=
        (((hdL1_S.mul_left (2 * M_succ)).add hb_lowS).mul_left (2 * C₁)).mul_right (Real.sqrt δ)
      let W : ℕ → ℝ := Nat.rec (2 * M_succ) (fun n w ↦ (1 / 2 : ℝ) * w + b_step n)
      have hW0 : 0 ≤ W 0 := by change 0 ≤ 2 * M_succ; positivity
      have hW_rec : ∀ n, W (n + 1) = (1 / 2 : ℝ) * W n + b_step n := fun _ ↦ rfl
      have hW_nonneg : ∀ n, 0 ≤ W n := fun n ↦ by
        induction n with | zero => exact hW0 | succ n ih => rw [hW_rec]; linarith [hb_step0 n]
      have hW_sum : Summable W := summable_of_half_rec hW0 hb_step0 hb_stepS hW_rec
      have hW_exp : ∀ n, ∀ t ∈ Icc 0 δ, ∀ x,
          |iteratedDeriv (m + 1) (aP (n + 1) t) x - iteratedDeriv (m + 1) (aP n t) x| ≤
            W n * Real.exp (lam * t) ∧
          |iteratedDeriv (m + 1) (aN (n + 1) t) x - iteratedDeriv (m + 1) (aN n t) x| ≤
            W n * Real.exp (lam * t) := by
        intro n; induction n with
        | zero =>
          intro t ht x
          have hexp1 : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (mul_nonneg hlam_pos.le ht.1)
          have hW0_le : 2 * M_succ ≤ W 0 * Real.exp (lam * t) := by
            change 2 * M_succ ≤ (2 * M_succ) * Real.exp (lam * t); nlinarith
          have hp01 : |iteratedDeriv (m + 1) (aP 1 t) x - iteratedDeriv (m + 1) (aP 0 t) x| ≤
              2 * M_succ :=
            (abs_sub _ _).trans (by linarith [(hM_succ 1 t ht x).1, (hM_succ 0 t ht x).1])
          have hn01 : |iteratedDeriv (m + 1) (aN 1 t) x - iteratedDeriv (m + 1) (aN 0 t) x| ≤
              2 * M_succ :=
            (abs_sub _ _).trans (by linarith [(hM_succ 1 t ht x).2, (hM_succ 0 t ht x).2])
          exact ⟨hp01.trans hW0_le, hn01.trans hW0_le⟩
        | succ n ihn =>
          have hch_W : ∀ {g₀ : ℝ → ℝ} {a₁ a₀ : ℝ → ℝ → ℝ},
              ContDiff ℝ (⊤ : ℕ∞) g₀ → (∀ j, ∃ C, ∀ x, |iteratedDeriv j g₀ x| ≤ C) →
              IsStripSmooth δ a₁ → IsStripSmooth δ a₀ →
              IsStripSmooth δ (picardForcing β a₁ (velOf (aP (n + 1)) (aN (n + 1)))) →
              IsStripSmooth δ (picardForcing β a₀ (velOf (aP n) (aN n))) →
              (∀ s ∈ Icc 0 δ, ∀ y, |iteratedDeriv (m + 1) (a₀ s) y| ≤ M_succ) →
              (∀ s ∈ Icc 0 δ, ∀ y, |iteratedDeriv (m + 1) (a₁ s) y -
                iteratedDeriv (m + 1) (a₀ s) y| ≤ W n * Real.exp (lam * s)) →
              (∀ s ∈ Icc 0 δ, ∀ y, |lowerForcing β m (aP (n + 1)) (aN (n + 1)) a₁ s y -
                lowerForcing β m (aP n) (aN n) a₀ s y| ≤ b_low n) →
              ∀ {w₁ w₀ : ℝ → ℝ → ℝ},
              (∀ t x, w₁ t x = TauCeti.heatCauchyPotential g₀ t x + TauCeti.heatDuhamelPotential
                (clampTime hδ_nonneg (picardForcing β a₁ (velOf (aP (n + 1)) (aN (n + 1)))))
                t x) →
              (∀ t x, w₀ t x = TauCeti.heatCauchyPotential g₀ t x + TauCeti.heatDuhamelPotential
                (clampTime hδ_nonneg (picardForcing β a₀ (velOf (aP n) (aN n)))) t x) →
              ∀ t ∈ Icc 0 δ, ∀ x, |iteratedDeriv (m + 1) (w₁ t) x -
                iteratedDeriv (m + 1) (w₀ t) x| ≤ W (n + 1) * Real.exp (lam * t) := by
            intro g₀ a₁ a₀ hg₀_cd hg₀_bdd ha₁_sm ha₀_sm hf₁_sm hf₀_sm ha₀_M ha_W hlow_W
              w₁ w₀ hw₁_eq hw₀_eq t ht x
            rw [show w₁ t = fun y ↦ TauCeti.heatCauchyPotential g₀ t y +
                TauCeti.heatDuhamelPotential (clampTime hδ_nonneg
                  (picardForcing β a₁ (velOf (aP (n + 1)) (aN (n + 1))))) t y from
              funext (hw₁_eq t),
              show w₀ t = fun y ↦ TauCeti.heatCauchyPotential g₀ t y +
                TauCeti.heatDuhamelPotential (clampTime hδ_nonneg
                  (picardForcing β a₀ (velOf (aP n) (aN n)))) t y from funext (hw₀_eq t),
              congrFun (iteratedDeriv_succ_duhamel_sub hδ_nonneg hg₀_cd hg₀_bdd
                hf₁_sm hf₀_sm m ht) x]
            have hfp₁ := clampTime_isStripSmooth_props hδ_nonneg hf₁_sm
            have hfp₀ := clampTime_isStripSmooth_props hδ_nonneg hf₀_sm
            obtain ⟨M₁, hM₁⟩ := hfp₁.2.2 m; obtain ⟨M₀, hM₀⟩ := hfp₀.2.2 m
            have hdiff_exp : ∀ s ∈ Ioo 0 t, ∀ y, |iteratedDeriv m
                (clampTime hδ_nonneg (picardForcing β a₁ (velOf (aP (n + 1)) (aN (n + 1)))) s) y -
                iteratedDeriv m
                  (clampTime hδ_nonneg (picardForcing β a₀ (velOf (aP n) (aN n))) s) y| ≤
                  (2 * R * W n) * Real.exp (lam * s) + (2 * M_succ * dL1 n + b_low n) :=
              fun s hs y ↦ by
                have hs_mem : s ∈ Icc 0 δ := ⟨hs.1.le, hs.2.le.trans ht.2⟩
                have hcl₁ : clampTime hδ_nonneg
                    (picardForcing β a₁ (velOf (aP (n + 1)) (aN (n + 1)))) s =
                    picardForcing β a₁ (velOf (aP (n + 1)) (aN (n + 1))) s :=
                  funext fun z ↦ clampTime_eq_of_mem hδ_nonneg _ hs_mem z
                have hcl₀ : clampTime hδ_nonneg (picardForcing β a₀ (velOf (aP n) (aN n))) s =
                    picardForcing β a₀ (velOf (aP n) (aN n)) s :=
                  funext fun z ↦ clampTime_eq_of_mem hδ_nonneg _ hs_mem z
                rw [hcl₁, hcl₀,
                  iteratedDeriv_picardForcing_eq
                    (((isStripSmooth_iff δ _).mp (hStepA_ball (n + 1)).1).1 s hs_mem)
                    (((isStripSmooth_iff δ _).mp (hStepA_ball (n + 1)).2.1).1 s hs_mem)
                    (((isStripSmooth_iff δ _).mp ha₁_sm).1 s hs_mem) m y,
                  iteratedDeriv_picardForcing_eq
                    (((isStripSmooth_iff δ _).mp (hStepA_ball n).1).1 s hs_mem)
                    (((isStripSmooth_iff δ _).mp (hStepA_ball n).2.1).1 s hs_mem)
                    (((isStripSmooth_iff δ _).mp ha₀_sm).1 s hs_mem) m y]
                set V₁ := velOf (aP (n + 1)) (aN (n + 1)) s y
                set V₀ := velOf (aP n) (aN n) s y
                set D₁ := iteratedDeriv (m + 1) (a₁ s) y
                set D₀ := iteratedDeriv (m + 1) (a₀ s) y
                set L₁ := lowerForcing β m (aP (n + 1)) (aN (n + 1)) a₁ s y
                set L₀ := lowerForcing β m (aP n) (aN n) a₀ s y
                rw [show -(β * V₁ * D₁) + L₁ - (-(β * V₀ * D₀) + L₀) =
                    (-β * V₁ * (D₁ - D₀) - β * (V₁ - V₀) * D₀) + (L₁ - L₀) by ring]
                have hβV : |β| * |V₁| ≤ 2 * R :=
                  (mul_le_mul hβ (hVn_bdd (n + 1) s hs_mem y) (abs_nonneg _) zero_le_one).trans
                    (one_mul _).le
                have ht1 : |-β * V₁ * (D₁ - D₀)| ≤ (2 * R * W n) * Real.exp (lam * s) := by
                  rw [abs_mul, abs_mul, abs_neg]
                  exact (mul_le_mul hβV (ha_W s hs_mem y) (abs_nonneg _) (by positivity)).trans
                    (by ring_nf; rfl)
                have hβdV : |β| * |V₁ - V₀| ≤ 2 * dL1 n :=
                  (mul_le_mul hβ (hVn_diff n s hs_mem y) (abs_nonneg _) zero_le_one).trans
                    (one_mul _).le
                have ht2 : |β * (V₁ - V₀) * D₀| ≤ 2 * M_succ * dL1 n := by
                  rw [abs_mul, abs_mul]
                  exact (mul_le_mul hβdV (ha₀_M s hs_mem y) (abs_nonneg _) (by positivity)).trans
                    (by ring_nf; rfl)
                linarith [(abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
                  (add_le_add ht1 ht2)) (hlow_W s hs_mem y))]
            have hdiff_cont : Continuous (Function.uncurry fun s y ↦
                iteratedDeriv m
                  (clampTime hδ_nonneg (picardForcing β a₁ (velOf (aP (n + 1)) (aN (n + 1)))) s) y -
                iteratedDeriv m
                  (clampTime hδ_nonneg (picardForcing β a₀ (velOf (aP n) (aN n))) s) y) :=
              (hfp₁.2.1 m).sub (hfp₀.2.1 m)
            have hbound := abs_deriv_heatDuhamelPotential_le_exp hC₁ hC₁_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) hR_pos.le) (hW_nonneg n))
              (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM_succ0) (hdL1_0 n)) (hb_low0 n))
              hlam_pos ht.1 hdiff_cont
              (fun s y ↦ (abs_sub _ _).trans (add_le_add (hM₁ s y) (hM₀ s y))) hdiff_exp x
            have hA_le : C₁ * (2 * R * W n) * (3 / Real.sqrt lam) * Real.exp (lam * t) ≤
                (1 / 2 : ℝ) * W n * Real.exp (lam * t) := by
              rw [show C₁ * (2 * R * W n) * (3 / Real.sqrt lam) * Real.exp (lam * t) =
                (C₁ * (2 * R) * (3 / Real.sqrt lam)) * (W n * Real.exp (lam * t)) by ring]
              have := mul_le_mul_of_nonneg_right hlam_half
                (mul_nonneg (hW_nonneg n) (Real.exp_pos (lam * t)).le)
              linarith
            have hB_le : 2 * C₁ * (2 * M_succ * dL1 n + b_low n) * Real.sqrt t ≤
                b_step n * Real.exp (lam * t) := by
              have hsqrt : 2 * C₁ * (2 * M_succ * dL1 n + b_low n) * Real.sqrt t ≤ b_step n := by
                dsimp only [b_step]
                exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) (by
                  have := hdL1_0 n; have := hb_low0 n; positivity)
              have hexp1 : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (mul_nonneg hlam_pos.le ht.1)
              have hb0 := hb_step0 n; nlinarith
            rw [hW_rec]; linarith
          intro t ht x
          exact ⟨hch_W hp0_cd h0p_bdd (hStepA_ball (n + 1)).1 (hStepA_ball n).1
              (hfPn_sm (n + 1)) (hfPn_sm n) (fun s hs y ↦ (hM_succ n s hs y).1)
              (fun s hs y ↦ (ihn s hs y).1) (fun s hs y ↦ (hlow_diff n s hs y).1)
              (haP_succ (n + 1)) (haP_succ n) t ht x,
            hch_W hn0_cd h0n_bdd (hStepA_ball (n + 1)).2.1 (hStepA_ball n).2.1
              (hfNn_sm (n + 1)) (hfNn_sm n) (fun s hs y ↦ (hM_succ n s hs y).2)
              (fun s hs y ↦ (ihn s hs y).2) (fun s hs y ↦ (hlow_diff n s hs y).2)
              (haN_succ (n + 1)) (haN_succ n) t ht x⟩
      refine ⟨M_succ, fun n ↦ W n * Real.exp (lam * δ), hM_succ0,
        fun n ↦ mul_nonneg (hW_nonneg n) (Real.exp_pos _).le,
        hW_sum.mul_right _, hM_succ, fun n t ht x ↦ ?_⟩
      have hW_le : W n * Real.exp (lam * t) ≤ W n * Real.exp (lam * δ) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam_pos.le)) (hW_nonneg n)
      exact ⟨(hW_exp n t ht x).1.trans hW_le, (hW_exp n t ht x).2.trans hW_le⟩

/-- Uniform `W^{1,1} ∩ W^{1,\infty}` ball, geometric `L¹` contraction, and all-order spatial
derivative convergence estimates for the clamped unit-viscosity Picard sequence on `[0, δ]`, with
`δ > 0` depending only on `B₀`. -/
theorem exists_picard_iterates_convergent {B₀ β : ℝ} (hB₀ : 0 < B₀) (hβ : |β| ≤ 1) :
    ∃ (δ R : ℝ) (hδ : 0 < δ), 0 < R ∧
      ∀ {aPos₀ aNeg₀ : ℝ → ℝ},
        ContDiff ℝ (⊤ : ℕ∞) aPos₀ → ContDiff ℝ (⊤ : ℕ∞) aNeg₀ →
        Integrable aPos₀ → Integrable aNeg₀ →
        Integrable (deriv aPos₀) → Integrable (deriv aNeg₀) →
        (∀ k : ℕ, ∃ C : ℝ, ∀ x : ℝ,
          |iteratedDeriv k aPos₀ x| ≤ C ∧ |iteratedDeriv k aNeg₀ x| ≤ C) →
        (∀ x, |aPos₀ x| ≤ B₀ ∧ |aNeg₀ x| ≤ B₀) →
        (∫ x, |aPos₀ x|) ≤ B₀ → (∫ x, |aNeg₀ x|) ≤ B₀ →
        (∀ x, |deriv aPos₀ x| ≤ B₀ ∧ |deriv aNeg₀ x| ≤ B₀) →
        (∫ x, |deriv aPos₀ x|) ≤ B₀ → (∫ x, |deriv aNeg₀ x|) ≤ B₀ →
        ∃ (aP aN : ℕ → ℝ → ℝ → ℝ),
          (∀ n, IsStripSmooth δ (aP n) ∧ IsStripSmooth δ (aN n) ∧
            InStripBall δ R (aP n) (aN n)) ∧
          (∀ x, aP 0 0 x = aPos₀ x ∧ aN 0 0 x = aNeg₀ x) ∧
          (∀ n, ∀ t ∈ Icc 0 δ, ∀ k : ℕ,
            iteratedDeriv k (aP (n + 1) t) = (fun x ↦
              TauCeti.heatCauchyPotential (iteratedDeriv k aPos₀) t x +
              TauCeti.heatDuhamelPotential (fun s ↦
                iteratedDeriv k (clampTime (le_of_lt hδ)
                  (picardForcing β (aP n) (velOf (aP n) (aN n))) s)) t x) ∧
            iteratedDeriv k (aN (n + 1) t) = (fun x ↦
              TauCeti.heatCauchyPotential (iteratedDeriv k aNeg₀) t x +
              TauCeti.heatDuhamelPotential (fun s ↦
                iteratedDeriv k (clampTime (le_of_lt hδ)
                  (picardForcing β (aN n) (velOf (aP n) (aN n))) s)) t x)) ∧
          (∀ n, ∀ t ∈ Icc 0 δ,
            (∫ x, |aP (n + 1) t x - aP n t x|) ≤ (1 / 2 : ℝ) ^ n * (2 * R) ∧
            (∫ x, |aN (n + 1) t x - aN n t x|) ≤ (1 / 2 : ℝ) ^ n * (2 * R)) ∧
          (∀ k : ℕ, ∃ (Mk : ℝ) (Dk : ℕ → ℝ),
            0 ≤ Mk ∧ (∀ n, 0 ≤ Dk n) ∧ Summable Dk ∧
            (∀ n, ∀ t ∈ Icc 0 δ, ∀ x,
              |iteratedDeriv k (aP n t) x| ≤ Mk ∧ |iteratedDeriv k (aN n t) x| ≤ Mk) ∧
            (∀ n, ∀ t ∈ Icc 0 δ, ∀ x,
              |iteratedDeriv k (aP (n + 1) t) x - iteratedDeriv k (aP n t) x| ≤ Dk n ∧
              |iteratedDeriv k (aN (n + 1) t) x - iteratedDeriv k (aN n t) x| ≤ Dk n)) := by
  obtain ⟨C₁, hC₁_ge1, hC₁⟩ := exists_heatKernelDerivConst
  have hC₁_nonneg : 0 ≤ C₁ := by linarith
  have hC₁_ne : C₁ ≠ 0 := (by linarith : 0 < C₁).ne'
  set R : ℝ := 2 * B₀ + 2
  have hR_pos : 0 < R := by linarith
  have hBR : B₀ ≤ R := by dsimp only [R]; linarith
  set denom : ℝ := 24 * C₁ * R ^ 2
  have hdenom_ge : 1 ≤ denom := by
    have hR2 : 4 ≤ R ^ 2 := by nlinarith
    dsimp only [denom]; nlinarith
  have hdenom_pos : 0 < denom := by linarith
  set δ : ℝ := denom⁻¹ ^ 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_nonneg : 0 ≤ δ := hδ_pos.le
  have hsqrtδ : Real.sqrt δ = denom⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hdenom_pos.le)
  have hδ_le_sqrt : δ ≤ Real.sqrt δ := by
    rw [hsqrtδ]; dsimp only [δ]; rw [sq]
    have hinv_le1 : denom⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hdenom_ge
    nlinarith [inv_nonneg.mpr hdenom_pos.le]
  have hstep_ball : 6 * C₁ * R ^ 2 * Real.sqrt δ ≤ 1 := by
    rw [hsqrtδ]; have h1 : 6 * C₁ * R ^ 2 * denom⁻¹ = 1 / 4 := by
      dsimp only [denom]; field_simp [hC₁_ne, hR_pos.ne']; ring
    linarith
  have hstep_contr : 12 * C₁ * R * Real.sqrt δ ≤ 1 / 2 := by
    rw [hsqrtδ]; have h1 : 12 * C₁ * R * denom⁻¹ = 1 / (2 * R) := by
      dsimp only [denom]; field_simp [hC₁_ne, hR_pos.ne']; ring
    rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨δ, R, hδ_pos, hR_pos, ?_⟩
  intro aPos₀ aNeg₀ hp0_cd hn0_cd hp0_int hn0_int hdp0_int hdn0_int h0_bdd
    ha0_inf hp0_L1 hn0_L1 hd0_inf hdp0_L1 hdn0_L1
  let seq := picardSeq hδ_nonneg β aPos₀ aNeg₀
  let aP : ℕ → ℝ → ℝ → ℝ := fun n ↦ (seq n).1
  let aN : ℕ → ℝ → ℝ → ℝ := fun n ↦ (seq n).2
  let Vn : ℕ → ℝ → ℝ → ℝ := fun n ↦ velOf (aP n) (aN n)
  let fPn : ℕ → ℝ → ℝ → ℝ := fun n ↦ clampTime hδ_nonneg (picardForcing β (aP n) (Vn n))
  let fNn : ℕ → ℝ → ℝ → ℝ := fun n ↦ clampTime hδ_nonneg (picardForcing β (aN n) (Vn n))
  have haP_succ : ∀ n t x, aP (n + 1) t x = TauCeti.heatCauchyPotential aPos₀ t x +
      TauCeti.heatDuhamelPotential (fPn n) t x := fun n t x ↦ by
    dsimp only [aP, aN, seq, fPn, Vn]; rw [picardSeq_succ, picardStep_apply]
  have haN_succ : ∀ n t x, aN (n + 1) t x = TauCeti.heatCauchyPotential aNeg₀ t x +
      TauCeti.heatDuhamelPotential (fNn n) t x := fun n t x ↦ by
    dsimp only [aP, aN, seq, fNn, Vn]; rw [picardSeq_succ, picardStep_apply]
  have h0p_bdd : ∀ j, ∃ C, ∀ x, |iteratedDeriv j aPos₀ x| ≤ C := fun j ↦
    ⟨(h0_bdd j).choose, fun x ↦ ((h0_bdd j).choose_spec x).1⟩
  have h0n_bdd : ∀ j, ∃ C, ∀ x, |iteratedDeriv j aNeg₀ x| ≤ C := fun j ↦
    ⟨(h0_bdd j).choose, fun x ↦ ((h0_bdd j).choose_spec x).2⟩
  have hball_step : ∀ {g₀ : ℝ → ℝ} {aPos_u aNeg_u a_u : ℝ → ℝ → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) g₀ → (∀ k, ∃ C, ∀ x, |iteratedDeriv k g₀ x| ≤ C) →
      (∀ x, |g₀ x| ≤ B₀) → (Integrable g₀ ∧ ∫ x, |g₀ x| ≤ B₀) →
      (∀ x, |deriv g₀ x| ≤ B₀) → (Integrable (deriv g₀) ∧ ∫ x, |deriv g₀ x| ≤ B₀) →
      IsStripSmooth δ aPos_u → IsStripSmooth δ aNeg_u → IsStripSmooth δ a_u →
      InStripBall δ R aPos_u aNeg_u →
      (∀ t ∈ Icc 0 δ, (∀ x, |a_u t x| ≤ R) ∧ (Integrable (a_u t) ∧ ∫ x, |a_u t x| ≤ R) ∧
        (∀ x, |deriv (a_u t) x| ≤ R) ∧ (Integrable (deriv (a_u t)) ∧ ∫ x, |deriv (a_u t) x| ≤ R)) →
      let f := clampTime hδ_nonneg (picardForcing β a_u (velOf aPos_u aNeg_u))
      let w : ℝ → ℝ → ℝ := fun t x ↦ TauCeti.heatCauchyPotential g₀ t x +
        TauCeti.heatDuhamelPotential f t x
      IsStripSmooth δ w ∧ (∀ t ∈ Icc 0 δ, (∀ x, |w t x| ≤ R) ∧
        (Integrable (w t) ∧ ∫ x, |w t x| ≤ R) ∧ (∀ x, |deriv (w t) x| ≤ R) ∧
        (Integrable (deriv (w t)) ∧ ∫ x, |deriv (w t) x| ≤ R)) := by
    intro g₀ aPos_u aNeg_u a_u hg₀_cd hg₀_bdd hg₀_inf hg₀_L1 hdg₀_inf hdg₀_L1
      hp_sm hn_sm ha_sm hball ha_ball f w
    have hf_sm := picardForcing_isStripSmooth_of_inStripBall hδ_nonneg β hp_sm hn_sm ha_sm hball
    obtain ⟨hw_sm, -⟩ := isStripSmooth_heatCauchy_add_duhamel hδ_nonneg hg₀_cd hg₀_bdd hf_sm
    have hf_cont : Continuous (Function.uncurry f) := by
      simpa [iteratedDeriv_zero] using (clampTime_isStripSmooth_props hδ_nonneg hf_sm).2.1 0
    have hf_slice : ∀ s ∈ Icc 0 δ,
        (∀ y, |picardForcing β a_u (velOf aPos_u aNeg_u) s y| ≤ 3 * R ^ 2) ∧
        (Integrable (picardForcing β a_u (velOf aPos_u aNeg_u) s) ∧
          ∫ y, |picardForcing β a_u (velOf aPos_u aNeg_u) s y| ≤ 3 * R ^ 2) := fun s hs ↦
      forcing_bounds_in_ball hR_pos.le hβ (velOf_bdd_of_inStripBall hball hs) (ha_ball s hs).1
        (ha_ball s hs).2.1 (ha_ball s hs).2.2.1 (ha_ball s hs).2.2.2
        ((isStripSmooth_iff δ _).mp hf_sm |>.1 s hs).continuous
    have hf_glob_bdd : ∀ s y, |f s y| ≤ 3 * R ^ 2 := fun s y ↦ by
      rw [show f s y = picardForcing β a_u (velOf aPos_u aNeg_u) (Set.projIcc 0 δ hδ_nonneg s) y
        from clampTime_apply hδ_nonneg _ s y]
      exact (hf_slice _ (Set.projIcc 0 δ hδ_nonneg s).2).1 y
    have hf_glob_L1 : ∀ s, Integrable (f s) ∧ ∫ y, |f s y| ≤ 3 * R ^ 2 := fun s ↦ by
      rw [show f s = picardForcing β a_u (velOf aPos_u aNeg_u) (Set.projIcc 0 δ hδ_nonneg s)
        from funext fun y ↦ clampTime_apply hδ_nonneg _ s y]
      exact (hf_slice _ (Set.projIcc 0 δ hδ_nonneg s).2).2
    refine ⟨hw_sm, fun t ht ↦ ?_⟩
    have hsqrt_le : Real.sqrt t ≤ Real.sqrt δ := Real.sqrt_le_sqrt ht.2
    have h3R2_t : 3 * R ^ 2 * t ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left (ht.2.trans hδ_le_sqrt) (by positivity : 0 ≤ 3 * R ^ 2)
      nlinarith [hC₁_ge1, h1]
    have h6C1_t : 2 * C₁ * (3 * R ^ 2) * Real.sqrt t ≤ 1 :=
      (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans (by linarith)
    have hw_inf : ∀ x, |w t x| ≤ R := fun x ↦ by
      have h1 : |TauCeti.heatCauchyPotential g₀ t x| ≤ B₀ := by
        simpa [Real.norm_eq_abs] using TauCeti.norm_heatCauchyPotential_le (E := ℝ)
          (g := g₀) (M := B₀) (fun y ↦ by simpa [Real.norm_eq_abs] using hg₀_inf y) t x
      have h2 : |TauCeti.heatDuhamelPotential f t x| ≤ 3 * R ^ 2 * t := by
        simpa [Real.norm_eq_abs] using TauCeti.norm_heatDuhamelPotential_le (E := ℝ) (f := f)
          (M := 3 * R ^ 2) ht.1 (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs]; exact hf_glob_bdd s y) x
      linarith [(abs_add_le _ _).trans (add_le_add h1 h2)]
    have hw_L1 : Integrable (w t) ∧ ∫ x, |w t x| ≤ R := by
      obtain ⟨hcI, hcL1⟩ := integrable_heatCauchyPotential_and_integral_abs_le hg₀_L1.1 ht.1
      obtain ⟨hdI, hdL1⟩ := integrable_heatDuhamelPotential_and_integral_abs_le ht.1
        (by positivity) hf_cont (fun s _ ↦ hf_glob_L1 s)
      refine ⟨hcI.add hdI, ?_⟩
      calc ∫ x, |w t x|
          ≤ ∫ x, (|TauCeti.heatCauchyPotential g₀ t x| + |TauCeti.heatDuhamelPotential f t x|) :=
            integral_mono (hcI.add hdI).abs (hcI.abs.add hdI.abs) fun x ↦ abs_add_le _ _
        _ = (∫ x, |TauCeti.heatCauchyPotential g₀ t x|) +
              ∫ x, |TauCeti.heatDuhamelPotential f t x| := integral_add hcI.abs hdI.abs
        _ ≤ B₀ + 3 * R ^ 2 * t := add_le_add (hcL1.trans hg₀_L1.2) hdL1
        _ ≤ R := by linarith
    have hdw_eq : deriv (w t) = fun x ↦ TauCeti.heatCauchyPotential (deriv g₀) t x +
        deriv (TauCeti.heatDuhamelPotential f t) x := by
      simpa [iteratedDeriv_zero, iteratedDeriv_one, w, f] using
        iteratedDeriv_succ_heatCauchy_add_duhamel hδ_nonneg hg₀_cd hg₀_bdd hf_sm 0 ht
    have hdw_inf : ∀ x, |deriv (w t) x| ≤ R := fun x ↦ by
      rw [congrFun hdw_eq x]
      have h1 : |TauCeti.heatCauchyPotential (deriv g₀) t x| ≤ B₀ := by
        simpa [Real.norm_eq_abs] using TauCeti.norm_heatCauchyPotential_le (E := ℝ)
          (g := deriv g₀) (M := B₀) (fun y ↦ by simpa [Real.norm_eq_abs] using hdg₀_inf y) t x
      have h2 := abs_deriv_heatDuhamelPotential_le hC₁ hC₁_nonneg (by positivity) ht.1 hf_cont
        hf_glob_bdd x
      linarith [(abs_add_le _ _).trans (add_le_add h1 h2)]
    have hdw_L1 : Integrable (deriv (w t)) ∧ ∫ x, |deriv (w t) x| ≤ R := by
      obtain ⟨hcI, hcL1⟩ := integrable_heatCauchyPotential_and_integral_abs_le hdg₀_L1.1 ht.1
      obtain ⟨hdI, hdL1⟩ := integrable_deriv_heatDuhamelPotential_and_integral_abs_le hC₁
        hC₁_nonneg ht.1 (by positivity) hf_cont hf_glob_bdd (fun s _ ↦ hf_glob_L1 s)
      rw [hdw_eq]
      refine ⟨hcI.add hdI, ?_⟩
      calc ∫ x, |TauCeti.heatCauchyPotential (deriv g₀) t x +
              deriv (TauCeti.heatDuhamelPotential f t) x|
          ≤ ∫ x, (|TauCeti.heatCauchyPotential (deriv g₀) t x| +
              |deriv (TauCeti.heatDuhamelPotential f t) x|) :=
            integral_mono (hcI.add hdI).abs (hcI.abs.add hdI.abs) fun x ↦ abs_add_le _ _
        _ = (∫ x, |TauCeti.heatCauchyPotential (deriv g₀) t x|) +
              ∫ x, |deriv (TauCeti.heatDuhamelPotential f t) x| := integral_add hcI.abs hdI.abs
        _ ≤ B₀ + 2 * C₁ * (3 * R ^ 2) * Real.sqrt t := add_le_add (hcL1.trans hdg₀_L1.2) hdL1
        _ ≤ R := by linarith
    exact ⟨hw_inf, hw_L1, hdw_inf, hdw_L1⟩
  have hStepA_ball : ∀ n : ℕ,
      IsStripSmooth δ (aP n) ∧ IsStripSmooth δ (aN n) ∧ InStripBall δ R (aP n) (aN n) := by
    intro n; induction n with
    | zero =>
      have haP0 : aP 0 = fun _ ↦ aPos₀ :=
        funext fun _ ↦ funext fun x ↦ by simp [aP, seq, picardSeq_zero]
      have haN0 : aN 0 = fun _ ↦ aNeg₀ :=
        funext fun _ ↦ funext fun x ↦ by simp [aN, seq, picardSeq_zero]
      rw [haP0, haN0]
      refine ⟨isStripSmooth_const_time hp0_cd h0p_bdd, isStripSmooth_const_time hn0_cd h0n_bdd, ?_⟩
      rw [inStripBall_iff]
      exact fun t _ ↦ ⟨fun x ↦ ⟨(ha0_inf x).1.trans hBR, (ha0_inf x).2.trans hBR⟩,
        ⟨hp0_int, hp0_L1.trans hBR⟩, ⟨hn0_int, hn0_L1.trans hBR⟩,
        fun x ↦ ⟨(hd0_inf x).1.trans hBR, (hd0_inf x).2.trans hBR⟩,
        ⟨hdp0_int, hdp0_L1.trans hBR⟩, ⟨hdn0_int, hdn0_L1.trans hBR⟩⟩
    | succ n ih =>
      rcases ih with ⟨hp_sm, hn_sm, hball⟩
      have hball' := (inStripBall_iff δ R (aP n) (aN n)).mp hball
      have hP := hball_step hp0_cd h0p_bdd (fun x ↦ (ha0_inf x).1) ⟨hp0_int, hp0_L1⟩
        (fun x ↦ (hd0_inf x).1) ⟨hdp0_int, hdp0_L1⟩ hp_sm hn_sm hp_sm hball
        (fun t ht ↦ ⟨fun x ↦ (hball' t ht).1 x |>.1, (hball' t ht).2.1,
          fun x ↦ (hball' t ht).2.2.2.1 x |>.1, (hball' t ht).2.2.2.2.1⟩)
      have hN := hball_step hn0_cd h0n_bdd (fun x ↦ (ha0_inf x).2) ⟨hn0_int, hn0_L1⟩
        (fun x ↦ (hd0_inf x).2) ⟨hdn0_int, hdn0_L1⟩ hp_sm hn_sm hn_sm hball
        (fun t ht ↦ ⟨fun x ↦ (hball' t ht).1 x |>.2, (hball' t ht).2.2.1,
          fun x ↦ (hball' t ht).2.2.2.1 x |>.2, (hball' t ht).2.2.2.2.2⟩)
      rw [show aP (n + 1) = fun t x ↦ TauCeti.heatCauchyPotential aPos₀ t x +
          TauCeti.heatDuhamelPotential (fPn n) t x from
            funext fun t ↦ funext fun x ↦ haP_succ n t x,
        show aN (n + 1) = fun t x ↦ TauCeti.heatCauchyPotential aNeg₀ t x +
          TauCeti.heatDuhamelPotential (fNn n) t x from
            funext fun t ↦ funext fun x ↦ haN_succ n t x]
      refine ⟨hP.1, hN.1, ?_⟩
      rw [inStripBall_iff]
      exact fun t ht ↦ ⟨fun x ↦ ⟨(hP.2 t ht).1 x, (hN.2 t ht).1 x⟩, (hP.2 t ht).2.1,
        (hN.2 t ht).2.1, fun x ↦ ⟨(hP.2 t ht).2.2.1 x, (hN.2 t ht).2.2.1 x⟩,
        (hP.2 t ht).2.2.2, (hN.2 t ht).2.2.2⟩
  have hball_n := fun n ↦ (inStripBall_iff δ R (aP n) (aN n)).mp (hStepA_ball n).2.2
  have hsmP_n := fun n ↦ ((isStripSmooth_iff δ (aP n)).mp (hStepA_ball n).1).1
  have hsmN_n := fun n ↦ ((isStripSmooth_iff δ (aN n)).mp (hStepA_ball n).2.1).1
  have hVn_bdd : ∀ n, ∀ t ∈ Icc 0 δ, ∀ y, |Vn n t y| ≤ 2 * R := fun n t ht y ↦
    velOf_bdd_of_inStripBall (hStepA_ball n).2.2 ht y
  have hfPn_sm : ∀ n, IsStripSmooth δ (picardForcing β (aP n) (Vn n)) := fun n ↦
    picardForcing_isStripSmooth_of_inStripBall hδ_nonneg β
      (hStepA_ball n).1 (hStepA_ball n).2.1 (hStepA_ball n).1 (hStepA_ball n).2.2
  have hfNn_sm : ∀ n, IsStripSmooth δ (picardForcing β (aN n) (Vn n)) := fun n ↦
    picardForcing_isStripSmooth_of_inStripBall hδ_nonneg β
      (hStepA_ball n).1 (hStepA_ball n).2.1 (hStepA_ball n).2.1 (hStepA_ball n).2.2
  set d₀ : ℝ := 2 * R
  have hd₀_nonneg : 0 ≤ d₀ := by positivity
  have hStepA_contr : ∀ n : ℕ, ∀ t ∈ Icc 0 δ,
      (∀ x, |aP (n + 1) t x - aP n t x| ≤ (1 / 2 : ℝ) ^ n * d₀ ∧
        |aN (n + 1) t x - aN n t x| ≤ (1 / 2 : ℝ) ^ n * d₀) ∧
      (∫ x, |aP (n + 1) t x - aP n t x|) ≤ (1 / 2 : ℝ) ^ n * d₀ ∧
      (∫ x, |aN (n + 1) t x - aN n t x|) ≤ (1 / 2 : ℝ) ^ n * d₀ ∧
      (∀ x, |deriv (aP (n + 1) t) x - deriv (aP n t) x| ≤ (1 / 2 : ℝ) ^ n * d₀ ∧
        |deriv (aN (n + 1) t) x - deriv (aN n t) x| ≤ (1 / 2 : ℝ) ^ n * d₀) ∧
      (∫ x, |deriv (aP (n + 1) t) x - deriv (aP n t) x|) ≤ (1 / 2 : ℝ) ^ n * d₀ ∧
      (∫ x, |deriv (aN (n + 1) t) x - deriv (aN n t) x|) ≤ (1 / 2 : ℝ) ^ n * d₀ := by
    intro n; induction n with
    | zero =>
      intro t ht; have hb0 := hball_n 0 t ht; have hb1 := hball_n 1 t ht
      simp only [pow_zero, one_mul, d₀]
      exact ⟨fun x ↦ ⟨by linarith [abs_sub (aP 1 t x) (aP 0 t x), (hb1.1 x).1, (hb0.1 x).1],
          by linarith [abs_sub (aN 1 t x) (aN 0 t x), (hb1.1 x).2, (hb0.1 x).2]⟩,
        integral_abs_sub_le_two_mul hb1.2.1.1 hb1.2.1.2 hb0.2.1.1 hb0.2.1.2,
        integral_abs_sub_le_two_mul hb1.2.2.1.1 hb1.2.2.1.2 hb0.2.2.1.1 hb0.2.2.1.2,
        fun x ↦ ⟨by linarith [abs_sub (deriv (aP 1 t) x) (deriv (aP 0 t) x),
            (hb1.2.2.2.1 x).1, (hb0.2.2.2.1 x).1],
          by linarith [abs_sub (deriv (aN 1 t) x) (deriv (aN 0 t) x),
            (hb1.2.2.2.1 x).2, (hb0.2.2.2.1 x).2]⟩,
        integral_abs_sub_le_two_mul hb1.2.2.2.2.1.1 hb1.2.2.2.2.1.2
          hb0.2.2.2.2.1.1 hb0.2.2.2.2.1.2,
        integral_abs_sub_le_two_mul hb1.2.2.2.2.2.1 hb1.2.2.2.2.2.2
          hb0.2.2.2.2.2.1 hb0.2.2.2.2.2.2⟩
    | succ n ih =>
      set dn : ℝ := (1 / 2 : ℝ) ^ n * d₀
      have hdn : 0 ≤ dn := by positivity
      have hVn_diff : ∀ s ∈ Icc 0 δ, ∀ y, |Vn (n + 1) s y - Vn n s y| ≤ 2 * dn := fun s hs y ↦
        velOf_diff_of_inStripBall (hStepA_ball (n + 1)).1 (hStepA_ball (n + 1)).2.1
          (hStepA_ball n).1 (hStepA_ball n).2.1 (hStepA_ball (n + 1)).2.2 (hStepA_ball n).2.2 hs
          (ih s hs).2.1 (ih s hs).2.2.1 y
      have hch_contr : ∀ {f₁ f₀ : ℝ → ℝ → ℝ} {w₁ w₀ : ℝ → ℝ → ℝ},
          Continuous (Function.uncurry f₁) → (∃ M, ∀ s y, |f₁ s y| ≤ M) →
          Continuous (Function.uncurry f₀) → (∃ M, ∀ s y, |f₀ s y| ≤ M) →
          (∀ s y, |f₁ s y - f₀ s y| ≤ 6 * R * dn) →
          (∀ s, Integrable (fun y ↦ f₁ s y - f₀ s y) ∧ ∫ y, |f₁ s y - f₀ s y| ≤ 6 * R * dn) →
          (∀ t ∈ Icc 0 δ, ∀ x, w₁ t x - w₀ t x =
            TauCeti.heatDuhamelPotential f₁ t x - TauCeti.heatDuhamelPotential f₀ t x) →
          (∀ t ∈ Icc 0 δ, Differentiable ℝ (w₁ t) ∧ Differentiable ℝ (w₀ t)) →
          ∀ t ∈ Icc 0 δ,
            (∀ x, |w₁ t x - w₀ t x| ≤ (1 / 2 : ℝ) ^ (n + 1) * d₀) ∧
            (∫ x, |w₁ t x - w₀ t x|) ≤ (1 / 2 : ℝ) ^ (n + 1) * d₀ ∧
            (∀ x, |deriv (w₁ t) x - deriv (w₀ t) x| ≤ (1 / 2 : ℝ) ^ (n + 1) * d₀) ∧
            (∫ x, |deriv (w₁ t) x - deriv (w₀ t) x|) ≤ (1 / 2 : ℝ) ^ (n + 1) * d₀ := by
        intro f₁ f₀ w₁ w₀ hf₁_c ⟨M₁, hf₁_b⟩ hf₀_c ⟨M₀, hf₀_b⟩ hdiff_inf hdiff_L1 hw_sub hw_diff t ht
        let g : ℝ → ℝ → ℝ := fun s y ↦ f₁ s y - f₀ s y
        have hg_c : Continuous (Function.uncurry g) := hf₁_c.sub hf₀_c
        have hw_eq : (fun x ↦ w₁ t x - w₀ t x) = TauCeti.heatDuhamelPotential g t := funext fun x ↦
          by rw [hw_sub t ht x, heatDuhamelPotential_sub hf₁_c hf₁_b hf₀_c hf₀_b ht.1 x]
        have hdw_eq : (fun x ↦ deriv (w₁ t) x - deriv (w₀ t) x) =
            deriv (TauCeti.heatDuhamelPotential g t) := funext fun x ↦ by
          rw [← deriv_fun_sub ((hw_diff t ht).1 x) ((hw_diff t ht).2 x), hw_eq]
        have hpow : (1 / 2 : ℝ) * dn = (1 / 2 : ℝ) ^ (n + 1) * d₀ := by
          dsimp only [dn]; rw [pow_succ']; ring
        have h6R_t : 6 * R * dn * t ≤ (1 / 2 : ℝ) ^ (n + 1) * d₀ := by
          have hle1 := mul_le_mul_of_nonneg_left (ht.2.trans hδ_le_sqrt)
            (by positivity : 0 ≤ 6 * R * dn)
          have hle2 := le_mul_of_one_le_left
            (by positivity : 0 ≤ 6 * R * dn * Real.sqrt δ) hC₁_ge1
          have h2 := mul_le_mul_of_nonneg_right hstep_contr hdn; linarith
        have h12C1_t : 2 * C₁ * (6 * R * dn) * Real.sqrt t ≤ (1 / 2 : ℝ) ^ (n + 1) * d₀ := by
          have hle1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2)
            (by positivity : 0 ≤ 2 * C₁ * (6 * R * dn))
          have h2 := mul_le_mul_of_nonneg_right hstep_contr hdn; linarith
        refine ⟨fun x ↦ ?_, ?_, fun x ↦ ?_, ?_⟩
        · rw [congrFun hw_eq x]
          have h := TauCeti.norm_heatDuhamelPotential_le (E := ℝ) (f := g) (M := 6 * R * dn)
            ht.1 (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ by
              rw [Real.norm_eq_abs]; exact hdiff_inf s y) x
          rw [Real.norm_eq_abs] at h; exact h.trans h6R_t
        · simp only [congrFun hw_eq]
          exact (integrable_heatDuhamelPotential_and_integral_abs_le ht.1 (by positivity)
            hg_c (fun s _ ↦ hdiff_L1 s)).2.trans h6R_t
        · rw [congrFun hdw_eq x]
          exact (abs_deriv_heatDuhamelPotential_le hC₁ hC₁_nonneg (by positivity) ht.1
            hg_c hdiff_inf x).trans h12C1_t
        · simp only [congrFun hdw_eq]
          exact (integrable_deriv_heatDuhamelPotential_and_integral_abs_le hC₁ hC₁_nonneg ht.1
            (by positivity) hg_c hdiff_inf (fun s _ ↦ hdiff_L1 s)).2.trans h12C1_t
      have h_chan_contr : ∀ {a_u f_u : ℕ → ℝ → ℝ → ℝ},
          (∀ k, IsStripSmooth δ (picardForcing β (a_u k) (Vn k))) →
          (∀ k s y, f_u k s y = clampTime hδ_nonneg (picardForcing β (a_u k) (Vn k)) s y) →
          (∀ t x, a_u (n + 2) t x - a_u (n + 1) t x =
            TauCeti.heatDuhamelPotential (f_u (n + 1)) t x -
              TauCeti.heatDuhamelPotential (f_u n) t x) →
          (∀ k, ∀ t ∈ Icc 0 δ, Differentiable ℝ (a_u k t)) →
          (∀ k, ∀ τ ∈ Icc 0 δ, ∀ y, |a_u k τ y| ≤ R) →
          (∀ k, ∀ τ ∈ Icc 0 δ, Integrable (a_u k τ)) →
          (∀ k, ∀ τ ∈ Icc 0 δ, ∀ y, |deriv (a_u k τ) y| ≤ R) →
          (∀ k, ∀ τ ∈ Icc 0 δ, Integrable (deriv (a_u k τ)) ∧ ∫ y, |deriv (a_u k τ) y| ≤ R) →
          (∀ τ ∈ Icc 0 δ, ∀ y, |a_u (n + 1) τ y - a_u n τ y| ≤ dn) →
          (∀ τ ∈ Icc 0 δ, ∫ y, |a_u (n + 1) τ y - a_u n τ y| ≤ dn) →
          (∀ τ ∈ Icc 0 δ, ∀ y, |deriv (a_u (n + 1) τ) y - deriv (a_u n τ) y| ≤ dn) →
          (∀ τ ∈ Icc 0 δ, ∫ y, |deriv (a_u (n + 1) τ) y - deriv (a_u n τ) y| ≤ dn) →
          ∀ t ∈ Icc 0 δ,
            (∀ x, |a_u (n + 2) t x - a_u (n + 1) t x| ≤ (1 / 2 : ℝ) ^ (n + 1) * d₀) ∧
            (∫ x, |a_u (n + 2) t x - a_u (n + 1) t x|) ≤ (1 / 2 : ℝ) ^ (n + 1) * d₀ ∧
            (∀ x, |deriv (a_u (n + 2) t) x - deriv (a_u (n + 1) t) x| ≤
              (1 / 2 : ℝ) ^ (n + 1) * d₀) ∧
            (∫ x, |deriv (a_u (n + 2) t) x - deriv (a_u (n + 1) t) x|) ≤
              (1 / 2 : ℝ) ^ (n + 1) * d₀ := by
        intro a_u f_u hf_sm hf_eq ha_succ ha_diff ha_inf ha_L1 hd_inf hd_L1 hda hda_L1 hdd hdd_L1
        have hf_d : ∀ s, (∀ y, |f_u (n + 1) s y - f_u n s y| ≤ 6 * R * dn) ∧
            (Integrable (fun y ↦ f_u (n + 1) s y - f_u n s y) ∧
              ∫ y, |f_u (n + 1) s y - f_u n s y| ≤ 6 * R * dn) := fun s ↦ by
          set τ := (Set.projIcc 0 δ hδ_nonneg s : ℝ)
          have hτ : τ ∈ Icc 0 δ := (Set.projIcc 0 δ hδ_nonneg s).2
          have hc1 := ((isStripSmooth_iff δ _).mp (hf_sm (n + 1)) |>.1 τ hτ).continuous
          have hc0 := ((isStripSmooth_iff δ _).mp (hf_sm n) |>.1 τ hτ).continuous
          have hf1_s : f_u (n + 1) s = picardForcing β (a_u (n + 1)) (Vn (n + 1)) τ :=
            funext fun y ↦ by rw [hf_eq _ s y, clampTime_apply]
          have hf0_s : f_u n s = picardForcing β (a_u n) (Vn n) τ := funext fun y ↦ by
            rw [hf_eq _ s y, clampTime_apply]
          rw [hf1_s, hf0_s]; simp only [picardForcing_apply]
          exact forcing_diff_bounds hR_pos.le hdn hβ (ha_inf n τ hτ) (ha_inf (n + 1) τ hτ)
            (hVn_bdd n τ hτ) (hVn_diff τ hτ) (hd_inf (n + 1) τ hτ) (hd_L1 (n + 1) τ hτ)
            (hda τ hτ) ⟨(ha_L1 (n + 1) τ hτ).sub (ha_L1 n τ hτ), hda_L1 τ hτ⟩ (hdd τ hτ)
            ⟨(hd_L1 (n + 1) τ hτ).1.sub (hd_L1 n τ hτ).1, hdd_L1 τ hτ⟩
            (by convert hc1.sub hc0 using 1; ext y; simp [picardForcing_apply])
        have hpr1 := clampTime_isStripSmooth_props hδ_nonneg (hf_sm (n + 1))
        have hpr0 := clampTime_isStripSmooth_props hδ_nonneg (hf_sm n)
        have hf1_c : Continuous (Function.uncurry (f_u (n + 1))) := (hpr1.2.1 0).congr fun q ↦ by
          change clampTime hδ_nonneg (picardForcing β (a_u (n + 1)) (Vn (n + 1))) q.1 q.2 =
            f_u (n + 1) q.1 q.2; rw [hf_eq]
        have hf0_c : Continuous (Function.uncurry (f_u n)) := (hpr0.2.1 0).congr fun q ↦ by
          change clampTime hδ_nonneg (picardForcing β (a_u n) (Vn n)) q.1 q.2 =
            f_u n q.1 q.2; rw [hf_eq]
        obtain ⟨M₁, hM₁⟩ := hpr1.2.2 0; obtain ⟨M₀, hM₀⟩ := hpr0.2.2 0
        exact hch_contr
          hf1_c ⟨M₁, fun s y ↦ by rw [hf_eq]; simpa [iteratedDeriv_zero] using hM₁ s y⟩
          hf0_c ⟨M₀, fun s y ↦ by rw [hf_eq]; simpa [iteratedDeriv_zero] using hM₀ s y⟩
          (fun s y ↦ (hf_d s).1 y) (fun s ↦ (hf_d s).2) (fun t _ x ↦ ha_succ t x)
          (fun t ht ↦ ⟨ha_diff (n + 2) t ht, ha_diff (n + 1) t ht⟩)
      have hP_c := h_chan_contr hfPn_sm (fun _ _ _ ↦ rfl)
        (fun t x ↦ by rw [haP_succ, haP_succ]; ring)
        (fun k t ht ↦ (hsmP_n k t ht).differentiable (by simp))
        (fun k τ hτ y ↦ ((hball_n k τ hτ).1 y).1) (fun k τ hτ ↦ (hball_n k τ hτ).2.1.1)
        (fun k τ hτ y ↦ ((hball_n k τ hτ).2.2.2.1 y).1) (fun k τ hτ ↦ (hball_n k τ hτ).2.2.2.2.1)
        (fun τ hτ y ↦ ((ih τ hτ).1 y).1) (fun τ hτ ↦ (ih τ hτ).2.1)
        (fun τ hτ y ↦ ((ih τ hτ).2.2.2.1 y).1) (fun τ hτ ↦ (ih τ hτ).2.2.2.2.1)
      have hN_c := h_chan_contr hfNn_sm (fun _ _ _ ↦ rfl)
        (fun t x ↦ by rw [haN_succ, haN_succ]; ring)
        (fun k t ht ↦ (hsmN_n k t ht).differentiable (by simp))
        (fun k τ hτ y ↦ ((hball_n k τ hτ).1 y).2) (fun k τ hτ ↦ (hball_n k τ hτ).2.2.1.1)
        (fun k τ hτ y ↦ ((hball_n k τ hτ).2.2.2.1 y).2) (fun k τ hτ ↦ (hball_n k τ hτ).2.2.2.2.2)
        (fun τ hτ y ↦ ((ih τ hτ).1 y).2) (fun τ hτ ↦ (ih τ hτ).2.2.1)
        (fun τ hτ y ↦ ((ih τ hτ).2.2.2.1 y).2) (fun τ hτ ↦ (ih τ hτ).2.2.2.2.2)
      exact fun t ht ↦ ⟨fun x ↦ ⟨(hP_c t ht).1 x, (hN_c t ht).1 x⟩, (hP_c t ht).2.1,
        (hN_c t ht).2.1, fun x ↦ ⟨(hP_c t ht).2.2.1 x, (hN_c t ht).2.2.1 x⟩,
        (hP_c t ht).2.2.2, (hN_c t ht).2.2.2⟩
  have haP_iter_eq : ∀ n, ∀ t ∈ Icc 0 δ, ∀ k : ℕ,
      iteratedDeriv k (aP (n + 1) t) = fun x ↦
        TauCeti.heatCauchyPotential (iteratedDeriv k aPos₀) t x +
          TauCeti.heatDuhamelPotential (fun s ↦ iteratedDeriv k (fPn n s)) t x := fun n t ht k ↦ by
    rw [show aP (n + 1) t = fun x ↦ TauCeti.heatCauchyPotential aPos₀ t x +
        TauCeti.heatDuhamelPotential (fPn n) t x from funext fun x ↦ haP_succ n t x]
    exact (isStripSmooth_heatCauchy_add_duhamel hδ_nonneg hp0_cd h0p_bdd (hfPn_sm n)).2 t ht k
  have haN_iter_eq : ∀ n, ∀ t ∈ Icc 0 δ, ∀ k : ℕ,
      iteratedDeriv k (aN (n + 1) t) = fun x ↦
        TauCeti.heatCauchyPotential (iteratedDeriv k aNeg₀) t x +
          TauCeti.heatDuhamelPotential (fun s ↦ iteratedDeriv k (fNn n s)) t x := fun n t ht k ↦ by
    rw [show aN (n + 1) t = fun x ↦ TauCeti.heatCauchyPotential aNeg₀ t x +
        TauCeti.heatDuhamelPotential (fNn n) t x from funext fun x ↦ haN_succ n t x]
    exact (isStripSmooth_heatCauchy_add_duhamel hδ_nonneg hn0_cd h0n_bdd (hfNn_sm n)).2 t ht k
  have hStepB := picard_higher_deriv_step hC₁ hC₁_nonneg hR_pos hδ_nonneg hβ hp0_cd hn0_cd
    h0_bdd hStepA_ball (fun _ x ↦ by simp [aP, seq, picardSeq_zero])
    (fun _ x ↦ by simp [aN, seq, picardSeq_zero]) haP_succ haN_succ hStepA_contr
  refine ⟨aP, aN, hStepA_ball, fun x ↦ by simp [aP, aN, seq, picardSeq_zero],
    fun n t ht k ↦ ⟨haP_iter_eq n t ht k, haN_iter_eq n t ht k⟩,
    fun n t ht ↦ ⟨(hStepA_contr n t ht).2.1, (hStepA_contr n t ht).2.2.1⟩, hStepB⟩

end PicardConvergence

end Papers.arxiv_2604_09949

end
