module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, Loucas
   Pillaud-Vivien, "Oscillating solutions to the mean-field Langevin descent-ascent flow",
   arXiv:2604.11134, https://arxiv.org/abs/2604.11134. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11134.CenteredDynamics

/-!
# Uniform-in-$\alpha$ Second and Higher Centered Moment Bounds for MFL-DA

A priori uniform-in-$\alpha$ bounds on the second moment $\mathbb{E}[X_t^2 + Y_t^2]$
(Proposition 3.1) and all even centered moments $\mathbb{E}[\tilde X_t^k + \tilde Y_t^k]$
(Proposition 3.2) for the mean-field Langevin descent-ascent (MFL-DA) flow (`(1.4)`) from
Section 3 of Jean-Christophe Mourrat and Loucas Pillaud-Vivien, *Oscillating solutions to the
mean-field Langevin descent-ascent flow* (`arXiv:2604.11134`,
`wasserstein_gda.tex`).

## Main declarations

- `second_moment_control`: Proposition 3.1 (`\label{p.2moment.control}`), showing
  $\mathbb{E}[X_t^2 + Y_t^2] \le \max(8, \mathbb{E}[X_0^2 + Y_0^2])$ uniformly over
  $\alpha \ge 0$, $\varepsilon \in (0, 1]$, and $t \ge 0$.
- `mean_norm_sq_le_eight`: Cauchy–Schwarz corollary $|m_t|^2 + |n_t|^2 \le 8$ when
  $\mathbb{E}[X_0^2 + Y_0^2] \le 8$.
- `centered_even_moment_bounds`: Proposition 3.2 (`\label{p.moment.bounds}`), proving
  uniform-in-$(\alpha, \varepsilon, t)$ bounds $\mathbb{E}[\tilde X_t^k + \tilde Y_t^k] \le C_k$
  for every even integer $k \ge 2$.

## Source correspondence

- Propositions 3.1 and 3.2 and equations `(3.1)–(3.6)` in Section 3 of
  `wasserstein_gda.tex`.

-/

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2604_11134

public section

private lemma even_poly_damped_bound {m : ℕ} {A c_damp : ℝ}
    (hA : 0 < A) (hc : 0 < c_damp) (z : ℝ) :
    A * z ^ (2 * m) - c_damp * z ^ (2 * m + 2) ≤ A * (max 1 (A / c_damp)) ^ (2 * m) := by
  let R : ℝ := max 1 (A / c_damp)
  have hR1 : 1 ≤ R := le_max_left 1 _
  have hR2 : A / c_damp ≤ R := le_max_right 1 _
  by_cases hle : |z| ≤ R
  · have hpow : z ^ (2 * m) ≤ R ^ (2 * m) := by
      rw [pow_mul, ← sq_abs, ← pow_mul]
      exact pow_le_pow_left₀ (abs_nonneg z) hle _
    have hnonneg : 0 ≤ c_damp * z ^ (2 * m + 2) := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega]
      exact mul_nonneg hc.le (even_pow_nonneg (m + 1) z)
    nlinarith
  · push Not at hle
    have hz1 : 1 ≤ |z| := hR1.trans hle.le
    have hAc : A ≤ c_damp * |z| := by
      have := (div_le_iff₀ hc).mp (hR2.trans hle.le)
      linarith
    have hAz2 : A ≤ c_damp * z ^ 2 := by
      have hsq : |z| ≤ z ^ 2 := by
        rw [← sq_abs]
        nlinarith
      nlinarith
    have hev : 0 ≤ z ^ (2 * m) := even_pow_nonneg m z
    have hpow_eq : z ^ (2 * m + 2) = z ^ 2 * z ^ (2 * m) := by ring
    have hRnn : 0 ≤ A * R ^ (2 * m) := mul_nonneg hA.le (pow_nonneg (by positivity) _)
    nlinarith

private lemma even_cubic_lin_bound {M d z : ℝ} (hM : 0 ≤ M) (hd : |d| ≤ M) (p : ℕ) :
    d * z ^ (2 * p + 1) - (1 / 3 : ℝ) * z ^ (2 * p + 2) ≤
      6 * M ^ 2 * z ^ (2 * p) - (1 / 6 : ℝ) * z ^ (2 * p + 2) := by
  have hev_nn : 0 ≤ z ^ (2 * p) := even_pow_nonneg p z
  have h1 : d * z ^ (2 * p + 1) ≤ M * |z| ^ (2 * p + 1) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right hd (pow_nonneg (abs_nonneg _) _)
  have hpow1 : |z| ^ (2 * p + 1) = |z| * z ^ (2 * p) := by
    rw [pow_succ', pow_mul, sq_abs, ← pow_mul]
  have hpow2 : z ^ (2 * p + 2) = |z| ^ 2 * z ^ (2 * p) := by
    rw [pow_add, pow_mul, sq_abs, ← pow_mul, mul_comm]
  by_cases hz : |z| ≤ 6 * M
  · have h1' : M * |z| ^ (2 * p + 1) ≤ 6 * M ^ 2 * z ^ (2 * p) := by
      rw [hpow1]
      calc M * (|z| * z ^ (2 * p)) ≤ M * (6 * M * z ^ (2 * p)) := by gcongr
        _ = 6 * M ^ 2 * z ^ (2 * p) := by ring
    have hz2_nn : 0 ≤ z ^ (2 * p + 2) := by
      rw [show 2 * p + 2 = 2 * (p + 1) by omega]
      exact even_pow_nonneg (p + 1) z
    linarith
  · push Not at hz
    have hz_nn : 0 ≤ |z| := abs_nonneg z
    have hmul : M * |z| ≤ (1 / 6 : ℝ) * |z| ^ 2 := by nlinarith
    have h1' : M * |z| ^ (2 * p + 1) ≤ (1 / 6 : ℝ) * z ^ (2 * p + 2) := by
      calc M * |z| ^ (2 * p + 1) = (M * |z|) * z ^ (2 * p) := by rw [hpow1]; ring
        _ ≤ ((1 / 6 : ℝ) * |z| ^ 2) * z ^ (2 * p) := mul_le_mul_of_nonneg_right hmul hev_nn
        _ = (1 / 6 : ℝ) * z ^ (2 * p + 2) := by rw [hpow2]; ring
    have h2' : 0 ≤ 6 * M ^ 2 * z ^ (2 * p) := by positivity
    linarith

private lemma centered_single_even_moment_bound {m : ℕ} (hm : 1 ≤ m) (M₁ B₂ : ℝ) :
    ∀ K₀ : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ}, ε ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
        {mproc : ℝ≥0 → ℝ} {Z : ℝ≥0 → Ω → ℝ},
        Continuous mproc →
        Continuous (fun t ↦ mproc t * (∫ ω, Z t ω ^ 2 ∂P) + (∫ ω, Z t ω ^ 3 ∂P) / 3) →
        (∀ t : ℝ≥0, |mproc t| ≤ M₁) →
        (∀ t : ℝ≥0, ∫ ω, Z t ω ^ 2 ∂P ≤ B₂) →
        IsItoProcess ℱ W P Z
          (polyDrift
            (fun t ↦ mproc t * (∫ ω, Z t ω ^ 2 ∂P) + (∫ ω, Z t ω ^ 3 ∂P) / 3)
            (fun t ↦ 1 - mproc t ^ 2)
            (fun t ↦ -mproc t) Z)
          (fun _ _ ↦ Real.sqrt (2 * ε)) →
        Integrable (fun ω ↦ Z 0 ω ^ (2 * m)) P →
        ∫ ω, Z 0 ω ^ (2 * m) ∂P ≤ K₀ →
        ∀ t : ℝ≥0, Integrable (fun ω ↦ Z t ω ^ (2 * m)) P ∧ ∫ ω, Z t ω ^ (2 * m) ∂P ≤ K := by
  let M₁' : ℝ := max M₁ 0
  let B₂' : ℝ := max B₂ 0
  induction m, hm using Nat.le_induction with
  | base =>
    intro K₀
    refine ⟨B₂', le_max_right _ _, fun {ε} hε {Ω mΩ ℱ W P _ mproc Z} hm_cont hbc_cont _ hB2
      hZ_ito hint0 _ t ↦ ?_⟩
    obtain ⟨hint_q, -, -, -, -, -, -, -, -⟩ := integral_pow_eq_of_polyDrift hbc_cont
      (continuous_const.sub (hm_cont.pow 2)) hm_cont.neg hε.1.le hZ_ito le_rfl hint0
    exact ⟨hint_q 2 (by omega) t, (hB2 t).trans (le_max_left _ _)⟩
  | succ r hr ih =>
    intro K₀
    let K₀' : ℝ := max K₀ 0
    obtain ⟨Kr, hKr0, hKr⟩ := ih (1 + K₀')
    let k : ℝ := 2 * ((r : ℝ) + 1)
    have hk_pos : 0 < k := by dsimp only [k]; positivity
    let A : ℝ := k * (Kr + B₂' + M₁' * B₂' + 1 + 7 * M₁' ^ 2) + 1
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    let c_damp : ℝ := k / 6
    have hc_pos : 0 < c_damp := by dsimp only [c_damp]; positivity
    let C_const : ℝ := k * (B₂' + M₁' * B₂' + (2 * (r : ℝ) + 1) * Kr)
    let Cbd : ℝ := max (1 + K₀') (C_const + A * (max 1 (A / c_damp)) ^ (2 * (r + 1)) + 1)
    refine ⟨Cbd, by positivity, ?_⟩
    intro ε hε Ω mΩ ℱ W P _ mproc Z hm_cont hbc_cont hm_bd hZ2 hZ_ito hint_succ hinit_succ t
    have hε0 : 0 ≤ ε := hε.1.le
    have hε1 : ε ≤ 1 := hε.2
    have hZ_meas (s : ℝ≥0) : AEStronglyMeasurable (Z s) P :=
      ((hZ_ito.isStronglyPredictable_X.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
    have hint_r0 : Integrable (fun ω ↦ Z 0 ω ^ (2 * r)) P :=
      integrable_pow_of_even_bound (by omega) (hZ_meas 0) hint_succ
    have hinit_r0 : ∫ ω, Z 0 ω ^ (2 * r) ∂P ≤ 1 + K₀' := by
      have hle : ∫ ω, Z 0 ω ^ (2 * r) ∂P ≤ ∫ ω, (1 + Z 0 ω ^ (2 * (r + 1))) ∂P :=
        integral_mono_ae hint_r0 ((integrable_const (1 : ℝ)).add hint_succ)
          (.of_forall fun ω ↦ by
            have := abs_pow_le_one_add_even_pow (r := 2 * r) (m := r + 1) (by omega) (Z 0 ω)
            rwa [pow_mul, sq_abs, ← pow_mul] at this)
      rw [integral_add (integrable_const (1 : ℝ)) hint_succ, integral_const,
        probReal_univ, smul_eq_mul, one_mul] at hle
      linarith [le_max_left K₀ 0]
    have hZr_bd (s : ℝ≥0) : ∫ ω, Z s ω ^ (2 * r) ∂P ≤ Kr :=
      (hKr hε hm_cont hbc_cont hm_bd hZ2 hZ_ito hint_r0 hinit_r0 s).2
    let cc : ℝ≥0 → ℝ := fun s ↦ 1 - mproc s ^ 2
    let dc : ℝ≥0 → ℝ := fun s ↦ -mproc s
    let bc : ℝ≥0 → ℝ := fun s ↦ mproc s * (∫ ω, Z s ω ^ 2 ∂P) + (∫ ω, Z s ω ^ 3 ∂P) / 3
    obtain ⟨hint_q, -, hZp_eq, hcont_q, hintOn_g, hae_higher, -, -, -⟩ :=
      integral_pow_eq_of_polyDrift hbc_cont (continuous_const.sub (hm_cont.pow 2))
        hm_cont.neg hε0 hZ_ito (by omega : 1 ≤ r + 1) hint_succ
    refine ⟨hint_q (2 * (r + 1)) le_rfl t, ?_⟩
    let y : ℝ → ℝ := fun u ↦ ∫ ω, Z u.toNNReal ω ^ (2 * (r + 1)) ∂P
    let g : ℝ → ℝ := fun u ↦ ∫ ω, polyPowDrift bc cc dc ε (2 * (r + 1)) Z u.toNNReal ω ∂P
    have hy_cont : ContinuousOn y (Ici 0) :=
      ((hcont_q (2 * (r + 1)) le_rfl).comp continuous_real_toNNReal).continuousOn
    have hy0 : y 0 ≤ Cbd := by
      dsimp only [y]
      rw [Real.toNNReal_zero]
      exact (hinit_succ.trans (le_max_left K₀ 0)).trans
        ((by linarith : K₀' ≤ 1 + K₀').trans (le_max_left _ _))
    have hstep (s₁ s₂ : ℝ) (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) :
        y s₂ - y s₁ ≤ ∫ u in Ioc s₁ s₂, g u := by
      have hs₂ : 0 ≤ s₂ := hs₁.trans hs₁₂
      have heq1 : y s₁ = y 0 + ∫ u in Ioc 0 s₁, g u := by
        have h := hZp_eq (2 * (r + 1)) (by omega) (by omega) s₁.toNNReal
        dsimp only [y, g, bc, cc, dc]
        simpa [Real.toNNReal_zero, Real.coe_toNNReal s₁ hs₁] using h
      have heq2 : y s₂ = y 0 + ∫ u in Ioc 0 s₂, g u := by
        have h := hZp_eq (2 * (r + 1)) (by omega) (by omega) s₂.toNNReal
        dsimp only [y, g, bc, cc, dc]
        simpa [Real.toNNReal_zero, Real.coe_toNNReal s₂ hs₂] using h
      have hint2 : IntegrableOn g (Ioc 0 s₂) := by
        have h := hintOn_g (2 * (r + 1)) (by omega) (by omega) s₂.toNNReal
        dsimp only [g, bc, cc, dc]
        simpa [Real.coe_toNNReal s₂ hs₂] using h
      have hunion : Ioc (0 : ℝ) s₂ = Ioc 0 s₁ ∪ Ioc s₁ s₂ := (Ioc_union_Ioc_eq_Ioc hs₁ hs₁₂).symm
      rw [heq2, heq1, hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc
        (hint2.mono_set (Ioc_subset_Ioc_right hs₁₂))
        (hint2.mono_set (Ioc_subset_Ioc_left hs₁))]
      linarith
    have hdec : ∀ᵐ u ∂volume, 0 ≤ u → Cbd < y u → g u ≤ 0 := by
      filter_upwards [hae_higher] with u hu_hi hu_nn hy_gt
      have hi_hi : Integrable (fun ω ↦ Z u.toNNReal ω ^ (2 * (r + 1) + 2)) P := hu_hi hu_nn
      set s : ℝ≥0 := u.toNNReal
      have hcast_k : (((2 * (r + 1) : ℕ) : ℝ)) = k := by dsimp only [k]; push_cast; ring
      have hcast_km1 : (((2 * (r + 1) - 1 : ℕ) : ℝ)) = 2 * (r : ℝ) + 1 := by
        have hsub : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
        rw [hsub]; push_cast; ring
      have hdecomp : g u =
          k * bc s * (∫ ω, Z s ω ^ (2 * r + 1) ∂P) +
          k * cc s * y u +
          (∫ ω, (k * dc s * Z s ω ^ (2 * (r + 1) + 1) -
            (k / 3) * Z s ω ^ (2 * (r + 1) + 2)) ∂P) +
          ε * k * (2 * (r : ℝ) + 1) * (∫ ω, Z s ω ^ (2 * r) ∂P) := by
        have hpt (ω : Ω) :
            polyPowDrift bc cc dc ε (2 * (r + 1)) Z s ω =
              k * bc s * Z s ω ^ (2 * r + 1) +
              k * cc s * Z s ω ^ (2 * (r + 1)) +
              (k * dc s * Z s ω ^ (2 * (r + 1) + 1) -
                (k / 3) * Z s ω ^ (2 * (r + 1) + 2)) +
              ε * k * (2 * (r : ℝ) + 1) * Z s ω ^ (2 * r) := by
          have hs1 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
          have hs2 : 2 * (r + 1) - 2 = 2 * r := by omega
          rw [polyPowDrift_apply, polyDrift_apply, hcast_k, hcast_km1, hs1, hs2]
          ring
        dsimp only [g, y]
        change (∫ ω, polyPowDrift bc cc dc ε (2 * (r + 1)) Z s ω ∂P) = _
        simp_rw [hpt]
        have i1 := (hint_q (2 * r + 1) (by omega) s).const_mul (k * bc s)
        have i2 := (hint_q (2 * (r + 1)) le_rfl s).const_mul (k * cc s)
        have i3a := (integrable_pow_of_even_bound (m := r + 2) (q := 2 * (r + 1) + 1)
          (by omega) (hZ_meas s) hi_hi).const_mul (k * dc s)
        have i3b := hi_hi.const_mul (k / 3)
        have i4 := (hint_q (2 * r) (by omega) s).const_mul (ε * k * (2 * (r : ℝ) + 1))
        rw [integral_add
            (f := fun ω ↦ k * bc s * Z s ω ^ (2 * r + 1) + k * cc s * Z s ω ^ (2 * (r + 1)) +
              (k * dc s * Z s ω ^ (2 * (r + 1) + 1) - (k / 3) * Z s ω ^ (2 * (r + 1) + 2)))
            (g := fun ω ↦ ε * k * (2 * (r : ℝ) + 1) * Z s ω ^ (2 * r))
            ((i1.add i2).add (i3a.sub i3b)) i4,
          integral_add
            (f := fun ω ↦ k * bc s * Z s ω ^ (2 * r + 1) + k * cc s * Z s ω ^ (2 * (r + 1)))
            (g := fun ω ↦ k * dc s * Z s ω ^ (2 * (r + 1) + 1) -
              (k / 3) * Z s ω ^ (2 * (r + 1) + 2))
            (i1.add i2) (i3a.sub i3b),
          integral_add
            (f := fun ω ↦ k * bc s * Z s ω ^ (2 * r + 1))
            (g := fun ω ↦ k * cc s * Z s ω ^ (2 * (r + 1))) i1 i2,
          integral_const_mul, integral_const_mul, integral_const_mul]
      have hy_nn : 0 ≤ y u := integral_nonneg fun ω ↦ even_pow_nonneg (r + 1) _
      have hm_le : |mproc s| ≤ M₁' := (hm_bd s).trans (le_max_left M₁ 0)
      have h2_le : ∫ ω, Z s ω ^ 2 ∂P ≤ B₂' := (hZ2 s).trans (le_max_left B₂ 0)
      have h2_nn : 0 ≤ ∫ ω, Z s ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
      have hr_nn : 0 ≤ ∫ ω, Z s ω ^ (2 * r) ∂P := integral_nonneg fun ω ↦ even_pow_nonneg r _
      have h4_le : ∫ ω, Z s ω ^ 4 ∂P ≤ 1 + y u := by
        have hle : ∫ ω, Z s ω ^ 4 ∂P ≤ ∫ ω, (1 + Z s ω ^ (2 * (r + 1))) ∂P :=
          integral_mono_ae (hint_q 4 (by omega) s)
            ((integrable_const (1 : ℝ)).add (hint_q (2 * (r + 1)) le_rfl s))
            (.of_forall fun ω ↦ by
              have := abs_pow_le_one_add_even_pow (r := 4) (m := r + 1) (by omega) (Z s ω)
              rwa [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul] at this)
        rw [integral_add (integrable_const (1 : ℝ)) (hint_q (2 * (r + 1)) le_rfl s),
          integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
        exact hle
      have h3_sq : (∫ ω, Z s ω ^ 3 ∂P) ^ 2 ≤ B₂' * (1 + y u) := by
        have hcs := sq_integral_mul_le (P := P) (f := fun ω ↦ Z s ω) (g := fun ω ↦ Z s ω ^ 2)
          (hint_q 2 (by omega) s)
          (by convert hint_q 4 (by omega) s using 2; ring)
          (by convert hint_q 3 (by omega) s using 2; ring)
        have h3_eq : (∫ ω, Z s ω * Z s ω ^ 2 ∂P) = ∫ ω, Z s ω ^ 3 ∂P :=
          integral_congr_ae (.of_forall fun ω ↦ by dsimp only; ring)
        have h4_eq : (∫ ω, (Z s ω ^ 2) ^ 2 ∂P) = ∫ ω, Z s ω ^ 4 ∂P :=
          integral_congr_ae (.of_forall fun ω ↦ by dsimp only; ring)
        rw [h3_eq, h4_eq] at hcs
        exact hcs.trans (mul_le_mul h2_le h4_le
          (integral_nonneg fun ω ↦ even_pow_nonneg 2 _) (le_max_right B₂ 0))
      have h2r1_le_1y : |∫ ω, Z s ω ^ (2 * r + 1) ∂P| ≤ 1 + y u := by
        refine abs_integral_le_integral_abs.trans ?_
        have hle : ∫ ω, |Z s ω ^ (2 * r + 1)| ∂P ≤ ∫ ω, (1 + Z s ω ^ (2 * (r + 1))) ∂P :=
          integral_mono_ae (hint_q (2 * r + 1) (by omega) s).abs
            ((integrable_const (1 : ℝ)).add (hint_q (2 * (r + 1)) le_rfl s))
            (.of_forall fun ω ↦ by
              dsimp only
              rw [abs_pow]
              exact abs_pow_le_one_add_even_pow (r := 2 * r + 1) (m := r + 1) (by omega) (Z s ω))
        rw [integral_add (integrable_const (1 : ℝ)) (hint_q (2 * (r + 1)) le_rfl s),
          integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
        exact hle
      have h2r1_sq : (∫ ω, Z s ω ^ (2 * r + 1) ∂P) ^ 2 ≤ Kr * y u := by
        have hcs := sq_integral_mul_le (P := P) (f := fun ω ↦ Z s ω ^ r)
          (g := fun ω ↦ Z s ω ^ (r + 1))
          (by convert hint_q (2 * r) (by omega) s using 2; ring)
          (by convert hint_q (2 * (r + 1)) le_rfl s using 2; ring)
          (by convert hint_q (2 * r + 1) (by omega) s using 2; ring)
        have hp1 : (∫ ω, Z s ω ^ r * Z s ω ^ (r + 1) ∂P) = ∫ ω, Z s ω ^ (2 * r + 1) ∂P :=
          integral_congr_ae (.of_forall fun ω ↦ by
            dsimp only; rw [← pow_add, show r + (r + 1) = 2 * r + 1 by omega])
        have hp2 : (∫ ω, (Z s ω ^ r) ^ 2 ∂P) = ∫ ω, Z s ω ^ (2 * r) ∂P :=
          integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [← pow_mul, mul_comm r 2])
        have hp3 : (∫ ω, (Z s ω ^ (r + 1)) ^ 2 ∂P) = ∫ ω, Z s ω ^ (2 * (r + 1)) ∂P :=
          integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [← pow_mul, mul_comm (r + 1) 2])
        rw [hp1, hp2, hp3] at hcs
        exact hcs.trans (mul_le_mul (hZr_bd s) le_rfl hy_nn hKr0)
      have hterm1 : k * bc s * (∫ ω, Z s ω ^ (2 * r + 1) ∂P) ≤
          k * (M₁' * B₂' * (1 + y u) + B₂' * (1 + y u) + Kr * y u) := by
        have h1 : |mproc s * (∫ ω, Z s ω ^ 2 ∂P) * (∫ ω, Z s ω ^ (2 * r + 1) ∂P)| ≤
            M₁' * B₂' * (1 + y u) := by
          rw [abs_mul, abs_mul, abs_of_nonneg h2_nn]
          exact mul_le_mul (mul_le_mul hm_le h2_le h2_nn (le_max_right M₁ 0)) h2r1_le_1y
            (abs_nonneg _) (mul_nonneg (le_max_right M₁ 0) (le_max_right B₂ 0))
        have h2 : ((∫ ω, Z s ω ^ 3 ∂P) / 3) * (∫ ω, Z s ω ^ (2 * r + 1) ∂P) ≤
            B₂' * (1 + y u) + Kr * y u := by
          have hamgm :=
            two_mul_le_add_sq ((∫ ω, Z s ω ^ 3 ∂P) / 3) (∫ ω, Z s ω ^ (2 * r + 1) ∂P)
          have hdiv9 : ((∫ ω, Z s ω ^ 3 ∂P) / 3) ^ 2 ≤ (∫ ω, Z s ω ^ 3 ∂P) ^ 2 := by
            have := sq_nonneg (∫ ω, Z s ω ^ 3 ∂P)
            linarith [show ((∫ ω, Z s ω ^ 3 ∂P) / 3) ^ 2 = (∫ ω, Z s ω ^ 3 ∂P) ^ 2 / 9 by ring]
          have h2_le_sum : 2 * (((∫ ω, Z s ω ^ 3 ∂P) / 3) * (∫ ω, Z s ω ^ (2 * r + 1) ∂P)) ≤
              B₂' * (1 + y u) + Kr * y u := by
            calc 2 * (((∫ ω, Z s ω ^ 3 ∂P) / 3) * (∫ ω, Z s ω ^ (2 * r + 1) ∂P))
              _ = 2 * ((∫ ω, Z s ω ^ 3 ∂P) / 3) * (∫ ω, Z s ω ^ (2 * r + 1) ∂P) := by ring
              _ ≤ ((∫ ω, Z s ω ^ 3 ∂P) / 3) ^ 2 + (∫ ω, Z s ω ^ (2 * r + 1) ∂P) ^ 2 := hamgm
              _ ≤ (∫ ω, Z s ω ^ 3 ∂P) ^ 2 + (∫ ω, Z s ω ^ (2 * r + 1) ∂P) ^ 2 :=
                  add_le_add hdiv9 le_rfl
              _ ≤ B₂' * (1 + y u) + Kr * y u := add_le_add h3_sq h2r1_sq
          have hsum_nn : 0 ≤ B₂' * (1 + y u) + Kr * y u := by
            have : 0 ≤ B₂' := le_max_right B₂ 0
            positivity
          linarith
        have hsplit : bc s * (∫ ω, Z s ω ^ (2 * r + 1) ∂P) =
            mproc s * (∫ ω, Z s ω ^ 2 ∂P) * (∫ ω, Z s ω ^ (2 * r + 1) ∂P) +
            ((∫ ω, Z s ω ^ 3 ∂P) / 3) * (∫ ω, Z s ω ^ (2 * r + 1) ∂P) := by
          dsimp only [bc]; ring
        rw [mul_assoc, hsplit]
        exact mul_le_mul_of_nonneg_left
          ((add_le_add ((le_abs_self _).trans h1) h2).trans_eq (by ring)) hk_pos.le
      have hterm2 : k * cc s * y u ≤ k * (1 + M₁' ^ 2) * y u := by
        have hcc : cc s ≤ 1 + M₁' ^ 2 := by
          dsimp only [cc]
          nlinarith [sq_nonneg (mproc s)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcc hk_pos.le) hy_nn
      have hterm3 : (∫ ω, (k * dc s * Z s ω ^ (2 * (r + 1) + 1) -
            (k / 3) * Z s ω ^ (2 * (r + 1) + 2)) ∂P) ≤
          6 * k * M₁' ^ 2 * y u - c_damp * (∫ ω, Z s ω ^ (2 * (r + 1) + 2) ∂P) := by
        have hdc : |dc s| ≤ M₁' := by dsimp only [dc]; rwa [abs_neg]
        have hpt (ω : Ω) :
            k * dc s * Z s ω ^ (2 * (r + 1) + 1) - (k / 3) * Z s ω ^ (2 * (r + 1) + 2) ≤
              6 * k * M₁' ^ 2 * Z s ω ^ (2 * (r + 1)) -
                c_damp * Z s ω ^ (2 * (r + 1) + 2) := by
          have hb := even_cubic_lin_bound (le_max_right M₁ 0) hdc (r + 1) (z := Z s ω)
          have h1 : k * dc s * Z s ω ^ (2 * (r + 1) + 1) - (k / 3) * Z s ω ^ (2 * (r + 1) + 2) =
              k * (dc s * Z s ω ^ (2 * (r + 1) + 1) -
                (1 / 3 : ℝ) * Z s ω ^ (2 * (r + 1) + 2)) := by ring
          have h2 : 6 * k * M₁' ^ 2 * Z s ω ^ (2 * (r + 1)) -
                c_damp * Z s ω ^ (2 * (r + 1) + 2) =
              k * (6 * M₁' ^ 2 * Z s ω ^ (2 * (r + 1)) -
                (1 / 6 : ℝ) * Z s ω ^ (2 * (r + 1) + 2)) := by
            dsimp only [c_damp]; ring
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_left hb hk_pos.le
        have i3a : Integrable (fun ω ↦ k * dc s * Z s ω ^ (2 * (r + 1) + 1)) P :=
          (integrable_pow_of_even_bound (m := r + 2) (q := 2 * (r + 1) + 1)
            (by omega) (hZ_meas s) hi_hi).const_mul (k * dc s)
        have i3b : Integrable (fun ω ↦ (k / 3) * Z s ω ^ (2 * (r + 1) + 2)) P :=
          hi_hi.const_mul (k / 3)
        have i_r1 : Integrable (fun ω ↦ 6 * k * M₁' ^ 2 * Z s ω ^ (2 * (r + 1))) P :=
          (hint_q (2 * (r + 1)) le_rfl s).const_mul (6 * k * M₁' ^ 2)
        have i_r2 : Integrable (fun ω ↦ c_damp * Z s ω ^ (2 * (r + 1) + 2)) P :=
          hi_hi.const_mul c_damp
        have hmono := integral_mono_ae (i3a.sub i3b) (i_r1.sub i_r2) (.of_forall hpt)
        have hrhs : ∫ ω, (6 * k * M₁' ^ 2 * Z s ω ^ (2 * (r + 1)) -
              c_damp * Z s ω ^ (2 * (r + 1) + 2)) ∂P =
            6 * k * M₁' ^ 2 * y u - c_damp * ∫ ω, Z s ω ^ (2 * (r + 1) + 2) ∂P := by
          rw [integral_sub i_r1 i_r2, integral_const_mul, integral_const_mul]
        exact (hmono.trans_eq hrhs)
      have hterm4 : ε * k * (2 * (r : ℝ) + 1) * (∫ ω, Z s ω ^ (2 * r) ∂P) ≤
          k * ((2 * (r : ℝ) + 1) * Kr) := by
        have h1 : ε * k * (2 * (r : ℝ) + 1) ≤ 1 * k * (2 * (r : ℝ) + 1) := by
          have : 0 ≤ k * (2 * (r : ℝ) + 1) := by positivity
          nlinarith
        have h2 : ε * k * (2 * (r : ℝ) + 1) * (∫ ω, Z s ω ^ (2 * r) ∂P) ≤
            k * (2 * (r : ℝ) + 1) * Kr := by
          calc ε * k * (2 * (r : ℝ) + 1) * (∫ ω, Z s ω ^ (2 * r) ∂P)
            _ ≤ (1 * k * (2 * (r : ℝ) + 1)) * Kr :=
                mul_le_mul h1 (hZr_bd s) hr_nn (by positivity)
            _ = k * (2 * (r : ℝ) + 1) * Kr := by ring
        linarith
      have hdamped :
          A * y u - c_damp * (∫ ω, Z s ω ^ (2 * (r + 1) + 2) ∂P) ≤
            A * (max 1 (A / c_damp)) ^ (2 * (r + 1)) := by
        have hpt := even_poly_damped_bound (m := r + 1) hA_pos hc_pos
        have i1 : Integrable (fun ω ↦ A * Z s ω ^ (2 * (r + 1))) P :=
          (hint_q (2 * (r + 1)) le_rfl s).const_mul A
        have i2 : Integrable (fun ω ↦ c_damp * Z s ω ^ (2 * (r + 1) + 2)) P :=
          hi_hi.const_mul c_damp
        have hmono :=
          integral_mono_ae (i1.sub i2) (integrable_const _) (.of_forall fun ω ↦ hpt (Z s ω))
        have hlhs : ∫ ω, (A * Z s ω ^ (2 * (r + 1)) - c_damp * Z s ω ^ (2 * (r + 1) + 2)) ∂P =
            A * y u - c_damp * ∫ ω, Z s ω ^ (2 * (r + 1) + 2) ∂P := by
          rw [integral_sub i1 i2, integral_const_mul, integral_const_mul]
        have hrhs : ∫ _ : Ω, A * (max 1 (A / c_damp)) ^ (2 * (r + 1)) ∂P =
            A * (max 1 (A / c_damp)) ^ (2 * (r + 1)) := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
        exact (hlhs ▸ hrhs ▸ hmono)
      have hCbd_ge : C_const + A * (max 1 (A / c_damp)) ^ (2 * (r + 1)) + 1 ≤ Cbd :=
        le_max_right _ _
      have hA_eq :
          k * (M₁' * B₂' * (1 + y u) + B₂' * (1 + y u) + Kr * y u) +
            k * (1 + M₁' ^ 2) * y u + 6 * k * M₁' ^ 2 * y u +
            k * ((2 * (r : ℝ) + 1) * Kr) - c_damp * (∫ ω, Z s ω ^ (2 * (r + 1) + 2) ∂P) =
          C_const + (A * y u - c_damp * (∫ ω, Z s ω ^ (2 * (r + 1) + 2) ∂P)) - y u := by
        dsimp only [A, C_const]
        ring
      have hg_le1 : g u ≤ k * (M₁' * B₂' * (1 + y u) + B₂' * (1 + y u) + Kr * y u) +
            k * (1 + M₁' ^ 2) * y u + 6 * k * M₁' ^ 2 * y u +
            k * ((2 * (r : ℝ) + 1) * Kr) - c_damp * (∫ ω, Z s ω ^ (2 * (r + 1) + 2) ∂P) := by
        linarith only [hdecomp, hterm1, hterm2, hterm3, hterm4]
      linarith only [hg_le1, hA_eq, hdamped, hCbd_ge, hy_gt]
    simpa only [y, Real.toNNReal_coe] using
      integral_barrier_Ici hy_cont hy0 hstep hdec t (NNReal.coe_nonneg t)

/-! ### Uniform-in-$\alpha$ second and higher centered moment bounds (Propositions 3.1 and 3.2) -/

/-- Uniform-in-$\alpha$ second moment control: for every $\alpha \ge 0$, $\varepsilon \in (0, 1]$,
and $t \ge 0$, the second moment satisfies
$\mathbb{E}[X_t^2 + Y_t^2] \le \max(8, \mathbb{E}[X_0^2 + Y_0^2])$. -/
theorem second_moment_control {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α ε : ℝ} (_hα : 0 ≤ α) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    {X Y : ℝ≥0 → Ω → ℝ} (hsol : IsMFLDASolution ℱ B B' P α ε X Y)
    (hint2 : Integrable (fun ω ↦ X 0 ω ^ 2 + Y 0 ω ^ 2) P) (t : ℝ≥0) :
    Integrable (fun ω ↦ X t ω ^ 2 + Y t ω ^ 2) P ∧
      ∫ ω, (X t ω ^ 2 + Y t ω ^ 2) ∂P ≤ max 8 (∫ ω, (X 0 ω ^ 2 + Y 0 ω ^ 2) ∂P) := by
  have hX0 := aestronglyMeasurable_X hsol 0
  have hY0 := aestronglyMeasurable_Y hsol 0
  obtain ⟨hintX0, hintY0⟩ := integrable_left_of_sum_even (m := 1) hX0 hY0 hint2
  let aX : ℝ≥0 → ℝ := (fun _ ↦ -α) * meanProcess P Y
  let aY : ℝ≥0 → ℝ := (fun _ ↦ α) * meanProcess P X
  obtain ⟨hintXq, -, hX2_eq, hcontX, hintOnX, haeX4, -, -, -⟩ :=
    integral_pow_eq_of_polyDrift (continuous_const.mul hsol.continuous_mean_Y)
      continuous_const continuous_const hε.1.le (mflda_drift_X hsol) le_rfl hintX0
  obtain ⟨hintYq, -, hY2_eq, hcontY, hintOnY, haeY4, -, -, -⟩ :=
    integral_pow_eq_of_polyDrift (continuous_const.mul hsol.continuous_mean_X)
      continuous_const continuous_const hε.1.le (mflda_drift_Y hsol) le_rfl hintY0
  refine ⟨(hintXq 2 le_rfl t).add (hintYq 2 le_rfl t), ?_⟩
  let y : ℝ → ℝ := fun u ↦ (∫ ω, X u.toNNReal ω ^ 2 ∂P) + (∫ ω, Y u.toNNReal ω ^ 2 ∂P)
  let g : ℝ → ℝ := fun u ↦
    (∫ ω, polyPowDrift aX (fun _ ↦ 1) (fun _ ↦ 0) ε 2 X u.toNNReal ω ∂P) +
      (∫ ω, polyPowDrift aY (fun _ ↦ 1) (fun _ ↦ 0) ε 2 Y u.toNNReal ω ∂P)
  have hy_eq (s : ℝ≥0) : ∫ ω, (X s ω ^ 2 + Y s ω ^ 2) ∂P = y s := by
    rw [integral_add (hintXq 2 le_rfl s) (hintYq 2 le_rfl s)]
    simp [y]
  rw [hy_eq t, hy_eq 0]
  have hy_cont : ContinuousOn y (Ici 0) :=
    (((hcontX 2 le_rfl).add (hcontY 2 le_rfl)).comp continuous_real_toNNReal).continuousOn
  have hstep (s₁ s₂ : ℝ) (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) :
      y s₂ - y s₁ ≤ ∫ u in Ioc s₁ s₂, g u := by
    have hs₂ : 0 ≤ s₂ := hs₁.trans hs₁₂
    have heq (s : ℝ) (hs : 0 ≤ s) : y s = y 0 + ∫ u in Ioc 0 s, g u := by
      have hx := hX2_eq 2 le_rfl le_rfl s.toNNReal
      have hy' := hY2_eq 2 le_rfl le_rfl s.toNNReal
      have hi1 := (hintOnX 2 le_rfl le_rfl s.toNNReal).mono_set
        (by rw [Real.coe_toNNReal s hs])
      have hi2 := (hintOnY 2 le_rfl le_rfl s.toNNReal).mono_set
        (by rw [Real.coe_toNNReal s hs])
      rw [Real.coe_toNNReal s hs] at hx hy'
      dsimp only [y, g]
      rw [Real.toNNReal_zero, hx, hy']
      have hadd := integral_add (μ := volume.restrict (Ioc 0 s)) hi1 hi2
      change (∫ ω, X 0 ω ^ 2 ∂P) + _ + ((∫ ω, Y 0 ω ^ 2 ∂P) + _) =
        (∫ ω, X 0 ω ^ 2 ∂P) + (∫ ω, Y 0 ω ^ 2 ∂P) +
          ∫ u in Ioc 0 s, ((∫ ω, polyPowDrift aX (fun _ ↦ 1) (fun _ ↦ 0) ε 2 X u.toNNReal ω ∂P) +
            ∫ ω, polyPowDrift aY (fun _ ↦ 1) (fun _ ↦ 0) ε 2 Y u.toNNReal ω ∂P)
      change ∫ u in Ioc 0 s,
          ((∫ ω, polyPowDrift aX (fun _ ↦ 1) (fun _ ↦ 0) ε 2 X u.toNNReal ω ∂P) +
            ∫ ω, polyPowDrift aY (fun _ ↦ 1) (fun _ ↦ 0) ε 2 Y u.toNNReal ω ∂P) =
        (∫ u in Ioc 0 s, ∫ ω, polyPowDrift aX (fun _ ↦ 1) (fun _ ↦ 0) ε 2 X u.toNNReal ω ∂P) +
          (∫ u in Ioc 0 s, ∫ ω, polyPowDrift aY (fun _ ↦ 1) (fun _ ↦ 0) ε 2 Y u.toNNReal ω ∂P)
        at hadd
      rw [hadd]
      ring
    have heq1 := heq s₁ hs₁
    have heq2 := heq s₂ hs₂
    have hint2g : IntegrableOn g (Ioc 0 s₂) :=
      ((hintOnX 2 le_rfl le_rfl s₂.toNNReal).mono_set
        (by rw [Real.coe_toNNReal s₂ hs₂])).add
        ((hintOnY 2 le_rfl le_rfl s₂.toNNReal).mono_set
          (by rw [Real.coe_toNNReal s₂ hs₂]))
    have hunion : Ioc (0 : ℝ) s₂ = Ioc 0 s₁ ∪ Ioc s₁ s₂ := (Ioc_union_Ioc_eq_Ioc hs₁ hs₁₂).symm
    rw [heq2, heq1, hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc
      (hint2g.mono_set (Ioc_subset_Ioc_right hs₁₂))
      (hint2g.mono_set (Ioc_subset_Ioc_left hs₁))]
    linarith
  have hdec : ∀ᵐ u ∂volume, 0 ≤ u → max 8 (y 0) < y u → g u ≤ 0 := by
    filter_upwards [haeX4, haeY4] with u huX4 huY4 hu_nn hy_gt
    set s : ℝ≥0 := u.toNNReal
    have hiX4 : Integrable (fun ω ↦ X s ω ^ 4) P := huX4 hu_nn
    have hiY4 : Integrable (fun ω ↦ Y s ω ^ 4) P := huY4 hu_nn
    have hexp_comp {Z : ℝ≥0 → Ω → ℝ} {a : ℝ≥0 → ℝ}
        (hZ1 : Integrable (Z s) P) (hZ2 : Integrable (fun ω ↦ Z s ω ^ 2) P)
        (hZ4 : Integrable (fun ω ↦ Z s ω ^ 4) P) :
        ∫ ω, polyPowDrift a (fun _ ↦ 1) (fun _ ↦ 0) ε 2 Z s ω ∂P =
          2 * a s * meanProcess P Z s + 2 * (∫ ω, Z s ω ^ 2 ∂P) -
            (2 / 3) * (∫ ω, Z s ω ^ 4 ∂P) + 2 * ε := by
      have hpt (ω : Ω) :
          polyPowDrift a (fun _ ↦ 1) (fun _ ↦ 0) ε 2 Z s ω =
            2 * a s * Z s ω + 2 * Z s ω ^ 2 - (2 / 3) * Z s ω ^ 4 + 2 * ε := by
        rw [polyPowDrift_apply, polyDrift_apply]
        simp only [Nat.reduceSub, pow_one, pow_zero, Nat.cast_ofNat]
        ring
      simp_rw [hpt, meanProcess_apply]
      have i1 := hZ1.const_mul (2 * a s)
      have i2 := hZ2.const_mul (2 : ℝ)
      have i3 := hZ4.const_mul (2 / 3 : ℝ)
      rw [integral_add (f := fun ω ↦ 2 * a s * Z s ω + 2 * Z s ω ^ 2 - (2 / 3) * Z s ω ^ 4)
          (g := fun _ : Ω ↦ 2 * ε) ((i1.add i2).sub i3) (integrable_const (2 * ε)),
        integral_sub (f := fun ω ↦ 2 * a s * Z s ω + 2 * Z s ω ^ 2)
          (g := fun ω ↦ (2 / 3) * Z s ω ^ 4) (i1.add i2) i3,
        integral_add (f := fun ω ↦ 2 * a s * Z s ω) (g := fun ω ↦ 2 * Z s ω ^ 2) i1 i2,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hg_eq : g u = 2 * y u - (2 / 3) * ((∫ ω, X s ω ^ 4 ∂P) + (∫ ω, Y s ω ^ 4 ∂P)) +
        4 * ε := by
      dsimp only [g, y]
      rw [hexp_comp (by simpa using hintXq 1 (by omega) s) (hintXq 2 le_rfl s) hiX4,
        hexp_comp (by simpa using hintYq 1 (by omega) s) (hintYq 2 le_rfl s) hiY4]
      dsimp only [aX, aY]
      simp only [Pi.mul_apply]
      ring
    have hcsX : (∫ ω, X s ω ^ 2 ∂P) ^ 2 ≤ ∫ ω, X s ω ^ 4 ∂P := by
      have h := sq_integral_le_integral_sq (hintXq 2 le_rfl s)
        (by convert hiX4 using 2; ring)
      exact h.trans_eq (integral_congr_ae (.of_forall fun ω ↦ by ring))
    have hcsY : (∫ ω, Y s ω ^ 2 ∂P) ^ 2 ≤ ∫ ω, Y s ω ^ 4 ∂P := by
      have h := sq_integral_le_integral_sq (hintYq 2 le_rfl s)
        (by convert hiY4 using 2; ring)
      exact h.trans_eq (integral_congr_ae (.of_forall fun ω ↦ by ring))
    have hsq_sum : (1 / 2 : ℝ) * y u ^ 2 ≤ (∫ ω, X s ω ^ 4 ∂P) + (∫ ω, Y s ω ^ 4 ∂P) := by
      dsimp only [y]
      nlinarith [sq_nonneg ((∫ ω, X s ω ^ 2 ∂P) - (∫ ω, Y s ω ^ 2 ∂P))]
    have hgt8 : 8 < y u := (le_max_left 8 (y 0)).trans_lt hy_gt
    have hε1 : ε ≤ 1 := hε.2
    nlinarith
  exact integral_barrier_Ici hy_cont (le_max_right 8 (y 0)) hstep hdec t (NNReal.coe_nonneg t)

/-- Trapping bound for the mean squared norm: if $\mathbb{E}[X_0^2 + Y_0^2] \le 8$, then
$|m_t|^2 + |n_t|^2 \le 8$ for every $t \ge 0$. -/
theorem mean_norm_sq_le_eight {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α ε : ℝ} (hα : 0 ≤ α) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    {X Y : ℝ≥0 → Ω → ℝ} (hsol : IsMFLDASolution ℱ B B' P α ε X Y)
    (hint2 : Integrable (fun ω ↦ X 0 ω ^ 2 + Y 0 ω ^ 2) P)
    (hinit8 : ∫ ω, (X 0 ω ^ 2 + Y 0 ω ^ 2) ∂P ≤ 8) (t : ℝ≥0) :
    meanProcess P X t ^ 2 + meanProcess P Y t ^ 2 ≤ 8 := by
  obtain ⟨hint_t, hle⟩ := second_moment_control hα hε hsol hint2 t
  have hXt := aestronglyMeasurable_X hsol t
  have hYt := aestronglyMeasurable_Y hsol t
  obtain ⟨hX2, hY2⟩ := integrable_left_of_sum_even (m := 1) hXt hYt hint_t
  have hX1 : Integrable (X t) P := by
    simpa using integrable_pow_of_even_bound (m := 1) (q := 1) (by omega) hXt hX2
  have hY1 : Integrable (Y t) P := by
    simpa using integrable_pow_of_even_bound (m := 1) (q := 1) (by omega) hYt hY2
  have hmX := sq_integral_le_integral_sq hX1 hX2
  have hmY := sq_integral_le_integral_sq hY1 hY2
  rw [integral_add hX2 hY2, max_eq_left hinit8] at hle
  simp only [meanProcess_apply]
  linarith

private lemma centered_even_moment_setup {m : ℕ} (hm : 1 ≤ m) {M₀ : ℝ}
    {α ε : ℝ} (hα : 0 ≤ α) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ≥0 → Ω → ℝ} (hsol : IsMFLDASolution ℱ B B' P α ε X Y)
    (hintk : Integrable (fun ω ↦ X 0 ω ^ (m + m) + Y 0 ω ^ (m + m)) P)
    (hinitk : ∫ ω, (X 0 ω ^ (m + m) + Y 0 ω ^ (m + m)) ∂P ≤ M₀) :
    let M₀' : ℝ := max M₀ 0
    let B₂ : ℝ := max 8 (2 + M₀')
    let M₁ : ℝ := Real.sqrt B₂
    let K₀ : ℝ := (2 : ℝ) ^ (2 * m) * (M₀' + M₁ ^ (2 * m))
    Integrable (fun ω ↦ X 0 ω ^ (2 * m)) P ∧
    Integrable (fun ω ↦ Y 0 ω ^ (2 * m)) P ∧
    (∀ t : ℝ≥0,
      Integrable (fun ω ↦ X t ω ^ 2) P ∧
      Integrable (fun ω ↦ Y t ω ^ 2) P ∧
      |meanProcess P X t| ≤ M₁ ∧
      |meanProcess P Y t| ≤ M₁ ∧
      ∫ ω, centeredProcess P X t ω ^ 2 ∂P ≤ B₂ ∧
      ∫ ω, centeredProcess P Y t ω ^ 2 ∂P ≤ B₂ ∧
      (∫ ω, centeredProcess P X t ω ^ 2 ∂P) + (∫ ω, centeredProcess P Y t ω ^ 2 ∂P) ≤ B₂) ∧
    ∫ ω, centeredProcess P X 0 ω ^ (2 * m) ∂P ≤ K₀ ∧
    ∫ ω, centeredProcess P Y 0 ω ^ (2 * m) ∂P ≤ K₀ := by
  intro M₀' B₂ M₁ K₀
  have hk_eq : m + m = 2 * m := (two_mul m).symm
  have hX_meas (s : ℝ≥0) := aestronglyMeasurable_X hsol s
  have hY_meas (s : ℝ≥0) := aestronglyMeasurable_Y hsol s
  rw [hk_eq] at hintk hinitk
  obtain ⟨hintX2m, hintY2m⟩ := integrable_left_of_sum_even (hX_meas 0) (hY_meas 0) hintk
  have hintX2_0 : Integrable (fun ω ↦ X 0 ω ^ 2) P :=
    integrable_pow_of_even_bound (by omega) (hX_meas 0) hintX2m
  have hintY2_0 : Integrable (fun ω ↦ Y 0 ω ^ 2) P :=
    integrable_pow_of_even_bound (by omega) (hY_meas 0) hintY2m
  have hinit2_0 : ∫ ω, (X 0 ω ^ 2 + Y 0 ω ^ 2) ∂P ≤ 2 + M₀' := by
    have hle : ∫ ω, (X 0 ω ^ 2 + Y 0 ω ^ 2) ∂P ≤
        ∫ ω, ((1 + X 0 ω ^ (2 * m)) + (1 + Y 0 ω ^ (2 * m))) ∂P :=
      integral_mono_ae (hintX2_0.add hintY2_0)
        (((integrable_const (1 : ℝ)).add hintX2m).add ((integrable_const (1 : ℝ)).add hintY2m))
        (.of_forall fun ω ↦ by
          have hx := abs_pow_le_one_add_even_pow (r := 2) (m := m) (by omega) (X 0 ω)
          have hy := abs_pow_le_one_add_even_pow (r := 2) (m := m) (by omega) (Y 0 ω)
          rw [sq_abs] at hx hy
          linarith)
    have hsplit : ∫ ω, ((1 + X 0 ω ^ (2 * m)) + (1 + Y 0 ω ^ (2 * m))) ∂P =
        2 + ∫ ω, (X 0 ω ^ (2 * m) + Y 0 ω ^ (2 * m)) ∂P := by
      have hpt (ω : Ω) : (1 + X 0 ω ^ (2 * m)) + (1 + Y 0 ω ^ (2 * m)) =
          2 + (X 0 ω ^ (2 * m) + Y 0 ω ^ (2 * m)) := by ring
      simp_rw [hpt]
      rw [integral_add (integrable_const (2 : ℝ)) hintk,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith [le_max_left M₀ 0]
  have h2_ctrl (t : ℝ≥0) := second_moment_control hα hε hsol (hintX2_0.add hintY2_0) t
  have hB2_ge : max 8 (∫ ω, (X 0 ω ^ 2 + Y 0 ω ^ 2) ∂P) ≤ B₂ :=
    max_le_max_left 8 hinit2_0
  have hprop_t (t : ℝ≥0) :
      Integrable (fun ω ↦ X t ω ^ 2) P ∧
      Integrable (fun ω ↦ Y t ω ^ 2) P ∧
      |meanProcess P X t| ≤ M₁ ∧
      |meanProcess P Y t| ≤ M₁ ∧
      ∫ ω, centeredProcess P X t ω ^ 2 ∂P ≤ B₂ ∧
      ∫ ω, centeredProcess P Y t ω ^ 2 ∂P ≤ B₂ ∧
      (∫ ω, centeredProcess P X t ω ^ 2 ∂P) + (∫ ω, centeredProcess P Y t ω ^ 2 ∂P) ≤ B₂ := by
    obtain ⟨hint2_t, hle_t⟩ := h2_ctrl t
    obtain ⟨hX2_t, hY2_t⟩ := integrable_left_of_sum_even (m := 1) (hX_meas t) (hY_meas t) hint2_t
    have hX1_t : Integrable (X t) P := by
      simpa using integrable_pow_of_even_bound (m := 1) (q := 1) (by omega) (hX_meas t) hX2_t
    have hY1_t : Integrable (Y t) P := by
      simpa using integrable_pow_of_even_bound (m := 1) (q := 1) (by omega) (hY_meas t) hY2_t
    have hsum_le : (∫ ω, X t ω ^ 2 ∂P) + (∫ ω, Y t ω ^ 2 ∂P) ≤ B₂ := by
      rw [← integral_add hX2_t hY2_t]
      exact hle_t.trans hB2_ge
    have hX2_nn : 0 ≤ ∫ ω, X t ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hY2_nn : 0 ≤ ∫ ω, Y t ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hmX_sq : meanProcess P X t ^ 2 ≤ B₂ :=
      (sq_integral_le_integral_sq hX1_t hX2_t).trans (by linarith)
    have hmY_sq : meanProcess P Y t ^ 2 ≤ B₂ :=
      (sq_integral_le_integral_sq hY1_t hY2_t).trans (by linarith)
    have hmX_abs : |meanProcess P X t| ≤ M₁ :=
      Real.abs_le_sqrt hmX_sq
    have hmY_abs : |meanProcess P Y t| ≤ M₁ :=
      Real.abs_le_sqrt hmY_sq
    have hcX2 : ∫ ω, centeredProcess P X t ω ^ 2 ∂P =
        (∫ ω, X t ω ^ 2 ∂P) - meanProcess P X t ^ 2 := by
      have hpt (ω : Ω) : centeredProcess P X t ω ^ 2 =
          X t ω ^ 2 - 2 * meanProcess P X t * X t ω + meanProcess P X t ^ 2 := by
        simp only [centeredProcess_apply]; ring
      simp_rw [hpt]
      rw [integral_add
          (f := fun ω ↦ X t ω ^ 2 - 2 * meanProcess P X t * X t ω)
          (g := fun _ : Ω ↦ meanProcess P X t ^ 2)
          (hX2_t.sub (hX1_t.const_mul _)) (integrable_const _),
        integral_sub (f := fun ω ↦ X t ω ^ 2) (g := fun ω ↦ 2 * meanProcess P X t * X t ω)
          hX2_t (hX1_t.const_mul _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      change (∫ ω, X t ω ^ 2 ∂P) - 2 * meanProcess P X t * meanProcess P X t +
        meanProcess P X t ^ 2 = _
      ring
    have hcY2 : ∫ ω, centeredProcess P Y t ω ^ 2 ∂P =
        (∫ ω, Y t ω ^ 2 ∂P) - meanProcess P Y t ^ 2 := by
      have hpt (ω : Ω) : centeredProcess P Y t ω ^ 2 =
          Y t ω ^ 2 - 2 * meanProcess P Y t * Y t ω + meanProcess P Y t ^ 2 := by
        simp only [centeredProcess_apply]; ring
      simp_rw [hpt]
      rw [integral_add
          (f := fun ω ↦ Y t ω ^ 2 - 2 * meanProcess P Y t * Y t ω)
          (g := fun _ : Ω ↦ meanProcess P Y t ^ 2)
          (hY2_t.sub (hY1_t.const_mul _)) (integrable_const _),
        integral_sub (f := fun ω ↦ Y t ω ^ 2) (g := fun ω ↦ 2 * meanProcess P Y t * Y t ω)
          hY2_t (hY1_t.const_mul _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      change (∫ ω, Y t ω ^ 2 ∂P) - 2 * meanProcess P Y t * meanProcess P Y t +
        meanProcess P Y t ^ 2 = _
      ring
    have hmx_nn : 0 ≤ meanProcess P X t ^ 2 := sq_nonneg _
    have hmy_nn : 0 ≤ meanProcess P Y t ^ 2 := sq_nonneg _
    exact ⟨hX2_t, hY2_t, hmX_abs, hmY_abs, by linarith, by linarith, by linarith⟩
  have hinit_comp {U : ℝ≥0 → Ω → ℝ} (hU0_meas : AEStronglyMeasurable (U 0) P)
      (hintU : Integrable (fun ω ↦ U 0 ω ^ (2 * m)) P)
      (hU_le : ∫ ω, U 0 ω ^ (2 * m) ∂P ≤ M₀')
      (hm_le : |meanProcess P U 0| ≤ M₁) :
      ∫ ω, centeredProcess P U 0 ω ^ (2 * m) ∂P ≤ K₀ := by
    set c : ℝ := meanProcess P U 0
    have hc_pow : c ^ (2 * m) ≤ M₁ ^ (2 * m) := by
      rw [pow_mul, ← sq_abs, ← pow_mul]
      exact pow_le_pow_left₀ (abs_nonneg c) hm_le _
    have hpt (ω : Ω) :
        centeredProcess P U 0 ω ^ (2 * m) ≤
          (2 : ℝ) ^ (2 * m) * U 0 ω ^ (2 * m) + (2 : ℝ) ^ (2 * m) * c ^ (2 * m) := by
      simp only [centeredProcess_apply, c]
      have habs : |U 0 ω - c| ≤ 2 * max |U 0 ω| |c| := by
        calc |U 0 ω - c| ≤ |U 0 ω| + |c| := abs_sub _ _
          _ ≤ max |U 0 ω| |c| + max |U 0 ω| |c| := add_le_add (le_max_left _ _) (le_max_right _ _)
          _ = 2 * max |U 0 ω| |c| := by ring
      have hmax : (max |U 0 ω| |c|) ^ (2 * m) ≤ U 0 ω ^ (2 * m) + c ^ (2 * m) := by
        rcases le_total |U 0 ω| |c| with hle | hle
        · rw [max_eq_right hle, pow_mul, sq_abs, ← pow_mul]
          linarith [even_pow_nonneg m (U 0 ω)]
        · rw [max_eq_left hle, pow_mul, sq_abs, ← pow_mul]
          linarith [even_pow_nonneg m c]
      have hpow_eq : (U 0 ω - c) ^ (2 * m) = |U 0 ω - c| ^ (2 * m) := by
        rw [pow_mul, pow_mul, sq_abs]
      calc (U 0 ω - c) ^ (2 * m) = |U 0 ω - c| ^ (2 * m) := hpow_eq
        _ ≤ (2 * max |U 0 ω| |c|) ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg _) habs _
        _ = (2 : ℝ) ^ (2 * m) * (max |U 0 ω| |c|) ^ (2 * m) := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ (2 * m) * (U 0 ω ^ (2 * m) + c ^ (2 * m)) := by gcongr
        _ = (2 : ℝ) ^ (2 * m) * U 0 ω ^ (2 * m) + (2 : ℝ) ^ (2 * m) * c ^ (2 * m) := by ring
    have hmono := integral_mono_ae
      (by simpa only [centeredProcess_apply, meanProcess_apply] using
        integrable_centered_even_of_raw hm hU0_meas hintU)
      ((hintU.const_mul ((2 : ℝ) ^ (2 * m))).add (integrable_const _)) (.of_forall hpt)
    change ∫ ω, centeredProcess P U 0 ω ^ (2 * m) ∂P ≤
      ∫ ω, ((2 : ℝ) ^ (2 * m) * U 0 ω ^ (2 * m) + (2 : ℝ) ^ (2 * m) * c ^ (2 * m)) ∂P at hmono
    rw [integral_add (f := fun ω ↦ (2 : ℝ) ^ (2 * m) * U 0 ω ^ (2 * m))
        (g := fun _ : Ω ↦ (2 : ℝ) ^ (2 * m) * c ^ (2 * m))
        (hintU.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
    have h2m_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by positivity
    dsimp only [K₀]
    nlinarith
  have hX0_le : ∫ ω, X 0 ω ^ (2 * m) ∂P ≤ M₀' := by
    have hnn : 0 ≤ ∫ ω, Y 0 ω ^ (2 * m) ∂P := integral_nonneg fun _ ↦ even_pow_nonneg m _
    rw [integral_add hintX2m hintY2m] at hinitk
    linarith [le_max_left M₀ 0]
  have hY0_le : ∫ ω, Y 0 ω ^ (2 * m) ∂P ≤ M₀' := by
    have hnn : 0 ≤ ∫ ω, X 0 ω ^ (2 * m) ∂P := integral_nonneg fun _ ↦ even_pow_nonneg m _
    rw [integral_add hintX2m hintY2m] at hinitk
    linarith [le_max_left M₀ 0]
  exact ⟨hintX2m, hintY2m, hprop_t,
    hinit_comp (hX_meas 0) hintX2m hX0_le (hprop_t 0).2.2.1,
    hinit_comp (hY_meas 0) hintY2m hY0_le (hprop_t 0).2.2.2.1⟩

/-- Uniform-in-$\alpha$ centered even-moment bounds: for every even integer $k \ge 2$ and upper
bound $M_0$ on $\mathbb{E}[X_0^k + Y_0^k]$, there exists $C_k$ independent of $\alpha \ge 0$,
$\varepsilon \in (0, 1]$, and $t \ge 0$ such that
$\mathbb{E}[\tilde X_t^k + \tilde Y_t^k] \le C_k$. -/
theorem centered_even_moment_bounds {k : ℕ} (hk_even : Even k) (hk2 : 2 ≤ k) (M₀ : ℝ) :
    ∃ C_k : ℝ, ∀ {α ε : ℝ}, 0 ≤ α → ε ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
        {X Y : ℝ≥0 → Ω → ℝ},
        IsMFLDASolution ℱ B B' P α ε X Y →
        Integrable (fun ω ↦ X 0 ω ^ k + Y 0 ω ^ k) P →
        ∫ ω, (X 0 ω ^ k + Y 0 ω ^ k) ∂P ≤ M₀ →
        ∀ t : ℝ≥0,
          Integrable (fun ω ↦ centeredProcess P X t ω ^ k + centeredProcess P Y t ω ^ k) P ∧
          ∫ ω, (centeredProcess P X t ω ^ k + centeredProcess P Y t ω ^ k) ∂P ≤ C_k := by
  obtain ⟨m, rfl⟩ := hk_even
  have hm : 1 ≤ m := by omega
  have hk_eq : m + m = 2 * m := (two_mul m).symm
  let M₀' : ℝ := max M₀ 0
  let B₂ : ℝ := max 8 (2 + M₀')
  let M₁ : ℝ := Real.sqrt B₂
  let K₀ : ℝ := (2 : ℝ) ^ (2 * m) * (M₀' + M₁ ^ (2 * m))
  rcases eq_or_lt_of_le hm with rfl | hm2
  · refine ⟨B₂, fun {α ε} hα hε {Ω mΩ ℱ B B' P _ X Y} hsol hintk hinitk t ↦ ?_⟩
    obtain ⟨-, -, hprop_t, -, -⟩ := centered_even_moment_setup le_rfl hα hε hsol hintk hinitk
    obtain ⟨hX2_t, hY2_t, -, -, -, -, hsum_c2⟩ := hprop_t t
    have hXt := aestronglyMeasurable_X hsol t
    have hYt := aestronglyMeasurable_Y hsol t
    have hcX_int : Integrable (fun ω ↦ centeredProcess P X t ω ^ (1 + 1)) P := by
      simpa [centeredProcess_apply, meanProcess_apply] using
        integrable_centered_even_of_raw (m := 1) le_rfl hXt hX2_t
    have hcY_int : Integrable (fun ω ↦ centeredProcess P Y t ω ^ (1 + 1)) P := by
      simpa [centeredProcess_apply, meanProcess_apply] using
        integrable_centered_even_of_raw (m := 1) le_rfl hYt hY2_t
    refine ⟨hcX_int.add hcY_int, ?_⟩
    rw [integral_add hcX_int hcY_int]
    exact hsum_c2
  · obtain ⟨K, -, hK⟩ := centered_single_even_moment_bound hm M₁ B₂ K₀
    refine ⟨2 * K, fun {α ε} hα hε {Ω mΩ ℱ B B' P _ X Y} hsol hintk hinitk t ↦ ?_⟩
    obtain ⟨hintX2m, hintY2m, hprop_t, hinitX0, hinitY0⟩ :=
      centered_even_moment_setup hm hα hε hsol hintk hinitk
    have hX0 := aestronglyMeasurable_X hsol 0
    have hY0 := aestronglyMeasurable_Y hsol 0
    have hintX4 : Integrable (fun ω ↦ X 0 ω ^ 4) P := by
      simpa using integrable_pow_of_even_bound (m := m) (q := 4) (by omega) hX0 hintX2m
    have hintY4 : Integrable (fun ω ↦ Y 0 ω ^ 4) P := by
      simpa using integrable_pow_of_even_bound (m := m) (q := 4) (by omega) hY0 hintY2m
    obtain ⟨-, hcX_ito, hbcX, _, _⟩ :=
      component_mean_and_centered (continuous_const.mul hsol.continuous_mean_Y) hε.1.le
        (mflda_drift_X hsol) hintX4
    obtain ⟨-, hcY_ito, hbcY, _, _⟩ :=
      component_mean_and_centered (continuous_const.mul hsol.continuous_mean_X) hε.1.le
        (mflda_drift_Y hsol) hintY4
    have hcX0 : Integrable (fun ω ↦ centeredProcess P X 0 ω ^ (2 * m)) P := by
      simpa [centeredProcess_apply, meanProcess_apply] using
        integrable_centered_even_of_raw hm hX0 hintX2m
    have hcY0 : Integrable (fun ω ↦ centeredProcess P Y 0 ω ^ (2 * m)) P := by
      simpa [centeredProcess_apply, meanProcess_apply] using
        integrable_centered_even_of_raw hm hY0 hintY2m
    have hresX := hK hε hsol.continuous_mean_X hbcX
      (fun s ↦ (hprop_t s).2.2.1) (fun s ↦ (hprop_t s).2.2.2.2.1)
      hcX_ito hcX0 hinitX0 t
    have hresY := hK hε hsol.continuous_mean_Y hbcY
      (fun s ↦ (hprop_t s).2.2.2.1) (fun s ↦ (hprop_t s).2.2.2.2.2.1)
      hcY_ito hcY0 hinitY0 t
    rw [hk_eq]
    refine ⟨hresX.1.add hresY.1, ?_⟩
    rw [integral_add hresX.1 hresY.1]
    linarith [hresX.2, hresY.2]

end

end Papers.arxiv_2604_11134
