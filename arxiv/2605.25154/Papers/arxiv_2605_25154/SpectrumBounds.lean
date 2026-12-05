module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Tadej, "Eigenvalues and
   eigenfunctions of the non-local dispersal with Neumann-type boundary condition and symmetric
   kernel", arXiv:2605.25154, https://arxiv.org/abs/2605.25154. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25154.Defs

import PaperLib.Analysis.Noncompactness.Operator

/-!
# Essential Spectrum, Variational Eigenvalue Bounds, and Spectral Gap

Establishes the essential spectrum characterization for the non-local Neumann dispersal operator,
the lower and upper bounds on its variational principal eigenvalue $\beta_1$, the existence and
strict positivity on $\overline{\Omega}$ of the principal eigenfunction for the non-local
Dirichlet operator, and the strict spectral gap under a disjoint equal-measure domain partition.

## Main declarations

- `essentialSpectrum_nonlocalNeumannOp_eq`, `sSup_essentialSpectrum_nonlocalNeumannOp`,
  `sSup_essentialSpectrum_nonlocalNeumannOp_eq_neg_minLocalPotential`: essential spectrum of
  `nonlocalNeumannOp J Ω` as `Set.image (-localPotential J Ω) (closure Ω)` and its supremum.
- `supContinuousSpectrum_le_principalRayleighSup`, `principalRayleighSup_lt_zero`, `beta1_bounds`:
  bounds `supContinuousSpectrum J Ω ≤ principalRayleighSup J Ω < 0` on bounded connected open `Ω`.
- `exists_dirichlet_principal_eigenpair`: principal eigenpair `(β₁, v₀)` of
  `nonlocalDirichletOp J Ω` with continuous extension `v₀_cont > 0` on `closure Ω`.
- `spectral_gap_of_domainProperties1`: strict gap `supContinuousSpectrum J Ω <
  principalRayleighSup J Ω` under `DomainProperties1 J Ω`.

## Source correspondence (`main.tex`, `arXiv:2605.25154`)

- `\label{thm:contninous_spectrum}` (`main.tex:271-280`): `essentialSpectrum_nonlocalNeumannOp_eq`,
  `sSup_essentialSpectrum_nonlocalNeumannOp`.
- `\label{thm:beta1_bounds}` (`main.tex:173-182`, `287-296`):
  `supContinuousSpectrum_le_principalRayleighSup`, `principalRayleighSup_lt_zero`, `beta1_bounds`.
- `\label{thm:dirichlet_principal_eigenvalue}` (`main.tex:184-190`):
  `exists_dirichlet_principal_eigenpair`.
- `\label{prop:spectral_gap}` (`main.tex:300-317`): `spectral_gap_of_domainProperties1`.
-/

public section
noncomputable section
open ContinuousLinearMap (essentialSpectrum)
open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2605_25154

/-! ### Geometric, measure-theoretic, and step-function helpers -/
private abbrev ESpace (n : ℕ) := EuclideanSpace ℝ (Fin n)
section Helpers

private lemma volume_singleton_euclidean_eq_zero {n : ℕ} (hn : 1 ≤ n) (x : ESpace n) :
    volume ({x} : Set (ESpace n)) = 0 :=
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; measure_singleton x

private lemma restrict_measure_ne_top_of_subset {n : ℕ} {Ω A : Set (ESpace n)}
    (hΩ : IsBoundedOpenDomain Ω) (hA : MeasurableSet A) (hAsub : A ⊆ Ω) :
    volume.restrict Ω A ≠ ⊤ := by
  rw [Measure.restrict_apply hA, inter_eq_left.mpr hAsub]
  exact ((measure_mono hAsub).trans_lt hΩ.volume_lt_top).ne

private lemma measureReal_restrict_of_subset {n : ℕ} {Ω A : Set (ESpace n)}
    (hA : MeasurableSet A) (hAsub : A ⊆ Ω) : (volume.restrict Ω).real A = volume.real A := by
  simp only [Measure.real, Measure.restrict_apply hA, inter_eq_left.mpr hAsub]
private lemma rpow_neg_half_sq {a : ℝ} (ha : 0 < a) : (a ^ (-(1 : ℝ) / 2)) ^ 2 = a⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num; exact Real.rpow_neg_one a
private lemma integrable_sq_of_lp {n : ℕ} {Ω : Set (ESpace n)}
    (v : Lp ℝ 2 (volume.restrict Ω)) : Integrable (fun x ↦ (v x) ^ 2) (volume.restrict Ω) :=
  ((Lp.memLp v).integrable_norm_rpow (by norm_num) (by norm_num)).congr
    (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, sq])
private lemma norm_sq_lp_eq_setIntegral {n : ℕ} {Ω : Set (ESpace n)}
    (v : Lp ℝ 2 (volume.restrict Ω)) : ‖v‖ ^ 2 = ∫ x in Ω, (v x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [inner, RCLike.re_to_real,
    star_trivial, sq])

private lemma exists_disjoint_equal_volume_subsets {n : ℕ} (hn : 1 ≤ n) {U : Set (ESpace n)}
    (hUopen : IsOpen U) (hUne : U.Nonempty) (hUfin : volume U < ⊤) :
    ∃ A B : Set (ESpace n), MeasurableSet A ∧ MeasurableSet B ∧ Disjoint A B ∧
      A ⊆ U ∧ B ⊆ U ∧ 0 < volume.real A ∧ volume.real A = volume.real B := by
  obtain ⟨p, hp⟩ := hUne; obtain ⟨ρ, hρpos, hball⟩ := Metric.isOpen_iff.mp hUopen p hp
  let e₀ : ESpace n := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hhalf : ‖(ρ / 2) • e₀‖ = ρ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
  let A := Metric.ball (p + (ρ / 2) • e₀) (ρ / 4); let B := Metric.ball (p - (ρ / 2) • e₀) (ρ / 4)
  have hAsub : A ⊆ U := fun x hx ↦ hball <| by
    rw [Metric.mem_ball] at hx ⊢
    have h1 : dist (p + (ρ / 2) • e₀) p = ρ / 2 := by rw [dist_self_add_left, hhalf]
    linarith [dist_triangle x (p + (ρ / 2) • e₀) p]
  have hBsub : B ⊆ U := fun x hx ↦ hball <| by
    rw [Metric.mem_ball] at hx ⊢
    have h1 : dist (p - (ρ / 2) • e₀) p = ρ / 2 := by rw [dist_self_sub_left, hhalf]
    linarith [dist_triangle x (p - (ρ / 2) • e₀) p]
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]; intro x hxA hxB; rw [Metric.mem_ball] at hxA hxB
    have hdist : dist (p + (ρ / 2) • e₀) (p - (ρ / 2) • e₀) = ρ := by
      rw [dist_eq_norm, add_sub_sub_cancel, ← two_smul ℝ, norm_smul,
        Real.norm_of_nonneg (by positivity), hhalf]; ring
    linarith [dist_triangle (p + (ρ / 2) • e₀) x (p - (ρ / 2) • e₀), dist_comm x (p + (ρ / 2) • e₀)]
  have hvol_eq : volume A = volume B := by
    have hpre : (fun x ↦ x + ρ • e₀) ⁻¹' A = B := by
      ext x; simp only [A, B, mem_preimage, Metric.mem_ball, dist_eq_norm]
      have heq : x + ρ • e₀ - (p + (ρ / 2) • e₀) = x - (p - (ρ / 2) • e₀) := by module
      rw [heq]
    rw [← hpre, measure_preimage_add_right]
  have hApos : 0 < volume A :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by positivity : 0 < ρ / 4))
  have hAfin : volume A ≠ ⊤ := ((measure_mono hAsub).trans_lt hUfin).ne
  refine ⟨A, B, Metric.isOpen_ball.measurableSet, Metric.isOpen_ball.measurableSet,
    hdisj, hAsub, hBsub, ENNReal.toReal_pos hApos.ne' hAfin, ?_⟩
  simp [Measure.real, hvol_eq]

private noncomputable def unitIndicatorLp {n : ℕ} {Ω A : Set (ESpace n)}
    (hA : MeasurableSet A) (hAfin : volume.restrict Ω A ≠ ⊤) : Lp ℝ 2 (volume.restrict Ω) :=
  (volume.real A) ^ (-(1 : ℝ) / 2) • indicatorConstLp 2 hA hAfin (1 : ℝ)

private lemma coeFn_unitIndicatorLp {n : ℕ} {Ω A : Set (ESpace n)}
    (hA : MeasurableSet A) (hAfin : volume.restrict Ω A ≠ ⊤) :
    (unitIndicatorLp hA hAfin : ESpace n → ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ (volume.real A) ^ (-(1 : ℝ) / 2) * A.indicator (fun _ ↦ (1 : ℝ)) x := by
  filter_upwards [Lp.coeFn_smul ((volume.real A) ^ (-(1 : ℝ) / 2))
      (indicatorConstLp 2 hA hAfin (1 : ℝ)),
    indicatorConstLp_coeFn (p := 2) (μ := volume.restrict Ω) (hs := hA)
      (hμs := hAfin) (c := (1 : ℝ))] with x hsm hind
  change ((volume.real A) ^ (-(1 : ℝ) / 2) • indicatorConstLp 2 hA hAfin (1 : ℝ)) x = _
  rw [hsm, Pi.smul_apply, hind, smul_eq_mul]

private lemma norm_unitIndicatorLp {n : ℕ} {Ω A : Set (ESpace n)}
    (hA : MeasurableSet A) (hAfin : volume.restrict Ω A ≠ ⊤)
    (hAsub : A ⊆ Ω) (hApos : 0 < volume.real A) : ‖unitIndicatorLp hA hAfin‖ = 1 := by
  have hsq : ‖unitIndicatorLp hA hAfin‖ ^ 2 = 1 := by
    rw [norm_sq_lp_eq_setIntegral]
    have hcongr : ∫ x in Ω, (unitIndicatorLp hA hAfin x) ^ 2 =
        ∫ x in Ω, ((volume.real A) ^ (-(1 : ℝ) / 2)) ^ 2 * A.indicator (fun _ ↦ (1 : ℝ)) x := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_unitIndicatorLp hA hAfin] with x hx
      rw [hx]; by_cases hxA : x ∈ A <;> simp [hxA]
    rw [hcongr, integral_const_mul, integral_indicator_const (1 : ℝ) hA,
      measureReal_restrict_of_subset hA hAsub, smul_eq_mul, mul_one,
      rpow_neg_half_sq hApos, inv_mul_cancel₀ hApos.ne']
  nlinarith only [hsq, norm_nonneg (unitIndicatorLp hA hAfin)]

private lemma inner_unitIndicatorLp_of_disjoint {n : ℕ} {Ω A B : Set (ESpace n)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : volume.restrict Ω A ≠ ⊤) (hBfin : volume.restrict Ω B ≠ ⊤) (hdisj : Disjoint A B) :
    ⟪unitIndicatorLp hA hAfin, unitIndicatorLp hB hBfin⟫_ℝ = 0 := by
  rw [L2.inner_def]; have hcongr : ∫ x, ⟪unitIndicatorLp hA hAfin x, unitIndicatorLp hB hBfin x⟫_ℝ
      ∂(volume.restrict Ω) = ∫ _ in Ω, (0 : ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_unitIndicatorLp hA hAfin, coeFn_unitIndicatorLp hB hBfin] with x hxa hxb
    simp only [inner, RCLike.re_to_real, star_trivial]
    change unitIndicatorLp hB hBfin x * unitIndicatorLp hA hAfin x = _; rw [hxa, hxb]
    by_cases hxA : x ∈ A
    · simp [hxA, Set.disjoint_left.mp hdisj hxA]
    · simp [hxA]
  rw [hcongr, integral_zero]

private noncomputable def twoStepLp {n : ℕ} {Ω A B : Set (ESpace n)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : volume.restrict Ω A ≠ ⊤) (hBfin : volume.restrict Ω B ≠ ⊤) :
    Lp ℝ 2 (volume.restrict Ω) := let c := (2 * volume.real A) ^ (-(1 : ℝ) / 2)
  c • indicatorConstLp 2 hA hAfin (1 : ℝ) - c • indicatorConstLp 2 hB hBfin (1 : ℝ)

private lemma coeFn_twoStepLp {n : ℕ} {Ω A B : Set (ESpace n)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : volume.restrict Ω A ≠ ⊤) (hBfin : volume.restrict Ω B ≠ ⊤) :
    (twoStepLp hA hB hAfin hBfin : ESpace n → ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ (2 * volume.real A) ^ (-(1 : ℝ) / 2) *
        (A.indicator (fun _ ↦ (1 : ℝ)) x - B.indicator (fun _ ↦ (1 : ℝ)) x) := by
  let c := (2 * volume.real A) ^ (-(1 : ℝ) / 2)
  filter_upwards [Lp.coeFn_sub (c • indicatorConstLp 2 hA hAfin (1 : ℝ))
      (c • indicatorConstLp 2 hB hBfin (1 : ℝ)),
    Lp.coeFn_smul c (indicatorConstLp 2 hA hAfin (1 : ℝ)),
    Lp.coeFn_smul c (indicatorConstLp 2 hB hBfin (1 : ℝ)),
    indicatorConstLp_coeFn (p := 2) (μ := volume.restrict Ω) (hs := hA) (hμs := hAfin)
      (c := (1 : ℝ)),
    indicatorConstLp_coeFn (p := 2) (μ := volume.restrict Ω) (hs := hB) (hμs := hBfin)
      (c := (1 : ℝ))]
    with x hsub hsm1 hsm2 hind1 hind2
  change (c • indicatorConstLp 2 hA hAfin (1 : ℝ) - c • indicatorConstLp 2 hB hBfin (1 : ℝ)) x = _
  rw [hsub, Pi.sub_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, hind1, hind2,
    smul_eq_mul, smul_eq_mul]; ring

private lemma twoStepLp_mem_admissibleFirstSet {n : ℕ} {Ω A B : Set (ESpace n)}
    (hΩ : IsBoundedOpenDomain Ω) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdisj : Disjoint A B) (hAsub : A ⊆ Ω) (hBsub : B ⊆ Ω)
    (hApos : 0 < volume.real A) (hvol : volume.real A = volume.real B) :
    twoStepLp hA hB (restrict_measure_ne_top_of_subset hΩ hA hAsub)
      (restrict_measure_ne_top_of_subset hΩ hB hBsub) ∈ admissibleFirstSet Ω := by
  let hAfin := restrict_measure_ne_top_of_subset hΩ hA hAsub
  let hBfin := restrict_measure_ne_top_of_subset hΩ hB hBsub
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  let v := twoStepLp hA hB hAfin hBfin; let c := (2 * volume.real A) ^ (-(1 : ℝ) / 2)
  refine ⟨?_, ?_⟩
  · have hsq : ‖v‖ ^ 2 = 1 := by
      have hv_eq : v = (2 : ℝ) ^ (-(1 : ℝ) / 2) •
          (unitIndicatorLp hA hAfin - unitIndicatorLp hB hBfin) := by
        dsimp [v, twoStepLp, unitIndicatorLp]
        rw [← hvol, Real.mul_rpow zero_le_two hApos.le, smul_sub, smul_smul, smul_smul]
      rw [hv_eq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        rpow_neg_half_sq zero_lt_two, norm_sub_sq_real, norm_unitIndicatorLp hA hAfin hAsub hApos,
        norm_unitIndicatorLp hB hBfin hBsub (hvol ▸ hApos),
        inner_unitIndicatorLp_of_disjoint hA hB hAfin hBfin hdisj]; norm_num
    nlinarith only [hsq, norm_nonneg v]
  · have hintA := (integrableOn_const (C := (1 : ℝ)) (hs := hAfin)).integrable_indicator hA
    have hintB := (integrableOn_const (C := (1 : ℝ)) (hs := hBfin)).integrable_indicator hB
    have hcongr : ∫ x in Ω, v x =
        ∫ x in Ω, (c * A.indicator (fun _ ↦ (1 : ℝ)) x - c * B.indicator (fun _ ↦ (1 : ℝ)) x) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_twoStepLp hA hB hAfin hBfin] with x hx; rw [hx]; dsimp [c]; ring
    rw [hcongr, integral_sub (hintA.const_mul _) (hintB.const_mul _),
      integral_const_mul, integral_const_mul, integral_indicator_const (1 : ℝ) hA,
      integral_indicator_const (1 : ℝ) hB, measureReal_restrict_of_subset hA hAsub,
      measureReal_restrict_of_subset hB hBsub, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, hvol, sub_self]

private lemma exists_pairwiseDisjoint_balls_near {n : ℕ} (hn : 1 ≤ n) {Ω : Set (ESpace n)}
    (hΩ : IsBoundedOpenDomain Ω) {x₀ : ESpace n} (hx₀ : x₀ ∈ closure Ω) :
    ∃ (B : ℕ → Set (ESpace n)), (∀ m, IsOpen (B m)) ∧ (∀ m, (B m).Nonempty) ∧
      (∀ m, B m ⊆ Metric.ball x₀ (1 / (m + 1 : ℝ)) ∩ Ω) ∧
      Pairwise fun i j ↦ Disjoint (B i) (B j) := by
  let e₀ : ESpace n := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ); have he₀ : ‖e₀‖ = 1 := by
    simp [e₀]
  have hstep : ∀ r > 0, ∃ (y : ESpace n) (ρ r' : ℝ),
      0 < ρ ∧ 0 < r' ∧ Metric.ball y ρ ⊆ Metric.ball x₀ r ∩ Ω ∧
      Disjoint (Metric.ball y ρ) (Metric.ball x₀ r') := fun r hr ↦ by
    have hUopen := Metric.isOpen_ball (x := x₀) (ε := r).inter hΩ.isOpen
    obtain ⟨z, hz⟩ := mem_closure_iff_nhds.mp hx₀ (Metric.ball x₀ r) (Metric.ball_mem_nhds x₀ hr)
    obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hUopen z hz
    by_cases hzx₀ : z = x₀
    · subst hzx₀; let y := z + (δ / 2) • e₀
      have hyz : dist y z = δ / 2 := by
        rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity), he₀]; ring
      refine ⟨y, δ / 4, δ / 4, by positivity, by positivity, ?_, ?_⟩
      · intro w hw; apply hδball; rw [Metric.mem_ball] at hw ⊢; linarith [dist_triangle w y z]
      · rw [Set.disjoint_left]; intro w hwy hwz; rw [Metric.mem_ball] at hwy hwz
        linarith [dist_triangle y w z, dist_comm w y]
    · let d := dist z x₀; have hdpos : 0 < d := dist_pos.mpr hzx₀; let ρ := min (δ / 2) (d / 3)
      refine ⟨z, ρ, d / 3, by positivity, by positivity, ?_, ?_⟩
      · intro w hw; apply hδball; rw [Metric.mem_ball] at hw ⊢
        exact hw.trans_le ((min_le_left _ _).trans (by linarith))
      · rw [Set.disjoint_left]; intro w hwz hwx₀; rw [Metric.mem_ball] at hwz hwx₀
        have hρle : ρ ≤ d / 3 := min_le_right _ _; linarith [dist_triangle z w x₀, dist_comm w z]
  choose Y ρF rF hρpos hrpos hBsub hBdisj using hstep
  let stepR : ℝ → ℝ := fun r ↦ if hr : 0 < r then min (r / 2) (rF r hr) else 1
  let seq : ℕ → ℝ := Nat.rec 1 (fun _ r ↦ stepR r)
  have hseq_pos : ∀ m, 0 < seq m := fun m ↦ by
    induction m with
    | zero => exact zero_lt_one
    | succ k ih =>
        change 0 < stepR (seq k); dsimp [stepR]; rw [dite_eq_left ih]
        exact lt_min (by positivity) (hrpos _ ih)
  have hseq_succ_le_half : ∀ m, seq (m + 1) ≤ seq m / 2 := fun m ↦ by
    change stepR (seq m) ≤ seq m / 2; dsimp [stepR]; rw [dite_eq_left (hseq_pos m)]
    exact min_le_left _ _
  have hseq_succ_le_rF : ∀ m, seq (m + 1) ≤ rF (seq m) (hseq_pos m) := fun m ↦ by
    change stepR (seq m) ≤ rF (seq m) (hseq_pos m); dsimp [stepR]
    rw [dite_eq_left (hseq_pos m)]; exact min_le_right _ _
  have hseq_le_inv : ∀ m, seq m ≤ 1 / (m + 1 : ℝ) := fun m ↦ by
    induction m with
    | zero => norm_num [seq]
    | succ k ih =>
        have h1 := hseq_succ_le_half k
        have h2 : (1 / (k + 1 : ℝ)) / 2 ≤ 1 / ((k + 1 : ℕ) + 1 : ℝ) := by
          rw [div_div, one_div_le_one_div (by positivity) (by positivity)]; push_cast; linarith
        linarith
  have hseq_anti : Antitone seq :=
    antitone_nat_of_succ_le fun m ↦ (hseq_succ_le_half m).trans (by linarith [hseq_pos m])
  let B : ℕ → Set (ESpace n) := fun m ↦
    Metric.ball (Y (seq m) (hseq_pos m)) (ρF (seq m) (hseq_pos m))
  refine ⟨B, fun _ ↦ Metric.isOpen_ball, fun m ↦ Metric.nonempty_ball.mpr (hρpos _ _),
    fun m ↦ (hBsub (seq m) (hseq_pos m)).trans
      (inter_subset_inter_left Ω (Metric.ball_subset_ball (hseq_le_inv m))), fun i j hij ↦ ?_⟩
  wlog hlt : i < j generalizing i j
  · exact (this (i := j) (j := i) hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  exact (hBdisj (seq i) (hseq_pos i)).mono_right
    (((hBsub (seq j) (hseq_pos j)).trans inter_subset_left).trans
      ((Metric.ball_subset_ball (hseq_anti (Nat.succ_le_of_lt hlt))).trans
        (Metric.ball_subset_ball (hseq_succ_le_rF i))))

end Helpers

/-! ### Essential spectrum of the non-local Neumann operator (Theorem 2.1) -/

section EssentialSpectrum

private lemma not_isFredholm_of_orthonormal_tendsto_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (u : ℕ → H) (hu_norm : ∀ m, ‖u m‖ = 1)
    (hu_ortho : ∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ = 0)
    (hu_lim : Tendsto (fun m ↦ ‖A (u m)‖) atTop (𝓝 0)) : ¬ A.IsFredholm := by
  intro hF; obtain ⟨pkg⟩ := hF.nonempty_fredholmPackage
  let X₀ := pkg.decDom.X₀; let X₁ := pkg.decDom.X₁
  have : FiniteDimensional ℝ X₀ := pkg.decDom.finite_X₀
  let P₀ : H →L[ℝ] X₀ := X₀.projectionOntoL X₁ pkg.decDom.isTopCompl.symm
  let eqSymm : pkg.decCodom.X₁ →L[ℝ] pkg.decDom.X₁ :=
    (pkg.equiv.symm : pkg.decCodom.X₁ →L[ℝ] pkg.decDom.X₁)
  have hproj_bound : ∀ x : H, ‖pkg.decDom.proj x‖ ≤ ‖eqSymm‖ * ‖A x‖ := fun x ↦ by
    have hAeq : A x = pkg.decCodom.X₁.subtypeL (pkg.equiv (pkg.decDom.proj x)) :=
      DFunLike.congr_fun pkg.eq_equiv x
    have hAx : ‖A x‖ = ‖pkg.equiv (pkg.decDom.proj x)‖ := by rw [hAeq]; rfl
    calc ‖pkg.decDom.proj x‖ = ‖eqSymm (pkg.equiv (pkg.decDom.proj x))‖ := by simp [eqSymm]
      _ ≤ ‖eqSymm‖ * ‖pkg.equiv (pkg.decDom.proj x)‖ := eqSymm.le_opNorm _
      _ = ‖eqSymm‖ * ‖A x‖ := by rw [hAx]
  have hdiff_lim : Tendsto (fun m ↦ u m - X₀.subtypeL (P₀ (u m))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa using hu_lim.const_mul ‖eqSymm‖)
    have hdecomp : u m - X₀.subtypeL (P₀ (u m)) = X₁.subtypeL (pkg.decDom.proj (u m)) :=
      sub_eq_iff_eq_add.mpr
        (X₁.projectionL_add_projectionL_eq_self pkg.decDom.isTopCompl (u m)).symm
    rw [hdecomp]; exact hproj_bound (u m)
  have hP₀_mem : ∀ m, P₀ (u m) ∈ Metric.closedBall (0 : X₀) ‖P₀‖ := fun m ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; simpa [hu_norm m] using P₀.le_opNorm (u m)
  obtain ⟨y₀, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall (0 : X₀) ‖P₀‖).tendsto_subseq hP₀_mem
  have huφ_lim : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 (X₀.subtypeL y₀)) := by
    simpa using (hdiff_lim.comp hφ_mono.tendsto_atTop).add
      ((X₀.subtypeL.continuous.tendsto y₀).comp hφ_lim)
  have hnorm_diff_lim : Tendsto (fun k ↦ ‖u (φ (k + 1)) - u (φ k)‖) atTop (𝓝 0) := by
    simpa using ((huφ_lim.comp (tendsto_add_atTop_nat 1)).sub huφ_lim).norm
  have hnorm_const : ∀ k, ‖u (φ (k + 1)) - u (φ k)‖ = Real.sqrt 2 := fun k ↦ by
    have hne : φ (k + 1) ≠ φ k := hφ_mono.injective.ne (Nat.succ_ne_self k)
    have hsq : ‖u (φ (k + 1)) - u (φ k)‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hu_norm, hu_norm, hu_ortho _ _ hne]; ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hsqrt0 : Real.sqrt 2 = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hnorm_const k).symm) hnorm_diff_lim
  linarith [Real.sqrt_pos.mpr zero_lt_two]

private lemma essentialSpectrum_neg_nonlocalMultOp_eq {n : ℕ} {J : ESpace n → ℝ}
    {Ω : Set (ESpace n)} (hΩ : IsBoundedOpenDomain Ω) (hn : 1 ≤ n) (hJc : Continuous J) :
    essentialSpectrum ℝ (-nonlocalMultOp J Ω) = (fun x ↦ -localPotential J Ω x) '' closure Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure; ext μ; constructor
  · intro hμ; by_contra hnot
    let g : ESpace n → ℝ := fun x ↦ -localPotential J Ω x - μ
    have hg_cont : Continuous g := (continuous_localPotential hΩ hJc).neg.sub continuous_const
    have hg_ne : ∀ x ∈ closure Ω, g x ≠ 0 := fun x hx hgx ↦
      hnot ⟨x, hx, by linarith [show -localPotential J Ω x - μ = 0 from hgx]⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hΩ.isCompact_closure.exists_isMinOn hΩ.nonempty_closure
      (continuous_abs.comp hg_cont).continuousOn
    let δ := |g x₀|; have hδpos : 0 < δ := abs_pos.mpr (hg_ne x₀ hx₀)
    have hmem_inv : MemLp (fun x ↦ (g x)⁻¹) ∞ (volume.restrict Ω) :=
      memLp_top_of_bound hg_cont.measurable.inv.aestronglyMeasurable δ⁻¹
        ((ae_restrict_mem hΩ.measurableSet).mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_inv]; exact inv_anti₀ hδpos (hmin (subset_closure hx)))
    let aInv := hmem_inv.toLp (fun x ↦ (g x)⁻¹)
    let B : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) := Lp.mulOp aInv
    let T := -nonlocalMultOp J Ω - μ • (1 : Lp ℝ 2 (volume.restrict Ω) →L[ℝ]
      Lp ℝ 2 (volume.restrict Ω))
    have hTB : ∀ v : Lp ℝ 2 (volume.restrict Ω), T (B v) = v := fun v ↦ by
      ext; filter_upwards [Lp.coeFn_sub (-nonlocalMultOp J Ω (B v)) (μ • B v),
        Lp.coeFn_neg (nonlocalMultOp J Ω (B v)), coeFn_nonlocalMultOp hΩ hJc (B v),
        Lp.coeFn_smul μ (B v), (Lp.mulOp_eq_iff aInv v _).1 rfl, hmem_inv.coeFn_toLp,
        ae_restrict_mem hΩ.measurableSet] with x hsub hneg hM hsm hBvx hinv hxΩ
      change (-nonlocalMultOp J Ω (B v) - μ • B v) x = v x
      rw [hsub, Pi.sub_apply, hneg, Pi.neg_apply, hM, hsm, Pi.smul_apply, smul_eq_mul, ← hBvx]
      change -(localPotential J Ω x * (aInv x • v x)) - μ * (aInv x • v x) = v x
      rw [hinv, smul_eq_mul, show -(localPotential J Ω x * ((g x)⁻¹ * v x)) -
        μ * ((g x)⁻¹ * v x) = (g x * (g x)⁻¹) * v x by dsimp [g]; ring,
        mul_inv_cancel₀ (hg_ne x (subset_closure hxΩ)), one_mul]
    have hBT : ∀ v : Lp ℝ 2 (volume.restrict Ω), B (T v) = v := fun v ↦ by
      ext; filter_upwards [(Lp.mulOp_eq_iff aInv (T v) _).1 rfl, hmem_inv.coeFn_toLp,
        Lp.coeFn_sub (-nonlocalMultOp J Ω v) (μ • v), Lp.coeFn_neg (nonlocalMultOp J Ω v),
        coeFn_nonlocalMultOp hΩ hJc v, Lp.coeFn_smul μ v,
        ae_restrict_mem hΩ.measurableSet] with x hBvx hinv hsub hneg hM hsm hxΩ
      rw [← hBvx]; change aInv x • (-nonlocalMultOp J Ω v - μ • v) x = v x
      rw [hinv, smul_eq_mul, hsub, Pi.sub_apply, hneg, Pi.neg_apply, hM, hsm,
        Pi.smul_apply, smul_eq_mul, show (g x)⁻¹ * (-(localPotential J Ω x * v x) - μ * v x) =
        ((g x)⁻¹ * g x) * v x by dsimp [g]; ring,
        inv_mul_cancel₀ (hg_ne x (subset_closure hxΩ)), one_mul]
    have hunit : IsUnit T := ⟨⟨T, B, ContinuousLinearMap.ext hTB, ContinuousLinearMap.ext hBT⟩, rfl⟩
    exact (ContinuousLinearMap.mem_essentialSpectrum_iff.mp hμ) hunit.isWeyl.isFredholm
  · rintro ⟨x₀, hx₀, rfl⟩; rw [ContinuousLinearMap.mem_essentialSpectrum_iff]
    obtain ⟨B, hBopen, hBne, hBsub, hBdisj⟩ := exists_pairwiseDisjoint_balls_near hn hΩ hx₀
    have hBmeas : ∀ m, MeasurableSet (B m) := fun m ↦ (hBopen m).measurableSet
    have hBsubΩ : ∀ m, B m ⊆ Ω := fun m ↦ (hBsub m).trans inter_subset_right
    have hBfin : ∀ m, volume.restrict Ω (B m) ≠ ⊤ := fun m ↦
      restrict_measure_ne_top_of_subset hΩ (hBmeas m) (hBsubΩ m)
    have hBpos : ∀ m, 0 < volume.real (B m) := fun m ↦
      ENNReal.toReal_pos ((hBopen m).measure_pos volume (hBne m)).ne'
        ((measure_mono (hBsubΩ m)).trans_lt hΩ.volume_lt_top).ne
    let u : ℕ → Lp ℝ 2 (volume.restrict Ω) := fun m ↦ unitIndicatorLp (hBmeas m) (hBfin m)
    have hu_coe := fun m ↦ coeFn_unitIndicatorLp (hBmeas m) (hBfin m)
    have hu_norm := fun m ↦ norm_unitIndicatorLp (hBmeas m) (hBfin m) (hBsubΩ m) (hBpos m)
    have hu_ortho : ∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ = 0 := fun i j hij ↦
      inner_unitIndicatorLp_of_disjoint (hBmeas i) (hBmeas j) (hBfin i) (hBfin j) (hBdisj hij)
    let A := -nonlocalMultOp J Ω - (-localPotential J Ω x₀) •
      (1 : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω))
    have hu_lim : Tendsto (fun m ↦ ‖A (u m)‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨δ, hδpos, hδball⟩ := Metric.continuousAt_iff.mp
        ((continuous_localPotential hΩ hJc).continuousAt (x := x₀)) (ε / 2) (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ); refine ⟨N, fun m hm ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hm_inv : 1 / (m + 1 : ℝ) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < δ * N := by linarith [(div_lt_iff₀ hδpos).mp hN]
        have h2 : (N : ℝ) ≤ m + 1 := by exact_mod_cast Nat.le_succ_of_le hm
        nlinarith
      have hsq : ‖A (u m)‖ ^ 2 ≤ (ε / 2) ^ 2 := by
        rw [norm_sq_lp_eq_setIntegral]
        have hcongr : ∫ x in Ω, (A (u m) x) ^ 2 =
            ∫ x in Ω, (localPotential J Ω x₀ - localPotential J Ω x) ^ 2 * (u m x) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (-nonlocalMultOp J Ω (u m)) ((-localPotential J Ω x₀) • u m),
            Lp.coeFn_neg (nonlocalMultOp J Ω (u m)), coeFn_nonlocalMultOp hΩ hJc (u m),
            Lp.coeFn_smul (-localPotential J Ω x₀) (u m)] with x hsub hneg hM hsm
          have hAx : (A (u m) : ESpace n → ℝ) x =
              (localPotential J Ω x₀ - localPotential J Ω x) * u m x := by
            change (-nonlocalMultOp J Ω (u m) - (-localPotential J Ω x₀) • u m) x = _
            rw [hsub, Pi.sub_apply, hneg, Pi.neg_apply, hM, hsm, Pi.smul_apply, smul_eq_mul]; ring
          rw [hAx]; ring
        rw [hcongr]
        have hpoint : ∀ᵐ x ∂(volume.restrict Ω),
            (localPotential J Ω x₀ - localPotential J Ω x) ^ 2 * (u m x) ^ 2 ≤
              (ε / 2) ^ 2 * (u m x) ^ 2 := by
          filter_upwards [hu_coe m] with x hxm
          by_cases hxB : x ∈ B m
          · have hdiff : |localPotential J Ω x₀ - localPotential J Ω x| < ε / 2 := by
              rw [abs_sub_comm]; exact hδball ((Metric.mem_ball.mp (hBsub m hxB).1).trans hm_inv)
            exact mul_le_mul_of_nonneg_right
              (sq_le_sq.mpr (by simpa [abs_of_pos (half_pos hε)] using hdiff.le)) (sq_nonneg _)
          · simp [hxB] at hxm; dsimp [u]; simp [hxm]
        calc ∫ x in Ω, (localPotential J Ω x₀ - localPotential J Ω x) ^ 2 * (u m x) ^ 2
            ≤ ∫ x in Ω, (ε / 2) ^ 2 * (u m x) ^ 2 :=
              integral_mono_ae (((integrable_sq_of_lp (u m)).const_mul ((ε / 2) ^ 2)).mono'
                (((continuous_const.sub (continuous_localPotential hΩ hJc)).pow
                  2).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (u m)).pow 2))
                (hpoint.mono fun _ hx ↦ by
                  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]; exact hx))
                ((integrable_sq_of_lp (u m)).const_mul _) hpoint
          _ = (ε / 2) ^ 2 * ∫ x in Ω, (u m x) ^ 2 := integral_const_mul _ _
          _ = (ε / 2) ^ 2 * ‖u m‖ ^ 2 := by rw [norm_sq_lp_eq_setIntegral]
          _ = (ε / 2) ^ 2 := by rw [hu_norm m]; ring
      by_contra hge; push Not at hge; nlinarith [norm_nonneg (A (u m)), hε]
    exact not_isFredholm_of_orthonormal_tendsto_zero A u hu_norm hu_ortho hu_lim

/-- **Theorem 2.1 (`\label{thm:contninous_spectrum}`)**: The essential spectrum of the non-local
Neumann dispersal operator `nonlocalNeumannOp J Ω` on `L²(Ω)` coincides with the range of
`-localPotential J Ω` on `closure Ω`. -/
theorem essentialSpectrum_nonlocalNeumannOp_eq {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hn : 1 ≤ n)
    (hJ : KernelProperties J) :
    essentialSpectrum ℝ (nonlocalNeumannOp J Ω) =
      (fun x ↦ -localPotential J Ω x) '' closure Ω := by
  have heq : nonlocalNeumannOp J Ω = -nonlocalMultOp J Ω + nonlocalKernelOp J Ω := by
    rw [nonlocalNeumannOp_def, sub_eq_neg_add]
  rw [heq, ContinuousLinearMap.essentialSpectrum_add_of_isCompactOperator
    (-nonlocalMultOp J Ω) (isCompactOperator_nonlocalKernelOp hΩ hJ.continuous)]
  exact essentialSpectrum_neg_nonlocalMultOp_eq hΩ hn hJ.continuous

/-- The supremum of the essential spectrum of `nonlocalNeumannOp J Ω` equals
`supContinuousSpectrum J Ω`. -/
theorem sSup_essentialSpectrum_nonlocalNeumannOp {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hn : 1 ≤ n)
    (hJ : KernelProperties J) :
    sSup (essentialSpectrum ℝ (nonlocalNeumannOp J Ω)) = supContinuousSpectrum J Ω :=
  (essentialSpectrum_nonlocalNeumannOp_eq hΩ hn hJ) ▸ supContinuousSpectrum_def J Ω

/-- The supremum of the essential spectrum of `nonlocalNeumannOp J Ω` equals
`-minLocalPotential J Ω`. -/
theorem sSup_essentialSpectrum_nonlocalNeumannOp_eq_neg_minLocalPotential {n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) (hn : 1 ≤ n) (hJ : KernelProperties J) :
    sSup (essentialSpectrum ℝ (nonlocalNeumannOp J Ω)) = -minLocalPotential J Ω :=
  (sSup_essentialSpectrum_nonlocalNeumannOp hΩ hn hJ).trans
    (supContinuousSpectrum_eq_neg_minLocalPotential hΩ hJ.continuous)

end EssentialSpectrum

/-! ### Variational bounds on the first non-trivial eigenvalue (Theorems 1.1 and 2.2) -/

section Beta1Bounds

/-- **Theorems 1.1 and 2.2 (lower bound, `\label{thm:beta1_bounds}`)**: The variational principal
eigenvalue `principalRayleighSup J Ω` is bounded below by the upper edge
`supContinuousSpectrum J Ω` of the essential spectrum. -/
theorem supContinuousSpectrum_le_principalRayleighSup {n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) (hn : 1 ≤ n) (hJ : KernelProperties J) :
    supContinuousSpectrum J Ω ≤ principalRayleighSup J Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  rw [supContinuousSpectrum_eq_neg_minLocalPotential hΩ hJ.continuous]
  obtain ⟨x₀, hx₀, hmin⟩ := exists_mem_closure_localPotential_eq_min hΩ hJ.continuous; rw [← hmin]
  obtain ⟨M₀, hM₀⟩ := (hΩ.isCompact_closure.prod hΩ.isCompact_closure).exists_bound_of_continuousOn
    (hJ.continuous.comp (continuous_fst.sub continuous_snd)).continuousOn
  let M := max M₀ 1; have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hJbound : ∀ x ∈ Ω, ∀ y ∈ Ω, J (x - y) ≤ M := fun x hx y hy ↦ by
    have hb : ‖J (x - y)‖ ≤ M₀ := hM₀ (x, y) ⟨subset_closure hx, subset_closure hy⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hJ.nonneg _)] at hb; exact hb.trans (le_max_left M₀ 1)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁pos, hδ₁ball⟩ := Metric.continuousAt_iff.mp
    ((continuous_localPotential hΩ hJ.continuous).continuousAt (x := x₀)) (ε / 2) (by positivity)
  let S : ℕ → Set (ESpace n) := fun k ↦ Metric.ball x₀ (1 / (k + 1 : ℝ)) ∩ Ω
  have hS_anti : Antitone S := fun i j hij ↦ inter_subset_inter_left Ω (Metric.ball_subset_ball
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)))
  have hS_inter_zero : volume (⋂ k, S k) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (volume_singleton_euclidean_eq_zero hn x₀)
    rw [mem_singleton_iff]; by_contra hne; have hd : 0 < dist x x₀ := dist_pos.mpr hne
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / dist x x₀)
    have hmem := Metric.mem_ball.mp (mem_iInter.mp hx k).1
    have hlt : 1 / (k + 1 : ℝ) < dist x x₀ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < dist x x₀ * k := by linarith [(div_lt_iff₀ hd).mp hk]
      nlinarith
    linarith
  have hS_tendsto : Tendsto (fun k ↦ volume (S k)) atTop (𝓝 0) :=
    hS_inter_zero ▸ tendsto_measure_iInter_atTop
      (fun _ ↦ (Metric.isOpen_ball.inter hΩ.isOpen).measurableSet.nullMeasurableSet) hS_anti
      ⟨0, ((measure_mono inter_subset_right).trans_lt hΩ.volume_lt_top).ne⟩
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp
    ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hS_tendsto)
    (ε / (2 * M)) (by positivity)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (1 / δ₁); let k := max K₁ K₂; let r := 1 / (k + 1 : ℝ)
  have hrpos : 0 < r := by positivity
  have hr_lt_δ₁ : r < δ₁ := by
    dsimp [r]; rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < δ₁ * K₂ := by linarith [(div_lt_iff₀ hδ₁pos).mp hK₂]
    have h2 : (K₂ : ℝ) ≤ k + 1 := by exact_mod_cast Nat.le_succ_of_le (le_max_right K₁ K₂)
    nlinarith
  have hvol_S : volume.real (S k) < ε / (2 * M) := by
    have hk : dist (volume.real (S k)) 0 < ε / (2 * M) := hK₁ k (le_max_left K₁ K₂)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hk
  have hUopen : IsOpen (S k) := Metric.isOpen_ball.inter hΩ.isOpen
  have hUne : (S k).Nonempty :=
    mem_closure_iff_nhds.mp hx₀ (Metric.ball x₀ r) (Metric.ball_mem_nhds x₀ hrpos)
  have hUfin : volume (S k) < ⊤ := (measure_mono inter_subset_right).trans_lt hΩ.volume_lt_top
  obtain ⟨A, B, hA, hB, hdisj, hAsubU, hBsubU, hApos, hvolAB⟩ :=
    exists_disjoint_equal_volume_subsets hn hUopen hUne hUfin
  have hAsubΩ : A ⊆ Ω := hAsubU.trans inter_subset_right
  have hBsubΩ : B ⊆ Ω := hBsubU.trans inter_subset_right
  let v := twoStepLp hA hB (restrict_measure_ne_top_of_subset hΩ hA hAsubΩ)
    (restrict_measure_ne_top_of_subset hΩ hB hBsubΩ)
  have hv_mem : v ∈ admissibleFirstSet Ω :=
    twoStepLp_mem_admissibleFirstSet hΩ hA hB hdisj hAsubΩ hBsubΩ hApos hvolAB
  have hv_coe := coeFn_twoStepLp hA hB (restrict_measure_ne_top_of_subset hΩ hA hAsubΩ)
    (restrict_measure_ne_top_of_subset hΩ hB hBsubΩ)
  let c := (2 * volume.real A) ^ (-(1 : ℝ) / 2)
  have h2Apos : 0 < 2 * volume.real A := by positivity
  have hmult_le : ⟪nonlocalMultOp J Ω v, v⟫_ℝ ≤ localPotential J Ω x₀ + ε / 2 := by
    rw [L2.inner_def]
    have hcongr : ∫ x, ⟪nonlocalMultOp J Ω v x, v x⟫_ℝ ∂(volume.restrict Ω) =
        ∫ x in Ω, localPotential J Ω x * (v x) ^ 2 :=
      integral_congr_ae ((coeFn_nonlocalMultOp hΩ hJ.continuous v).mono fun x hx ↦ by
        simp only [inner, RCLike.re_to_real, star_trivial, hx]; ring)
    rw [hcongr]
    have hmono : ∫ x in Ω, localPotential J Ω x * (v x) ^ 2 ≤
        ∫ x in Ω, (localPotential J Ω x₀ + ε / 2) * (v x) ^ 2 := by
      refine integral_mono_ae ?_ ((integrable_sq_of_lp v).const_mul _) ?_
      · obtain ⟨Mb, hMb⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
          (continuous_localPotential hΩ hJ.continuous).continuousOn
        refine ((integrable_sq_of_lp v).const_mul Mb).mono'
          ((continuous_localPotential hΩ hJ.continuous).aestronglyMeasurable.mul
            ((Lp.aestronglyMeasurable v).pow 2)) ?_
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg (localPotential_nonneg hJ Ω x) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (hMb x (subset_closure hx))) (sq_nonneg _)
      · filter_upwards [hv_coe] with x hxv
        by_cases hxU : x ∈ S k
        · have hxball : dist x x₀ < δ₁ := (Metric.mem_ball.mp hxU.1).trans hr_lt_δ₁
          have hdiff : localPotential J Ω x ≤ localPotential J Ω x₀ + ε / 2 := by
            linarith [(abs_lt.mp (hδ₁ball hxball)).2]
          exact mul_le_mul_of_nonneg_right hdiff (sq_nonneg _)
        · have hxA : x ∉ A := fun h ↦ hxU (hAsubU h); have hxB : x ∉ B := fun h ↦ hxU (hBsubU h)
          simp only [hxA, hxB, not_false_eq_true, indicator_of_notMem, sub_self, mul_zero] at hxv
          rw [hxv]; norm_num
    calc ∫ x in Ω, localPotential J Ω x * (v x) ^ 2
        ≤ ∫ x in Ω, (localPotential J Ω x₀ + ε / 2) * (v x) ^ 2 := hmono
      _ = (localPotential J Ω x₀ + ε / 2) * ∫ x in Ω, (v x) ^ 2 := integral_const_mul _ _
      _ = (localPotential J Ω x₀ + ε / 2) * ‖v‖ ^ 2 := by rw [norm_sq_lp_eq_setIntegral]
      _ = localPotential J Ω x₀ + ε / 2 := by rw [hv_mem.1]; ring
  have hv_abs_int : ∫ x in Ω, |v x| = Real.sqrt (2 * volume.real A) := by
    have hcongr : ∫ x in Ω, |v x| =
        ∫ x in Ω, (c * A.indicator (fun _ ↦ (1 : ℝ)) x + c * B.indicator (fun _ ↦ (1 : ℝ)) x) := by
      refine integral_congr_ae ?_; filter_upwards [hv_coe] with x hx; rw [hx]
      by_cases hxA : x ∈ A
      · simp [hxA, Set.disjoint_left.mp hdisj hxA, c, abs_of_pos (Real.rpow_pos_of_pos h2Apos _)]
      · by_cases hxB : x ∈ B <;> simp [hxA, hxB, c, abs_of_pos (Real.rpow_pos_of_pos h2Apos _)]
    have hintA := (integrableOn_const (C := (1 : ℝ))
      (hs := restrict_measure_ne_top_of_subset hΩ hA hAsubΩ)).integrable_indicator hA
    have hintB := (integrableOn_const (C := (1 : ℝ))
      (hs := restrict_measure_ne_top_of_subset hΩ hB hBsubΩ)).integrable_indicator hB
    rw [hcongr, integral_add (hintA.const_mul _) (hintB.const_mul _),
      integral_const_mul, integral_const_mul, integral_indicator_const (1 : ℝ) hA,
      integral_indicator_const (1 : ℝ) hB, measureReal_restrict_of_subset hA hAsubΩ,
      measureReal_restrict_of_subset hB hBsubΩ, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, ← hvolAB]
    have hmul : c * (2 * volume.real A) = Real.sqrt (2 * volume.real A) := by
      dsimp [c]; rw [Real.sqrt_eq_rpow]
      nth_rw 2 [← Real.rpow_one (2 * volume.real A)]; rw [← Real.rpow_add h2Apos]; norm_num
    linarith
  have hkern_ge : -(ε / 2) ≤ ⟪nonlocalKernelOp J Ω v, v⟫_ℝ := by
    have habs : |⟪nonlocalKernelOp J Ω v, v⟫_ℝ| ≤ ε / 2 := by
      rw [L2.inner_def]
      have hcongr : ∫ x, ⟪nonlocalKernelOp J Ω v x, v x⟫_ℝ ∂(volume.restrict Ω) =
          ∫ x in Ω, (∫ y in Ω, J (x - y) * v y) * v x :=
        integral_congr_ae ((coeFn_nonlocalKernelOp hΩ hJ.continuous v).mono fun x hx ↦ by
          simp only [inner, RCLike.re_to_real, star_trivial, hx, mul_comm])
      rw [hcongr]; have hint_abs := ((Lp.memLp v).integrable one_le_two).abs
      have hint_lhs : Integrable (fun x ↦ (∫ y in Ω, J (x - y) * v y) * v x) (volume.restrict Ω) :=
        ((Lp.memLp (nonlocalKernelOp J Ω v)).integrable_mul (Lp.memLp v)).congr
          ((coeFn_nonlocalKernelOp hΩ hJ.continuous v).mono fun x hx ↦ by simp [Pi.mul_apply, hx])
      have hpoint : ∀ᵐ x ∂(volume.restrict Ω),
          ‖(∫ y in Ω, J (x - y) * v y) * v x‖ ≤ (M * ∫ y in Ω, |v y|) * |v x| := by
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hxΩ
        rw [Real.norm_eq_abs, abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hae_bd : ∀ᵐ y ∂(volume.restrict Ω), ‖J (x - y) * v y‖ ≤ M * |v y| := by
          filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hyΩ
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg _)]
          exact mul_le_mul_of_nonneg_right (hJbound x hxΩ y hyΩ) (abs_nonneg _)
        calc |∫ y in Ω, J (x - y) * v y|
            = ‖∫ y in Ω, J (x - y) * v y‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ y in Ω, ‖J (x - y) * v y‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ y in Ω, M * |v y| := integral_mono_ae ((hint_abs.const_mul M).mono'
              (((hJ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
                (Lp.aestronglyMeasurable v)).norm) (by simpa using hae_bd))
              (hint_abs.const_mul M) hae_bd
          _ = M * ∫ y in Ω, |v y| := integral_const_mul _ _
      calc |∫ x in Ω, (∫ y in Ω, J (x - y) * v y) * v x|
          = ‖∫ x in Ω, (∫ y in Ω, J (x - y) * v y) * v x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x in Ω, ‖(∫ y in Ω, J (x - y) * v y) * v x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ω, (M * ∫ y in Ω, |v y|) * |v x| :=
            integral_mono_ae hint_lhs.norm (hint_abs.const_mul _) hpoint
        _ = (M * ∫ y in Ω, |v y|) * ∫ x in Ω, |v x| := integral_const_mul _ _
        _ = M * (2 * volume.real A) := by
            rw [hv_abs_int, ← mul_assoc, mul_assoc M, Real.mul_self_sqrt h2Apos.le]; ring
        _ ≤ M * volume.real (S k) := by
            refine mul_le_mul_of_nonneg_left ?_ hMpos.le
            have hAfin : volume A ≠ ⊤ := ((measure_mono hAsubΩ).trans_lt hΩ.volume_lt_top).ne
            have hBfin : volume B ≠ ⊤ := ((measure_mono hBsubΩ).trans_lt hΩ.volume_lt_top).ne
            have hvol_union : volume.real A + volume.real B ≤ volume.real (S k) := by
              rw [← measureReal_union hdisj hB hAfin hBfin]
              exact measureReal_mono (union_subset hAsubU hBsubU) hUfin.ne
            linarith
        _ ≤ M * (ε / (2 * M)) := mul_le_mul_of_nonneg_left hvol_S.le hMpos.le
        _ = ε / 2 := by field_simp
    linarith [(abs_le.mp habs).1]
  have hray : -localPotential J Ω x₀ - ε ≤ ⟪nonlocalNeumannOp J Ω v, v⟫_ℝ := by
    rw [nonlocalNeumannOp_apply, inner_sub_left]; linarith
  linarith [inner_le_principalRayleighSup hΩ hJ hv_mem]

private lemma integrableOn_sq_sub_const {n : ℕ} {Ω A : Set (ESpace n)}
    (hΩ : IsBoundedOpenDomain Ω) (hAsub : A ⊆ Ω) (v : Lp ℝ 2 (volume.restrict Ω)) (c : ℝ) :
    IntegrableOn (fun x ↦ (v x - c) ^ 2) A volume := by
  have : IsFiniteMeasure (volume.restrict A) :=
    ⟨by simpa using (measure_mono hAsub).trans_lt hΩ.volume_lt_top⟩
  have hvA2 := (Lp.memLp v).mono_measure (Measure.restrict_mono hAsub le_rfl)
  exact ((hvA2.sub (memLp_const c)).integrable_mul (hvA2.sub (memLp_const c))).congr
    (ae_of_all _ fun x ↦ by simp [Pi.sub_apply, Pi.mul_apply, sq])

private lemma integrableOn_sq_sub_prod {n : ℕ} {Ω A B : Set (ESpace n)}
    (hΩ : IsBoundedOpenDomain Ω) (hAsub : A ⊆ Ω) (hBsub : B ⊆ Ω) (v : Lp ℝ 2 (volume.restrict Ω)) :
    IntegrableOn (fun p : ESpace n × ESpace n ↦ (v p.1 - v p.2) ^ 2) (A ×ˢ B) volume := by
  have : IsFiniteMeasure (volume.restrict A) :=
    ⟨by simpa using (measure_mono hAsub).trans_lt hΩ.volume_lt_top⟩
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by simpa using (measure_mono hBsub).trans_lt hΩ.volume_lt_top⟩
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict A B]
  have h1 := ((Lp.memLp v).mono_measure (Measure.restrict_mono hAsub le_rfl)).comp_fst
    (volume.restrict B)
  have h2 := ((Lp.memLp v).mono_measure (Measure.restrict_mono hBsub le_rfl)).comp_snd
    (volume.restrict A)
  exact ((h1.sub h2).integrable_mul (h1.sub h2)).congr
    (ae_of_all _ fun p ↦ by simp [Pi.sub_apply, Pi.mul_apply, sq])

private lemma setIntegral_sq_sub_eq_of_prod {n : ℕ} {Ω A B : Set (ESpace n)}
    (hΩ : IsBoundedOpenDomain Ω) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAsub : A ⊆ Ω) (hBsub : B ⊆ Ω) (hApos : 0 < volume.real A) (hBpos : 0 < volume.real B)
    (v : Lp ℝ 2 (volume.restrict Ω)) :
    let mA := (volume.real A)⁻¹ * ∫ x in A, v x; let mB := (volume.real B)⁻¹ * ∫ y in B, v y
    ∫ p in A ×ˢ B, (v p.1 - v p.2) ^ 2 = volume.real B * (∫ x in A, (v x - mA) ^ 2) +
      volume.real A * volume.real B * (mA - mB) ^ 2 +
      volume.real A * (∫ y in B, (v y - mB) ^ 2) := by
  intro mA mB; have _ := hA; have _ := hB
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  have : IsFiniteMeasure (volume.restrict A) :=
    ⟨by simpa using (measure_mono hAsub).trans_lt hΩ.volume_lt_top⟩
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by simpa using (measure_mono hBsub).trans_lt hΩ.volume_lt_top⟩
  have hvA1 :=
    ((Lp.memLp v).mono_measure (Measure.restrict_mono hAsub le_rfl)).integrable one_le_two
  have hvB1 :=
    ((Lp.memLp v).mono_measure (Measure.restrict_mono hBsub le_rfl)).integrable one_le_two
  have hmeanA : ∫ x in A, (v x - mA) = 0 := by
    rw [integral_sub hvA1 (integrable_const _), integral_const]
    simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
    dsimp [mA, Measure.real]; have : (volume A).toReal ≠ 0 := hApos.ne'; field_simp; ring
  have hmeanB : ∫ y in B, (v y - mB) = 0 := by
    rw [integral_sub hvB1 (integrable_const _), integral_const]
    simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
    dsimp [mB, Measure.real]; have : (volume B).toReal ≠ 0 := hBpos.ne'; field_simp; ring
  have hsqA := integrableOn_sq_sub_const hΩ hAsub v mA
  have hsqB := integrableOn_sq_sub_const hΩ hBsub v mB
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict A B, integral_prod]
  · have hinner : ∀ x, ∫ y in B, (v x - v y) ^ 2 =
        volume.real B * (v x - mB) ^ 2 + ∫ y in B, (v y - mB) ^ 2 := fun x ↦ by
      have hexp : (fun y ↦ (v x - v y) ^ 2) =
          fun y ↦ ((v x - mB) ^ 2 - (2 * (v x - mB)) * (v y - mB)) + (v y - mB) ^ 2 := by
        ext y; ring
      have hvB_sub : Integrable (fun y ↦ v y - mB) (volume.restrict B) :=
        hvB1.sub (integrable_const (μ := volume.restrict B) mB)
      have hlin : Integrable (fun y ↦ (v x - mB) ^ 2 - (2 * (v x - mB)) * (v y - mB))
          (volume.restrict B) :=
        (integrable_const (μ := volume.restrict B) ((v x - mB) ^ 2)).sub (hvB_sub.const_mul _)
      rw [hexp, integral_add hlin hsqB,
        integral_sub (integrable_const (μ := volume.restrict B) _) (hvB_sub.const_mul _),
        integral_const, integral_const_mul, hmeanB, mul_zero, sub_zero]
      simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
    simp_rw [hinner]
    have hvA_sub : Integrable (fun x ↦ v x - mA) (volume.restrict A) :=
      hvA1.sub (integrable_const (μ := volume.restrict A) mA)
    have hexpA : (fun x ↦ volume.real B * (v x - mB) ^ 2) =
        fun x ↦ (volume.real B * (v x - mA) ^ 2 + volume.real B * (mA - mB) ^ 2) +
          (2 * volume.real B * (mA - mB)) * (v x - mA) := by ext x; ring
    have hlin1 : Integrable (fun x ↦ volume.real B * (v x - mA) ^ 2 +
        volume.real B * (mA - mB) ^ 2) (volume.restrict A) :=
      (hsqA.const_mul _).add (integrable_const (μ := volume.restrict A) _)
    have hlin2 : Integrable (fun x ↦ (volume.real B * (v x - mA) ^ 2 +
        volume.real B * (mA - mB) ^ 2) + (2 * volume.real B * (mA - mB)) * (v x - mA))
        (volume.restrict A) := hlin1.add (hvA_sub.const_mul _)
    rw [integral_add (by rwa [hexpA]) (integrable_const _),
      hexpA, integral_add hlin1 (hvA_sub.const_mul _),
      integral_add (hsqA.const_mul _) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const_mul, hmeanA, mul_zero, add_zero,
      integral_const, integral_const]
    simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul]; ring
  · have hsq := integrableOn_sq_sub_prod hΩ hAsub hBsub v
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict A B] at hsq; exact hsq

private lemma connected_finite_ball_cover_chain {n : ℕ} {Ω : Set (ESpace n)}
    (hΩ : IsBoundedOpenDomain Ω) (hconn : IsConnected Ω) {r : ℝ} (hrpos : 0 < r) :
    ∃ (S : Finset (ESpace n)) (c₀ : ESpace n),
      c₀ ∈ S ∧ (∀ c ∈ S, c ∈ Ω) ∧ (Ω ⊆ ⋃ c ∈ S, (Metric.ball c (r / 2) ∩ Ω)) ∧
      ∀ (f : ESpace n → ℝ) (B_edge : ℝ), 0 ≤ B_edge →
        (∀ a ∈ S, ∀ b ∈ S, ((Metric.ball a (r / 2) ∩ Ω) ∩ (Metric.ball b (r / 2) ∩ Ω)).Nonempty →
          (f a - f b) ^ 2 ≤ B_edge) → ∀ c ∈ S, (f c - f c₀) ^ 2 ≤ (S.card : ℝ) ^ 2 * B_edge := by
  classical
  have hcov : closure Ω ⊆ ⋃ c ∈ Ω, Metric.ball c (r / 2) := fun x hx ↦ by
    obtain ⟨c, hcx, hcΩ⟩ := mem_closure_iff_nhds.mp hx (Metric.ball x (r / 2))
      (Metric.ball_mem_nhds x (by positivity))
    exact mem_iUnion₂.mpr ⟨c, hcΩ, Metric.mem_ball'.mpr hcx⟩
  obtain ⟨Sset, hS_subΩ, hS_fin, hS_cov⟩ := hΩ.isCompact_closure.elim_finite_subcover_image
    (fun c _ ↦ Metric.isOpen_ball) hcov
  let S := hS_fin.toFinset; have hS_mem : ∀ c, c ∈ S ↔ c ∈ Sset := fun c ↦ hS_fin.mem_toFinset
  obtain ⟨xinit, hxinit⟩ := hΩ.nonempty
  obtain ⟨c₀, hc₀Sset, _⟩ := mem_iUnion₂.mp (hS_cov (subset_closure hxinit))
  have hc₀S : c₀ ∈ S := (hS_mem c₀).mpr hc₀Sset
  let U : ESpace n → Set (ESpace n) := fun c ↦ Metric.ball c (r / 2) ∩ Ω
  have hU_open : ∀ c, IsOpen (U c) := fun _ ↦ Metric.isOpen_ball.inter hΩ.isOpen
  have hU_covΩ : Ω ⊆ ⋃ c ∈ S, U c := fun x hxΩ ↦ by
    obtain ⟨c, hcS, hxc⟩ := mem_iUnion₂.mp (hS_cov (subset_closure hxΩ))
    exact mem_iUnion₂.mpr ⟨c, (hS_mem c).mpr hcS, hxc, hxΩ⟩
  let stepReach : Finset (ESpace n) → Finset (ESpace n) :=
    fun R ↦ R ∪ S.filter fun c ↦ ∃ c' ∈ R, (U c' ∩ U c).Nonempty
  let reach : ℕ → Finset (ESpace n) := Nat.rec {c₀} (fun _ R ↦ stepReach R)
  have hreach_sub : ∀ k, reach k ⊆ S := fun k ↦ by
    induction k with
    | zero => exact Finset.singleton_subset_iff.mpr hc₀S
    | succ k ih =>
        intro c hc; rcases Finset.mem_union.mp hc with hcR | hcF
        · exact ih hcR
        · exact (Finset.mem_filter.mp hcF).1
  have hreach_mono : Monotone reach := monotone_nat_of_le_succ fun _ ↦ Finset.subset_union_left
  have hreach_stable : ∀ c' ∈ reach S.card, ∀ c ∈ S, (U c' ∩ U c).Nonempty → c ∈ reach S.card := by
    have hex_eq : ∃ k ≤ S.card, reach (k + 1) = reach k := by
      by_contra hno; push Not at hno
      have hcard : ∀ k ≤ S.card + 1, k + 1 ≤ (reach k).card := fun k hk ↦ by
        induction k with
        | zero => simp [reach]
        | succ k ih =>
            have hssub : reach k ⊂ reach (k + 1) :=
              lt_of_le_of_ne (hreach_mono (Nat.le_succ k)) (Ne.symm (hno k
    (Nat.le_of_succ_le_succ hk)))
            exact Nat.succ_le_of_lt
              (lt_of_le_of_lt (ih (Nat.le_of_succ_le hk)) (Finset.card_lt_card hssub))
      have hle := Finset.card_le_card (hreach_sub (S.card + 1))
      have hge := hcard (S.card + 1) le_rfl; omega
    obtain ⟨k, hk_le, hfix⟩ := hex_eq
    have hfix_all : ∀ m ≥ k, reach m = reach k := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m _ ih => change stepReach (reach m) = reach k; rw [ih]; exact hfix
    have hreach_eq_k : reach S.card = reach k := hfix_all S.card hk_le; intro c' hc' c hcS hinter
    rw [hreach_eq_k] at hc' ⊢; rw [← hfix]; change c ∈ stepReach (reach k)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcS, c', hc', hinter⟩)
  have hreach_all : reach S.card = S := by
    refine Finset.Subset.antisymm (hreach_sub S.card) fun c hcS ↦ ?_
    rcases Classical.em (c ∈ reach S.card) with hc_mem | hc_mem
    · exact hc_mem
    · let O₁ := ⋃ a ∈ reach S.card, U a; let O₂ := ⋃ b ∈ S \ reach S.card, U b
      have hO₁_open : IsOpen O₁ := isOpen_biUnion fun a _ ↦ hU_open a
      have hO₂_open : IsOpen O₂ := isOpen_biUnion fun b _ ↦ hU_open b
      have hO₁_ne : (Ω ∩ O₁).Nonempty :=
        ⟨c₀, hS_subΩ hc₀Sset, mem_iUnion₂.mpr ⟨c₀, hreach_mono (Nat.zero_le _)
          (Finset.mem_singleton_self c₀), Metric.mem_ball_self (by positivity), hS_subΩ hc₀Sset⟩⟩
      have hO₂_ne : (Ω ∩ O₂).Nonempty :=
        ⟨c, hS_subΩ ((hS_mem c).mp hcS), mem_iUnion₂.mpr ⟨c, Finset.mem_sdiff.mpr ⟨hcS, hc_mem⟩,
          Metric.mem_ball_self (by positivity), hS_subΩ ((hS_mem c).mp hcS)⟩⟩
      have hdisjO : Disjoint O₁ O₂ := by
        rw [Set.disjoint_left]; intro x hx₁ hx₂; obtain ⟨a, haR, hxa⟩ := mem_iUnion₂.mp hx₁
        obtain ⟨b, hbS, hxb⟩ := mem_iUnion₂.mp hx₂; rw [Finset.mem_sdiff] at hbS
        exact hbS.2 (hreach_stable a haR b hbS.1 ⟨x, hxa, hxb⟩)
      have hcovO : Ω ⊆ O₁ ∪ O₂ := fun x hxΩ ↦ by
        obtain ⟨a, haS, hxa⟩ := mem_iUnion₂.mp (hU_covΩ hxΩ)
        rcases Classical.em (a ∈ reach S.card) with haR | haR
        · exact Or.inl (mem_iUnion₂.mpr ⟨a, haR, hxa⟩)
        · exact Or.inr (mem_iUnion₂.mpr ⟨a, Finset.mem_sdiff.mpr ⟨haS, haR⟩, hxa⟩)
      obtain ⟨_, _, hy₁, hy₂⟩ := hconn.isPreconnected O₁ O₂ hO₁_open hO₂_open hcovO hO₁_ne hO₂_ne
      exact False.elim (Set.disjoint_left.mp hdisjO hy₁ hy₂)
  refine ⟨S, c₀, hc₀S, fun c hc ↦ hS_subΩ ((hS_mem c).mp hc), hU_covΩ, ?_⟩
  intro f B_edge hB_nonneg hedge
  have hchain : ∀ k : ℕ, ∀ c ∈ reach k, (f c - f c₀) ^ 2 ≤ (k : ℝ) ^ 2 * B_edge := fun k ↦ by
    induction k with
    | zero => intro c hc; rw [Finset.mem_singleton.mp hc]; simp
    | succ k ih =>
        intro c hc; rcases Finset.mem_union.mp hc with hcR | hcF
        · exact (ih c hcR).trans (mul_le_mul_of_nonneg_right
            (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]) hB_nonneg)
        · obtain ⟨hcS, c', hc'R, hinter⟩ := Finset.mem_filter.mp hcF
          have h1 : (f c' - f c) ^ 2 ≤ B_edge := hedge c' (hreach_sub k hc'R) c hcS hinter
          have h2 := ih c' hc'R
          by_cases hk0 : k = 0
          · subst hk0; rw [Finset.mem_singleton.mp hc'R] at h1
            simpa [show (f c - f c₀) ^ 2 = (f c₀ - f c) ^ 2 by ring] using h1
          · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
            have htri : (f c - f c₀) ^ 2 ≤ (1 + (k : ℝ)) * (f c' - f c) ^ 2 +
                (1 + 1 / (k : ℝ)) * (f c' - f c₀) ^ 2 := by
              have hsq : 0 ≤ ((f c - f c') - (1 / (k : ℝ)) * (f c' - f c₀)) ^ 2 := sq_nonneg _
              rw [show (f c - f c₀) = (f c - f c') + (f c' - f c₀) by ring]
              calc ((f c - f c') + (f c' - f c₀)) ^ 2
                  ≤ ((f c - f c') + (f c' - f c₀)) ^ 2 +
                    (k : ℝ) * ((f c - f c') - (1 / (k : ℝ)) * (f c' - f c₀)) ^ 2 := by
                      linarith [mul_nonneg hkpos.le hsq]
                _ = (1 + (k : ℝ)) * (f c' - f c) ^ 2 +
                    (1 + 1 / (k : ℝ)) * (f c' - f c₀) ^ 2 := by field_simp; ring
            have hprod : (1 + 1 / (k : ℝ)) * ((k : ℝ) ^ 2 * B_edge) =
                ((k : ℝ) + (k : ℝ) ^ 2) * B_edge := by field_simp; ring
            calc (f c - f c₀) ^ 2
                ≤ (1 + (k : ℝ)) * B_edge + (1 + 1 / (k : ℝ)) * ((k : ℝ) ^ 2 * B_edge) := by
                    nlinarith [show (0 : ℝ) ≤ 1 + (k : ℝ) by positivity,
                      show (0 : ℝ) ≤ 1 + 1 / (k : ℝ) by positivity]
              _ = ((k + 1 : ℕ) : ℝ) ^ 2 * B_edge := by rw [hprod, Nat.cast_add, Nat.cast_one]; ring
  intro c hcS; exact hchain S.card c (by rw [hreach_all]; exact hcS)

private lemma setIntegral_biUnion_finset_le {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (S : Finset ι) {B : Set α} {U : ι → Set α}
    (hU : ∀ i ∈ S, MeasurableSet (U i)) (hUsub : ∀ i ∈ S, U i ⊆ B)
    {f : α → ℝ} (hf : IntegrableOn f B μ) (hf_nonneg : ∀ x, 0 ≤ f x) :
    ∫ x in ⋃ i ∈ S, U i, f x ∂μ ≤ ∑ i ∈ S, ∫ x in U i, f x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hU_a := hU a (Finset.mem_insert_self a s)
      have hU_s := fun i hi ↦ hU i (Finset.mem_insert_of_mem hi)
      have hsub_s := fun i hi ↦ hUsub i (Finset.mem_insert_of_mem hi)
      have hmeas_s := s.measurableSet_biUnion hU_s; have hsub_union := iUnion₂_subset hsub_s
      rw [Finset.set_biUnion_insert, ← union_sdiff_self,
        setIntegral_union disjoint_sdiff_self_right (hmeas_s.diff hU_a)
          (hf.mono_set (hUsub a (Finset.mem_insert_self a s)))
          (hf.mono_set (sdiff_subset.trans hsub_union)), Finset.sum_insert ha]
      have hdiff_le : ∫ x in (⋃ i ∈ s, U i) \ U a, f x ∂μ ≤ ∫ x in ⋃ i ∈ s, U i, f x ∂μ :=
        setIntegral_mono_set (hf.mono_set hsub_union) (ae_of_all _ hf_nonneg)
          (ae_subset.mpr (by rw [sdiff_eq_empty.mpr sdiff_subset, measure_empty]))
      linarith [ih hU_s hsub_s]

private lemma poincare_ball_cover_bound {n : ℕ} {J : ESpace n → ℝ} {Ω : Set (ESpace n)}
    (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J) {r η : ℝ} (hrpos : 0 < r) (hηpos : 0 < η)
    (hJ_near : ∀ x y : ESpace n, dist x y < 2 * r → η ≤ J (x - y))
    (S : Finset (ESpace n)) (c₀ : ESpace n)
    (hS_subΩ : ∀ c ∈ S, c ∈ Ω) (hU_covΩ : Ω ⊆ ⋃ c ∈ S, (Metric.ball c (r / 2) ∩ Ω))
    (hchain : ∀ (f : ESpace n → ℝ) (B_edge : ℝ), 0 ≤ B_edge →
      (∀ a ∈ S, ∀ b ∈ S, ((Metric.ball a (r / 2) ∩ Ω) ∩ (Metric.ball b (r / 2) ∩ Ω)).Nonempty →
        (f a - f b) ^ 2 ≤ B_edge) → ∀ c ∈ S, (f c - f c₀) ^ 2 ≤ (S.card : ℝ) ^ 2 * B_edge) :
    ∃ C_P > 0, ∀ v : Lp ℝ 2 (volume.restrict Ω),
      ∫ x in Ω, (v x - (volume.real (Metric.ball c₀ (r / 2) ∩ Ω))⁻¹ *
        ∫ y in Metric.ball c₀ (r / 2) ∩ Ω, v y) ^ 2 ≤
        C_P * ∫ p in Ω ×ˢ Ω, J (p.1 - p.2) * (v p.1 - v p.2) ^ 2 := by
  classical
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  let U : ESpace n → Set (ESpace n) := fun c ↦ Metric.ball c (r / 2) ∩ Ω
  have hU_open : ∀ c, IsOpen (U c) := fun _ ↦ Metric.isOpen_ball.inter hΩ.isOpen
  have hU_meas := fun c ↦ (hU_open c).measurableSet
  have hU_subΩ : ∀ c, U c ⊆ Ω := fun _ ↦ inter_subset_right
  have hU_pos : ∀ c ∈ S, 0 < volume.real (U c) := fun c hcS ↦
    ENNReal.toReal_pos ((hU_open c).measure_pos volume
      ⟨c, Metric.mem_ball_self (by positivity), hS_subΩ c hcS⟩).ne'
      ((measure_mono (hU_subΩ c)).trans_lt hΩ.volume_lt_top).ne
  let edgeConst : ESpace n → ESpace n → ℝ := fun a b ↦ if (U a ∩ U b).Nonempty then
      2 * η⁻¹ * ((volume.real (U a ∩ U b) * volume.real (U a))⁻¹ +
        (volume.real (U a ∩ U b) * volume.real (U b))⁻¹)
    else 0
  let C_edge : ℝ := ∑ a ∈ S, ∑ b ∈ S, edgeConst a b
  have hC_edge_nonneg : 0 ≤ C_edge := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ by dsimp [edgeConst]; split_ifs <;> positivity
  let C_patch : ℝ := ∑ c ∈ S, (2 * η * volume.real (U c))⁻¹
  have hC_patch_nonneg : 0 ≤ C_patch :=
    Finset.sum_nonneg fun c hcS ↦ by have := hU_pos c hcS; positivity
  let C_P : ℝ := 2 * C_patch + 2 * ((S.card : ℝ) * volume.real Ω) * ((S.card : ℝ) ^ 2 * C_edge) + 1
  refine ⟨C_P, by have := hΩ.volume_real_pos; positivity, fun v ↦ ?_⟩
  let E := ∫ p in Ω ×ˢ Ω, J (p.1 - p.2) * (v p.1 - v p.2) ^ 2
  have hE_nonneg : 0 ≤ E := setIntegral_nonneg (hΩ.measurableSet.prod hΩ.measurableSet)
    fun _ _ ↦ mul_nonneg (hJ.nonneg _) (sq_nonneg _)
  have hJ_int : ∀ A B : Set (ESpace n), MeasurableSet A → MeasurableSet B → A ⊆ Ω → B ⊆ Ω →
      (∀ x ∈ A, ∀ y ∈ B, dist x y < 2 * r) → η * ∫ p in A ×ˢ B, (v p.1 - v p.2) ^ 2 ≤ E := by
    intro A B hA hB hAsub hBsub hdist
    obtain ⟨MJ, hMJ⟩ :=
      (hΩ.isCompact_closure.prod hΩ.isCompact_closure).exists_bound_of_continuousOn
        (hJ.continuous.comp (continuous_fst.sub continuous_snd)).continuousOn
    have hJsqΩ : IntegrableOn (fun p : ESpace n × ESpace n ↦
        J (p.1 - p.2) * (v p.1 - v p.2) ^ 2) (Ω ×ˢ Ω) volume :=
      (integrableOn_sq_sub_prod hΩ Subset.rfl Subset.rfl v).bdd_mul (c := MJ)
        ((hJ.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)
        ((ae_restrict_mem (hΩ.measurableSet.prod hΩ.measurableSet)).mono fun p hp ↦
          hMJ p ⟨subset_closure hp.1, subset_closure hp.2⟩)
    rw [← integral_const_mul]
    calc ∫ p in A ×ˢ B, η * (v p.1 - v p.2) ^ 2
        ≤ ∫ p in A ×ˢ B, J (p.1 - p.2) * (v p.1 - v p.2) ^ 2 :=
          setIntegral_mono_on ((integrableOn_sq_sub_prod hΩ hAsub hBsub v).const_mul η)
            (hJsqΩ.mono_set (prod_mono hAsub hBsub)) (hA.prod hB) fun p hp ↦
            mul_le_mul_of_nonneg_right (hJ_near p.1 p.2 (hdist p.1 hp.1 p.2 hp.2)) (sq_nonneg _)
      _ ≤ E := setIntegral_mono_set hJsqΩ
          (ae_of_all _ fun _ ↦ mul_nonneg (hJ.nonneg _) (sq_nonneg _))
          (ae_subset.mpr (by rw [sdiff_eq_empty.mpr (prod_mono hAsub hBsub), measure_empty]))
  let mean : Set (ESpace n) → ℝ := fun A ↦ (volume.real A)⁻¹ * ∫ x in A, v x
  have hpatch_var : ∀ c ∈ S,
      ∫ x in U c, (v x - mean (U c)) ^ 2 ≤ (2 * η * volume.real (U c))⁻¹ * E := fun c hcS ↦ by
    have hUcpos := hU_pos c hcS
    have hid := setIntegral_sq_sub_eq_of_prod hΩ (hU_meas c) (hU_meas c)
      (hU_subΩ c) (hU_subΩ c) hUcpos hUcpos v
    have hle : η * (2 * volume.real (U c) * ∫ x in U c, (v x - mean (U c)) ^ 2) ≤ E := by
      have hsum_le : 2 * volume.real (U c) * ∫ x in U c, (v x - mean (U c)) ^ 2 ≤
          ∫ p in U c ×ˢ U c, (v p.1 - v p.2) ^ 2 := by rw [hid]; linarith
      refine (mul_le_mul_of_nonneg_left hsum_le hηpos.le).trans
        (hJ_int (U c) (U c) (hU_meas c) (hU_meas c) (hU_subΩ c) (hU_subΩ c) fun x hx y hy ↦ ?_)
      calc dist x y ≤ dist x c + dist c y := dist_triangle _ _ _
        _ < r / 2 + r / 2 := add_lt_add hx.1 (Metric.mem_ball'.mp hy.1)
        _ = r := by ring
        _ < 2 * r := by linarith
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  have hedge_diff : ∀ a ∈ S, ∀ b ∈ S, (U a ∩ U b).Nonempty →
      (mean (U a) - mean (U b)) ^ 2 ≤ C_edge * E := fun a haS b hbS hinter ↦ by
    let W := U a ∩ U b
    have hWopen := (hU_open a).inter (hU_open b); have hWmeas := hWopen.measurableSet
    have hWsubΩ : W ⊆ Ω := inter_subset_left.trans (hU_subΩ a)
    have hWpos : 0 < volume.real W := ENNReal.toReal_pos (hWopen.measure_pos volume hinter).ne'
        ((measure_mono hWsubΩ).trans_lt hΩ.volume_lt_top).ne
    have hW_patch : ∀ c ∈ S, W ⊆ U c →
        (mean W - mean (U c)) ^ 2 ≤ η⁻¹ * (volume.real W * volume.real (U c))⁻¹ * E :=
      fun c hcS hWsubU ↦ by
        have hUcpos := hU_pos c hcS
        have hid := setIntegral_sq_sub_eq_of_prod hΩ hWmeas (hU_meas c)
          hWsubΩ (hU_subΩ c) hWpos hUcpos v
        have hnonneg1 : 0 ≤ volume.real (U c) * ∫ x in W, (v x - mean W) ^ 2 :=
          mul_nonneg hUcpos.le (setIntegral_nonneg hWmeas fun _ _ ↦ sq_nonneg _)
        have hnonneg2 : 0 ≤ volume.real W * ∫ y in U c, (v y - mean (U c)) ^ 2 :=
          mul_nonneg hWpos.le (setIntegral_nonneg (hU_meas c) fun _ _ ↦ sq_nonneg _)
        have hle : η * (volume.real W * volume.real (U c) * (mean W - mean (U c)) ^ 2) ≤ E := by
          have hsum_le : volume.real W * volume.real (U c) * (mean W - mean (U c)) ^ 2 ≤
              ∫ p in W ×ˢ U c, (v p.1 - v p.2) ^ 2 := by rw [hid]; linarith
          refine (mul_le_mul_of_nonneg_left hsum_le hηpos.le).trans
            (hJ_int W (U c) hWmeas (hU_meas c) hWsubΩ (hU_subΩ c) fun x hx y hy ↦ ?_)
          calc dist x y ≤ dist x c + dist c y := dist_triangle _ _ _
            _ < r / 2 + r / 2 := add_lt_add (hWsubU hx).1 (Metric.mem_ball'.mp hy.1)
            _ = r := by ring
            _ < 2 * r := by linarith
        calc (mean W - mean (U c)) ^ 2
            ≤ E / (η * (volume.real W * volume.real (U c))) := by
              rw [le_div_iff₀ (by positivity)]; linarith
          _ = η⁻¹ * (volume.real W * volume.real (U c))⁻¹ * E := by
              rw [div_eq_mul_inv, mul_inv, mul_comm]
    have hWa := hW_patch a haS inter_subset_left; have hWb := hW_patch b hbS inter_subset_right
    have htri : (mean (U a) - mean (U b)) ^ 2 ≤
        2 * (mean W - mean (U a)) ^ 2 + 2 * (mean W - mean (U b)) ^ 2 := by
      nlinarith [sq_nonneg ((mean W - mean (U a)) + (mean W - mean (U b)))]
    have hedge_le : edgeConst a b ≤ C_edge :=
      (Finset.single_le_sum (fun _ _ ↦ by dsimp [edgeConst]; split_ifs <;> positivity) hbS).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
          dsimp [edgeConst]; split_ifs <;> positivity) haS)
    have hedge_eq : edgeConst a b = 2 * η⁻¹ * ((volume.real W * volume.real (U a))⁻¹ +
        (volume.real W * volume.real (U b))⁻¹) := by simp [edgeConst, hinter, W]
    have h1 := mul_le_mul_of_nonneg_left hWa zero_le_two
    have h2 := mul_le_mul_of_nonneg_left hWb zero_le_two
    have hstep_le : (mean (U a) - mean (U b)) ^ 2 ≤ edgeConst a b * E := by
      rw [hedge_eq]; linarith only [htri, h1, h2]
    exact hstep_le.trans (mul_le_mul_of_nonneg_right hedge_le hE_nonneg)
  have hmean_all := hchain (fun c ↦ mean (U c)) (C_edge * E)
    (mul_nonneg hC_edge_nonneg hE_nonneg) hedge_diff
  have hsqΩ := integrableOn_sq_sub_const hΩ Subset.rfl v (mean (U c₀))
  calc ∫ x in Ω, (v x - mean (U c₀)) ^ 2
      ≤ ∫ x in ⋃ c ∈ S, U c, (v x - mean (U c₀)) ^ 2 :=
        setIntegral_mono_set (hsqΩ.mono_set (iUnion₂_subset fun c _ ↦ hU_subΩ c))
          (ae_of_all _ fun _ ↦ sq_nonneg _)
          (ae_subset.mpr (by rw [sdiff_eq_empty.mpr hU_covΩ, measure_empty]))
    _ ≤ ∑ c ∈ S, ∫ x in U c, (v x - mean (U c₀)) ^ 2 :=
        setIntegral_biUnion_finset_le S (fun c _ ↦ hU_meas c) (fun c _ ↦ hU_subΩ c)
          hsqΩ (fun _ ↦ sq_nonneg _)
    _ ≤ ∑ c ∈ S, (2 * ((2 * η * volume.real (U c))⁻¹ * E) +
          2 * volume.real (U c) * ((S.card : ℝ) ^ 2 * (C_edge * E))) := by
        refine Finset.sum_le_sum fun c hcS ↦ ?_
        have : IsFiniteMeasure (volume.restrict (U c)) :=
          ⟨by simpa using (measure_mono (hU_subΩ c)).trans_lt hΩ.volume_lt_top⟩
        have h2sq := (integrableOn_sq_sub_const hΩ (hU_subΩ c) v (mean (U c))).const_mul 2
        calc ∫ x in U c, (v x - mean (U c₀)) ^ 2
            ≤ ∫ x in U c, (2 * (v x - mean (U c)) ^ 2 + 2 * (mean (U c) - mean (U c₀)) ^ 2) := by
              refine setIntegral_mono_on (hsqΩ.mono_set (hU_subΩ c))
                (h2sq.add (integrable_const _)) (hU_meas c) fun x _ ↦ ?_
              linarith only [sq_nonneg ((v x - mean (U c)) - (mean (U c) - mean (U c₀)))]
          _ = (2 * ∫ x in U c, (v x - mean (U c)) ^ 2) +
              2 * volume.real (U c) * (mean (U c) - mean (U c₀)) ^ 2 := by
              rw [integral_add h2sq (integrable_const _), integral_const_mul, integral_const]
              simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul]; ring
          _ ≤ 2 * ((2 * η * volume.real (U c))⁻¹ * E) +
              2 * volume.real (U c) * ((S.card : ℝ) ^ 2 * (C_edge * E)) :=
              add_le_add (mul_le_mul_of_nonneg_left (hpatch_var c hcS) zero_le_two)
                (mul_le_mul_of_nonneg_left (hmean_all c hcS)
                  (mul_nonneg zero_le_two (ENNReal.toReal_nonneg (a := volume (U c)))))
    _ ≤ C_P * E := by
        rw [Finset.sum_add_distrib]
        have h1 : (∑ c ∈ S, 2 * ((2 * η * volume.real (U c))⁻¹ * E)) = 2 * C_patch * E := by
          dsimp [C_patch]; rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have h2 : (∑ c ∈ S, 2 * volume.real (U c) * ((S.card : ℝ) ^ 2 * (C_edge * E))) =
            2 * (∑ c ∈ S, volume.real (U c)) * ((S.card : ℝ) ^ 2 * C_edge) * E := by
          rw [show (∑ c ∈ S, 2 * volume.real (U c) * ((S.card : ℝ) ^ 2 * (C_edge * E))) =
              ∑ c ∈ S, (2 * ((S.card : ℝ) ^ 2 * C_edge) * E) * volume.real (U c) from
              Finset.sum_congr rfl fun _ _ ↦ by ring, ← Finset.mul_sum]; ring
        rw [h1, h2]
        have hsum_vol : ∑ c ∈ S, volume.real (U c) ≤ (S.card : ℝ) * volume.real Ω :=
          (Finset.sum_le_sum fun c _ ↦
            measureReal_mono (hU_subΩ c) hΩ.volume_ne_top).trans_eq (by simp)
        dsimp [C_P]; have hnonneg_fac : 0 ≤ 2 * ((S.card : ℝ) ^ 2 * C_edge) * E := by positivity
        nlinarith only [h1, h2, hsum_vol, hnonneg_fac, hE_nonneg]

private lemma nonlocal_poincare_ineq {n : ℕ} {J : ESpace n → ℝ} {Ω : Set (ESpace n)}
    (hΩ : IsBoundedOpenDomain Ω) (hconn : IsConnected Ω) (hJ : KernelProperties J) :
    ∃ C_P > 0, ∀ v : Lp ℝ 2 (volume.restrict Ω), (∫ x in Ω, v x = 0) →
      ∫ x in Ω, (v x) ^ 2 ≤ C_P * ∫ p in Ω ×ˢ Ω, J (p.1 - p.2) * (v p.1 - v p.2) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  obtain ⟨δ, hδpos, hδball⟩ := Metric.continuousAt_iff.mp
    (hJ.continuous.continuousAt (x := (0 : ESpace n))) (J 0 / 2) (by linarith [hJ.pos_zero])
  let r := δ / 4; have hrpos : 0 < r := by dsimp [r]; positivity
  let η := J 0 / 2; have hηpos : 0 < η := by dsimp [η]; linarith [hJ.pos_zero]
  have hJ_near : ∀ x y : ESpace n, dist x y < 2 * r → η ≤ J (x - y) := fun x y hdist ↦ by
    have hz : dist (x - y) 0 < δ := by
      rw [dist_zero_right, ← dist_eq_norm]; dsimp [r] at hdist; linarith
    have habs := abs_lt.mp (hδball hz); dsimp [η]; linarith
  obtain ⟨S, c₀, _, hS_subΩ, hU_covΩ, hchain⟩ := connected_finite_ball_cover_chain hΩ hconn hrpos
  obtain ⟨C_P, hCP_pos, hcov_bound⟩ :=
    poincare_ball_cover_bound hΩ hJ hrpos hηpos hJ_near S c₀ hS_subΩ hU_covΩ hchain
  refine ⟨C_P, hCP_pos, fun v hv_zero ↦ ?_⟩
  let m₀ := (volume.real (Metric.ball c₀ (r / 2) ∩ Ω))⁻¹ * ∫ y in Metric.ball c₀ (r / 2) ∩ Ω, v y
  have hshift_eq : ∫ x in Ω, (v x - m₀) ^ 2 = (∫ x in Ω, (v x) ^ 2) + volume.real Ω * m₀ ^ 2 := by
    have hv1 := (Lp.memLp v).integrable one_le_two; have hvsq := integrable_sq_of_lp v
    have hexp : (fun x ↦ (v x - m₀) ^ 2) =
        fun x ↦ ((v x) ^ 2 - (2 * m₀) * v x) + m₀ ^ 2 := by ext x; ring
    have hsub_int : Integrable (fun x ↦ (v x) ^ 2 - (2 * m₀) * v x) (volume.restrict Ω) :=
      hvsq.sub (hv1.const_mul (2 * m₀))
    rw [hexp, integral_add hsub_int (integrable_const _),
      integral_sub hvsq (hv1.const_mul (2 * m₀)),
      integral_const_mul, hv_zero, mul_zero, sub_zero, integral_const]
    simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
  have hnonneg_shift : 0 ≤ volume.real Ω * m₀ ^ 2 := by positivity
  linarith [hcov_bound v]

/-- **Theorems 1.1 and 2.2 (strict upper bound, `\label{thm:beta1_bounds}`)**: On a bounded
connected open domain, the variational principal eigenvalue `principalRayleighSup J Ω` is
strictly negative. -/
theorem principalRayleighSup_lt_zero {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hconn : IsConnected Ω)
    (hn : 1 ≤ n) (hJ : KernelProperties J) : principalRayleighSup J Ω < 0 := by
  obtain ⟨C_P, hCP_pos, hpoincare⟩ := nonlocal_poincare_ineq hΩ hconn hJ
  obtain ⟨A, B, hA, hB, hdisj, hAsub, hBsub, hApos, hvolAB⟩ :=
    exists_disjoint_equal_volume_subsets hn hΩ.isOpen hΩ.nonempty hΩ.volume_lt_top
  let v₀ := twoStepLp hA hB (restrict_measure_ne_top_of_subset hΩ hA hAsub)
    (restrict_measure_ne_top_of_subset hΩ hB hBsub)
  have hv₀_mem := twoStepLp_mem_admissibleFirstSet hΩ hA hB hdisj hAsub hBsub hApos hvolAB
  have hne : (Set.range fun v : admissibleFirstSet Ω ↦
      ⟪nonlocalNeumannOp J Ω v.1, v.1⟫_ℝ).Nonempty := ⟨_, ⟨⟨v₀, hv₀_mem⟩, rfl⟩⟩
  have hbound : ∀ v : admissibleFirstSet Ω,
      ⟪nonlocalNeumannOp J Ω v.1, v.1⟫_ℝ ≤ -(1 / (2 * C_P)) := by
    intro v
    have hnorm1 : ∫ x in Ω, (v.1 x) ^ 2 = 1 := by rw [← norm_sq_lp_eq_setIntegral, v.2.1]; ring
    have hE_ge : 1 / C_P ≤ ∫ p in Ω ×ˢ Ω, J (p.1 - p.2) * (v.1 p.1 - v.1 p.2) ^ 2 := by
      rw [div_le_iff₀ hCP_pos]; linarith [hpoincare v.1 v.2.2, hnorm1]
    rw [inner_nonlocalNeumannOp_self hΩ hJ.continuous hJ.symm v.1,
      show -(1 / (2 * C_P)) = -(1 / 2) * (1 / C_P) by ring]; linarith
  have hsup_le : principalRayleighSup J Ω ≤ -(1 / (2 * C_P)) :=
    csSup_le hne (by rintro _ ⟨v, rfl⟩; exact hbound v)
  have hneg : -(1 / (2 * C_P)) < 0 := by rw [neg_lt_zero]; positivity
  linarith

/-- **Theorems 1.1 and 2.2 (`\label{thm:beta1_bounds}`)**: The variational principal eigenvalue
`principalRayleighSup J Ω` satisfies `supContinuousSpectrum J Ω ≤ principalRayleighSup J Ω < 0`
on any bounded connected open domain. -/
theorem beta1_bounds {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hconn : IsConnected Ω)
    (hn : 1 ≤ n) (hJ : KernelProperties J) :
    supContinuousSpectrum J Ω ≤ principalRayleighSup J Ω ∧ principalRayleighSup J Ω < 0 :=
  ⟨supContinuousSpectrum_le_principalRayleighSup hΩ hn hJ,
   principalRayleighSup_lt_zero hΩ hconn hn hJ⟩

end Beta1Bounds

/-! ### Principal eigenpair for the non-local Dirichlet operator (Theorem 1.2) -/

section DirichletPrincipalEigenpair

private lemma integrableOn_kernel_mul_prod {n : ℕ} {J : ESpace n → ℝ} {Ω : Set (ESpace n)}
    (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J) (u v : Lp ℝ 2 (volume.restrict Ω)) :
    IntegrableOn (fun p : ESpace n × ESpace n ↦ J (p.1 - p.2) * (u p.2 * v p.1)) (Ω ×ˢ Ω)
    volume := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  obtain ⟨M, hM⟩ := (hΩ.isCompact_closure.prod hΩ.isCompact_closure).exists_bound_of_continuousOn
    (hJc.comp (continuous_fst.sub continuous_snd)).continuousOn
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict Ω Ω]
  refine (((Lp.memLp u).comp_snd (volume.restrict Ω)).integrable_mul
    ((Lp.memLp v).comp_fst (volume.restrict Ω))).bdd_mul (c := M)
    ((hJc.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable) ?_
  rw [Measure.prod_restrict Ω Ω, ← Measure.volume_eq_prod]
  filter_upwards [ae_restrict_mem (hΩ.measurableSet.prod hΩ.measurableSet)] with p hp
  exact hM p ⟨subset_closure hp.1, subset_closure hp.2⟩

private lemma ae_prod_fst_of_ae {n : ℕ} {Ω : Set (ESpace n)} {P : ESpace n → Prop}
    (h : ∀ᵐ x ∂(volume.restrict Ω), P x) : ∀ᵐ p ∂(volume.restrict (Ω ×ˢ Ω)), P p.1 := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h

private lemma ae_prod_snd_of_ae {n : ℕ} {Ω : Set (ESpace n)} {P : ESpace n → Prop}
    (h : ∀ᵐ x ∂(volume.restrict Ω), P x) : ∀ᵐ p ∂(volume.restrict (Ω ×ˢ Ω)), P p.2 := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h

private lemma inner_nonlocalKernelOp_eq_prod {n : ℕ} {J : ESpace n → ℝ} {Ω : Set (ESpace n)}
    (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J) (u v : Lp ℝ 2 (volume.restrict Ω)) :
    ⟪nonlocalKernelOp J Ω u, v⟫_ℝ = ∫ p in Ω ×ˢ Ω, J (p.1 - p.2) * (u p.2 * v p.1) := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  have hint := integrableOn_kernel_mul_prod hΩ hJc u v
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict Ω Ω] at hint
  rw [L2.inner_def, Measure.volume_eq_prod, ← Measure.prod_restrict Ω Ω, integral_prod _ hint]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_nonlocalKernelOp hΩ hJc u] with x hx
  simp only [inner, RCLike.re_to_real, star_trivial, hx]
  rw [mul_comm (v x), ← integral_mul_const]; exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)

private lemma exists_kernelOp_principal_eigenpair {n : ℕ} {J : ESpace n → ℝ} {Ω : Set (ESpace n)}
    (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J) :
    ∃ (μ₁ : ℝ) (v₀ : Lp ℝ 2 (volume.restrict Ω)),
      0 < μ₁ ∧ nonlocalKernelOp J Ω v₀ = μ₁ • v₀ ∧ ‖v₀‖ = 1 ∧
      ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ v₀ x := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  let K := nonlocalKernelOp J Ω; have hKc := isCompactOperator_nonlocalKernelOp hΩ hJ.continuous
  have hKsymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_nonlocalKernelOp hΩ hJ.continuous hJ.symm)
  let absLp : Lp ℝ 2 (volume.restrict Ω) → Lp ℝ 2 (volume.restrict Ω) := fun v ↦
    (Lp.memLp v).abs.toLp (fun x ↦ |v x|)
  have habsLp_coe : ∀ v : Lp ℝ 2 (volume.restrict Ω),
      (absLp v : ESpace n → ℝ) =ᵐ[volume.restrict Ω] fun x ↦ |v x| :=
    fun v ↦ (Lp.memLp v).abs.coeFn_toLp
  have habsLp_norm : ∀ v, ‖absLp v‖ = ‖v‖ := fun v ↦ by
    have hsq : ‖absLp v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sq_lp_eq_setIntegral, norm_sq_lp_eq_setIntegral]; refine integral_congr_ae ?_
      filter_upwards [habsLp_coe v] with x hx; rw [hx, sq_abs]
    nlinarith only [hsq, norm_nonneg (absLp v), norm_nonneg v]
  have habsLp_inner : ∀ v, |⟪K v, v⟫_ℝ| ≤ ⟪K (absLp v), absLp v⟫_ℝ := fun v ↦ by
    rw [inner_nonlocalKernelOp_eq_prod hΩ hJ.continuous v v,
      inner_nonlocalKernelOp_eq_prod hΩ hJ.continuous (absLp v) (absLp v)]
    have hint_abs := integrableOn_kernel_mul_prod hΩ hJ.continuous (absLp v) (absLp v)
    have hint_lhs := integrableOn_kernel_mul_prod hΩ hJ.continuous v v
    calc |∫ p in Ω ×ˢ Ω, J (p.1 - p.2) * (v p.2 * v p.1)|
        = ‖∫ p in Ω ×ˢ Ω, J (p.1 - p.2) * (v p.2 * v p.1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ p in Ω ×ˢ Ω, ‖J (p.1 - p.2) * (v p.2 * v p.1)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ p in Ω ×ˢ Ω, J (p.1 - p.2) * (absLp v p.2 * absLp v p.1) := by
          refine integral_mono_ae hint_lhs.norm hint_abs ?_
          filter_upwards [ae_prod_fst_of_ae (habsLp_coe v),
            ae_prod_snd_of_ae (habsLp_coe v)] with p hp1 hp2
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hJ.nonneg _), ← hp1, ← hp2]
  let S_ray : Set ℝ := (fun v : Lp ℝ 2 (volume.restrict Ω) ↦ ⟪K v, v⟫_ℝ) '' {v | ‖v‖ = 1}
  have hS_ne : S_ray.Nonempty := ⟨_, ⟨trivialEigenfunction Ω, norm_trivialEigenfunction hΩ, rfl⟩⟩
  have hS_bdd : BddAbove S_ray := ⟨‖K‖, by
    rintro _ ⟨v, hv, rfl⟩
    calc ⟪K v, v⟫_ℝ ≤ |⟪K v, v⟫_ℝ| := le_abs_self _
      _ ≤ ‖K v‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖K‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (K.le_opNorm v) (norm_nonneg _)
      _ = ‖K‖ := by rw [hv]; ring⟩
  let μ₁ := sSup S_ray
  have hμ₁_pos : 0 < μ₁ := by
    obtain ⟨δ₀, hδ₀pos, hδ₀ball⟩ := Metric.continuousAt_iff.mp
      (hJ.continuous.continuousAt (x := (0 : ESpace n))) (J 0 / 2) (by linarith [hJ.pos_zero])
    obtain ⟨p₀, hp₀⟩ := hΩ.nonempty
    obtain ⟨ρ₀, hρ₀pos, hρ₀ball⟩ := Metric.isOpen_iff.mp hΩ.isOpen p₀ hp₀
    let r₀ := min ρ₀ (δ₀ / 3); have hr₀pos : 0 < r₀ := by dsimp [r₀]; positivity
    let B₀ := Metric.ball p₀ r₀
    have hB₀sub : B₀ ⊆ Ω := (Metric.ball_subset_ball (min_le_left _ _)).trans hρ₀ball
    have hB₀pos : 0 < volume.real B₀ := ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
        (Metric.nonempty_ball.mpr hr₀pos)).ne' ((measure_mono hB₀sub).trans_lt hΩ.volume_lt_top).ne
    let c₀ := (volume.real Ω) ^ (-(1 : ℝ) / 2)
    have hc₀pos : 0 < c₀ := Real.rpow_pos_of_pos hΩ.volume_real_pos _
    have hJint : IntegrableOn (fun p : ESpace n × ESpace n ↦ J (p.1 - p.2)) (Ω ×ˢ Ω) volume :=
      ((hJ.continuous.comp (continuous_fst.sub continuous_snd)).continuousOn.integrableOn_compact
        (hΩ.isCompact_closure.prod hΩ.isCompact_closure)).mono_set
        (prod_mono subset_closure subset_closure)
    have htriv_inner : ⟪K (trivialEigenfunction Ω), trivialEigenfunction Ω⟫_ℝ =
        c₀ ^ 2 * ∫ p in Ω ×ˢ Ω, J (p.1 - p.2) := by
      have hcongr : ∫ p in Ω ×ˢ Ω,
          J (p.1 - p.2) * (trivialEigenfunction Ω p.2 * trivialEigenfunction Ω p.1) =
          ∫ p in Ω ×ˢ Ω, c₀ ^ 2 * J (p.1 - p.2) :=
        integral_congr_ae ((ae_prod_fst_of_ae (coeFn_trivialEigenfunction hΩ)).mp
          ((ae_prod_snd_of_ae (coeFn_trivialEigenfunction hΩ)).mono fun _ hp2 hp1 ↦ by
            dsimp only; rw [hp1, hp2]; dsimp only [c₀]; ring))
      rw [inner_nonlocalKernelOp_eq_prod hΩ hJ.continuous, hcongr, integral_const_mul]
    have hJ_int_pos : 0 < ∫ p in Ω ×ˢ Ω, J (p.1 - p.2) := by
      have hB₀prod : B₀ ×ˢ B₀ ⊆ Ω ×ˢ Ω := prod_mono hB₀sub hB₀sub
      have hsub_int : ∫ p in B₀ ×ˢ B₀, (J 0 / 2) ≤ ∫ p in B₀ ×ˢ B₀, J (p.1 - p.2) := by
        refine setIntegral_mono_on (integrableOn_const (hs := ((measure_mono hB₀prod).trans_lt
            ((hΩ.isCompact_closure.prod hΩ.isCompact_closure).measure_lt_top.trans_le'
              (measure_mono (prod_mono subset_closure subset_closure)))).ne))
          (hJint.mono_set hB₀prod)
          (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet) fun p hp ↦ ?_
        have hdist : dist (p.1 - p.2) 0 < δ₀ := by
          rw [dist_zero_right, ← dist_eq_norm]; have h1 := Metric.mem_ball.mp hp.1
          have h2 := Metric.mem_ball.mp hp.2; have hr₀le : r₀ ≤ δ₀ / 3 := min_le_right _ _
          linarith [dist_triangle p.1 p₀ p.2, dist_comm p.2 p₀]
        linarith [(abs_lt.mp (hδ₀ball hdist)).1]
      have hmono := setIntegral_mono_set hJint (ae_of_all _ fun _ ↦ hJ.nonneg _)
        (ae_subset.mpr (by rw [sdiff_eq_empty.mpr hB₀prod, measure_empty]))
      rw [integral_const, smul_eq_mul] at hsub_int
      have hB₀prod_pos : 0 < (volume.restrict (B₀ ×ˢ B₀)).real univ := by
        simp only [Measure.real, Measure.restrict_apply_univ, Measure.volume_eq_prod,
          Measure.prod_prod, ENNReal.toReal_mul]; dsimp [Measure.real] at hB₀pos; positivity
      have hJ0pos : 0 < J 0 / 2 := by linarith [hJ.pos_zero]
      linarith [mul_pos hB₀prod_pos hJ0pos]
    have hle_sup := le_csSup hS_bdd ⟨trivialEigenfunction Ω, norm_trivialEigenfunction hΩ, rfl⟩
    dsimp only at hle_sup; rw [htriv_inner] at hle_sup
    nlinarith only [hle_sup, hJ_int_pos, sq_pos_of_pos hc₀pos]
  have hquad_bound : ∀ z : Lp ℝ 2 (volume.restrict Ω), |⟪K z, z⟫_ℝ| ≤ μ₁ * ‖z‖ ^ 2 := fun z ↦ by
    by_cases hz : z = 0
    · simp [hz]
    · have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz; let w := ‖z‖⁻¹ • z
      have hwnorm : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hznorm.le), inv_mul_cancel₀ hznorm.ne']
      have hw_le : |⟪K w, w⟫_ℝ| ≤ μ₁ := (habsLp_inner w).trans (le_csSup hS_bdd ⟨absLp w, by
          change ‖absLp w‖ = 1; rw [habsLp_norm, hwnorm], rfl⟩)
      have hscale : ⟪K z, z⟫_ℝ = ‖z‖ ^ 2 * ⟪K w, w⟫_ℝ := by
        simp only [w, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
        have : ‖z‖ ≠ 0 := hznorm.ne'; field_simp
      rw [hscale, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right hw_le (sq_nonneg _)
  have hop_bound : ∀ x : Lp ℝ 2 (volume.restrict Ω), ‖x‖ = 1 → ‖K x‖ ≤ μ₁ := fun x hx ↦ by
    by_cases hKx : K x = 0
    · simp [hKx, hμ₁_pos.le]
    · have hKxpos : 0 < ‖K x‖ := norm_pos_iff.mpr hKx; let y := ‖K x‖⁻¹ • K x
      have hynorm : ‖y‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hKxpos.le), inv_mul_cancel₀ hKxpos.ne']
      have hpol : 4 * ⟪K x, y⟫_ℝ = ⟪K (x + y), x + y⟫_ℝ - ⟪K (x - y), x - y⟫_ℝ := by
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right]
        have hxy : ⟪K x, y⟫_ℝ = ⟪K y, x⟫_ℝ := (hKsymm x y).trans (real_inner_comm (K y) x)
        linarith
      have hinner_xy : ⟪K x, y⟫_ℝ = ‖K x‖ := by
        simp only [y, inner_smul_right, real_inner_self_eq_norm_sq]
        have : ‖K x‖ ≠ 0 := hKxpos.ne'; field_simp
      have h1 := (le_abs_self _).trans (hquad_bound (x + y))
      have h2 := (neg_le_abs _).trans (hquad_bound (x - y))
      have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
        linarith [norm_add_sq_real x y, norm_sub_sq_real x y]
      rw [hx, hynorm] at hpar
      nlinarith only [hpol, hinner_xy, h1, h2, hpar, hx, hynorm, hμ₁_pos.le]
  obtain ⟨seq, _, hseq_lim, hseq_mem⟩ := exists_seq_tendsto_sSup hS_ne hS_bdd
  choose u hu_norm hu_eq using hseq_mem
  have hu_lim : Tendsto (fun k ↦ ⟪K (u k), u k⟫_ℝ) atTop (𝓝 μ₁) := by simpa [hu_eq] using hseq_lim
  obtain ⟨w, φ, hφ_mono, hφ_lim⟩ := (K.isCompactOperator_iff_exists_subseq_tendsto.mp hKc) u
    (isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨k, rfl⟩; exact (hu_norm k).le⟩)
  have hsub_inner_lim := hu_lim.comp hφ_mono.tendsto_atTop
  have hresid_lim : Tendsto (fun k ↦ K (u (φ k)) - μ₁ • u (φ k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun k ↦ Real.sqrt (2 * μ₁ * (μ₁ - ⟪K (u (φ k)), u (φ k)⟫_ℝ)))
      (fun _ ↦ norm_nonneg _) (fun k ↦ Real.le_sqrt_of_sq_le ?_)
      (by simpa using ((tendsto_const_nhds (x := μ₁)).sub hsub_inner_lim).const_mul (2 * μ₁)
        |>.sqrt)
    simp only [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ₁_pos.le, inner_smul_right]
    rw [show ‖u (φ k)‖ = 1 from hu_norm (φ k)]
    have hk_le : ‖K (u (φ k))‖ ≤ μ₁ := hop_bound _ (hu_norm (φ k))
    nlinarith only [hk_le, hμ₁_pos.le, norm_nonneg (K (u (φ k)))]
  let v₁ := μ₁⁻¹ • w
  have huφ_lim : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 v₁) := by
    simpa [v₁, smul_smul, inv_mul_cancel₀ hμ₁_pos.ne'] using
      (by simpa using hφ_lim.sub hresid_lim : Tendsto (fun k ↦ μ₁ • u (φ k)) atTop (𝓝 w)).const_smul
        μ₁⁻¹
  have hv₁_norm : ‖v₁‖ = 1 :=
    tendsto_nhds_unique (huφ_lim.norm) (tendsto_const_nhds.congr fun k ↦ (hu_norm (φ k)).symm)
  have hv₁_inner : ⟪K v₁, v₁⟫_ℝ = μ₁ :=
    tendsto_nhds_unique ((K.continuous.tendsto v₁ |>.comp huφ_lim).inner huφ_lim) hsub_inner_lim
  let v₀ := absLp v₁; have hv₀_norm : ‖v₀‖ = 1 := (habsLp_norm v₁).trans hv₁_norm
  have hv₀_nonneg : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ v₀ x :=
    (habsLp_coe v₁).mono fun _ hx ↦ by rw [hx]; exact abs_nonneg _
  have hv₀_inner : ⟪K v₀, v₀⟫_ℝ = μ₁ :=
    le_antisymm (le_csSup hS_bdd ⟨v₀, hv₀_norm, rfl⟩)
      ((by rw [hv₁_inner, abs_of_pos hμ₁_pos] : μ₁ = |⟪K v₁, v₁⟫_ℝ|).trans_le (habsLp_inner v₁))
  have hKv₀ : K v₀ = μ₁ • v₀ := by
    have hsq : ‖K v₀ - μ₁ • v₀‖ ^ 2 ≤ 0 := by
      simp only [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ₁_pos.le, hv₀_norm,
        inner_smul_right, hv₀_inner]
      have hk_le : ‖K v₀‖ ≤ μ₁ := hop_bound v₀ hv₀_norm
      nlinarith only [hk_le, hμ₁_pos.le, norm_nonneg (K v₀)]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [hsq, norm_nonneg (K v₀ - μ₁ • v₀)]))
  exact ⟨μ₁, v₀, hμ₁_pos, hKv₀, hv₀_norm, hv₀_nonneg⟩

/-- **Theorem 1.2 (`\label{thm:dirichlet_principal_eigenvalue}`)**: On any bounded connected open
domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), the non-local Dirichlet dispersal operator `nonlocalDirichletOp J Ω`
admits a principal eigenvalue `β₁` with an $L^2(\Omega)$-normalized non-negative eigenfunction
`v₀` that agrees almost everywhere on `Ω` with a continuous function `v₀_cont : ℝⁿ → ℝ`
strictly positive on `closure Ω`. -/
theorem exists_dirichlet_principal_eigenpair {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hconn : IsConnected Ω)
    (hn : 1 ≤ n) (hJ : KernelProperties J) :
    ∃ (β₁ : ℝ) (v₀ : Lp ℝ 2 (volume.restrict Ω))
      (v₀_cont : EuclideanSpace ℝ (Fin n) → ℝ), nonlocalDirichletOp J Ω v₀ = β₁ • v₀ ∧ ‖v₀‖ = 1 ∧
      (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ v₀ x) ∧ Continuous v₀_cont ∧
      (∀ x ∈ closure Ω, 0 < v₀_cont x) ∧ ∀ᵐ x ∂(volume.restrict Ω), v₀ x = v₀_cont x := by
  have _ := hn; have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  obtain ⟨μ₁, v₀, hμ₁_pos, hKv₀, hv₀_norm, hv₀_nonneg⟩ := exists_kernelOp_principal_eigenpair hΩ hJ
  have hDir : nonlocalDirichletOp J Ω v₀ = (μ₁ - 1) • v₀ := by
    rw [nonlocalDirichletOp_apply, hKv₀, sub_smul, one_smul]
  let v₀_cont : ESpace n → ℝ := fun x ↦ μ₁⁻¹ * ∫ y in Ω, J (x - y) * v₀ y
  have hv₀_cont_cont : Continuous v₀_cont := by
    refine continuous_const.mul (continuous_iff_continuousAt.2 fun x₀ ↦ ?_)
    obtain ⟨M, hM⟩ :=
      ((isCompact_closedBall x₀ 1).prod hΩ.isCompact_closure).exists_bound_of_continuousOn
        (hJ.continuous.comp (continuous_fst.sub continuous_snd)).continuousOn
    refine continuousAt_of_dominated (bound := fun y ↦ max M 0 * |v₀ y|)
      (Filter.Eventually.of_forall fun _ ↦ (hJ.continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable v₀)) ?_
      (((Lp.memLp v₀).integrable one_le_two).abs.const_mul _)
      (Filter.Eventually.of_forall fun _ ↦
        ((hJ.continuous.comp (continuous_id.sub continuous_const)).mul
          continuous_const).continuousAt)
    filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right
      ((hM (x, y) ⟨hx, subset_closure hy⟩).trans (le_max_left M 0)) (abs_nonneg _)
  have hv₀_ae_eq : ∀ᵐ x ∂(volume.restrict Ω), v₀ x = v₀_cont x := by
    have hv₀_eq : v₀ = μ₁⁻¹ • nonlocalKernelOp J Ω v₀ := by
      rw [hKv₀, smul_smul, inv_mul_cancel₀ hμ₁_pos.ne', one_smul]
    have hcoe := Lp.coeFn_smul μ₁⁻¹ (nonlocalKernelOp J Ω v₀); rw [← hv₀_eq] at hcoe
    filter_upwards [hcoe, coeFn_nonlocalKernelOp hΩ hJ.continuous v₀] with x hsm hK
    rw [hsm, Pi.smul_apply, smul_eq_mul, hK]
  have hv₀_cont_nonneg : ∀ x, 0 ≤ v₀_cont x := fun x ↦ mul_nonneg (inv_nonneg.mpr hμ₁_pos.le)
    (integral_nonneg_of_ae (hv₀_nonneg.mono fun _ hy ↦ mul_nonneg (hJ.nonneg _) hy))
  obtain ⟨δ, hδpos, hδball⟩ := Metric.continuousAt_iff.mp
    (hJ.continuous.continuousAt (x := (0 : ESpace n))) (J 0 / 2) (by linarith [hJ.pos_zero])
  have hzero_ball : ∀ x₀ ∈ closure Ω, v₀_cont x₀ = 0 →
      ∀ y ∈ Metric.ball x₀ δ ∩ Ω, v₀_cont y = 0 := fun x₀ hx₀ h0 ↦ by
    obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
      (hJ.continuous.comp (continuous_const.sub continuous_id)).continuousOn
    have hint_y : Integrable (fun y ↦ J (x₀ - y) * v₀ y) (volume.restrict Ω) :=
      ((Lp.memLp v₀).integrable one_le_two).bdd_mul (c := M)
        ((hJ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        ((ae_restrict_mem hΩ.measurableSet).mono fun y hy ↦ hM y (subset_closure hy))
    have hae0 : ∀ᵐ y ∂(volume.restrict Ω), J (x₀ - y) * v₀ y = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (hv₀_nonneg.mono fun _ hy ↦ mul_nonneg (hJ.nonneg _) hy) hint_y).mp
        ((mul_eq_zero.mp h0).resolve_left (inv_ne_zero hμ₁_pos.ne'))
    have hae_ball : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ δ ∩ Ω)), v₀_cont y = 0 := by
      filter_upwards [ae_mono (Measure.restrict_mono (s := Metric.ball x₀ δ ∩ Ω) (s' := Ω)
          inter_subset_right le_rfl) hae0,
        ae_mono (Measure.restrict_mono (s := Metric.ball x₀ δ ∩ Ω) (s' := Ω)
          inter_subset_right le_rfl) hv₀_ae_eq,
        ae_restrict_mem (Metric.isOpen_ball.inter hΩ.isOpen).measurableSet] with y hy0 hyEq hyMem
      have hJpos : 0 < J (x₀ - y) := by
        have hdist : dist (x₀ - y) 0 < δ := by
          rw [dist_zero_right, ← dist_eq_norm, dist_comm]; exact Metric.mem_ball.mp hyMem.1
        linarith [(abs_lt.mp (hδball hdist)).1, hJ.pos_zero]
      have hv0y : v₀ y = 0 := (mul_eq_zero.mp hy0).resolve_left hJpos.ne'; linarith
    intro y hy; by_contra hy_ne
    have hWopen : IsOpen ({z | v₀_cont z ≠ 0} ∩ (Metric.ball x₀ δ ∩ Ω)) :=
      (isOpen_ne_fun hv₀_cont_cont continuous_const).inter (Metric.isOpen_ball.inter hΩ.isOpen)
    have hWpos : 0 < volume.restrict (Metric.ball x₀ δ ∩ Ω)
        ({z | v₀_cont z ≠ 0} ∩ (Metric.ball x₀ δ ∩ Ω)) := by
      rw [Measure.restrict_apply hWopen.measurableSet, inter_eq_left.mpr inter_subset_right]
      exact hWopen.measure_pos volume ⟨y, hy_ne, hy⟩
    exact hWpos.ne' (measure_mono_null (fun _ hz ↦ hz.1) (ae_iff.mp hae_ball))
  have hv₀_cont_pos : ∀ x ∈ closure Ω, 0 < v₀_cont x := fun x₀ hx₀ ↦ by
    refine lt_of_le_of_ne (hv₀_cont_nonneg x₀) (Ne.symm fun h0 ↦ ?_)
    obtain ⟨z₀, hz₀⟩ :=
      mem_closure_iff_nhds.mp hx₀ (Metric.ball x₀ δ) (Metric.ball_mem_nhds x₀ hδpos)
    let O₁ := ⋃ x ∈ {x ∈ Ω | v₀_cont x = 0}, Metric.ball x δ; let O₂ := {x | v₀_cont x ≠ 0}
    have hO₁_ne : (Ω ∩ O₁).Nonempty := ⟨z₀, hz₀.2, mem_iUnion₂.mpr
      ⟨z₀, ⟨hz₀.2, hzero_ball x₀ hx₀ h0 z₀ hz₀⟩, Metric.mem_ball_self hδpos⟩⟩
    have hcovO : Ω ⊆ O₁ ∪ O₂ := fun x hxΩ ↦ if hx0 : v₀_cont x = 0 then
      Or.inl (mem_iUnion₂.mpr ⟨x, ⟨hxΩ, hx0⟩, Metric.mem_ball_self hδpos⟩) else Or.inr hx0
    have hdisjO : Disjoint (Ω ∩ O₁) (Ω ∩ O₂) := by
      rw [Set.disjoint_left]; intro y hy₁ hy₂; obtain ⟨x, hxZ, hyB⟩ := mem_iUnion₂.mp hy₁.2
      exact hy₂.2 (hzero_ball x (subset_closure hxZ.1) hxZ.2 y ⟨hyB, hy₁.1⟩)
    have hO₂_empty : ¬ (Ω ∩ O₂).Nonempty := fun hO₂_ne ↦ by
      obtain ⟨y, hyΩ, hy₁, hy₂⟩ := hconn.isPreconnected O₁ O₂
        (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
        (isOpen_ne_fun hv₀_cont_cont continuous_const) hcovO hO₁_ne hO₂_ne
      exact Set.disjoint_left.mp hdisjO ⟨hyΩ, hy₁⟩ ⟨hyΩ, hy₂⟩
    have hv₀_zero : v₀ = 0 := by
      ext; filter_upwards [hv₀_ae_eq, Lp.coeFn_zero ℝ 2 (volume.restrict Ω),
        ae_restrict_mem hΩ.measurableSet] with x hx1 hx0 hxΩ
      rw [hx1, hx0, Pi.zero_apply]; by_contra hxne; exact hO₂_empty ⟨x, hxΩ, hxne⟩
    have h1 := hv₀_norm; rw [hv₀_zero, norm_zero] at h1; norm_num at h1
  exact ⟨μ₁ - 1, v₀, v₀_cont, hDir, hv₀_norm, hv₀_nonneg, hv₀_cont_cont, hv₀_cont_pos, hv₀_ae_eq⟩

end DirichletPrincipalEigenpair

/-! ### Strict spectral gap under disjoint cross-dispersal partition (Proposition 2.1) -/

section SpectralGap

/-- **Proposition 2.1 (`\label{prop:spectral_gap}`)**: If `Ω` admits a measurable partition
`Ω = Ω₁ ∪ Ω₂` into disjoint equal-volume subsets satisfying `DomainProperties1 J Ω`, then
there is a strict spectral gap `supContinuousSpectrum J Ω < principalRayleighSup J Ω`. -/
theorem spectral_gap_of_domainProperties1 {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hJ : KernelProperties J)
    (hdom : DomainProperties1 J Ω) :
    supContinuousSpectrum J Ω < principalRayleighSup J Ω := by
  obtain ⟨hΩ, Ω₁, Ω₂, hΩ₁, hΩ₂, hdisj, hunion, hvol_eq, hgap⟩ := hdom
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  have hΩ₁sub : Ω₁ ⊆ Ω := hunion ▸ subset_union_left
  have hΩ₂sub : Ω₂ ⊆ Ω := hunion ▸ subset_union_right
  have hvol_real_sum : volume.real Ω = 2 * volume.real Ω₁ := by
    simp only [Measure.real, show volume Ω = volume Ω₁ + volume Ω₂ by
      rw [← hunion, measure_union hdisj hΩ₂], hvol_eq, ← two_mul, ENNReal.toReal_mul]; norm_num
  have hΩ₁pos : 0 < volume.real Ω₁ := by linarith [hΩ.volume_real_pos]
  have hvol_real_eq : volume.real Ω₁ = volume.real Ω₂ := by simp [Measure.real, hvol_eq]
  let v := twoStepLp hΩ₁ hΩ₂ (restrict_measure_ne_top_of_subset hΩ hΩ₁ hΩ₁sub)
    (restrict_measure_ne_top_of_subset hΩ hΩ₂ hΩ₂sub)
  have hv_mem := twoStepLp_mem_admissibleFirstSet hΩ hΩ₁ hΩ₂ hdisj hΩ₁sub hΩ₂sub hΩ₁pos hvol_real_eq
  have hv_coe := coeFn_twoStepLp hΩ₁ hΩ₂ (restrict_measure_ne_top_of_subset hΩ hΩ₁ hΩ₁sub)
    (restrict_measure_ne_top_of_subset hΩ hΩ₂ hΩ₂sub)
  let c := (volume.real Ω) ^ (-(1 : ℝ) / 2)
  have hc_eq : (2 * volume.real Ω₁) ^ (-(1 : ℝ) / 2) = c := by dsimp [c]; rw [hvol_real_sum]
  have hsq_ae : ∀ᵐ p ∂(volume.restrict (Ω ×ˢ Ω)), J (p.1 - p.2) * (v p.1 - v p.2) ^ 2 =
        (4 / volume.real Ω) * ((Ω₁ ×ˢ Ω₂).indicator (fun q ↦ J (q.1 - q.2)) p +
          (Ω₂ ×ˢ Ω₁).indicator (fun q ↦ J (q.1 - q.2)) p) := by
    filter_upwards [ae_prod_fst_of_ae hv_coe, ae_prod_snd_of_ae hv_coe,
      ae_restrict_mem (hΩ.measurableSet.prod hΩ.measurableSet)] with p hp1 hp2 hpΩ
    dsimp only [v]; rw [hc_eq] at hp1 hp2
    rcases (hunion ▸ hpΩ.1 : p.1 ∈ Ω₁ ∪ Ω₂) with h1 | h1 <;>
      rcases (hunion ▸ hpΩ.2 : p.2 ∈ Ω₁ ∪ Ω₂) with h2 | h2
    · simp [hp1, hp2, h1, h2, Set.disjoint_left.mp hdisj h1, Set.disjoint_left.mp hdisj h2]
    · have h1n := Set.disjoint_left.mp hdisj h1; have h2n := Set.disjoint_right.mp hdisj h2
      simp [hp1, hp2, h1, h2, h1n, h2n]; ring_nf; rw [rpow_neg_half_sq hΩ.volume_real_pos]
    · have h1n := Set.disjoint_right.mp hdisj h1; have h2n := Set.disjoint_left.mp hdisj h2
      simp [hp1, hp2, h1, h2, h1n, h2n]; ring_nf; rw [rpow_neg_half_sq hΩ.volume_real_pos]
    · simp [hp1, hp2, h1, h2, Set.disjoint_right.mp hdisj h1, Set.disjoint_right.mp hdisj h2]
  have hJ_int : IntegrableOn (fun p : ESpace n × ESpace n ↦ J (p.1 - p.2)) (Ω ×ˢ Ω) volume :=
    ((hJ.continuous.comp (continuous_fst.sub continuous_snd)).continuousOn.integrableOn_compact
      (hΩ.isCompact_closure.prod hΩ.isCompact_closure)).mono_set
      (prod_mono subset_closure subset_closure)
  have hcross_symm : ∫ p in Ω₂ ×ˢ Ω₁, J (p.1 - p.2) = ∫ p in Ω₁ ×ˢ Ω₂, J (p.1 - p.2) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict Ω₂ Ω₁, ← Measure.prod_restrict Ω₁ Ω₂,
      ← integral_prod_swap]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by simpa [neg_sub] using hJ.symm (p.1 - p.2))
  have henergy : ⟪nonlocalNeumannOp J Ω v, v⟫_ℝ =
      -(4 / volume.real Ω) * ∫ p in Ω₁ ×ˢ Ω₂, J (p.1 - p.2) := by
    rw [inner_nonlocalNeumannOp_self hΩ hJ.continuous hJ.symm v,
      show ∫ p in Ω ×ˢ Ω, J (p.1 - p.2) * (v p.1 - v p.2) ^ 2 =
          (4 / volume.real Ω) * ∫ p in Ω ×ˢ Ω, ((Ω₁ ×ˢ Ω₂).indicator (fun q ↦ J (q.1 - q.2)) p +
              (Ω₂ ×ˢ Ω₁).indicator (fun q ↦ J (q.1 - q.2)) p) by
        rw [← integral_const_mul]; exact integral_congr_ae hsq_ae,
      integral_add ((hJ_int.mono_set (prod_mono hΩ₁sub hΩ₂sub)).integrable_indicator
          (hΩ₁.prod hΩ₂)).integrableOn
        ((hJ_int.mono_set (prod_mono hΩ₂sub hΩ₁sub)).integrable_indicator
          (hΩ₂.prod hΩ₁)).integrableOn,
      integral_indicator (hΩ₁.prod hΩ₂), integral_indicator (hΩ₂.prod hΩ₁),
      Measure.restrict_restrict (hΩ₁.prod hΩ₂), Measure.restrict_restrict (hΩ₂.prod hΩ₁),
      inter_eq_left.mpr (prod_mono hΩ₁sub hΩ₂sub), inter_eq_left.mpr (prod_mono hΩ₂sub hΩ₁sub),
      hcross_symm]; ring
  rw [supContinuousSpectrum_eq_neg_minLocalPotential hΩ hJ.continuous]
  linarith [inner_le_principalRayleighSup hΩ hJ hv_mem]
end SpectralGap
end Papers.arxiv_2605_25154
