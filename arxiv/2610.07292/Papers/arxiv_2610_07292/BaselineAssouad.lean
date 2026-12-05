module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyotishka Ray Choudhury, Kabir Aladin
   Verchand, Richard J. Samworth, Ashwin Pananjady, "Assumption-lean logistic regression with
   missing covariates", arXiv:2610.07292 (v1), https://arxiv.org/abs/2610.07292. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChiSquareTensorization
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Papers.arxiv_2610_07292.Defs

import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Baseline Assouad Hypercube Construction and Large-Radius Minimax Lower Bound

Euclidean hypercube Assouad reduction and the baseline hypercube lower-bound construction for
assumption-lean logistic regression with MCAR covariates (`arXiv:2610.07292v1`, Section 4.1 and
Appendix B.1), consuming Pearson $\chi^2$-divergence data-processing, product tensorization, and
total-variation bounds from
`PaperLib.InformationTheory.KullbackLeibler.ChiSquareTensorization`.

## Main declarations

- `Papers.arxiv_2610_07292.dimMinimaxRisk_ge_of_hypercube_chiSqDiv`
- `Papers.arxiv_2610_07292.baselineDim`, `Papers.arxiv_2610_07292.baselineVec`,
  `Papers.arxiv_2610_07292.baselineCovariateLaw`, `Papers.arxiv_2610_07292.baselineTheta`
- `Papers.arxiv_2610_07292.chiSqDiv_observedLaw_baseline_flip_le`,
  `Papers.arxiv_2610_07292.chiSqDiv_iidObservedLaw_baseline_flip_le`
- `Papers.arxiv_2610_07292.baselineAssouadConst`,
  `Papers.arxiv_2610_07292.baselineAssouad_minimaxRiskHomog_ge`,
  `Papers.arxiv_2610_07292.exists_baselineAssouad_lower_bound`

## Source correspondence

- `main.tex` (`arXiv:2610.07292v1`), Section 4.1 and Appendix B.1:
  - , : `baselineDim`, `one_le_baselineDim`,
    `baselineDim_bounds`.
  - , : `baselineVec`,
    `baselineCovariateLaw`, `secondMomentMatrix_baselineCovariateLaw`,
    `isCovariateLaw_baselineCovariateLaw`, `baselineTheta`, `norm_baselineTheta_sq`,
    `baselineTheta_mem_closedBall`, `norm_baselineTheta_sub_sq`, `norm_baselineTheta_flip_sub_sq`.
  - , ,
    , ,
    , ,
    , :
    `chiSqDiv_observedLaw_baseline_flip_le`, `chiSqDiv_iidObservedLaw_baseline_flip_le`.
  - , ,
    : `baselineAssouadConst`,
    `baselineAssouad_minimaxRiskHomog_ge`, `exists_baselineAssouad_lower_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07292

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix

/-! ### Euclidean hypercube Assouad reduction -/

section ChiSqAndAssouadBridges

private lemma iidModelKernel_apply_eq (n d : ℕ) (R μ q : ℝ) (m : ModelIndex d R μ) :
    iidModelKernel n d R μ q m = iidObservedLaw n m.1.1 m.1.2 (fun _ ↦ q) := rfl

private lemma sqEuclidLoss_apply_eq (d : ℕ) (R μ : ℝ) (m : ModelIndex d R μ)
    (y : EuclideanSpace ℝ (Fin d)) :
    sqEuclidLoss d R μ m y = ENNReal.ofReal (‖y - m.1.2‖ ^ 2) := rfl

private lemma dimMinimaxRisk_def (n d : ℕ) (R μ q : ℝ) :
    dimMinimaxRisk n d R μ q = (dimMinimaxERisk n d R μ q).toReal := rfl

private lemma dimMinimaxERisk_def (n d : ℕ) (R μ q : ℝ) :
    dimMinimaxERisk n d R μ q =
      ProbabilityTheory.minimaxRisk (sqEuclidLoss d R μ) (iidModelKernel n d R μ q) := rfl

/-- Coordinate hypercube Assouad reduction for `dimMinimaxRisk`: if a hypercube family
`inst : (Fin p → Bool) → ModelIndex d R μ` embeds `p` coordinates via an injection
`emb : Fin p → Fin d` with `(inst u).1.2 (emb k) = if u k then a₁ else a₀`, and every
coordinate-flip pair (`u k = false`) has $n$-sample observed-data $\chi^2$-divergence at most
`ENNReal.ofReal b` (`0 ≤ b`), then
`((p : ℝ) * (a₁ - a₀) ^ 2 / 8) * max (1 - √(b / 2)) 0 ≤ dimMinimaxRisk n d R μ q`. -/
theorem dimMinimaxRisk_ge_of_hypercube_chiSqDiv {n p d : ℕ} {R μ q a₀ a₁ b : ℝ}
    (hR : 0 ≤ R) (hb : 0 ≤ b) {emb : Fin p → Fin d} (hemb : Function.Injective emb)
    (inst : (Fin p → Bool) → ModelIndex d R μ)
    (hcoord : ∀ (u : Fin p → Bool) (k : Fin p), (inst u).1.2 (emb k) = if u k then a₁ else a₀)
    (hchi : ∀ (k : Fin p) (u : Fin p → Bool), u k = false →
      chiSqDiv (iidObservedLaw n (inst (hypercubeFlip u k)).1.1
          (inst (hypercubeFlip u k)).1.2 (fun _ ↦ q))
        (iidObservedLaw n (inst u).1.1 (inst u).1.2 (fun _ ↦ q)) ≤ ENNReal.ofReal b) :
    ((p : ℝ) * (a₁ - a₀) ^ 2 / 8) * max (1 - Real.sqrt (b / 2)) 0 ≤
      dimMinimaxRisk n d R μ q := by
  let negCube : (Fin p → Bool) → (Fin p → Bool) := fun v k ↦ !v k
  let θ' : (Fin p → Bool) → ModelIndex d R μ := fun v ↦ inst (negCube v)
  let ℓCoord : Fin p → Bool → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun k bit y ↦ ENNReal.ofReal ((y (emb k) - if bit then a₀ else a₁) ^ 2)
  let L : ℝ := (a₁ - a₀) ^ 2 / 4
  have hL : 0 ≤ L := by positivity
  have hdecomp : ∀ (v : Fin p → Bool) (y : EuclideanSpace ℝ (Fin d)),
      ∑ k : Fin p, ℓCoord k (v k) y ≤ sqEuclidLoss d R μ (θ' v) y := fun v y ↦ by
    let w : EuclideanSpace ℝ (Fin d) := (θ' v).1.2
    have hterm : ∀ k : Fin p,
        ℓCoord k (v k) y = ENNReal.ofReal ((y (emb k) - w (emb k)) ^ 2) := fun k ↦ by
      dsimp only [ℓCoord, w, θ', negCube]; rw [hcoord]; cases v k <;> rfl
    rw [sqEuclidLoss_apply_eq]
    change ∑ k : Fin p, ℓCoord k (v k) y ≤ ENNReal.ofReal (‖y - w‖ ^ 2)
    simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [EuclideanSpace.real_norm_sq_eq]; simp_rw [PiLp.sub_apply]
    rw [← Finset.sum_image (f := fun j : Fin d ↦ (y j - w j) ^ 2) (fun _ _ _ _ h ↦ hemb h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (y j - w j)
  have hmeas : ∀ k : Fin p, Measurable (ℓCoord k false) := fun k ↦ by
    dsimp only [ℓCoord]
    have hev : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ y (emb k) :=
      (measurable_pi_apply (emb k)).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable
    fun_prop
  have hsep : ∀ (k : Fin p) (y : EuclideanSpace ℝ (Fin d)),
      ENNReal.ofReal L ≤ max (ℓCoord k false y) (ℓCoord k true y) := fun k y ↦ by
    dsimp only [ℓCoord, L]; rw [← ENNReal.ofReal_max]; refine ENNReal.ofReal_le_ofReal ?_
    have htri : |a₁ - a₀| ≤ |y (emb k) - a₁| + |y (emb k) - a₀| := by
      calc |a₁ - a₀| = |(a₁ - y (emb k)) + (y (emb k) - a₀)| := by ring_nf
        _ ≤ |a₁ - y (emb k)| + |y (emb k) - a₀| := abs_add_le _ _
        _ = |y (emb k) - a₁| + |y (emb k) - a₀| := by rw [abs_sub_comm a₁]
    rcases le_total |y (emb k) - a₁| |y (emb k) - a₀| with hle | hle
    · have hsq := pow_le_pow_left₀ (by positivity)
        (show |a₁ - a₀| / 2 ≤ |y (emb k) - a₀| by linarith) 2
      rw [div_pow, sq_abs, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
      exact hsq.trans (le_max_right _ _)
    · have hsq := pow_le_pow_left₀ (by positivity)
        (show |a₁ - a₀| / 2 ≤ |y (emb k) - a₁| by linarith) 2
      rw [div_pow, sq_abs, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
      exact hsq.trans (le_max_left _ _)
  have hkl : ∀ (k : Fin p) (v : Fin p → Bool), v k = false →
      klDiv (iidModelKernel n d R μ q (θ' v))
        (iidModelKernel n d R μ q (θ' (hypercubeFlip v k))) ≤ ENNReal.ofReal b := fun k v hvk ↦ by
    let u : Fin p → Bool := negCube (hypercubeFlip v k)
    have huk : u k = false := by dsimp only [u, negCube]; rw [hypercubeFlip_self, hvk]; rfl
    have hflip : hypercubeFlip u k = negCube v := by
      ext j
      by_cases hjk : j = k <;> [subst hjk; skip] <;> simp [u, negCube, hypercubeFlip_of_ne, *]
    have hθv : θ' v = inst (hypercubeFlip u k) := congrArg inst hflip.symm
    refine (klDiv_le_chiSqDiv _ _).trans ?_
    rw [hθv, show θ' (hypercubeFlip v k) = inst u from rfl,
      iidModelKernel_apply_eq, iidModelKernel_apply_eq]
    exact hchi k u huk
  have hassouad := assouad_minimaxRisk_lower_bound_of_klDiv_le
    (P := iidModelKernel n d R μ q) (θ := θ') (ℓ := sqEuclidLoss d R μ) (ℓCoord := ℓCoord)
    hL hb hdecomp hmeas hsep hkl
  have htop : dimMinimaxERisk n d R μ q ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (dimMinimaxERisk_le_R_sq n d hR μ q)
  have hreal := ENNReal.toReal_mono htop (dimMinimaxERisk_def n d R μ q ▸ hassouad)
  rw [ENNReal.toReal_ofReal (by positivity), ← dimMinimaxRisk_def] at hreal
  exact (show ((p : ℝ) * (a₁ - a₀) ^ 2 / 8) * max (1 - Real.sqrt (b / 2)) 0 =
    (p : ℝ) * L / 2 * max (1 - Real.sqrt (b / 2)) 0 by dsimp [L]; ring).trans_le hreal

end ChiSqAndAssouadBridges

/-! ### Baseline covariate distribution and hypercube parameter family -/

section BaselineConstruction

/-- Baseline hypercube dimension $p := \max\{1, \lfloor 1 / (4 \mu) \rfloor\}$. -/
noncomputable def baselineDim (μ : ℝ) : ℕ := max 1 ⌊1 / (4 * μ)⌋₊

/-- Definitional unfolding of `baselineDim`. -/
lemma baselineDim_def (μ : ℝ) : baselineDim μ = max 1 ⌊1 / (4 * μ)⌋₊ := rfl

/-- The baseline hypercube dimension satisfies $1 \le p$. -/
lemma one_le_baselineDim (μ : ℝ) : 1 ≤ baselineDim μ := le_max_left 1 _

/-- Dimension-curvature sandwich $\frac{1}{8\mu} \le p \le \frac{1}{2\mu} \le \frac{1}{\mu}$ for
$\mu \in (0, 1/3]$. -/
theorem baselineDim_bounds {μ : ℝ} (hμ : μ ∈ Set.Ioc (0 : ℝ) (1 / 3)) :
    1 / (8 * μ) ≤ (baselineDim μ : ℝ) ∧
      (baselineDim μ : ℝ) ≤ 1 / (2 * μ) ∧ (baselineDim μ : ℝ) ≤ 1 / μ := by
  have hμ0 := hμ.1; have hμ3 := hμ.2
  have hcast : (baselineDim μ : ℝ) = max (1 : ℝ) (⌊1 / (4 * μ)⌋₊ : ℝ) := by
    rw [baselineDim_def, Nat.cast_max, Nat.cast_one]
  refine ⟨?_, ?_, ?_⟩ <;> rw [hcast]
  · rcases lt_or_ge (1 / (4 * μ)) 2 with hlt | hge
    · exact (show 1 / (8 * μ) ≤ 1 by
        have : 1 / (8 * μ) = (1 / (4 * μ)) / 2 := by ring
        linarith).trans (le_max_left _ _)
    · exact (show 1 / (8 * μ) ≤ 1 / (4 * μ) - 1 by
        have : 1 / (4 * μ) = 2 * (1 / (8 * μ)) := by ring
        linarith).trans ((Nat.sub_one_lt_floor _).le.trans (le_max_right _ _))
  · exact max_le (by rw [le_div_iff₀ (by positivity)]; linarith)
      ((Nat.floor_le (by positivity)).trans
        (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)))
  · exact max_le (by rw [le_div_iff₀ hμ0]; linarith) ((Nat.floor_le (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one hμ0 (by linarith)))

/-- Baseline covariate vector $\frac{1}{\sqrt{2}} e_0 + \frac{B}{\sqrt{2}} e_{k+1} \in
\mathbb{R}^{p+1}$. -/
noncomputable def baselineVec (p : ℕ) (k : Fin p) (b : Bool) :
    EuclideanSpace ℝ (Fin (p + 1)) :=
  (1 / Real.sqrt 2) • EuclideanSpace.single 0 1 +
    (respSign b / Real.sqrt 2) • EuclideanSpace.single k.succ 1

/-- Coordinate `0` of `baselineVec`. -/
@[simp] lemma baselineVec_zero (p : ℕ) (k : Fin p) (b : Bool) :
    baselineVec p k b 0 = 1 / Real.sqrt 2 := by simp [baselineVec]

/-- Coordinate `ℓ.succ` of `baselineVec`. -/
lemma baselineVec_succ (p : ℕ) (k ℓ : Fin p) (b : Bool) :
    baselineVec p k b ℓ.succ = if ℓ = k then respSign b / Real.sqrt 2 else 0 := by
  simp [baselineVec, Fin.succ_inj]

/-- Every realization of `baselineVec` has unit Euclidean norm. -/
theorem norm_baselineVec (p : ℕ) (k : Fin p) (b : Bool) : ‖baselineVec p k b‖ = 1 := by
  have hsq : ‖baselineVec p k b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, baselineVec_zero]
    simp_rw [baselineVec_succ]
    rw [Finset.sum_eq_single k (fun ℓ _ hℓk ↦ by simp [hℓk])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [↓reduceIte, div_pow, Real.sq_sqrt zero_le_two, respSign_sq]; norm_num
  nlinarith [norm_nonneg (baselineVec p k b)]

private noncomputable def unifFin (p : ℕ) : Measure (Fin p) :=
  Measure.sum fun k : Fin p ↦ ((p : ℝ≥0∞)⁻¹) • Measure.dirac k

private noncomputable def unifBool : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def latentCovMeasure (p : ℕ) : Measure (Fin p × Bool) :=
  (unifFin p).prod unifBool

private lemma isProbabilityMeasure_unifFin {p : ℕ} (hp : 1 ≤ p) :
    IsProbabilityMeasure (unifFin p) := by
  have hp_ne : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  refine ⟨?_⟩; rw [unifFin, Measure.sum_apply_of_countable]
  simp only [tsum_fintype, smul_apply, Measure.dirac_apply' _ .univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel hp_ne (ENNReal.natCast_ne_top p)

private lemma isProbabilityMeasure_latentCovMeasure {p : ℕ} (hp : 1 ≤ p) :
    IsProbabilityMeasure (latentCovMeasure p) := by
  let _ := isProbabilityMeasure_unifFin hp
  have _ : IsProbabilityMeasure unifBool := by dsimp [unifBool]; infer_instance
  dsimp [latentCovMeasure]; infer_instance

private lemma unifFin_real_singleton {p : ℕ} (k : Fin p) :
    (unifFin p).real {k} = 1 / (p : ℝ) := by
  rw [measureReal_def, unifFin, Measure.sum_apply_of_countable]
  simp only [tsum_fintype, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k),
    smul_eq_mul]
  rw [Finset.sum_eq_single k
    (fun ℓ _ hℓk ↦ by rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hℓk), mul_zero])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp [ENNReal.toReal_inv, one_div]

private lemma unifBool_real_singleton (b : Bool) : unifBool.real {b} = 1 / 2 := by
  cases b
  · rw [unifBool, bernoulliMeasure_real_apply_of_notMem_of_mem _
      (measurableSet_singleton false) (by simp) rfl]; norm_num
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem _
      (measurableSet_singleton true) rfl (by simp)

private lemma latentCovMeasure_real_singleton {p : ℕ} (kb : Fin p × Bool) :
    (latentCovMeasure p).real {kb} = 1 / (2 * (p : ℝ)) := by
  rcases kb with ⟨k, b⟩
  have hsing : ({(k, b)} : Set (Fin p × Bool)) = {k} ×ˢ {b} := by ext ⟨_, _⟩; simp
  let _ : IsFiniteMeasure (unifFin p) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [show unifFin 0 = 0 by simp [unifFin]]; infer_instance
    · let _ := isProbabilityMeasure_unifFin hp; infer_instance
  rw [latentCovMeasure, measureReal_def, hsing, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, unifFin_real_singleton, unifBool_real_singleton]; ring

/-- Baseline covariate distribution $P_X^{\mathrm{base}}$ on `EuclideanSpace ℝ (Fin (p + 1))`,
defined as the law of $\frac{1}{\sqrt{2}} e_0 + \frac{B}{\sqrt{2}} e_{K+1}$ for independent
$K \sim \mathrm{Unif}(\mathrm{Fin}\,p)$ and $B \sim \mathrm{Unif}(\mathrm{Bool})$. -/
noncomputable def baselineCovariateLaw (p : ℕ) : Measure (EuclideanSpace ℝ (Fin (p + 1))) :=
  ((Measure.sum fun k : Fin p ↦ ((p : ℝ≥0∞)⁻¹) • Measure.dirac k).prod
    (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)).map
    (fun kb ↦ baselineVec p kb.1 kb.2)

private lemma baselineCovariateLaw_eq_map (p : ℕ) :
    baselineCovariateLaw p = (latentCovMeasure p).map (fun kb ↦ baselineVec p kb.1 kb.2) := rfl

/-- When $1 \le p$, `baselineCovariateLaw p` is a probability measure. -/
theorem isProbabilityMeasure_baselineCovariateLaw {p : ℕ} (hp : 1 ≤ p) :
    IsProbabilityMeasure (baselineCovariateLaw p) := by
  let _ := isProbabilityMeasure_latentCovMeasure hp; rw [baselineCovariateLaw_eq_map]
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- Under `baselineCovariateLaw p`, covariates have unit Euclidean norm almost surely. -/
lemma ae_norm_baselineCovariateLaw_eq_one {p : ℕ} (hp : 1 ≤ p) :
    ∀ᵐ x ∂baselineCovariateLaw p, ‖x‖ = 1 := by
  let _ := isProbabilityMeasure_baselineCovariateLaw hp
  rw [baselineCovariateLaw_eq_map, ae_map_iff Measurable.of_discrete.aemeasurable
    (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
  exact Filter.Eventually.of_forall fun kb ↦ norm_baselineVec p kb.1 kb.2

/-- Exact diagonal second-moment matrix of `baselineCovariateLaw p`:
$\mathbb{E}[X X^\top] = \mathrm{diag}(1/2, \frac{1}{2p} I_p)$. -/
theorem secondMomentMatrix_baselineCovariateLaw {p : ℕ} (hp : 1 ≤ p) :
    secondMomentMatrix (baselineCovariateLaw p) id =
      Matrix.diagonal (Fin.cases (1 / 2 : ℝ) (fun _ ↦ 1 / (2 * (p : ℝ)))) := by
  let _ := isProbabilityMeasure_latentCovMeasure hp
  refine Matrix.ext fun i j ↦ ?_
  rw [secondMomentMatrix_apply]
  dsimp only [id_eq]
  rw [baselineCovariateLaw_eq_map,
    integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
    integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  simp_rw [smul_eq_mul, latentCovMeasure_real_singleton, Fintype.sum_bool]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp only [Matrix.diagonal_apply_eq, Fin.cases_zero, baselineVec_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hp_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']; rw [h2]; ring
  · simp only [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j').symm, baselineVec_zero,
      baselineVec_succ]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hjk : j' = k <;> simp only [hjk, ↓reduceIte, respSign_true, respSign_false] <;> ring
  · simp only [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i'), baselineVec_zero, baselineVec_succ]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i' = k <;> simp only [hik, ↓reduceIte, respSign_true, respSign_false] <;> ring
  · simp only [baselineVec_succ]
    by_cases hij : i' = j'
    · subst hij; simp only [Matrix.diagonal_apply_eq, Fin.cases_succ]
      rw [Finset.sum_eq_single i' (fun k _ hki ↦ by simp [Ne.symm hki])
        (fun hi ↦ absurd (Finset.mem_univ i') hi)]
      simp only [↓reduceIte, respSign_true, respSign_false]
      field_simp [hp_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']; rw [h2]; ring
    · rw [Matrix.diagonal_apply_ne _ (fun h ↦ hij (Fin.succ_inj.mp h))]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i' = k <;> [subst hik; skip] <;> simp [Ne.symm hij, *]

/-- Whenever $1 \le p$ and $\mu \le \frac{1}{2p}$, the baseline covariate distribution satisfies
`IsCovariateLaw μ (baselineCovariateLaw p)`. -/
theorem isCovariateLaw_baselineCovariateLaw {p : ℕ} (hp : 1 ≤ p) {μ : ℝ}
    (hμ : μ ≤ 1 / (2 * (p : ℝ))) :
    IsCovariateLaw μ (baselineCovariateLaw p) := by
  let _ := isProbabilityMeasure_baselineCovariateLaw hp
  have hnorm : ∀ᵐ x ∂baselineCovariateLaw p, ‖x‖ ≤ 1 := by
    filter_upwards [ae_norm_baselineCovariateLaw_eq_one hp] with _ hx; exact hx.le
  refine isCovariateLaw_of_forall_dotProduct_secondMomentMatrix hnorm fun v ↦ ?_
  rw [secondMomentMatrix_baselineCovariateLaw hp]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hμ_half : μ ≤ 1 / 2 :=
    hμ.trans (div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith))
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, mul_add, Finset.mul_sum]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ]
  have h0 : μ * v 0 ^ 2 ≤ v 0 * (1 / 2 * v 0) := by nlinarith [sq_nonneg (v 0)]
  have hrest : ∑ k : Fin p, μ * v k.succ ^ 2 ≤
      ∑ k : Fin p, v k.succ * (1 / (2 * (p : ℝ)) * v k.succ) :=
    Finset.sum_le_sum fun k _ ↦ by nlinarith [sq_nonneg (v k.succ)]
  linarith

/-- Baseline hypercube parameter vector
$\theta_\omega := \frac{R}{\sqrt{2}} e_0 + 2\sqrt{2}\,\alpha \sum_{k=1}^p \omega_k e_{k+1}
\in \mathbb{R}^{p+1}$. -/
noncomputable def baselineTheta {p : ℕ} (R α : ℝ) (ω : Fin p → Bool) :
    EuclideanSpace ℝ (Fin (p + 1)) :=
  WithLp.toLp 2 (Fin.cases (R / Real.sqrt 2) (fun k ↦ 2 * Real.sqrt 2 * α * respSign (ω k)))

/-- Coordinate `0` of `baselineTheta`. -/
@[simp] lemma baselineTheta_zero {p : ℕ} (R α : ℝ) (ω : Fin p → Bool) :
    baselineTheta R α ω 0 = R / Real.sqrt 2 := rfl

/-- Coordinate `k.succ` of `baselineTheta`. -/
@[simp] lemma baselineTheta_succ {p : ℕ} (R α : ℝ) (ω : Fin p → Bool) (k : Fin p) :
    baselineTheta R α ω k.succ = 2 * Real.sqrt 2 * α * respSign (ω k) := rfl

/-- Squared Euclidean norm identity $\|\theta_\omega\|_2^2 = \frac{R^2}{2} + 8 p \alpha^2$. -/
theorem norm_baselineTheta_sq {p : ℕ} (R α : ℝ) (ω : Fin p → Bool) :
    ‖baselineTheta R α ω‖ ^ 2 = R ^ 2 / 2 + 8 * (p : ℝ) * α ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, baselineTheta_zero]
  simp_rw [baselineTheta_succ]
  have hterm : ∀ k : Fin p, (2 * Real.sqrt 2 * α * respSign (ω k)) ^ 2 = 8 * α ^ 2 := fun k ↦ by
    calc (2 * Real.sqrt 2 * α * respSign (ω k)) ^ 2
        = 4 * (Real.sqrt 2 ^ 2) * α ^ 2 * (respSign (ω k) ^ 2) := by ring
      _ = 8 * α ^ 2 := by rw [Real.sq_sqrt zero_le_two, respSign_sq]; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
    Real.sq_sqrt zero_le_two]; ring

/-- Whenever $0 \le R$ and $p \alpha^2 \le R^2 / 16$, every hypercube vertex $\theta_\omega$ lies in
$\Theta_R = \mathrm{closedBall}(0, R)$. -/
theorem baselineTheta_mem_closedBall {p : ℕ} {R α : ℝ} (hR : 0 ≤ R)
    (hα : (p : ℝ) * α ^ 2 ≤ R ^ 2 / 16) (ω : Fin p → Bool) :
    baselineTheta R α ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) R := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖baselineTheta R α ω‖ ^ 2 ≤ R ^ 2 := by rw [norm_baselineTheta_sq]; linarith
  nlinarith [norm_nonneg (baselineTheta R α ω)]

/-- Exact Hamming separation identity for `baselineTheta`:
$\|\theta_\omega - \theta_{\omega'}\|_2^2 = 32 \alpha^2 \, d_{\mathrm{H}}(\omega, \omega')$. -/
theorem norm_baselineTheta_sub_sq {p : ℕ} (R α : ℝ) (ω ω' : Fin p → Bool) :
    ‖baselineTheta R α ω - baselineTheta R α ω'‖ ^ 2 =
      32 * α ^ 2 * ((Finset.univ.filter fun k : Fin p ↦ ω k ≠ ω' k).card : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp only [PiLp.sub_apply, baselineTheta_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add, baselineTheta_succ]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hpt : ∀ k : Fin p,
      (2 * Real.sqrt 2 * α * respSign (ω k) - 2 * Real.sqrt 2 * α * respSign (ω' k)) ^ 2 =
        if ω k ≠ ω' k then 32 * α ^ 2 else 0 := fun k ↦ by
    cases ω k <;> cases ω' k <;> simp <;> linear_combination 16 * α ^ 2 * h2
  simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Along any single coordinate flip $k \in \mathrm{Fin}\,p$,
$\|\theta_{\omega^{(k)}} - \theta_\omega\|_2^2 = 32 \alpha^2$. -/
theorem norm_baselineTheta_flip_sub_sq {p : ℕ} (R α : ℝ) (ω : Fin p → Bool) (k : Fin p) :
    ‖baselineTheta R α (hypercubeFlip ω k) - baselineTheta R α ω‖ ^ 2 = 32 * α ^ 2 := by
  rw [norm_baselineTheta_sub_sq]
  have hflt : (Finset.univ.filter fun j : Fin p ↦ hypercubeFlip ω k j ≠ ω j) = {k} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hjk : j = k <;> [subst hjk; skip] <;> simp [hypercubeFlip_of_ne, *]
  rw [hflt, Finset.card_singleton, Nat.cast_one, mul_one]

end BaselineConstruction

/-! ### Single-sample and $n$-sample hypercube-edge $\chi^2$-divergence bounds -/

section BaselineDivergence

private noncomputable def logisticPmf (u : ℝ) (y : Bool) : ℝ :=
  Real.exp (respSign y * u) / (2 * Real.cosh u)

private lemma logisticPmf_pos (u : ℝ) (y : Bool) : 0 < logisticPmf u y :=
  div_pos (Real.exp_pos _) (mul_pos zero_lt_two (Real.cosh_pos u))

private lemma sum_sq_sub_div_logisticPmf (a s : ℝ) :
    (∑ y : Bool, (logisticPmf (a + s) y - logisticPmf (a - s) y) ^ 2 / logisticPmf (a - s) y) =
      Real.sinh (2 * s) ^ 2 / Real.cosh (a + s) ^ 2 := by
  have hca : Real.cosh (a + s) ≠ 0 := (Real.cosh_pos (a + s)).ne'
  have hcb : Real.cosh (a - s) ≠ 0 := (Real.cosh_pos (a - s)).ne'
  have hdiff (y : Bool) : logisticPmf (a + s) y - logisticPmf (a - s) y =
      respSign y * Real.sinh (2 * s) / (2 * Real.cosh (a + s) * Real.cosh (a - s)) := by
    dsimp only [logisticPmf]
    have hca' : (Real.exp (a + s) + Real.exp (-(a + s))) / 2 ≠ 0 := Real.cosh_eq (a + s) ▸ hca
    have hcb' : (Real.exp (a - s) + Real.exp (-(a - s))) / 2 ≠ 0 := Real.cosh_eq (a - s) ▸ hcb
    rw [Real.cosh_eq (a + s), Real.cosh_eq (a - s), Real.sinh_eq (2 * s)]; field_simp [hca', hcb']
    have hea : Real.exp a * Real.exp (-a) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2s : s * 2 = s + s := by ring
    cases y <;> simp only [respSign_false, respSign_true, neg_one_mul, one_mul, h2s,
      sub_eq_add_neg, neg_add_rev, neg_neg, Real.exp_add]
    · linear_combination (Real.exp (-s) * Real.exp (-s) - Real.exp s * Real.exp s) * hea
    · linear_combination (Real.exp s * Real.exp s - Real.exp (-s) * Real.exp (-s)) * hea
  rw [Fintype.sum_bool, hdiff true, hdiff false]; dsimp only [logisticPmf]
  simp only [respSign_true, respSign_false, one_mul, neg_one_mul]
  have hep : Real.exp (a - s) ≠ 0 := (Real.exp_pos (a - s)).ne'
  have hem : Real.exp (-(a - s)) ≠ 0 := (Real.exp_pos (-(a - s))).ne'
  have hexp_inv : 1 / Real.exp (a - s) + 1 / Real.exp (-(a - s)) = 2 * Real.cosh (a - s) := by
    rw [one_div, ← Real.exp_neg, one_div, ← Real.exp_neg, neg_neg, Real.cosh_eq]; ring
  calc (Real.sinh (2 * s) / (2 * Real.cosh (a + s) * Real.cosh (a - s))) ^ 2 /
          (Real.exp (a - s) / (2 * Real.cosh (a - s))) +
        (-Real.sinh (2 * s) / (2 * Real.cosh (a + s) * Real.cosh (a - s))) ^ 2 /
          (Real.exp (-(a - s)) / (2 * Real.cosh (a - s)))
      = (Real.sinh (2 * s) ^ 2 / (2 * Real.cosh (a + s) ^ 2 * Real.cosh (a - s))) *
          (1 / Real.exp (a - s) + 1 / Real.exp (-(a - s))) := by field_simp [hca, hcb, hep, hem]
    _ = Real.sinh (2 * s) ^ 2 / Real.cosh (a + s) ^ 2 := by rw [hexp_inv]; field_simp [hca, hcb]

private lemma half_inner_baselineVec_baselineTheta {p : ℕ} (R α : ℝ) (ω : Fin p → Bool)
    (k : Fin p) (b : Bool) :
    ⟪baselineVec p k b, baselineTheta R α ω⟫_ℝ / 2 = R / 4 + α * respSign b * respSign (ω k) := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, baselineVec_zero, baselineTheta_zero]
  simp_rw [baselineVec_succ, baselineTheta_succ]
  rw [Finset.sum_eq_single k (fun ℓ _ hℓk ↦ by simp [hℓk])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp only [↓reduceIte, RCLike.inner_apply, conj_trivial]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; rw [Real.sq_sqrt zero_le_two]; ring

private abbrev LatentFull (p : ℕ) : Type := ((Fin p × Bool) × Bool) × (Fin (p + 1) → Bool)
private abbrev TildeSpace (p : ℕ) : Type := Fin p × Bool × (Fin (p + 1) → Bool) × Bool

private def tildeMap (p : ℕ) (w : LatentFull p) : TildeSpace p :=
  (w.1.1.1, w.1.2, w.2, if w.2 w.1.1.1.succ then w.1.1.2 else false)

private noncomputable def obsFromTilde (p : ℕ) (z : TildeSpace p) :
    Bool × (Fin (p + 1) → Bool) × EuclideanSpace ℝ (Fin (p + 1)) :=
  (z.2.1, z.2.2.1, maskVec z.2.2.1 (baselineVec p z.1 z.2.2.2))

private noncomputable def latentFullLaw (p : ℕ) (q : ℝ)
    (θ : EuclideanSpace ℝ (Fin (p + 1))) : Measure (LatentFull p) :=
  ((latentCovMeasure p) ⊗ₘ
      (logisticKernel θ).comap (fun kb : Fin p × Bool ↦ baselineVec p kb.1 kb.2)
        Measurable.of_discrete).prod (mcarMaskMeasure (fun _ : Fin (p + 1) ↦ q))

private noncomputable def tildeLaw (p : ℕ) (q : ℝ)
    (θ : EuclideanSpace ℝ (Fin (p + 1))) : Measure (TildeSpace p) :=
  (latentFullLaw p q θ).map (tildeMap p)

private lemma isProbabilityMeasure_tildeLaw {p : ℕ} (hp : 1 ≤ p) (q : ℝ)
    (θ : EuclideanSpace ℝ (Fin (p + 1))) : IsProbabilityMeasure (tildeLaw p q θ) := by
  let _ := isProbabilityMeasure_latentCovMeasure hp
  have _ : IsProbabilityMeasure (latentFullLaw p q θ) := by dsimp [latentFullLaw]; infer_instance
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

private lemma observedLaw_baseline_eq_map_tildeLaw {p : ℕ} (hp : 1 ≤ p) (q : ℝ)
    (θ : EuclideanSpace ℝ (Fin (p + 1))) :
    observedLaw (baselineCovariateLaw p) θ (fun _ ↦ q) =
      (tildeLaw p q θ).map (obsFromTilde p) := by
  let _ := isProbabilityMeasure_latentCovMeasure hp
  let g : Fin p × Bool → EuclideanSpace ℝ (Fin (p + 1)) := fun kb ↦ baselineVec p kb.1 kb.2
  have hg : Measurable g := Measurable.of_discrete
  have hidB : Measurable (id : Bool → Bool) := measurable_id
  have hidM : Measurable (id : (Fin (p + 1) → Bool) → Fin (p + 1) → Bool) := measurable_id
  let μ₁ := (latentCovMeasure p) ⊗ₘ (logisticKernel θ).comap g hg
  let μ₂ := mcarMaskMeasure (fun _ : Fin (p + 1) ↦ q)
  have _ : IsProbabilityMeasure μ₁ := by dsimp [μ₁]; infer_instance
  have hcomp : completeLaw (baselineCovariateLaw p) θ = μ₁.map (Prod.map g id) := by
    rw [completeLaw_def, baselineCovariateLaw_eq_map]
    exact (Measure.map_prodMap_compProd_comap (latentCovMeasure p) (logisticKernel θ) hg).symm
  have hprod : (completeLaw (baselineCovariateLaw p) θ).prod μ₂ =
      (latentFullLaw p q θ).map (Prod.map (Prod.map g id) id) := by
    rw [hcomp]; conv_lhs => rw [← Measure.map_id (μ := μ₂)]
    exact Measure.map_prod_map μ₁ μ₂ (hg.prodMap hidB) hidM
  have hobserved : observedLaw (baselineCovariateLaw p) θ (fun _ ↦ q) =
      ((completeLaw (baselineCovariateLaw p) θ).prod μ₂).map toObservation := rfl
  rw [hobserved, hprod, Measure.map_map measurable_toObservation ((hg.prodMap hidB).prodMap hidM),
    tildeLaw, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1; funext ⟨⟨⟨k, b⟩, y⟩, m⟩
  simp only [Function.comp_apply, Prod.map_apply, id_eq, tildeMap, obsFromTilde]
  change (y, m, maskVec m (baselineVec p k b)) =
    (y, m, maskVec m (baselineVec p k (if m k.succ then b else false)))
  congr 2; ext j; simp only [maskVec_apply]; refine Fin.cases (by simp) (fun ℓ ↦ ?_) j
  by_cases hℓk : ℓ = k <;> [subst hℓk; skip]
  · by_cases hm : m ℓ.succ <;> simp [hm]
  · simp [baselineVec_succ, hℓk]

private lemma map_real_singleton_fintype {α β : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → β) (b : β) :
    (μ.map f).real {b} = ∑ a : α, if f a = b then μ.real {a} else 0 := by
  rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton b),
    ← integral_indicator_one MeasurableSet.of_discrete, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; by_cases h : f a = b <;> simp [h]

private lemma latentFullLaw_real_singleton {p : ℕ} (hp : 1 ≤ p) (q : ℝ)
    (θ : EuclideanSpace ℝ (Fin (p + 1))) (k : Fin p) (b y : Bool) (m : Fin (p + 1) → Bool) :
    (latentFullLaw p q θ).real {(((k, b), y), m)} =
      (1 / (2 * (p : ℝ))) * (mcarMaskMeasure (fun _ : Fin (p + 1) ↦ q)).real {m} *
        logisticPmf (⟪baselineVec p k b, θ⟫_ℝ / 2) y := by
  let _ := isProbabilityMeasure_latentCovMeasure hp
  let κ : Kernel (Fin p × Bool) Bool :=
    (logisticKernel θ).comap (fun kb : Fin p × Bool ↦ baselineVec p kb.1 kb.2)
      Measurable.of_discrete
  have hsing_prod : ({(((k, b), y), m)} : Set (LatentFull p)) = {((k, b), y)} ×ˢ {m} := by
    ext ⟨_, _⟩; simp
  have hcomp_sing : ((latentCovMeasure p) ⊗ₘ κ) {((k, b), y)} =
      κ (k, b) {y} * (latentCovMeasure p) {(k, b)} := by
    rw [Measure.compProd_apply (measurableSet_singleton ((k, b), y)), lintegral_fintype,
      Finset.sum_eq_single (k, b)
        (fun kb' _ hne ↦ by
          rw [show Prod.mk kb' ⁻¹' {((k, b), y)} = (∅ : Set Bool) by ext; simp [hne],
            measure_empty, zero_mul])
        (fun hmem ↦ absurd (Finset.mem_univ (k, b)) hmem),
      show Prod.mk (k, b) ⁻¹' {((k, b), y)} = ({y} : Set Bool) by ext; simp]
  rw [latentFullLaw, measureReal_def, hsing_prod, Measure.prod_prod, hcomp_sing,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    ← measureReal_def, latentCovMeasure_real_singleton]
  have hκ : (κ (k, b)).real {y} = logisticPmf (⟪baselineVec p k b, θ⟫_ℝ / 2) y := by
    change (logisticKernel θ (baselineVec p k b)).real {y} = _
    rw [logisticKernel_real_singleton_eq_exp_div_two_mul_cosh]
    dsimp only [logisticPmf]
    rw [show respSign y * ⟪baselineVec p k b, θ⟫_ℝ / 2 =
        respSign y * (⟪baselineVec p k b, θ⟫_ℝ / 2) by ring]
  rw [hκ]; ring

private lemma tildeLaw_real_singleton {p : ℕ} (hp : 1 ≤ p) (q : ℝ)
    (θ : EuclideanSpace ℝ (Fin (p + 1))) (ℓ : Fin p) (y : Bool)
    (m : Fin (p + 1) → Bool) (b₀ : Bool) :
    (tildeLaw p q θ).real {(ℓ, y, m, b₀)} =
      (1 / (2 * (p : ℝ))) * (mcarMaskMeasure (fun _ : Fin (p + 1) ↦ q)).real {m} *
        if m ℓ.succ then logisticPmf (⟪baselineVec p ℓ b₀, θ⟫_ℝ / 2) y
        else if b₀ then 0
        else logisticPmf (⟪baselineVec p ℓ false, θ⟫_ℝ / 2) y +
          logisticPmf (⟪baselineVec p ℓ true, θ⟫_ℝ / 2) y := by
  let _ := isProbabilityMeasure_latentCovMeasure hp
  have _ : IsProbabilityMeasure (latentFullLaw p q θ) := by dsimp [latentFullLaw]; infer_instance
  rw [tildeLaw, map_real_singleton_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ℓ
    (fun k' _ hk' ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [tildeMap, hk'])
    (fun h ↦ absurd (Finset.mem_univ ℓ) h)]
  have hb_collapse (b : Bool) :
      (∑ y' : Bool, ∑ m' : Fin (p + 1) → Bool,
        if tildeMap p (((ℓ, b), y'), m') = (ℓ, y, m, b₀) then
          (latentFullLaw p q θ).real {(((ℓ, b), y'), m')} else 0) =
        if (if m ℓ.succ then b else false) = b₀ then
          (latentFullLaw p q θ).real {(((ℓ, b), y), m)} else 0 := by
    rw [Finset.sum_eq_single y (fun y' _ hy' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [tildeMap, hy'])
        (fun h ↦ absurd (Finset.mem_univ y) h),
      Finset.sum_eq_single m (fun m' _ hm' ↦ by simp [tildeMap, hm'])
        (fun h ↦ absurd (Finset.mem_univ m) h)]
    simp [tildeMap]
  rw [Fintype.sum_bool, hb_collapse true, hb_collapse false]
  simp_rw [latentFullLaw_real_singleton hp q θ]
  by_cases hm : m ℓ.succ <;> cases b₀ <;>
    simp only [hm, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;> ring

private lemma sum_mcarMaskMeasure_coord_true {d : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (j : Fin d) :
    (∑ m : Fin d → Bool,
        if m j then (mcarMaskMeasure (fun _ : Fin d ↦ q)).real {m} else 0) = q := by
  let μ := mcarMaskMeasure (fun _ : Fin d ↦ q)
  have h1 : (∑ m : Fin d → Bool, if m j then μ.real {m} else 0) =
      (μ.map (Function.eval j)).real {true} := by
    simpa using (map_real_singleton_fintype μ (Function.eval j) true).symm
  have hmp : μ.map (Function.eval j) =
      bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one q) := by
    dsimp only [μ]; rw [mcarMaskMeasure_def]
    exact (measurePreserving_eval
      (fun _ : Fin d ↦ bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one q)) j).map_eq
  rw [h1, hmp, bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
    rfl (by simp)]
  change max 0 (min 1 q) = q; rw [min_eq_right hq.2, max_eq_right hq.1]

private lemma chiSqDiv_tildeLaw_baseline_flip_eq {p : ℕ} (hp : 1 ≤ p) {R q α : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (k : Fin p) (ω : Fin p → Bool) :
    chiSqDiv (tildeLaw p q (baselineTheta R α (hypercubeFlip ω k)))
        (tildeLaw p q (baselineTheta R α ω)) =
      ENNReal.ofReal ((q / (p : ℝ)) * (Real.sinh (2 * α) ^ 2 / 2) *
        (1 / Real.cosh (R / 4 + α) ^ 2 + 1 / Real.cosh (R / 4 - α) ^ 2)) := by
  set θ' := baselineTheta R α (hypercubeFlip ω k)
  set θ := baselineTheta R α ω
  let _ := isProbabilityMeasure_tildeLaw hp q θ'
  let _ := isProbabilityMeasure_tildeLaw hp q θ
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hac : ∀ z : TildeSpace p, tildeLaw p q θ {z} = 0 → tildeLaw p q θ' {z} = 0 := by
    rintro ⟨ℓ, y, m, b₀⟩ hz0
    rw [← measureReal_eq_zero_iff] at hz0 ⊢
    rw [tildeLaw_real_singleton hp q θ] at hz0; rw [tildeLaw_real_singleton hp q θ']
    have hp0 : (1 / (2 * (p : ℝ))) ≠ 0 := by positivity
    by_cases hm : m ℓ.succ
    · simp only [hm, ↓reduceIte, mul_eq_zero] at hz0 ⊢
      exact Or.inl (Or.inr ((hz0.resolve_right (logisticPmf_pos _ y).ne').resolve_left hp0))
    · cases b₀
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, mul_eq_zero] at hz0 ⊢
        have hpos := (add_pos (logisticPmf_pos (⟪baselineVec p ℓ false, θ⟫_ℝ / 2) y)
          (logisticPmf_pos (⟪baselineVec p ℓ true, θ⟫_ℝ / 2) y)).ne'
        exact Or.inl (Or.inr ((hz0.resolve_right hpos).resolve_left hp0))
      · simp [hm]
  rw [chiSqDiv_eq_ofReal_sum_of_fintype _ _ hac]; congr 1; rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k
    (fun ℓ _ hℓk ↦ Finset.sum_eq_zero fun ⟨y, m, b₀⟩ _ ↦ by
      have heq (b : Bool) : ⟪baselineVec p ℓ b, θ'⟫_ℝ / 2 = ⟪baselineVec p ℓ b, θ⟫_ℝ / 2 := by
        rw [half_inner_baselineVec_baselineTheta, half_inner_baselineVec_baselineTheta,
          hypercubeFlip_of_ne ω hℓk]
      rw [tildeLaw_real_singleton hp q θ', tildeLaw_real_singleton hp q θ,
        heq b₀, heq false, heq true, sub_self, sq, zero_mul, zero_div])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]; simp_rw [Fintype.sum_prod_type]
  have hinner_m : ∀ m : Fin (p + 1) → Bool,
      (∑ b₀ : Bool, ∑ y : Bool,
        ((tildeLaw p q θ').real {(k, y, m, b₀)} - (tildeLaw p q θ).real {(k, y, m, b₀)}) ^ 2 /
          (tildeLaw p q θ).real {(k, y, m, b₀)}) =
        if m k.succ then
          (1 / (2 * (p : ℝ))) * (mcarMaskMeasure (fun _ : Fin (p + 1) ↦ q)).real {m} *
            (Real.sinh (2 * α) ^ 2 *
              (1 / Real.cosh (R / 4 + α) ^ 2 + 1 / Real.cosh (R / 4 - α) ^ 2))
        else 0 := fun m ↦ by
    by_cases hm : m k.succ
    · simp only [hm, ↓reduceIte]
      set cm := (1 / (2 * (p : ℝ))) * (mcarMaskMeasure (fun _ : Fin (p + 1) ↦ q)).real {m}
      have hscale (A B : ℝ) : (cm * A - cm * B) ^ 2 / (cm * B) = cm * ((A - B) ^ 2 / B) := by
        by_cases hcm : cm = 0; · simp [hcm]
        calc (cm * A - cm * B) ^ 2 / (cm * B) = (cm * (cm * (A - B) ^ 2)) / (cm * B) := by ring
          _ = cm * ((A - B) ^ 2 / B) := by rw [mul_div_mul_left _ _ hcm, mul_div_assoc]
      have hswap : ∑ b₀ : Bool, ∑ y : Bool,
          ((tildeLaw p q θ').real {(k, y, m, b₀)} - (tildeLaw p q θ).real {(k, y, m, b₀)}) ^ 2 /
            (tildeLaw p q θ).real {(k, y, m, b₀)} =
          cm * ∑ b₀ : Bool, ∑ y : Bool,
            (logisticPmf (⟪baselineVec p k b₀, θ'⟫_ℝ / 2) y -
              logisticPmf (⟪baselineVec p k b₀, θ⟫_ℝ / 2) y) ^ 2 /
              logisticPmf (⟪baselineVec p k b₀, θ⟫_ℝ / 2) y := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [tildeLaw_real_singleton hp q θ', tildeLaw_real_singleton hp q θ]
        simp only [hm, ↓reduceIte]; exact hscale _ _
      rw [hswap]; congr 1
      have hb_eval (b₀ : Bool) :
          (∑ y : Bool, (logisticPmf (⟪baselineVec p k b₀, θ'⟫_ℝ / 2) y -
              logisticPmf (⟪baselineVec p k b₀, θ⟫_ℝ / 2) y) ^ 2 /
              logisticPmf (⟪baselineVec p k b₀, θ⟫_ℝ / 2) y) =
            Real.sinh (2 * α) ^ 2 / Real.cosh (R / 4 - α * respSign b₀ * respSign (ω k)) ^ 2 := by
        let s : ℝ := -α * respSign b₀ * respSign (ω k)
        have h1 : ⟪baselineVec p k b₀, θ'⟫_ℝ / 2 = R / 4 + s := by
          dsimp only [θ', s]
          rw [half_inner_baselineVec_baselineTheta, hypercubeFlip_self, respSign_not]; ring
        have h2 : ⟪baselineVec p k b₀, θ⟫_ℝ / 2 = R / 4 - s := by
          dsimp only [θ, s]; rw [half_inner_baselineVec_baselineTheta]; ring
        rw [h1, h2, sum_sq_sub_div_logisticPmf]
        have hsinh_sq : Real.sinh (2 * s) ^ 2 = Real.sinh (2 * α) ^ 2 := by
          dsimp only [s]; cases b₀ <;> cases ω k <;> simp [Real.sinh_neg]
        rw [hsinh_sq]; congr 3; dsimp only [s]; ring
      rw [Fintype.sum_bool, hb_eval true, hb_eval false]
      cases ω k <;> simp [sub_eq_add_neg] <;> ring
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]; rw [Fintype.sum_bool]
      have hf_swap (b : Bool) :
          ⟪baselineVec p k b, θ'⟫_ℝ / 2 = ⟪baselineVec p k (!b), θ⟫_ℝ / 2 := by
        dsimp only [θ', θ]
        rw [half_inner_baselineVec_baselineTheta, half_inner_baselineVec_baselineTheta,
          hypercubeFlip_self, respSign_not]
        cases b <;> cases ω k <;> simp
      have htrue : ∑ y : Bool, ((tildeLaw p q θ').real {(k, y, m, true)} -
          (tildeLaw p q θ).real {(k, y, m, true)}) ^ 2 /
            (tildeLaw p q θ).real {(k, y, m, true)} = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by
          rw [tildeLaw_real_singleton hp q θ', tildeLaw_real_singleton hp q θ]; simp [hm]
      have hfalse : ∑ y : Bool, ((tildeLaw p q θ').real {(k, y, m, false)} -
          (tildeLaw p q θ).real {(k, y, m, false)}) ^ 2 /
            (tildeLaw p q θ).real {(k, y, m, false)} = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by
          rw [tildeLaw_real_singleton hp q θ', tildeLaw_real_singleton hp q θ]
          simp only [hm, Bool.false_eq_true, ↓reduceIte]
          rw [hf_swap false, hf_swap true,
            show (!false : Bool) = true from rfl, show (!true : Bool) = false from rfl,
            add_comm (logisticPmf (⟪baselineVec p k true, θ⟫_ℝ / 2) y),
            sub_self, sq, zero_mul, zero_div]
      rw [htrue, hfalse, add_zero]
  simp_rw [hinner_m]
  set K := Real.sinh (2 * α) ^ 2 *
    (1 / Real.cosh (R / 4 + α) ^ 2 + 1 / Real.cosh (R / 4 - α) ^ 2)
  have hfactor : (∑ m : Fin (p + 1) → Bool,
        if m k.succ then
          1 / (2 * (p : ℝ)) * (mcarMaskMeasure (fun _ : Fin (p + 1) ↦ q)).real {m} * K else 0) =
      (1 / (2 * (p : ℝ)) * K) * ∑ m : Fin (p + 1) → Bool,
        if m k.succ then (mcarMaskMeasure (fun _ : Fin (p + 1) ↦ q)).real {m} else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> ring
  rw [hfactor, sum_mcarMaskMeasure_coord_true hq k.succ]; dsimp only [K]; ring

private lemma sinh_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.sinh u := by
  rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -u ≤ u)]

private lemma sinh_le_mul_exp (u : ℝ) : Real.sinh u ≤ u * Real.exp u := by
  have h1 : 1 - Real.exp (-2 * u) ≤ 2 * u := by linarith [Real.add_one_le_exp (-2 * u)]
  have h2 : (Real.exp u / 2) * (1 - Real.exp (-2 * u)) = Real.sinh u := by
    rw [Real.sinh_eq, mul_sub, mul_one,
      show Real.exp u / 2 * Real.exp (-2 * u) = (Real.exp u * Real.exp (-2 * u)) / 2 by ring,
      ← Real.exp_add, show u + -2 * u = -u by ring, sub_div]
  calc Real.sinh u = (Real.exp u / 2) * (1 - Real.exp (-2 * u)) := h2.symm
    _ ≤ (Real.exp u / 2) * (2 * u) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg (Real.exp_nonneg u) zero_le_two)
    _ = u * Real.exp u := by ring

private lemma cosh_sub_le_cosh_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.cosh (a - b) ≤ Real.cosh (a + b) := by
  rw [Real.cosh_sub, Real.cosh_add]
  linarith [mul_nonneg (sinh_nonneg_of_nonneg ha) (sinh_nonneg_of_nonneg hb)]

/-- Single-sample baseline Assouad $\chi^2$-divergence bound: for $1 \le p$,
$q \in (0, 1]$, and $0 < \alpha \le R / 24$,
$\chi^2(Q_{\omega^{(k)}}, Q_\omega) \le \frac{16 q \alpha^2}{p} \exp(-R / 4)$. -/
theorem chiSqDiv_observedLaw_baseline_flip_le {p : ℕ} (hp : 1 ≤ p) {R q α : ℝ}
    (hq : q ∈ Set.Ioc (0 : ℝ) 1) (hα0 : 0 < α) (hαR : α ≤ R / 24)
    (k : Fin p) (ω : Fin p → Bool) :
    chiSqDiv
        (observedLaw (baselineCovariateLaw p) (baselineTheta R α (hypercubeFlip ω k)) (fun _ ↦ q))
        (observedLaw (baselineCovariateLaw p) (baselineTheta R α ω) (fun _ ↦ q)) ≤
      ENNReal.ofReal ((16 * q * α ^ 2 / (p : ℝ)) * Real.exp (-R / 4)) := by
  let _ := isProbabilityMeasure_tildeLaw hp q (baselineTheta R α (hypercubeFlip ω k))
  let _ := isProbabilityMeasure_tildeLaw hp q (baselineTheta R α ω)
  rw [observedLaw_baseline_eq_map_tildeLaw hp, observedLaw_baseline_eq_map_tildeLaw hp]
  refine (chiSqDiv_map_le _ _ Measurable.of_discrete).trans ?_
  rw [chiSqDiv_tildeLaw_baseline_flip_eq hp ⟨hq.1.le, hq.2⟩ k ω]
  refine ENNReal.ofReal_le_ofReal ?_
  set R' : ℝ := R / 4
  have hR' : 6 * α ≤ R' := by dsimp [R']; linarith
  have hR'0 : 0 ≤ R' := by linarith
  have hcosh_cmp : 1 / Real.cosh (R' + α) ^ 2 ≤ 1 / Real.cosh (R' - α) ^ 2 :=
    one_div_le_one_div_of_le (pow_pos (Real.cosh_pos _) 2)
      (pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_sub_le_cosh_add hR'0 hα0.le) 2)
  have hcosh_lb : Real.exp (R' - α) / 2 ≤ Real.cosh (R' - α) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(R' - α))]
  have hinv_cosh_sq : 1 / Real.cosh (R' - α) ^ 2 ≤ 4 * Real.exp (-2 * R' + 2 * α) := by
    refine (one_div_le_one_div_of_le (pow_pos (by positivity) 2)
      (pow_le_pow_left₀ (by positivity) hcosh_lb 2)).trans_eq ?_
    calc 1 / (Real.exp (R' - α) / 2) ^ 2
        = 4 / Real.exp (R' - α) ^ 2 := by field_simp [(Real.exp_pos _).ne']; ring
      _ = 4 * Real.exp (-2 * R' + 2 * α) := by
          rw [div_eq_mul_inv, sq, ← Real.exp_add, ← Real.exp_neg]; congr 2; ring
  have hsinh_sq : Real.sinh (2 * α) ^ 2 ≤ 4 * α ^ 2 * Real.exp (4 * α) := by
    calc Real.sinh (2 * α) ^ 2
        ≤ (2 * α * Real.exp (2 * α)) ^ 2 :=
          pow_le_pow_left₀ (sinh_nonneg_of_nonneg (by positivity)) (sinh_le_mul_exp (2 * α)) 2
      _ = 4 * α ^ 2 * (Real.exp (2 * α) * Real.exp (2 * α)) := by ring
      _ = 4 * α ^ 2 * Real.exp (4 * α) := by rw [← Real.exp_add]; congr 2; ring
  have hmid : (Real.sinh (2 * α) ^ 2 / 2) *
      (1 / Real.cosh (R' + α) ^ 2 + 1 / Real.cosh (R' - α) ^ 2) ≤ 16 * α ^ 2 * Real.exp (-R') := by
    calc (Real.sinh (2 * α) ^ 2 / 2) * (1 / Real.cosh (R' + α) ^ 2 + 1 / Real.cosh (R' - α) ^ 2)
        ≤ Real.sinh (2 * α) ^ 2 * (1 / Real.cosh (R' - α) ^ 2) := by
          nlinarith [sq_nonneg (Real.sinh (2 * α)), hcosh_cmp]
      _ ≤ (4 * α ^ 2 * Real.exp (4 * α)) * (4 * Real.exp (-2 * R' + 2 * α)) :=
          mul_le_mul hsinh_sq hinv_cosh_sq (by positivity) (by positivity)
      _ = 16 * α ^ 2 * Real.exp (-2 * R' + 6 * α) := by
          rw [show (4 * α ^ 2 * Real.exp (4 * α)) * (4 * Real.exp (-2 * R' + 2 * α)) =
            16 * α ^ 2 * (Real.exp (4 * α) * Real.exp (-2 * R' + 2 * α)) by ring, ← Real.exp_add]
          congr 2; ring
      _ ≤ 16 * α ^ 2 * Real.exp (-R') :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hqp : 0 ≤ q / (p : ℝ) := div_nonneg hq.1.le (Nat.cast_nonneg p)
  have hneg : -R' = -R / 4 := by dsimp [R']; ring
  calc q / (p : ℝ) * (Real.sinh (2 * α) ^ 2 / 2) *
        (1 / Real.cosh (R / 4 + α) ^ 2 + 1 / Real.cosh (R / 4 - α) ^ 2)
      = (q / (p : ℝ)) * ((Real.sinh (2 * α) ^ 2 / 2) *
          (1 / Real.cosh (R' + α) ^ 2 + 1 / Real.cosh (R' - α) ^ 2)) := by dsimp [R']; ring
    _ ≤ (q / (p : ℝ)) * (16 * α ^ 2 * Real.exp (-R')) := mul_le_mul_of_nonneg_left hmid hqp
    _ = 16 * q * α ^ 2 / (p : ℝ) * Real.exp (-R / 4) := by rw [hneg]; ring

/-- $n$-sample baseline Assouad $\chi^2$-divergence bound: for $1 \le p$,
$q \in (0, 1]$, and $0 < \alpha \le R / 24$,
$\chi^2(Q_{\omega^{(k)}}^{\otimes n}, Q_\omega^{\otimes n}) \le
\exp\bigl(\frac{16 n q \alpha^2}{p} \exp(-R / 4)\bigr) - 1$. -/
theorem chiSqDiv_iidObservedLaw_baseline_flip_le (n : ℕ) {p : ℕ} (hp : 1 ≤ p) {R q α : ℝ}
    (hq : q ∈ Set.Ioc (0 : ℝ) 1) (hα0 : 0 < α) (hαR : α ≤ R / 24)
    (k : Fin p) (ω : Fin p → Bool) :
    chiSqDiv
        (iidObservedLaw n (baselineCovariateLaw p)
          (baselineTheta R α (hypercubeFlip ω k)) (fun _ ↦ q))
        (iidObservedLaw n (baselineCovariateLaw p) (baselineTheta R α ω) (fun _ ↦ q)) ≤
      ENNReal.ofReal
        (Real.exp ((16 * (n : ℝ) * q * α ^ 2 / (p : ℝ)) * Real.exp (-R / 4)) - 1) := by
  let _ := isProbabilityMeasure_baselineCovariateLaw hp
  have hc : 0 ≤ (16 * q * α ^ 2 / (p : ℝ)) * Real.exp (-R / 4) := by have := hq.1; positivity
  refine (chiSqDiv_pi_const_le_exp_sub_one n _ _ hc
    (chiSqDiv_observedLaw_baseline_flip_le hp hq hα0 hαR k ω)).trans_eq ?_
  congr 2; congr 1; ring

end BaselineDivergence

/-! ### Baseline Assouad minimax lower bound -/

section BaselineProposition

/-- Explicit universal constant $c = 1 / 18432 > 0$ in the baseline Assouad minimax lower bound. -/
noncomputable def baselineAssouadConst : ℝ := 1 / 18432

/-- Strict positivity of `baselineAssouadConst`. -/
theorem baselineAssouadConst_pos : 0 < baselineAssouadConst := by
  norm_num [baselineAssouadConst]

private lemma exp_one_div_thirty_six_sub_one_le_half :
    Real.exp (1 / 36 : ℝ) - 1 ≤ 1 / 2 := by
  have h1 : 1 - (1 / 36 : ℝ) ≤ Real.exp (-(1 / 36 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 36 : ℝ))]
  have hmul : (35 / 36 : ℝ) * Real.exp (1 / 36 : ℝ) ≤ 1 := by
    calc (35 / 36 : ℝ) * Real.exp (1 / 36 : ℝ)
        = (1 - (1 / 36 : ℝ)) * Real.exp (1 / 36 : ℝ) := by norm_num
      _ ≤ Real.exp (-(1 / 36 : ℝ)) * Real.exp (1 / 36 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith

/-- Baseline Assouad minimax lower bound: for $n \ge 1$,
$R > 0$, $\mu \in (0, 1 / 3]$, and $q \in (0, 1]$,
`baselineAssouadConst * min (R ^ 2) (Real.exp (R / 4) / (n * q * μ ^ 2)) ≤`
`minimaxRiskHomog n R μ q`. -/
theorem baselineAssouad_minimaxRiskHomog_ge {n : ℕ} (hn : 1 ≤ n) {R μ q : ℝ} (hR : 0 < R)
    (hμ : μ ∈ Set.Ioc (0 : ℝ) (1 / 3)) (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    baselineAssouadConst * min (R ^ 2) (Real.exp (R / 4) / ((n : ℝ) * q * μ ^ 2)) ≤
      minimaxRiskHomog n R μ q := by
  let p : ℕ := baselineDim μ
  have hp : 1 ≤ p := one_le_baselineDim μ
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq_pos : 0 < q := hq.1
  have hμ_pos : 0 < μ := hμ.1
  obtain ⟨hp_lb, hp_ub2, _⟩ := baselineDim_bounds hμ
  have hμ_le_p : μ ≤ 1 / (2 * (p : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]; linarith [(le_div_iff₀ (by positivity : 0 < 2 * μ)).mp hp_ub2]
  have hcov : IsCovariateLaw μ (baselineCovariateLaw p) :=
    isCovariateLaw_baselineCovariateLaw hp hμ_le_p
  set M : ℝ := min (R ^ 2 / (p : ℝ)) ((p : ℝ) * Real.exp (R / 4) / ((n : ℝ) * q))
  have hM_pos : 0 < M := lt_min (by positivity) (by positivity)
  let αSq : ℝ := (1 / 576 : ℝ) * M
  have hαSq_pos : 0 < αSq := mul_pos (by norm_num) hM_pos
  let α : ℝ := Real.sqrt αSq
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hαSq_pos
  have hα_sq : α ^ 2 = αSq := Real.sq_sqrt hαSq_pos.le
  have hp_α_sq : (p : ℝ) * α ^ 2 ≤ R ^ 2 / 576 := by
    rw [hα_sq]
    calc (p : ℝ) * ((1 / 576 : ℝ) * M)
        ≤ (p : ℝ) * ((1 / 576 : ℝ) * (R ^ 2 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) hp_pos.le
      _ = R ^ 2 / 576 := by field_simp [hp_pos.ne']
  have hα_ball : (p : ℝ) * α ^ 2 ≤ R ^ 2 / 16 := hp_α_sq.trans (by linarith [sq_nonneg R])
  have hα_le_R24 : α ≤ R / 24 := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hsq_le : α ^ 2 ≤ (R / 24) ^ 2 := by
      calc α ^ 2 ≤ (p : ℝ) * α ^ 2 := by nlinarith [sq_nonneg α]
        _ ≤ R ^ 2 / 576 := hp_α_sq
        _ = (R / 24) ^ 2 := by ring
    nlinarith [hα_pos, hR]
  let inst : (Fin p → Bool) → ModelIndex (p + 1) R μ :=
    fun ω ↦ ⟨(baselineCovariateLaw p, baselineTheta R α ω),
      hcov, baselineTheta_mem_closedBall hR.le hα_ball ω⟩
  have hcoord (ω : Fin p → Bool) (k : Fin p) :
      (inst ω).1.2 k.succ = if ω k then 2 * Real.sqrt 2 * α else -(2 * Real.sqrt 2 * α) := by
    change baselineTheta R α ω k.succ = _; rw [baselineTheta_succ]; cases ω k <;> simp
  have hchi : ∀ (k : Fin p) (ω : Fin p → Bool), ω k = false →
      chiSqDiv (iidObservedLaw n (inst (hypercubeFlip ω k)).1.1
          (inst (hypercubeFlip ω k)).1.2 (fun _ ↦ q))
        (iidObservedLaw n (inst ω).1.1 (inst ω).1.2 (fun _ ↦ q)) ≤ ENNReal.ofReal (1 / 2) :=
    fun k ω _ ↦ by
      refine (chiSqDiv_iidObservedLaw_baseline_flip_le n hp hq hα_pos hα_le_R24 k ω).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hexp_arg : (16 * (n : ℝ) * q * α ^ 2 / (p : ℝ)) * Real.exp (-R / 4) ≤ 1 / 36 := by
        rw [hα_sq]
        calc (16 * (n : ℝ) * q * ((1 / 576 : ℝ) * M) / (p : ℝ)) * Real.exp (-R / 4)
            = (16 * (n : ℝ) * q / (p : ℝ) * Real.exp (-R / 4) * (1 / 576 : ℝ)) * M := by ring
          _ ≤ (16 * (n : ℝ) * q / (p : ℝ) * Real.exp (-R / 4) * (1 / 576 : ℝ)) *
                ((p : ℝ) * Real.exp (R / 4) / ((n : ℝ) * q)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = (1 / 36 : ℝ) * (Real.exp (-R / 4) * Real.exp (R / 4)) := by
              field_simp [hp_pos.ne', hn_pos.ne', hq_pos.ne']; ring
          _ = 1 / 36 := by
              rw [← Real.exp_add, show -R / 4 + R / 4 = 0 by ring, Real.exp_zero, mul_one]
      exact (sub_le_sub_right (Real.exp_le_exp.mpr hexp_arg) 1).trans
        exp_one_div_thirty_six_sub_one_le_half
  have hdim_lb := dimMinimaxRisk_ge_of_hypercube_chiSqDiv (n := n) (q := q)
    (a₀ := -(2 * Real.sqrt 2 * α)) (a₁ := 2 * Real.sqrt 2 * α) (b := 1 / 2)
    hR.le (by norm_num) (Fin.succ_injective p) inst hcoord hchi
  have hsqrt_quarter : max (1 - Real.sqrt ((1 / 2 : ℝ) / 2)) 0 = 1 / 2 := by
    rw [show (1 / 2 : ℝ) / 2 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hsep_sq : (2 * Real.sqrt 2 * α - -(2 * Real.sqrt 2 * α)) ^ 2 = 32 * α ^ 2 := by
    calc (2 * Real.sqrt 2 * α - -(2 * Real.sqrt 2 * α)) ^ 2
        = 16 * (Real.sqrt 2 ^ 2) * α ^ 2 := by ring
      _ = 32 * α ^ 2 := by rw [Real.sq_sqrt zero_le_two]; ring
  rw [hsqrt_quarter, hsep_sq] at hdim_lb
  have hp_sq_ge : 1 / (64 * μ ^ 2) ≤ (p : ℝ) ^ 2 := by
    calc 1 / (64 * μ ^ 2) = (1 / (8 * μ)) ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hp_lb 2
  have hrate_le : baselineAssouadConst *
      min (R ^ 2) (Real.exp (R / 4) / ((n : ℝ) * q * μ ^ 2)) ≤
      ((p : ℝ) * (32 * α ^ 2) / 8) * (1 / 2) := by
    have hpM : (p : ℝ) * M = min (R ^ 2) ((p : ℝ) ^ 2 * Real.exp (R / 4) / ((n : ℝ) * q)) := by
      dsimp only [M]; rw [mul_min_of_nonneg _ _ hp_pos.le]
      congr 1; · exact mul_div_cancel₀ _ hp_pos.ne'
      · ring
    have hrhs : ((p : ℝ) * (32 * α ^ 2) / 8) * (1 / 2) =
        (1 / 288 : ℝ) * min (R ^ 2) ((p : ℝ) ^ 2 * Real.exp (R / 4) / ((n : ℝ) * q)) := by
      rw [hα_sq]; dsimp only [αSq]; rw [← hpM]; ring
    rw [hrhs, baselineAssouadConst]
    have hterm2 : (1 / 64 : ℝ) * (Real.exp (R / 4) / ((n : ℝ) * q * μ ^ 2)) ≤
        (p : ℝ) ^ 2 * Real.exp (R / 4) / ((n : ℝ) * q) := by
      calc (1 / 64 : ℝ) * (Real.exp (R / 4) / ((n : ℝ) * q * μ ^ 2))
          = (1 / (64 * μ ^ 2)) * (Real.exp (R / 4) / ((n : ℝ) * q)) := by
            field_simp [hn_pos.ne', hq_pos.ne', hμ_pos.ne']
        _ ≤ (p : ℝ) ^ 2 * (Real.exp (R / 4) / ((n : ℝ) * q)) :=
            mul_le_mul_of_nonneg_right hp_sq_ge (by positivity)
        _ = (p : ℝ) ^ 2 * Real.exp (R / 4) / ((n : ℝ) * q) := (mul_div_assoc _ _ _).symm
    have hmin_cmp : (1 / 64 : ℝ) * min (R ^ 2) (Real.exp (R / 4) / ((n : ℝ) * q * μ ^ 2)) ≤
        min (R ^ 2) ((p : ℝ) ^ 2 * Real.exp (R / 4) / ((n : ℝ) * q)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num)]
      exact min_le_min (by linarith [sq_nonneg R]) hterm2
    linarith
  exact (hrate_le.trans hdim_lb).trans
    (dimMinimaxRisk_le_minimaxRiskHomog n (Nat.le_add_left 1 p) hR.le μ q)

/-- Existential baseline Assouad minimax lower bound. -/
theorem exists_baselineAssouad_lower_bound :
    ∃ c > 0, ∀ {n : ℕ} {R μ q : ℝ}, 1 ≤ n → 0 < R →
      μ ∈ Set.Ioc (0 : ℝ) (1 / 3) → q ∈ Set.Ioc (0 : ℝ) 1 →
      c * min (R ^ 2) (Real.exp (R / 4) / ((n : ℝ) * q * μ ^ 2)) ≤
        minimaxRiskHomog n R μ q := by
  refine ⟨baselineAssouadConst, baselineAssouadConst_pos, ?_⟩
  intro n R μ q hn hR hμ hq
  exact baselineAssouad_minimaxRiskHomog_ge hn hR hμ hq

end BaselineProposition

end Papers.arxiv_2610_07292
