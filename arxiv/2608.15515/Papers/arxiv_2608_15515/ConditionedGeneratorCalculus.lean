module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwei Lu, Shengtao Guo, Ethan X. Fang,
   "Weak-Type Bounds for Convolution on the Boolean Hypercube", arXiv:2608.15515,
   https://arxiv.org/abs/2608.15515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15515.LocalizedScoreAndDuhamel
public import Mathlib.Probability.ConditionalProbability

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditioned Generator Calculus and Terminal Optional Stopping (`lem:conditioned-power`)

Foundational Doob-transform generator calculus and optional stopping for the conditioned measure
$\mathbb{P}^\zeta = \mathbb{P}(\cdot \mid V_T = \zeta)$ (`arXiv:2608.15515`, Sections 4.2 and 7.2,
Lemma `lem:conditioned-power`, Eq. `eq:conditioned-power-generator`):

- `condJointGen`: predictable conditioned generator
  $\mathcal{L}_t^{0, \zeta} + \mathbf{1}_{\text{active}} \mathcal{B}_t^\zeta$ on
  $[\theta, T_{\mathrm{o}}]$.
- `terminalLikelihood_self`, `syncJointGen_terminalLikelihood_mul`,
  `perturbGen_terminalLikelihood_mul`, `jointGen_terminalLikelihood_mul`: algebraic $H_t^\zeta$
  Doob-transform product identities linking $\mathcal{G}_t$ to `condJointGen`.
- `measurableSet_le_revStoppingTime_Icc`, `optionalStopping_terminalLikelihood`: filtration
  stopping-time measurability for `revStoppingTime` and optional stopping for the likelihood
  martingale $H_t^\zeta(V_t)$ on $[\tau, T]$.
- `measurable_clamp_condJointGen`, `exists_bound_clamp_condJointGen`,
  `measurable_clamp_condDynkin_rhs`, `integral_cond_eq`: boundedness and product measurability
  helpers for conditioned Dynkin identities.

## Source correspondence

- Lu, Guo, and Fang, *Weak-Type Bounds for Convolution on the Boolean Hypercube*
  (`arXiv:2608.15515`, Sections 4.2 and 7.2, Lemma `lem:conditioned-power`,
  Eq. `eq:conditioned-power-generator`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15515

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set
open CommunicationComplexity (boolSign)

section ConditionedGeneratorCalculus

private lemma continuous_sum_univ_cgc {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma sum_boolCube_eq_cgc {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    (∑ x : Fin n → Bool, g x) =
      @Finset.sum (Fin n → Bool) ℝ _ (@Finset.univ _ BooleanFunction.instFintypeBoolCube) g := by
  congr 1; exact congr_arg (@Finset.univ (Fin n → Bool)) (Subsingleton.elim _ _)

/-! ### 1. Conditioned Joint Generator and Algebraic Doob-Transform Identities -/

/-- Predictable conditioned joint generator
$\mathcal{L}_t^{0, \zeta} + \mathbf{1}_{\text{active}} \mathcal{B}_t^\zeta$. -/
@[expose] def condJointGen {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar : ℝ) (active : Bool)
    (zeta : Fin n → Bool) (h : (Fin n → Bool) → (Fin n → Bool) → ℝ) (x y : Fin n → Bool) : ℝ :=
  condSyncGen T t zeta h x y + if active then condPerturbGen T t f δbar zeta h x y else 0

/-- Definitional unfolding of `condJointGen`. -/
lemma condJointGen_def {n : ℕ} (T t : ℝ) (f : (Fin n → Bool) → ℝ) (δbar : ℝ) (active : Bool)
    (zeta : Fin n → Bool) (h : (Fin n → Bool) → (Fin n → Bool) → ℝ) (x y : Fin n → Bool) :
    condJointGen T t f δbar active zeta h x y =
      condSyncGen T t zeta h x y +
        if active then condPerturbGen T t f δbar zeta h x y else 0 := rfl

/-- Terminal boundary identity $H_T^\zeta(x) = \mathbf{1}_{\{x = \zeta\}}$ for $f > 0$. -/
theorem terminalLikelihood_self {n : ℕ} (T : ℝ) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (zeta x : Fin n → Bool) :
    terminalLikelihood T T f zeta x = if x = zeta then 1 else 0 := by
  classical
  rw [terminalLikelihood_def, sub_self, neg_zero, Real.exp_zero, heatFlow_zero]
  have hker : BooleanFunction.noiseKernel 1 x zeta = if x = zeta then 1 else 0 := by
    have hg := congrFun
      (heatFlow_zero (fun y : Fin n → Bool ↦ if y = zeta then (1 : ℝ) else 0)) x
    rw [heatFlow_apply, neg_zero, Real.exp_zero, BooleanFunction.noiseOp_eq_sum_noiseKernel,
      ← sum_boolCube_eq_cgc, Finset.sum_eq_single zeta (fun _ _ hy ↦ by simp [hy])
        (fun h ↦ absurd (Finset.mem_univ zeta) h)] at hg
    simpa using hg
  rw [hker]
  by_cases hx : x = zeta
  · subst hx; simp [div_self (hf x).ne']
  · simp [hx]

/-- Doob-transform product identity for the synchronized generator:
$\overline{\mathcal{L}}_t^0(H_t^\zeta h)(x, y) - h(x, y) \widetilde{\mathcal{L}}_t H_t^\zeta(x)
= H_t^\zeta(x) \mathcal{L}_t^{0, \zeta} h(x, y)$. -/
theorem syncJointGen_terminalLikelihood_mul {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ z, 0 < f z) (ht : t < T) (zeta : Fin n → Bool)
    (h : (Fin n → Bool) → (Fin n → Bool) → ℝ) (x y : Fin n → Bool) :
    syncJointGen T t f (fun u v ↦ terminalLikelihood T t f zeta u * h u v) x y -
        h x y * revGen T t f (terminalLikelihood T t f zeta) x =
      terminalLikelihood T t f zeta x * condSyncGen T t zeta h x y := by
  rw [syncJointGen_def, revGen_def, condSyncGen_def]
  have hpos := (terminalLikelihood_pos hf ht zeta x).ne'
  have hterm : ∀ i : Fin n,
      edgeRatio T t f i x * diffXY i (fun u v ↦ terminalLikelihood T t f zeta u * h u v) x y -
        h x y * (edgeRatio T t f i x *
          (terminalLikelihood T t f zeta (flipCoord x i) - terminalLikelihood T t f zeta x)) =
      terminalLikelihood T t f zeta x * (condEdgeRatio T t zeta i x * diffXY i h x y) := by
    intro i
    rw [diffXY_def, diffXY_def, ← likelihoodEdgeRatio_mul_edgeRatio hf ht zeta i x,
      likelihoodEdgeRatio_def]
    field_simp [hpos]
    ring
  calc (1 / 2 : ℝ) * ∑ i : Fin n,
          edgeRatio T t f i x * diffXY i (fun u v ↦ terminalLikelihood T t f zeta u * h u v) x y -
        h x y * ((1 / 2 : ℝ) * ∑ i : Fin n, edgeRatio T t f i x *
          (terminalLikelihood T t f zeta (flipCoord x i) - terminalLikelihood T t f zeta x))
      = (1 / 2 : ℝ) * ∑ i : Fin n,
          (edgeRatio T t f i x *
            diffXY i (fun u v ↦ terminalLikelihood T t f zeta u * h u v) x y -
          h x y * (edgeRatio T t f i x *
            (terminalLikelihood T t f zeta (flipCoord x i) -
              terminalLikelihood T t f zeta x))) := by
        have hms : h x y * ∑ i : Fin n, edgeRatio T t f i x *
              (terminalLikelihood T t f zeta (flipCoord x i) -
                terminalLikelihood T t f zeta x) =
            ∑ i : Fin n, h x y * (edgeRatio T t f i x *
              (terminalLikelihood T t f zeta (flipCoord x i) -
                terminalLikelihood T t f zeta x)) := Finset.mul_sum _ _ _
        rw [mul_left_comm, hms, ← mul_sub, ← Finset.sum_sub_distrib]
    _ = (1 / 2 : ℝ) * ∑ i : Fin n,
          terminalLikelihood T t f zeta x * (condEdgeRatio T t zeta i x * diffXY i h x y) := by
        simp_rw [hterm]
    _ = terminalLikelihood T t f zeta x *
          ((1 / 2 : ℝ) * ∑ i : Fin n, condEdgeRatio T t zeta i x * diffXY i h x y) := by
        rw [← Finset.mul_sum]; ring

/-- Doob-transform product identity for the power-perturbation generator:
$\mathcal{B}_t(H_t^\zeta h)(x, y) = H_t^\zeta(x) \mathcal{B}_t^\zeta h(x, y)$. -/
theorem perturbGen_terminalLikelihood_mul {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ z, 0 < f z) (ht : t < T) (δbar : ℝ) (zeta : Fin n → Bool)
    (h : (Fin n → Bool) → (Fin n → Bool) → ℝ) (x y : Fin n → Bool) :
    perturbGen T t f δbar (fun u v ↦ terminalLikelihood T t f zeta u * h u v) x y =
      terminalLikelihood T t f zeta x * condPerturbGen T t f δbar zeta h x y := by
  rw [perturbGen_def, condPerturbGen_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos := (terminalLikelihood_pos hf ht zeta x).ne'
  by_cases hS : 0 < scoreCoord T t f i x
  · simp only [hS, ↓reduceIte, diffY_def]; ring
  · simp only [hS, ↓reduceIte, diffY_def, likelihoodEdgeRatio_def]
    field_simp [hpos]

/-- Combined Doob-transform product identity for `jointGen`:
$\mathcal{G}_t(H_t^\zeta h)(x, y) - h(x, y) \widetilde{\mathcal{L}}_t H_t^\zeta(x)
= H_t^\zeta(x) \mathcal{G}_t^\zeta h(x, y)$. -/
theorem jointGen_terminalLikelihood_mul {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ z, 0 < f z) (ht : t < T) (δbar : ℝ) (active : Bool) (zeta : Fin n → Bool)
    (h : (Fin n → Bool) → (Fin n → Bool) → ℝ) (x y : Fin n → Bool) :
    jointGen T t f δbar active (fun u v ↦ terminalLikelihood T t f zeta u * h u v) x y -
        h x y * revGen T t f (terminalLikelihood T t f zeta) x =
      terminalLikelihood T t f zeta x * condJointGen T t f δbar active zeta h x y := by
  cases active
  · simp [jointGen_def, condJointGen_def, syncJointGen_terminalLikelihood_mul hf ht]
  · simp only [jointGen_def, condJointGen_def, ↓reduceIte]
    have h1 := syncJointGen_terminalLikelihood_mul hf ht zeta h x y
    have h2 := perturbGen_terminalLikelihood_mul hf ht δbar zeta h x y
    linarith

/-! ### 2. Stopping-Time Measurability, Past Invariance, and Optional Stopping -/

/-- Stopping-time filtration measurability $\{\tau \le u\} \in \mathcal{F}_u$ for
`revStoppingTime` on $u \in [\theta, T_{\mathrm{o}}]$. -/
lemma measurableSet_le_revStoppingTime_Icc {n : ℕ} {T M : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ z, 0 < f z) {θ u To : ℝ} (hθu : θ ≤ u) (huTo : u ≤ To) (hToT : To ≤ T) (ℓ : ℝ) :
    MeasurableSet[revFiltration n M u] {ω | revStoppingTime T M f θ To ℓ ω ≤ u} := by
  have hθTo : θ ≤ To := hθu.trans huTo
  rcases eq_or_lt_of_le huTo with rfl | hu_lt
  · have huniv : {ω | revStoppingTime T M f θ u ℓ ω ≤ u} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun ω ↦ (revStoppingTime_bounds T M f hθTo ℓ ω).2
    rw [huniv]; exact MeasurableSet.univ
  · let τ := revStoppingTime T M f θ To ℓ
    have heq : {ω | τ ω ≤ u} = {ω | min (τ ω) u < u} ∪
        {ω | ℓ + 1 ≤ revLogDensity T u f (reverseProcess T M f u ω)} := by
      ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro hτu
        rcases eq_or_lt_of_le hτu with rfl | hlt
        · exact Or.inr (revStoppingTime_attained hf hθTo hToT ℓ ω hu_lt)
        · exact Or.inl ((min_le_left _ _).trans_lt hlt)
      · rintro (hmin | hF)
        · exact ((min_lt_iff.mp hmin).resolve_right (lt_irrefl u)).le
        · exact csInf_le ⟨θ, fun r hr ↦ by
            rcases hr with ⟨hrIcc, _⟩ | rfl <;> [exact hrIcc.1; exact hθTo]⟩
            (Or.inl ⟨⟨hθu, huTo⟩, hF⟩)
    rw [heq]
    let _ : MeasurableSpace (CubePoissonSpace n) := revFiltration n M u
    exact (measurableSet_lt (measurable_min_revStoppingTime_revFiltration T M f hθu huTo ℓ)
      measurable_const).union (measurableSet_le measurable_const
        ((Measurable.of_discrete (f := revLogDensity T u f)).comp
          (measurable_reverseProcess_revFiltration T M f u)))

/-- Any bounded stopping time $\tau \in [\theta, T_{\mathrm{o}}]$ is
$\mathcal{F}_{T_{\mathrm{o}}}$-measurable. -/
lemma measurable_of_stoppingTime {n : ℕ} {M θ To : ℝ}
    (τ : CubePoissonSpace n → ℝ) (hτ_bds : ∀ ω, θ ≤ τ ω ∧ τ ω ≤ To)
    (hτ_stop : ∀ u ∈ Set.Icc θ To, MeasurableSet[revFiltration n M u] {ω | τ ω ≤ u}) :
    @Measurable (CubePoissonSpace n) ℝ (revFiltration n M To) _ τ := by
  let _ : MeasurableSpace (CubePoissonSpace n) := revFiltration n M To
  refine measurable_of_Iic fun c ↦ ?_
  change MeasurableSet[revFiltration n M To] {ω | τ ω ≤ c}
  by_cases hcθ : c < θ
  · have hempty : {ω | τ ω ≤ c} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω (h : τ ω ≤ c) ↦ hcθ.not_ge ((hτ_bds ω).1.trans h)
    rw [hempty]; exact MeasurableSet.empty
  · by_cases hcTo : To ≤ c
    · have huniv : {ω | τ ω ≤ c} = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun ω ↦ (hτ_bds ω).2.trans hcTo
      rw [huniv]; exact MeasurableSet.univ
    · have hcIcc : c ∈ Set.Icc θ To := ⟨not_lt.mp hcθ, (not_le.mp hcTo).le⟩
      exact (revFiltration n M).mono hcIcc.2 _ (hτ_stop c hcIcc)

private lemma measurableSet_lt_of_stoppingTime {n : ℕ} {M θ t To : ℝ} (ht : t ∈ Set.Ioc θ To)
    (τ : CubePoissonSpace n → ℝ)
    (hτ_stop : ∀ u ∈ Set.Icc θ To, MeasurableSet[revFiltration n M u] {ω | τ ω ≤ u}) :
    MeasurableSet[revFiltration n M t] {ω | τ ω < t} := by
  let u : ℕ → ℝ := fun k ↦ t - (t - θ) / ((k : ℝ) + 2)
  have hu_mem : ∀ k : ℕ, u k ∈ Set.Icc θ To := fun k ↦ by
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ k by positivity]
    have hd : (t - θ) / ((k : ℝ) + 2) < t - θ := div_lt_self (sub_pos.mpr ht.1) hk
    have hd0 : 0 < (t - θ) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr ht.1) (by positivity)
    exact ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith [ht.2]⟩
  have hu_le : ∀ k : ℕ, u k ≤ t := fun k ↦ by
    have hd0 : 0 ≤ (t - θ) / ((k : ℝ) + 2) := div_nonneg (sub_nonneg.mpr ht.1.le) (by positivity)
    dsimp only [u]; linarith
  have hu_lt : ∀ k : ℕ, u k < t := fun k ↦ by
    have hd0 : 0 < (t - θ) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr ht.1) (by positivity)
    dsimp only [u]; linarith
  have heq : {ω | τ ω < t} = ⋃ k : ℕ, {ω | τ ω ≤ u k} := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hlt) (sub_pos.mpr ht.1))
      refine ⟨k, ?_⟩
      have h1 : (t - θ) / ((k : ℝ) + 2) ≤ (t - θ) / ((k : ℝ) + 1) :=
        div_le_div_of_nonneg_left (sub_pos.mpr ht.1).le (by positivity) (by linarith)
      have h2 : (t - θ) / ((k : ℝ) + 1) < t - τ ω := by
        rw [div_eq_mul_one_div, mul_comm, ← lt_div_iff₀ (sub_pos.mpr ht.1)]; exact hk
      dsimp only [u]; linarith
    · rintro ⟨k, hk⟩; exact hk.trans_lt (hu_lt k)
  rw [heq]
  exact @MeasurableSet.iUnion _ _ (revFiltration n M t) _ _ fun k ↦
    (revFiltration n M).mono (hu_le k) _ (hτ_stop (u k) (hu_mem k))

/-- Left-continuous indicator $\mathbf{1}_{\{\tau_1 < t \le \tau_2\}} w$ is
$\mathcal{F}_t$-measurable when $\mathbf{1}_{\{\tau_1 \le u\}} w$ is $\mathcal{F}_u$-measurable
for all $u \in [\theta, T_{\mathrm{o}}]$. -/
lemma measurable_indicator_lt_le_of_adapt {n : ℕ} {M θ t To : ℝ} (ht : t ∈ Set.Ioc θ To)
    (τ₁ τ₂ : CubePoissonSpace n → ℝ)
    (hτ₂_stop : ∀ u ∈ Set.Icc θ To, MeasurableSet[revFiltration n M u] {ω | τ₂ ω ≤ u})
    (w : CubePoissonSpace n → ℝ)
    (hw_adapt : ∀ u ∈ Set.Icc θ To,
      @Measurable (CubePoissonSpace n) ℝ (revFiltration n M u) _
        (fun ω ↦ if τ₁ ω ≤ u then w ω else 0)) :
    @Measurable (CubePoissonSpace n) ℝ (revFiltration n M t) _
      (fun ω ↦ if τ₁ ω < t ∧ t ≤ τ₂ ω then w ω else 0) := by
  let _ : MeasurableSpace (CubePoissonSpace n) := revFiltration n M t
  let u : ℕ → ℝ := fun k ↦ t - (t - θ) / ((k : ℝ) + 2)
  have hu_mem : ∀ k : ℕ, u k ∈ Set.Icc θ To := fun k ↦ by
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ k by positivity]
    have hd : (t - θ) / ((k : ℝ) + 2) < t - θ := div_lt_self (sub_pos.mpr ht.1) hk
    have hd0 : 0 < (t - θ) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr ht.1) (by positivity)
    exact ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith [ht.2]⟩
  have hu_le : ∀ k : ℕ, u k ≤ t := fun k ↦ by
    have hd0 : 0 ≤ (t - θ) / ((k : ℝ) + 2) := div_nonneg (sub_nonneg.mpr ht.1.le) (by positivity)
    dsimp only [u]; linarith
  have hw_lt : @Measurable (CubePoissonSpace n) ℝ (revFiltration n M t) _
      (fun ω ↦ if τ₁ ω < t then w ω else 0) := by
    refine measurable_of_tendsto_metrizable
      (fun k ↦ (hw_adapt (u k) (hu_mem k)).mono ((revFiltration n M).mono (hu_le k)) le_rfl)
      (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases hlt : τ₁ ω < t
    · simp only [hlt, ↓reduceIte]
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hlt) (sub_pos.mpr ht.1))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
      have h1 : (t - θ) / ((k : ℝ) + 2) ≤ (t - θ) / ((K : ℝ) + 1) :=
        div_le_div_of_nonneg_left (sub_pos.mpr ht.1).le (by positivity)
          (by exact_mod_cast (by omega : K + 1 ≤ k + 2))
      have h2 : (t - θ) / ((K : ℝ) + 1) < t - τ₁ ω := by
        rw [div_eq_mul_one_div, mul_comm, ← lt_div_iff₀ (sub_pos.mpr ht.1)]; exact hK
      have hτu : τ₁ ω ≤ u k := by dsimp only [u]; linarith
      simp [hτu]
    · simp only [hlt, ↓reduceIte]
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun k _ ↦ ?_⟩)
      have hnot : ¬ τ₁ ω ≤ u k := fun hle ↦ hlt (hle.trans_lt (by
        have hd0 : 0 < (t - θ) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr ht.1) (by positivity)
        dsimp only [u]; linarith))
      simp [hnot]
  have hle_set : MeasurableSet[revFiltration n M t] {ω | t ≤ τ₂ ω} := by
    have heq : {ω | t ≤ τ₂ ω} = {ω | τ₂ ω < t}ᶜ := by ext ω; simp
    rw [heq]; exact (measurableSet_lt_of_stoppingTime ht τ₂ hτ₂_stop).compl
  have heq : (fun ω ↦ if τ₁ ω < t ∧ t ≤ τ₂ ω then w ω else 0) =
      fun ω ↦ if t ≤ τ₂ ω then (if τ₁ ω < t then w ω else 0) else 0 := by
    ext ω; by_cases h1 : τ₁ ω < t <;> by_cases h2 : t ≤ τ₂ ω <;> simp [h1, h2]
  rw [heq]
  exact Measurable.ite hle_set hw_lt measurable_const

/-- Inserting a Poisson point after $\tau(\omega)$ leaves a stopping time $\tau(\omega)$
unchanged. -/
lemma stoppingTime_eq_of_insertPt_of_lt {n : ℕ} {M θ To s : ℝ}
    (τ : CubePoissonSpace n → ℝ) (hτ_bds : ∀ ω, θ ≤ τ ω ∧ τ ω ≤ To)
    (hτ_stop : ∀ u ∈ Set.Icc θ To, MeasurableSet[revFiltration n M u] {ω | τ ω ≤ u})
    (i : Fin n) (z : ℝ) (ω : CubePoissonSpace n) (hτs : τ ω < s) :
    τ (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) = τ ω := by
  let ω' : CubePoissonSpace n := (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z)))
  have hle₁ : τ ω' ≤ τ ω :=
    (mem_of_revFiltration_insertPt hτs (hτ_stop (τ ω) (hτ_bds ω)) i z ω).mpr (le_rfl : τ ω ≤ τ ω)
  have hτ's : τ ω' < s := hle₁.trans_lt hτs
  have hle₂ : τ ω ≤ τ ω' :=
    (mem_of_revFiltration_insertPt hτ's (hτ_stop (τ ω') (hτ_bds ω')) i z ω).mp
      (le_rfl : τ ω' ≤ τ ω')
  exact le_antisymm hle₁ hle₂

/-- Equivalence $s \le \tau(\omega') \leftrightarrow s \le \tau(\omega)$ under insertion of a
Poisson point at $(s, z)$. -/
lemma stoppingTime_past_iff {n : ℕ} {M θ To s : ℝ}
    (τ : CubePoissonSpace n → ℝ) (hτ_bds : ∀ ω, θ ≤ τ ω ∧ τ ω ≤ To)
    (hτ_stop : ∀ u ∈ Set.Icc θ To, MeasurableSet[revFiltration n M u] {ω | τ ω ≤ u})
    (i : Fin n) (z : ℝ) (ω : CubePoissonSpace n) :
    s ≤ τ (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) ↔ s ≤ τ ω := by
  let ω' : CubePoissonSpace n := (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z)))
  rw [← not_lt, ← not_lt]
  refine not_congr ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have hle : τ ω ≤ τ ω' :=
      (mem_of_revFiltration_insertPt hlt (hτ_stop (τ ω') (hτ_bds ω')) i z ω).mp
        (le_rfl : τ ω' ≤ τ ω')
    exact hle.trans_lt hlt
  · rwa [stoppingTime_eq_of_insertPt_of_lt τ hτ_bds hτ_stop i z ω hlt]

/-- Past-invariance of an adapted weight $w$ upon inserting a Poisson point after
$\tau_1(\omega)$. -/
lemma weight_eq_of_insertPt_of_lt {n : ℕ} {M θ To s : ℝ} (hθTo : θ ≤ To)
    (τ₁ : CubePoissonSpace n → ℝ) (hτ₁_bds : ∀ ω, θ ≤ τ₁ ω ∧ τ₁ ω ≤ To)
    (hτ₁_stop : ∀ u ∈ Set.Icc θ To, MeasurableSet[revFiltration n M u] {ω | τ₁ ω ≤ u})
    (w : CubePoissonSpace n → ℝ)
    (hw_adapt : ∀ u ∈ Set.Icc θ To,
      @Measurable (CubePoissonSpace n) ℝ (revFiltration n M u) _
        (fun ω ↦ if τ₁ ω ≤ u then w ω else 0))
    (i : Fin n) (z : ℝ) (ω : CubePoissonSpace n) (hτs : τ₁ ω < s) :
    w (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) = w ω := by
  let ω' : CubePoissonSpace n := (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z)))
  have hτ_eq : τ₁ ω' = τ₁ ω :=
    stoppingTime_eq_of_insertPt_of_lt τ₁ hτ₁_bds hτ₁_stop i z ω hτs
  by_cases hsTo : To < s
  · have hw_To : @Measurable (CubePoissonSpace n) ℝ (revFiltration n M To) _ w := by
      convert hw_adapt To ⟨hθTo, le_rfl⟩ using 1
      ext η; simp [(hτ₁_bds η).2]
    exact (mem_of_revFiltration_insertPt hsTo (hw_To (measurableSet_singleton (w ω))) i z ω).mpr
      rfl
  · let u : ℝ := (τ₁ ω + s) / 2
    have hu_mem : u ∈ Set.Icc θ To := by
      dsimp only [u]
      exact ⟨by linarith [(hτ₁_bds ω).1, hτs], by linarith [(hτ₁_bds ω).2, not_lt.mp hsTo]⟩
    have hus : u < s := by dsimp only [u]; linarith
    have hτu : τ₁ ω ≤ u := by dsimp only [u]; linarith
    have hτ'u : τ₁ ω' ≤ u := hτ_eq ▸ hτu
    let gu : CubePoissonSpace n → ℝ := fun η ↦ if τ₁ η ≤ u then w η else 0
    have hmem : ω ∈ gu ⁻¹' {w ω} := by simp [gu, hτu]
    have hmem' : ω' ∈ gu ⁻¹' {w ω} :=
      (mem_of_revFiltration_insertPt hus
        ((hw_adapt u hu_mem) (measurableSet_singleton (w ω))) i z ω).mpr hmem
    simpa [gu, hτ'u] using hmem'

/-- Past-invariance of `coupledPairProcess` under inserting a Poisson point at time $s > r$. -/
lemma coupledPairProcess_eq_of_insertPt_of_lt {n : ℕ} (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) {θ To : ℝ} (hθTo : θ ≤ To) (ℓ δbar : ℝ)
    (xθ : CubePoissonSpace n → Fin n → Bool)
    (hxθ_meas : @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M θ) _ xθ)
    {r s : ℝ} (hθr : θ ≤ r) (hrs : r < s) (hrTo : r ≤ To) (i : Fin n) (z : ℝ)
    (ω : CubePoissonSpace n) :
    coupledPairProcess T M f θ To ℓ δbar xθ r
        (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) =
      coupledPairProcess T M f θ To ℓ δbar xθ r ω := by
  have hθs : θ < s := hθr.trans_lt hrs
  rw [coupledPairProcess_def, coupledPairProcess_def]
  refine jumpFoldLe_eq_of_insertPt_gt T M _ _ hrs i z ω ?_ ?_
  · ext1
    · exact reverseProcess_eq_of_insertPt_gt T M f hθs i z ω
    · exact (mem_of_revFiltration_insertPt hθs
        (hxθ_meas (measurableSet_singleton (xθ ω))) i z ω).mpr rfl
  · intro j s' z' y hs'r
    rw [coupledPairStep_def, coupledPairStep_def]
    by_cases hs'θ : s' ≤ θ
    · simp [hs'θ]
    · simp only [hs'θ, ↓reduceIte]
      have hs'To : s' ≤ To := hs'r.trans hrTo
      have hs's : s' < s := hs'r.trans_lt hrs
      have hiff : s' ≤ revStoppingTime T M f θ To ℓ
            (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) ↔
          s' ≤ revStoppingTime T M f θ To ℓ ω := by
        rw [← not_lt, ← not_lt]; refine not_congr ?_
        rw [revStoppingTime_lt_iff T M f hθTo hs'To, revStoppingTime_lt_iff T M f hθTo hs'To]
        exact exists_congr fun q ↦ and_congr_right fun hq ↦ by
          rw [reverseProcess_eq_of_insertPt_gt T M f (hq.2.trans hs's)]
      simp only [revStep_def, coupledStep_def, hiff]

/-- Jointly measurable evaluation $g(\tau(\omega), Z(\tau(\omega), \omega))$ along a stopping
time $\tau \in [\theta, T_{\mathrm{o}}]$ when $g(\cdot, y)$ is continuous on
$[\theta, T_{\mathrm{o}}]$. -/
lemma measurable_stopped_eval {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {θ To : ℝ} (τ : Ω → ℝ)
    (hτ_meas : Measurable τ) (hτ_bds : ∀ ω, θ ≤ τ ω ∧ τ ω ≤ To) (Z : ℝ → Ω → α)
    (hZ_meas : Measurable (fun p : ℝ × Ω ↦ Z p.1 p.2)) (g : ℝ → α → ℝ)
    (hg_cont : ∀ y : α, ContinuousOn (fun s ↦ g s y) (Set.Icc θ To)) :
    Measurable (fun ω ↦ g (τ ω) (Z (τ ω) ω)) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hZτ : Measurable (fun ω ↦ Z (τ ω) ω) := hZ_meas.comp (hτ_meas.prodMk measurable_id)
  rw [show (fun ω ↦ g (τ ω) (Z (τ ω) ω)) = fun ω ↦ ∑ y : α,
      if Z (τ ω) ω = y then (if τ ω ∈ Set.Icc θ To then g (τ ω) y else 0) else 0 from
    funext fun ω ↦ by simp [hτ_bds ω]]
  exact Finset.measurable_sum Finset.univ fun y _ ↦ Measurable.ite
    (measurableSet_eq_fun hZτ measurable_const)
    ((measurable_clamp_Icc θ To g hg_cont).comp (hτ_meas.prodMk measurable_const)) measurable_const

private lemma measurable_coupledPairStep_aux {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ To : ℝ} (hθTo : θ ≤ To) (ℓ δbar : ℝ) :
    Measurable (fun q : CubePoissonSpace n × Fin n × ℝ × ℝ ×
        ((Fin n → Bool) × (Fin n → Bool)) ↦
      coupledPairStep T M f θ To ℓ δbar q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  classical
  let Q := CubePoissonSpace n × Fin n × ℝ × ℝ × ((Fin n → Bool) × (Fin n → Bool))
  have hτ_meas := measurable_revStoppingTime T M f hθTo ℓ
  have hm_ω : Measurable (fun q : Q ↦ q.1) := measurable_fst
  have hm_i : Measurable (fun q : Q ↦ q.2.1) := measurable_fst.comp measurable_snd
  have hm_s : Measurable (fun q : Q ↦ q.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hm_z : Measurable (fun q : Q ↦ q.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hm_u : Measurable (fun q : Q ↦ q.2.2.2.2.1) := measurable_fst.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hm_v : Measurable (fun q : Q ↦ q.2.2.2.2.2) := measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have h1 := (measurable_revStep T f).comp (hm_ω.prodMk (hm_i.prodMk (hm_s.prodMk
    (hm_z.prodMk hm_u))))
  have hbr_m : ∀ active : Bool, Measurable (fun q : Q ↦
      coupledStep T f δbar active q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) :=
    fun active ↦ by
      have hrate := measurable_coordRate (fun i s x ↦ coupledJumpRate T s f δbar active i x)
        fun i x ↦ by
          simp only [coupledJumpRate_def, edgeRatio_def, powerSplitCoeff_def, scoreCoord_def]
          have her : Measurable (fun s : ℝ ↦
              heatFlow (T - s) f (flipCoord x i) / heatFlow (T - s) f x) :=
            (continuous_heatFlow_sub T f (flipCoord x i)).measurable.div
              (continuous_heatFlow_sub T f x).measurable
          refine (her.div_const 2).add ?_
          cases active
          · simp [measurable_const]
          · have hpr_m : Measurable (powerSplitRatio δbar) := by
              rw [show powerSplitRatio δbar = fun y ↦ if y < 1 then (1 - y ^ δbar) / (1 - y)
                  else if y = 1 then δbar else (y - y ^ (1 - δbar)) / (y - 1) from
                funext fun y ↦ powerSplitRatio_def δbar y]
              exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
                ((measurable_const.sub (measurable_id.pow_const δbar)).div
                  (measurable_const.sub measurable_id))
                (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
                  measurable_const
                  ((measurable_id.sub (measurable_id.pow_const (1 - δbar))).div
                    (measurable_id.sub measurable_const)))
            exact (hpr_m.comp her).mul ((measurable_const.sub her).div_const 2)
      have hm_rate : Measurable (fun q : Q ↦
          coupledJumpRate T q.2.2.1 f δbar active q.2.1 q.2.2.2.2.1) := by
        change Measurable (fun q : Q ↦ (fun q' : CubePoissonSpace n × Fin n × ℝ × ℝ ×
            (Fin n → Bool) ↦ coupledJumpRate T q'.2.2.1 f δbar active q'.2.1 q'.2.2.2.2)
          (q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1))
        exact hrate.comp (hm_ω.prodMk (hm_i.prodMk (hm_s.prodMk (hm_z.prodMk hm_u))))
      exact Measurable.ite (measurableSet_le hm_z hm_rate)
        ((Measurable.of_discrete (f := Function.uncurry (flipCoord (n := n)))).comp
          (hm_v.prodMk hm_i)) hm_v
  have heq : (fun q : Q ↦ coupledPairStep T M f θ To ℓ δbar q.1 q.2.1 q.2.2.1 q.2.2.2.1
      q.2.2.2.2) = fun q ↦ if q.2.2.1 ≤ θ then (q.2.2.2.2.1, q.2.2.2.2.2) else
        (revStep T f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1,
          if q.2.2.1 ≤ revStoppingTime T M f θ To ℓ q.1 then
            coupledStep T f δbar true q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2
          else
            coupledStep T f δbar false q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) := by
    ext q : 1; rw [coupledPairStep_def]
    by_cases hθ : q.2.2.1 ≤ θ <;> by_cases hτs : q.2.2.1 ≤ revStoppingTime T M f θ To ℓ q.1 <;>
      simp [hθ, hτs]
  rw [heq]
  exact Measurable.ite (measurableSet_le hm_s measurable_const) (hm_u.prodMk hm_v)
    (h1.prodMk (Measurable.ite (measurableSet_le hm_s (hτ_meas.comp hm_ω))
      (hbr_m true) (hbr_m false)))

/-- Joint product measurability of the left-limit process `coupledPairProcessPre`. -/
lemma measurable_coupledPairProcessPre {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ To : ℝ} (hθTo : θ ≤ To) (ℓ δbar : ℝ) (xθ : CubePoissonSpace n → Fin n → Bool)
    (hxθ_meas : @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M θ) _ xθ) :
    Measurable (fun p : ℝ × CubePoissonSpace n ↦
      coupledPairProcessPre T M f θ To ℓ δbar xθ p.1 p.2) :=
  measurable_jumpFoldLt T M _ _
    (((measurable_reverseProcess_revFiltration T M f θ).mono (revSigma_le n M θ) le_rfl).prodMk
      (hxθ_meas.mono (revSigma_le n M θ) le_rfl))
    (measurable_coupledPairStep_aux T M f hθTo ℓ δbar)

/-- For every $\omega$, the left-limit pair `coupledPairProcessPre` agrees Lebesgue-a.e. with
`coupledPairProcess`. -/
lemma coupledPairProcessPre_eq_ae_time {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ To ℓ δbar : ℝ) (xθ : CubePoissonSpace n → Fin n → Bool) (ω : CubePoissonSpace n) :
    ∀ᵐ t ∂volume, coupledPairProcessPre T M f θ To ℓ δbar xθ t ω =
      coupledPairProcess T M f θ To ℓ δbar xθ t ω := by
  let S : Set ℝ := ↑((taggedJumpPoints T M ω).image fun p ↦ (ofLex p).1)
  have hS : volume S = 0 := (Finset.finite_toSet _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hS] with t ht
  have hno : ∀ p ∈ taggedJumpPoints T M ω, (ofLex p).1 ≠ t := fun p hp hpt ↦
    ht (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hp, hpt⟩))
  have hfilt : ((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 < t) =
      ((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 ≤ t) := by
    ext p; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hp, hlt⟩ ↦ ⟨hp, hlt.le⟩,
      fun ⟨hp, hle⟩ ↦ ⟨hp, lt_of_le_of_ne hle (hno p hp)⟩⟩
  rw [coupledPairProcessPre_def, coupledPairProcess_def, jumpFoldLt_def, jumpFoldLe_def, hfilt]

/-- Optional stopping identity for the terminal-likelihood martingale $H_t^\zeta(V_t)$ on
$[\tau, T]$: for any stopping time $\tau \in [\theta, T]$ and bounded predictable-after-$\tau$
weight $Y$, $\mathbb{E}[Y \mathbf{1}_{\{V_T = \zeta\}}] = \mathbb{E}[Y H_\tau^\zeta(V_\tau)]$. -/
theorem optionalStopping_terminalLikelihood {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {T M θ : ℝ} (hθ0 : 0 ≤ θ) (hM : 0 < M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (hM_rate : ∀ t ∈ Set.Icc θ T, ∀ i x, revJumpRate T t f i x ≤ M)
    (zeta : Fin n → Bool) (τ : CubePoissonSpace n → ℝ)
    (hτ_bds : ∀ ω, θ ≤ τ ω ∧ τ ω ≤ T)
    (hτ_stop : ∀ u ∈ Set.Icc θ T, MeasurableSet[revFiltration n M u] {ω | τ ω ≤ u})
    (Y : CubePoissonSpace n → ℝ) (hY_meas : Measurable Y)
    (hY_bdd : ∃ C_Y, ∀ ω, |Y ω| ≤ C_Y)
    (hY_past : ∀ i s z ω, s ∈ Set.Ioc θ T → z ∈ Set.Ioc 0 M → τ ω < s →
      Y (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) = Y ω) :
    ∫ ω in {ω | reverseProcess T M f T ω = zeta}, Y ω ∂(cubePoissonMeasure μ₀ T M) =
      ∫ ω, Y ω * terminalLikelihood T (τ ω) f zeta (reverseProcess T M f (τ ω) ω)
        ∂(cubePoissonMeasure μ₀ T M) := by
  let μ := cubePoissonMeasure μ₀ T M
  let Eζ : Set (CubePoissonSpace n) := {ω | reverseProcess T M f T ω = zeta}
  have hτ_meas : Measurable τ :=
    (measurable_of_stoppingTime τ hτ_bds hτ_stop).mono (revSigma_le n M T) le_rfl
  have hVT_meas : Measurable (reverseProcess T M f T) :=
    (measurable_reverseProcess_revFiltration T M f T).mono (revSigma_le n M T) le_rfl
  have hEζ_m : MeasurableSet Eζ := hVT_meas (measurableSet_singleton zeta)
  have hH_cont : ∀ y, ContinuousOn (fun s ↦ terminalLikelihood T s f zeta y) (Set.Icc θ T) :=
    fun y ↦ continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr
      fun ⟨s, hs⟩ ↦
        (hasDerivAt_terminalLikelihood_add_revGen hf hs.2 zeta y).continuousAt.comp_of_eq
          continuousAt_subtype_val rfl)
  have hH'_cont : ∀ y, ContinuousOn
      (fun t ↦ -(revGen T t f (terminalLikelihood T t f zeta) y)) (Set.Icc θ T) :=
    fun y ↦ ContinuousOn.neg <| continuousOn_iff_continuous_domRestrict.mpr <| by
      simp only [revGen_def]
      have hcont_H : ∀ x, Continuous (fun s : Set.Icc θ T ↦ terminalLikelihood T s.1 f zeta x) :=
        fun x ↦ continuous_iff_continuousAt.mpr fun ⟨s, hs⟩ ↦
          (hasDerivAt_terminalLikelihood_add_revGen hf hs.2 zeta x).continuousAt.comp_of_eq
            continuousAt_subtype_val rfl
      exact continuous_const.mul (continuous_sum_univ_cgc Finset.univ _ fun i _ ↦
        (continuous_edgeRatio_subtype le_rfl hf i y).mul
          ((hcont_H (flipCoord y i)).sub (hcont_H y)))
  have hdyn := dynkin_jumpFold_between μ₀ hθ0 le_rfl hM (fun ω ↦ ω.1) (revStep T f)
    measurable_fst (measurable_revStep T f) (fun _ _ _ _ _ _ ↦ rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ rfl) τ (fun _ ↦ T)
    (fun ω ↦ ⟨(hτ_bds ω).1, (hτ_bds ω).2, le_rfl⟩) hτ_meas measurable_const
    (fun i s z ω _ _ ↦ ⟨stoppingTime_past_iff τ hτ_bds hτ_stop i z ω, Iff.rfl⟩)
    Y hY_meas hY_bdd (fun i s z ω hs hz hτs _ ↦ hY_past i s z ω hs hz hτs)
    (fun s y ↦ terminalLikelihood T s f zeta y)
    (fun t y ↦ -(revGen T t f (terminalLikelihood T t f zeta) y))
    (fun y t ht ↦ hasDerivAt_terminalLikelihood_add_revGen hf ht.2 zeta y) hH'_cont
  have hzero : ∫ t in Set.Ioc θ T, ∫ ω, (if τ ω < t ∧ t ≤ T then
      Y ω * (-(revGen T t f (terminalLikelihood T t f zeta) (jumpFoldLt T M (fun ω ↦ ω.1)
        (revStep T f) t ω)) + ∑ i : Fin n, ∫ z in Set.Ioc 0 M,
        (terminalLikelihood T t f zeta (revStep T f ω i t z
          (jumpFoldLt T M (fun ω ↦ ω.1) (revStep T f) t ω)) -
          terminalLikelihood T t f zeta (jumpFoldLt T M (fun ω ↦ ω.1) (revStep T f) t ω)))
      else 0) ∂μ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
      integral_eq_zero_of_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hcond : τ ω < t ∧ t ≤ T
    · simp only [hcond, and_self, ↓reduceIte]
      have htIcc : t ∈ Set.Icc θ T := Set.Ioc_subset_Icc_self ht
      have hM_t : ∀ i, revJumpRate T t f i (reverseProcessPre T M f t ω) ≤ M :=
        fun i ↦ hM_rate t htIcc i _
      have hj := integral_Ioc_jump_eq_jointGen hf ht.2 le_rfl zero_lt_one false
        (fun _ v ↦ terminalLikelihood T t f zeta v) (reverseProcessPre T M f t ω)
        (reverseProcessPre T M f t ω) hM_t
        (fun i ↦ by rw [coupledJumpRate_def]; simp [← revJumpRate_def, hM_t i])
      simp only [reverseProcessPre_def, coupledJumpRate_def, jointGen_def, syncJointGen_def,
        diffXY_def, Bool.false_eq_true, ↓reduceIte, add_zero] at hj ⊢
      have hsum_eq : (∑ i : Fin n, ∫ z in Set.Ioc 0 M,
            (terminalLikelihood T t f zeta (revStep T f ω i t z
              (jumpFoldLt T M (fun ω ↦ ω.1) (revStep T f) t ω)) -
              terminalLikelihood T t f zeta (jumpFoldLt T M (fun ω ↦ ω.1) (revStep T f) t ω))) =
          revGen T t f (terminalLikelihood T t f zeta)
            (jumpFoldLt T M (fun ω ↦ ω.1) (revStep T f) t ω) := by
        rw [revGen_def]
        refine Eq.trans ?_ hj
        refine Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ ?_
        rw [revStep_def]
        rw [if_congr (by rw [revJumpRate_def]) rfl rfl]
      rw [hsum_eq, neg_add_cancel, mul_zero]; rfl
    · simp [hcond]
  rw [hzero] at hdyn
  obtain ⟨C_Y, hC_Y⟩ := hY_bdd
  have hC_Y0 : 0 ≤ C_Y := (abs_nonneg _).trans (hC_Y default)
  have hHT_int : Integrable (fun ω ↦ Y ω * terminalLikelihood T T f zeta (reverseProcess T M f T ω))
      μ := by
    refine Integrable.of_bound
      ((hY_meas.mul ((Measurable.of_discrete (f := terminalLikelihood T T f zeta)).comp
        hVT_meas)).aestronglyMeasurable) C_Y (ae_of_all _ fun ω ↦ ?_)
    rw [terminalLikelihood_self T hf zeta, Real.norm_eq_abs, abs_mul]
    by_cases hω : reverseProcess T M f T ω = zeta
    · simp [hω, hC_Y ω]
    · simp [hω, hC_Y0]
  obtain ⟨C_H, hC_H⟩ := exists_bound_clamp_Icc θ T (fun s y ↦ terminalLikelihood T s f zeta y)
    hH_cont
  have hHτ_meas : Measurable (fun ω ↦
      terminalLikelihood T (τ ω) f zeta (reverseProcess T M f (τ ω) ω)) :=
    measurable_stopped_eval τ hτ_meas hτ_bds (reverseProcess T M f)
      (measurable_reverseProcess T M f) (fun s y ↦ terminalLikelihood T s f zeta y) hH_cont
  have hHτ_int : Integrable
      (fun ω ↦ Y ω * terminalLikelihood T (τ ω) f zeta (reverseProcess T M f (τ ω) ω)) μ :=
    Integrable.of_bound (hY_meas.mul hHτ_meas).aestronglyMeasurable (C_Y * C_H)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hC_Y ω)
          (by simpa [hτ_bds ω] using hC_H (τ ω) (reverseProcess T M f (τ ω) ω))
          (abs_nonneg _) hC_Y0)
  have hsub_eq : (∫ ω, (Y ω * terminalLikelihood T T f zeta (reverseProcess T M f T ω) -
      Y ω * terminalLikelihood T (τ ω) f zeta (reverseProcess T M f (τ ω) ω)) ∂μ) = 0 := by
    convert hdyn using 2; ext ω; simp only [reverseProcess_def]; ring
  rw [integral_sub hHT_int hHτ_int, sub_eq_zero] at hsub_eq
  rw [← integral_indicator hEζ_m]
  refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans hsub_eq
  rw [terminalLikelihood_self T hf zeta]
  by_cases hω : reverseProcess T M f T ω = zeta
  · simp [Eζ, hω]
  · simp [Eζ, hω]

/-! ### 3. Measurability and Uniform Boundedness Helpers for `condJointGen` -/

/-- Time measurability of clamped `condJointGen` on $[\theta, T_{\mathrm{o}}]$. -/
lemma measurable_clamp_condJointGen {n : ℕ} (T θ To : ℝ) (f : (Fin n → Bool) → ℝ)
    (δbar : ℝ) (zeta : Fin n → Bool) (h : ℝ → (Fin n → Bool) × (Fin n → Bool) → ℝ)
    (hh_cont : ∀ p, ContinuousOn (fun s ↦ h s p) (Set.Icc θ To))
    (q : Bool × (Fin n → Bool) × (Fin n → Bool)) :
    Measurable (fun t : ℝ ↦ if t ∈ Set.Icc θ To then
      condJointGen T t f δbar q.1 zeta (fun u v ↦ h t (u, v)) q.2.1 q.2.2 else 0) := by
  have hm_h : ∀ u v : Fin n → Bool, Measurable (fun t : ℝ ↦ if t ∈ Set.Icc θ To then h t (u, v)
      else 0) := fun u v ↦ (measurable_clamp_Icc θ To h hh_cont).comp
    (measurable_id.prodMk measurable_const)
  have hm_diffXY : ∀ i x y, Measurable (fun t : ℝ ↦ if t ∈ Set.Icc θ To then
      diffXY i (fun u v ↦ h t (u, v)) x y else 0) := fun i x y ↦ by
    rw [show (fun t : ℝ ↦ if t ∈ Set.Icc θ To then diffXY i (fun u v ↦ h t (u, v)) x y else 0) =
        fun t ↦ (if t ∈ Set.Icc θ To then h t (flipCoord x i, flipCoord y i) else 0) -
          (if t ∈ Set.Icc θ To then h t (x, y) else 0) from funext fun t ↦ by
      by_cases ht : t ∈ Set.Icc θ To <;> simp [ht, diffXY_def]]
    exact (hm_h _ _).sub (hm_h _ _)
  have hm_diffY : ∀ i x y, Measurable (fun t : ℝ ↦ if t ∈ Set.Icc θ To then
      diffY i (fun u v ↦ h t (u, v)) x y else 0) := fun i x y ↦ by
    rw [show (fun t : ℝ ↦ if t ∈ Set.Icc θ To then diffY i (fun u v ↦ h t (u, v)) x y else 0) =
        fun t ↦ (if t ∈ Set.Icc θ To then h t (x, flipCoord y i) else 0) -
          (if t ∈ Set.Icc θ To then h t (x, y) else 0) from funext fun t ↦ by
      by_cases ht : t ∈ Set.Icc θ To <;> simp [ht, diffY_def]]
    exact (hm_h _ _).sub (hm_h _ _)
  have hm_sc : ∀ i x, Measurable (fun t : ℝ ↦ scoreCoord T t f i x) := fun i x ↦ by
    simp only [scoreCoord_def, edgeRatio_def]
    exact (measurable_const.sub ((continuous_heatFlow_sub T f (flipCoord x i)).measurable.div
      (continuous_heatFlow_sub T f x).measurable)).div_const 2
  have hm_pr : ∀ i x, Measurable (fun t : ℝ ↦ powerSplitCoeff T t f δbar i x) := fun i x ↦ by
    simp only [powerSplitCoeff_def, edgeRatio_def]
    have hpr : Measurable (powerSplitRatio δbar) := by
      rw [show powerSplitRatio δbar = fun y ↦ if y < 1 then (1 - y ^ δbar) / (1 - y)
          else if y = 1 then δbar else (y - y ^ (1 - δbar)) / (y - 1) from
        funext fun y ↦ powerSplitRatio_def δbar y]
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
        ((measurable_const.sub (measurable_id.pow_const δbar)).div
          (measurable_const.sub measurable_id))
        (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
          measurable_const
          ((measurable_id.sub (measurable_id.pow_const (1 - δbar))).div
            (measurable_id.sub measurable_const)))
    exact hpr.comp ((continuous_heatFlow_sub T f (flipCoord x i)).measurable.div
      (continuous_heatFlow_sub T f x).measurable)
  have hm_exp : Measurable (fun t : ℝ ↦ Real.exp (-(T - t))) :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).measurable
  have hm_ce : ∀ i x, Measurable (fun t : ℝ ↦ condEdgeRatio T t zeta i x) := fun i x ↦ by
    simp only [condEdgeRatio_def]
    exact (measurable_const.sub ((hm_exp.mul measurable_const).mul measurable_const)).div
      (measurable_const.add ((hm_exp.mul measurable_const).mul measurable_const))
  have hm_tl : ∀ x, Measurable (fun t : ℝ ↦ terminalLikelihood T t f zeta x) := fun x ↦ by
    simp only [terminalLikelihood_def, BooleanFunction.noiseKernel_def]
    have hker : Measurable (fun t : ℝ ↦ ∏ i : Fin n,
        (1 + Real.exp (-(T - t)) * boolSign (x i) * boolSign (zeta i)) / 2) :=
      Finset.measurable_prod Finset.univ fun i _ ↦
        (measurable_const.add ((hm_exp.mul measurable_const).mul measurable_const)).div_const 2
    exact (measurable_const.mul hker).div (continuous_heatFlow_sub T f x).measurable
  have hm_lr : ∀ i x, Measurable (fun t : ℝ ↦ likelihoodEdgeRatio T t f zeta i x) :=
    fun i x ↦ (hm_tl (flipCoord x i)).div (hm_tl x)
  have hm_sync : Measurable (fun t : ℝ ↦ if t ∈ Set.Icc θ To then
      condSyncGen T t zeta (fun u v ↦ h t (u, v)) q.2.1 q.2.2 else 0) := by
    rw [show (fun t : ℝ ↦ if t ∈ Set.Icc θ To then
          condSyncGen T t zeta (fun u v ↦ h t (u, v)) q.2.1 q.2.2 else 0) =
        fun t ↦ (1 / 2 : ℝ) * ∑ i : Fin n, condEdgeRatio T t zeta i q.2.1 *
          (if t ∈ Set.Icc θ To then diffXY i (fun u v ↦ h t (u, v)) q.2.1 q.2.2 else 0) from
      funext fun t ↦ by by_cases ht : t ∈ Set.Icc θ To <;> simp [ht, condSyncGen_def]]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (hm_ce i q.2.1).mul (hm_diffXY i q.2.1 q.2.2))
  have hm_pert : Measurable (fun t : ℝ ↦ if t ∈ Set.Icc θ To then
      condPerturbGen T t f δbar zeta (fun u v ↦ h t (u, v)) q.2.1 q.2.2 else 0) := by
    rw [show (fun t : ℝ ↦ if t ∈ Set.Icc θ To then
          condPerturbGen T t f δbar zeta (fun u v ↦ h t (u, v)) q.2.1 q.2.2 else 0) =
        fun t ↦ ∑ i : Fin n, powerSplitCoeff T t f δbar i q.2.1 * scoreCoord T t f i q.2.1 *
          (if 0 < scoreCoord T t f i q.2.1 then
            (if t ∈ Set.Icc θ To then diffY i (fun u v ↦ h t (u, v)) q.2.1 q.2.2 else 0)
           else likelihoodEdgeRatio T t f zeta i q.2.1 *
            (if t ∈ Set.Icc θ To then
              diffY i (fun u v ↦ h t (u, v)) (flipCoord q.2.1 i) q.2.2 else 0)) from
      funext fun t ↦ by by_cases ht : t ∈ Set.Icc θ To <;> simp [ht, condPerturbGen_def]]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      ((hm_pr i q.2.1).mul (hm_sc i q.2.1)).mul (Measurable.ite
        (measurableSet_lt measurable_const (hm_sc i q.2.1))
        (hm_diffY i q.2.1 q.2.2) ((hm_lr i q.2.1).mul (hm_diffY i (flipCoord q.2.1 i) q.2.2)))
  rw [show (fun t : ℝ ↦ if t ∈ Set.Icc θ To then
        condJointGen T t f δbar q.1 zeta (fun u v ↦ h t (u, v)) q.2.1 q.2.2 else 0) =
      fun t ↦ (if t ∈ Set.Icc θ To then
          condSyncGen T t zeta (fun u v ↦ h t (u, v)) q.2.1 q.2.2 else 0) +
        if q.1 then (if t ∈ Set.Icc θ To then
          condPerturbGen T t f δbar zeta (fun u v ↦ h t (u, v)) q.2.1 q.2.2 else 0) else 0 from
    funext fun t ↦ by by_cases ht : t ∈ Set.Icc θ To <;> cases q.1 <;> simp [ht, condJointGen_def]]
  exact hm_sync.add (by cases q.1 <;> [exact measurable_const; exact hm_pert])

/-- Uniform bound on `condJointGen` over $[\theta, T_{\mathrm{o}}]$. -/
lemma exists_bound_clamp_condJointGen {n : ℕ} {a To T θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    {δbar : ℝ} (hδ0 : 0 ≤ δbar) (hδ1 : δbar < 1) (zeta : Fin n → Bool)
    (h : ℝ → (Fin n → Bool) × (Fin n → Bool) → ℝ)
    (hh_cont : ∀ p, ContinuousOn (fun s ↦ h s p) (Set.Icc θ To)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc θ To, ∀ (active : Bool) (x y : Fin n → Bool),
      |condJointGen T t f δbar active zeta (fun u v ↦ h t (u, v)) x y| ≤ C := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, le_rfl, fun _ _ active x y ↦ ?_⟩
    cases active <;> simp [condJointGen_def, condSyncGen_def, condPerturbGen_def]
  let q₀ : Fin n × (Fin n → Bool) := (⟨0, Nat.pos_of_ne_zero hn⟩, default)
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have hk0 : 0 < kappa a := zero_lt_one.trans (one_lt_kappa ha0 ha1)
  have hL0 : 0 ≤ lambdaConst a := (one_le_lambdaConst ha0 ha1).trans' zero_le_one
  obtain ⟨Ch, hCh⟩ := exists_bound_clamp_Icc θ To h hh_cont
  have hCh0 : 0 ≤ Ch := (abs_nonneg _).trans (hCh θ default)
  have htl_cont : ∀ x, ContinuousOn (fun t ↦ terminalLikelihood T t f zeta x) (Set.Icc θ To) :=
    fun x ↦ continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr
      fun ⟨t, ht⟩ ↦
        (hasDerivAt_terminalLikelihood_add_revGen hf (ht.2.trans hToT.le) zeta
          x).continuousAt.comp_of_eq continuousAt_subtype_val rfl)
  have hlr_cont : ∀ i x, ContinuousOn (fun t ↦ likelihoodEdgeRatio T t f zeta i x)
      (Set.Icc θ To) := fun i x ↦ by
    simp only [likelihoodEdgeRatio_def]
    exact (htl_cont (flipCoord x i)).div (htl_cont x) fun t ht ↦
      (terminalLikelihood_pos hf (ht.2.trans_lt hToT) zeta x).ne'
  let lr_fn : ℝ → Fin n × (Fin n → Bool) → ℝ := fun t q ↦ likelihoodEdgeRatio T t f zeta q.1 q.2
  obtain ⟨Clr, hClr⟩ := exists_bound_clamp_Icc θ To lr_fn fun q ↦ hlr_cont q.1 q.2
  have hClr0 : 0 ≤ Clr := (abs_nonneg _).trans (hClr θ q₀)
  refine ⟨(1 / 2 : ℝ) * (n * (kappa a * (2 * Ch))) +
      n * ((lambdaConst a * δbar) * ((1 / 2 : ℝ) * (1 + kappa a)) *
        max (2 * Ch) (Clr * (2 * Ch))),
    by positivity, fun t ht active x y ↦ ?_⟩
  have hh_bd : ∀ u v, |h t (u, v)| ≤ Ch := fun u v ↦ by simpa [ht] using hCh t (u, v)
  have hdiffXY : ∀ i u v, |diffXY i (fun a' b' ↦ h t (a', b')) u v| ≤ 2 * Ch := fun i u v ↦ by
    rw [diffXY_def]
    exact (abs_sub _ _).trans (by linarith [hh_bd (flipCoord u i) (flipCoord v i), hh_bd u v])
  have hdiffY : ∀ i u v, |diffY i (fun a' b' ↦ h t (a', b')) u v| ≤ 2 * Ch := fun i u v ↦ by
    rw [diffY_def]; exact (abs_sub _ _).trans (by linarith [hh_bd u (flipCoord v i), hh_bd u v])
  have hsync : |condSyncGen T t zeta (fun u v ↦ h t (u, v)) x y| ≤
      (1 / 2 : ℝ) * (n * (kappa a * (2 * Ch))) := by
    rw [condSyncGen_def, abs_mul, abs_of_nonneg (by norm_num)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
    refine (Finset.sum_le_sum (g := fun _ ↦ kappa a * (2 * Ch)) fun i _ ↦ ?_).trans
      (by simp [Finset.sum_const, nsmul_eq_mul])
    rw [abs_mul, abs_of_pos (condEdgeRatio_pos (ht.2.trans_lt hToT) zeta i x)]
    exact mul_le_mul (condEdgeRatio_mem_Icc ha0 ha1 hT ht.2 zeta i x).2 (hdiffXY i x y)
      (abs_nonneg _) hk0.le
  have hpert : |condPerturbGen T t f δbar zeta (fun u v ↦ h t (u, v)) x y| ≤
      n * ((lambdaConst a * δbar) * ((1 / 2 : ℝ) * (1 + kappa a)) *
        max (2 * Ch) (Clr * (2 * Ch))) := by
    rw [condPerturbGen_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (lambdaConst a * δbar) * ((1 / 2 : ℝ) * (1 + kappa a)) *
          max (2 * Ch) (Clr * (2 * Ch))) fun i _ ↦ ?_).trans
        (by simp [Finset.sum_const, nsmul_eq_mul]))
    rw [abs_mul, abs_mul]
    have hpr_bd : |powerSplitCoeff T t f δbar i x| ≤ lambdaConst a * δbar := by
      rw [abs_of_nonneg (powerSplitCoeff_nonneg hf (ht.2.trans hToT.le) hδ0 hδ1 i x)]
      exact powerSplitCoeff_le ha0 ha1 hT ht.2 hf hδ0 hδ1 i x
    have hsc_bd : |scoreCoord T t f i x| ≤ (1 / 2 : ℝ) * (1 + kappa a) := by
      rw [scoreCoord_def, abs_div, abs_two, div_le_iff₀ zero_lt_two]
      have he := edgeRatio_mem_Icc ha0 ha1 hT ht.2 hf i x
      have hsub : |1 - edgeRatio T t f i x| ≤ 1 + kappa a :=
        (abs_sub (1 : ℝ) (edgeRatio T t f i x)).trans (by
          rw [abs_one, abs_of_pos (edgeRatio_pos hf (ht.2.trans hToT.le) i x)]
          linarith [he.2])
      linarith
    have hif_bd : |if 0 < scoreCoord T t f i x then diffY i (fun u v ↦ h t (u, v)) x y
        else likelihoodEdgeRatio T t f zeta i x *
          diffY i (fun u v ↦ h t (u, v)) (flipCoord x i) y| ≤
        max (2 * Ch) (Clr * (2 * Ch)) := by
      split_ifs
      · exact (hdiffY i x y).trans (le_max_left _ _)
      · rw [abs_mul]
        refine (mul_le_mul (by simpa [lr_fn, ht] using hClr t (i, x))
          (hdiffY i (flipCoord x i) y) (abs_nonneg _) hClr0).trans (le_max_right _ _)
    exact mul_le_mul (mul_le_mul hpr_bd hsc_bd (abs_nonneg _) (mul_nonneg hL0 hδ0))
      hif_bd (abs_nonneg _) (mul_nonneg (mul_nonneg hL0 hδ0) (by positivity))
  rw [condJointGen_def]
  refine (abs_add_le _ _).trans (add_le_add hsync ?_)
  cases active
  · simpa using by positivity
  · simpa using hpert

/-- Joint product measurability of the clamped integrand in the conditioned Dynkin formula. -/
lemma measurable_clamp_condDynkin_rhs {n : ℕ} (T M θ To ℓ δbar : ℝ)
    (f : (Fin n → Bool) → ℝ) (zeta : Fin n → Bool)
    (τ₁ τ₂ : CubePoissonSpace n → ℝ) (hτ₁_meas : Measurable τ₁) (hτ₂_meas : Measurable τ₂)
    (w : CubePoissonSpace n → ℝ) (hw_meas : Measurable w)
    (h h' : ℝ → (Fin n → Bool) × (Fin n → Bool) → ℝ)
    (hh_cont : ∀ p, ContinuousOn (fun s ↦ h s p) (Set.Icc θ To))
    (hh'_cont : ∀ p, ContinuousOn (fun s ↦ h' s p) (Set.Icc θ To))
    (Zp : ℝ × CubePoissonSpace n → (Fin n → Bool) × (Fin n → Bool))
    (Vp : ℝ × CubePoissonSpace n → Fin n → Bool)
    (hZp : Measurable Zp) (hVp : Measurable Vp) :
    Measurable (fun p : ℝ × CubePoissonSpace n ↦
      if p.1 ∈ Set.Icc θ To then
        if τ₁ p.2 < p.1 ∧ p.1 ≤ τ₂ p.2 then
          w p.2 * (h' p.1 (Zp p) +
            condJointGen T p.1 f δbar (decide (p.1 ≤ revStoppingTime T M f θ To ℓ p.2)) zeta
              (fun u v ↦ h p.1 (u, v)) (Vp p) (Zp p).2) else 0
      else 0) := by
  by_cases hθTo : θ ≤ To
  · have hτ_stop_meas : Measurable (revStoppingTime T M f θ To ℓ) :=
      measurable_revStoppingTime T M f hθTo ℓ
    have hm_h' : Measurable (fun p : ℝ × CubePoissonSpace n ↦
        if p.1 ∈ Set.Icc θ To then h' p.1 (Zp p) else 0) := by
      rw [show (fun p : ℝ × CubePoissonSpace n ↦
          if p.1 ∈ Set.Icc θ To then h' p.1 (Zp p) else 0) = fun p ↦
          ∑ y : (Fin n → Bool) × (Fin n → Bool),
            if Zp p = y then (if p.1 ∈ Set.Icc θ To then h' p.1 y else 0) else 0 from
        funext fun p ↦ by by_cases hp : p.1 ∈ Set.Icc θ To <;> simp [hp]]
      exact Finset.measurable_sum Finset.univ fun y _ ↦ Measurable.ite
        (measurableSet_eq_fun hZp measurable_const)
        ((measurable_clamp_Icc θ To h' hh'_cont).comp (measurable_fst.prodMk measurable_const))
        measurable_const
    let Qp : ℝ × CubePoissonSpace n → Bool × (Fin n → Bool) × (Fin n → Bool) :=
      fun p ↦ (decide (p.1 ≤ revStoppingTime T M f θ To ℓ p.2), Vp p, (Zp p).2)
    have hQp_b : Measurable (fun p : ℝ × CubePoissonSpace n ↦
        decide (p.1 ≤ revStoppingTime T M f θ To ℓ p.2)) := by
      rw [show (fun p : ℝ × CubePoissonSpace n ↦
          decide (p.1 ≤ revStoppingTime T M f θ To ℓ p.2)) =
          fun p ↦ if p.1 ≤ revStoppingTime T M f θ To ℓ p.2 then true else false from
        funext fun p ↦ by by_cases hp : p.1 ≤ revStoppingTime T M f θ To ℓ p.2 <;> simp [hp]]
      exact Measurable.ite (measurableSet_le measurable_fst (hτ_stop_meas.comp measurable_snd))
        measurable_const measurable_const
    have hQp : Measurable Qp := hQp_b.prodMk (hVp.prodMk (measurable_snd.comp hZp))
    have hm_cg : Measurable (fun p : ℝ × CubePoissonSpace n ↦
        if p.1 ∈ Set.Icc θ To then
          condJointGen T p.1 f δbar (decide (p.1 ≤ revStoppingTime T M f θ To ℓ p.2)) zeta
            (fun u v ↦ h p.1 (u, v)) (Vp p) (Zp p).2 else 0) := by
      rw [show (fun p : ℝ × CubePoissonSpace n ↦ if p.1 ∈ Set.Icc θ To then
            condJointGen T p.1 f δbar (decide (p.1 ≤ revStoppingTime T M f θ To ℓ p.2)) zeta
              (fun u v ↦ h p.1 (u, v)) (Vp p) (Zp p).2 else 0) = fun p ↦
          ∑ q : Bool × (Fin n → Bool) × (Fin n → Bool),
            if Qp p = q then (if p.1 ∈ Set.Icc θ To then
              condJointGen T p.1 f δbar q.1 zeta (fun u v ↦ h p.1 (u, v)) q.2.1 q.2.2 else 0)
            else 0 from
        funext fun p ↦ by by_cases hp : p.1 ∈ Set.Icc θ To <;> simp [hp, Qp]]
      exact Finset.measurable_sum Finset.univ fun q _ ↦ Measurable.ite
        (measurableSet_eq_fun hQp measurable_const)
        ((measurable_clamp_condJointGen T θ To f δbar zeta h hh_cont q).comp measurable_fst)
        measurable_const
    rw [show (fun p : ℝ × CubePoissonSpace n ↦ if p.1 ∈ Set.Icc θ To then
          if τ₁ p.2 < p.1 ∧ p.1 ≤ τ₂ p.2 then w p.2 * (h' p.1 (Zp p) +
            condJointGen T p.1 f δbar (decide (p.1 ≤ revStoppingTime T M f θ To ℓ p.2)) zeta
              (fun u v ↦ h p.1 (u, v)) (Vp p) (Zp p).2) else 0 else 0) =
        fun p ↦ if τ₁ p.2 < p.1 ∧ p.1 ≤ τ₂ p.2 then
          w p.2 * ((if p.1 ∈ Set.Icc θ To then h' p.1 (Zp p) else 0) +
            (if p.1 ∈ Set.Icc θ To then
              condJointGen T p.1 f δbar (decide (p.1 ≤ revStoppingTime T M f θ To ℓ p.2)) zeta
                (fun u v ↦ h p.1 (u, v)) (Vp p) (Zp p).2 else 0)) else 0 from
      funext fun p ↦ by by_cases hp : p.1 ∈ Set.Icc θ To <;>
        by_cases hc : τ₁ p.2 < p.1 ∧ p.1 ≤ τ₂ p.2 <;> simp [hp, hc]]
    exact Measurable.ite ((measurableSet_lt (hτ₁_meas.comp measurable_snd) measurable_fst).inter
      (measurableSet_le measurable_fst (hτ₂_meas.comp measurable_snd)))
      ((hw_meas.comp measurable_snd).mul (hm_h'.add hm_cg)) measurable_const
  · simp only [Set.Icc_eq_empty hθTo, Set.mem_empty_iff_false, ↓reduceIte]
    exact measurable_const

/-- Normalization identity for Bochner expectation under the conditioned probability measure
`μ[|E]`. -/
lemma integral_cond_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Set Ω) (g : Ω → ℝ) :
    ∫ ω, g ω ∂(μ[|E]) = (μ.real E)⁻¹ * ∫ ω in E, g ω ∂μ := by
  change ∫ ω, g ω ∂((μ E)⁻¹ • μ.restrict E) = _
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, Measure.real_def]

end ConditionedGeneratorCalculus

end Papers.arxiv_2608_15515
