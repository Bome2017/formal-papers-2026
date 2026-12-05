module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Farzin, Yuen-Man Pun, Philipp
   Braun, Tyler Summers, Iman Shames, "Solving the Offline and Online Min-Max Problem of
   Non-smooth Submodular-Concave Functions: A Zeroth-Order Approach", arXiv:2601.21243 (v5),
   https://arxiv.org/abs/2601.21243. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_21243.OfflineZOEG
public import Papers.arxiv_2601_21243.OnlineSelector

/-!
# Online ZO-EG Convergence Theorems

Formalizes the online zeroth-order extragradient convergence results from Section 3.3 and
Appendix D of `arXiv:2601.21243v5` under standard Lean axioms:

* Diameter bound `norm_sub_le_sqrt_add_sq_of_mem_prodSetLp` ($D_z = \sqrt{n + D_y^2}$).
* Telescoping expected-gap bound `sum_one_step_expected_lovaszGap_le` for arbitrary
  prefix-measurable reference sequences `zRef k`.
* Deterministic restricted-gap theorem `th_on_restrictedGap`.
* Borel-measurable best-response selector `onlineBestResponse` (`\bar{z}_k`) factoring through
  `zoegPreMap` via `OnlineSelector`.
* Online duality-gap theorem `th_on_dualityGap` (`\label{eq:eqon1}`, with expectations outside
  `\bar{e}_0^2` and `\bar{P}_N`), `tauOnlineDualityGap = lovaszOnlineDualityGap`, and
  $O(\sqrt{N+1})$ rate theorems: `th_on_sqrt_dualityGap` (`\label{eq:eqon2}` under a
  deterministic a.s. path-length bound `\bar{P} ≥ \bar{P}_N`),
  `th_on_sqrt_dualityGap_of_bound` (general `h_2`-independent path bound `B`), and
  `th_on_sqrt_dualityGap_uncond` (explicit diameter bound `B = (3 N + 1)(n + D_y^2) + 1`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open Optimization (prodSetLp mem_prodSetLp_iff convex_prodSetLp nonempty_prodSetLp
  isComplete_prodSetLp)
open scoped BigOperators NNReal Papers.arxiv_2601_21243

namespace Papers.arxiv_2601_21243

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev ZSp (n m : ℕ) := WithLp 2 (Vec n × Vec m)
private abbrev ProdZ {n m : ℕ} (Y : Set (Vec m)) := prodSetLp (unitHypercube n) Y
private abbrev SFun (n m : ℕ) := Finset (Fin n) → Vec m → ℝ
private abbrev StepS (m : ℕ) (t : ℕ → ℕ) (k : ℕ) := ∀ i : Fin k, ZoegStepSample m (t i)
private abbrev PreDom (m : ℕ) (t : ℕ → ℕ) (k : ℕ) := StepS m t k × (Fin (t k) → Vec m)

private lemma integrable_finset_sum_r {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_r {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (by simp)) (integrable_finset_sum_r s fun j hj ↦
      hf j (Finset.mem_insert_of_mem hj)), ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma intervalIntegrable_finset_sum_r {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction with
  | empty => simp [intervalIntegrable_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_r {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (by simp))
      (intervalIntegrable_finset_sum_r s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integrable_bounded_r {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hm : Measurable g) {C : ℝ}
    (hbd : ∀ ω, |g ω| ≤ C) : Integrable g P :=
  (integrable_const C).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hbd ω)

/-! ### Diameter bound and greedy norm specialization (`D_z = √(n + D_y²)`) -/

/-- Diameter bound `‖z₁ - z₂‖ ≤ √(n + D_y²)` for `z₁, z₂ ∈ [0, 1]^n × Y` when `Y` has diameter
at most `D_y` (`\label{th:on}`, `mm_subm_conc.tex:720`). -/
theorem norm_sub_le_sqrt_add_sq_of_mem_prodSetLp {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {Dy : ℝ} (hDy : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, dist y₁ y₂ ≤ Dy)
    {z₁ z₂ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz₁ : z₁ ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (hz₂ : z₂ ∈ Optimization.prodSetLp (unitHypercube n) Y) :
    ‖z₁ - z₂‖ ≤ Real.sqrt ((n : ℝ) + Dy ^ 2) := by
  rw [mem_prodSetLp_iff] at hz₁ hz₂
  refine Real.le_sqrt_of_sq_le ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
  have hfst : ‖z₁.fst - z₂.fst‖ ^ 2 ≤ (n : ℝ) := by
    calc ‖z₁.fst - z₂.fst‖ ^ 2
        = ∑ i : Fin n, (z₁.fst i - z₂.fst i) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]; rfl
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have h1 := (mem_unitHypercube_iff.mp hz₁.1) i
          have h2 := (mem_unitHypercube_iff.mp hz₂.1) i
          nlinarith [h1.1, h1.2, h2.1, h2.2]
      _ = (n : ℝ) := by simp
  have hsnd : ‖z₁.snd - z₂.snd‖ ^ 2 ≤ Dy ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      ((dist_eq_norm z₁.snd z₂.snd).symm ▸ hDy z₁.snd hz₁.2 z₂.snd hz₂.2) 2
  exact add_le_add hfst hsnd

/-- Uniform greedy-subgradient norm bound `L_0 = min {L_{0x}, 4M}` across rounds `k ≤ N`
(`\label{th:on}`, `mm_subm_conc.tex:707`). -/
theorem norm_canonicalGreedySubgrad_le_min_online {n m : ℕ} (N : ℕ)
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ k ≤ N, IsSubmodularConcave (f k)) {L0x : ℝ≥0} {M : ℝ}
    (hlip_x : ∀ k ≤ N, ∀ y ∈ Y, LipschitzOnWith L0x (fun x ↦ lovaszKernel (f k) x y)
      (unitHypercube n))
    (hM : ∀ k ≤ N, ∀ x ∈ unitHypercube n, ∀ y ∈ Y, |lovaszKernel (f k) x y| ≤ M) :
    ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ‖canonicalGreedySubgrad (fun S ↦ f k S z.snd) z.fst‖ ≤ min (L0x : ℝ) (4 * M) :=
  fun k hk _ hz ↦ norm_canonicalGreedySubgrad_le_min_of_lovaszKernel (hf k hk) (hlip_x k hk)
    (hM k hk) hz

/-! ### Unified telescoping expected-gap bound for prefix-adapted reference sequences -/

/-- Telescoping online expected Lovász gap bound for any adapted bounded-domain reference sequence
`zRef k` factoring measurably through `zoegPreMap m (fun _ ↦ t) k` (`\label{eq:th_on1}`–`7`). -/
theorem sum_one_step_expected_lovaszGap_le {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (N : ℕ) {f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (hf : ∀ k ≤ N, IsSubmodularConcave (f k)) {L0y : ℝ≥0} {L0 : ℝ}
    (hlip : ∀ k ≤ N, IsLipschitzInSecond (f k) L0y)
    (hgreedy : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ‖canonicalGreedySubgrad (fun S ↦ f k S z.snd) z.fst‖ ≤ L0)
    {h1 h2 μ : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hμ : 0 < μ) {t : ℕ} (ht : 1 ≤ t)
    {Dy : ℝ} (hDy : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, dist y₁ y₂ ≤ Dy)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    {zRef : ℕ → (∀ _ : ℕ, ZoegStepSample m t) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hzRef_fac : ∀ k ≤ N, ∃ g : ((∀ _ : Fin k, ZoegStepSample m t) ×
        (Fin t → EuclideanSpace ℝ (Fin m))) →
        WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      Measurable g ∧ ∀ ω, zRef k ω = g (zoegPreMap m (fun _ ↦ t) k ω))
    (hzRef_mem : ∀ k ≤ N, ∀ ω, zRef k ω ∈ Optimization.prodSetLp (unitHypercube n) Y) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zHat := fun k ω ↦ (zoegOnlineStates Y hne hcomp hconv f (fun _ ↦ h1) (fun _ ↦ h2)
      μ (fun _ ↦ t) z0 ω k).2
    let Dz := Real.sqrt ((n : ℝ) + Dy ^ 2)
    ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
        ∫ ω, (lovaszKernel (f k) (zHat k ω).fst (zRef k ω).snd -
          lovaszKernel (f k) (zRef k ω).fst (zHat k ω).snd) ∂P ≤
      ((∫ ω, ‖z0 - zRef 0 ω‖ ^ 2 ∂P) +
          3 * Dz * ∫ ω, pathLength (fun k ↦ zRef k ω) N ∂P) / (2 * h2 * (N + 1 : ℝ)) +
        (h2 / 2 + h1) * (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) +
        μ * (L0y : ℝ) * Real.sqrt m := by
  dsimp only
  let P := zoegMeasure m (fun _ ↦ t)
  let z := fun k ω ↦ (zoegOnlineStates Y hne hcomp hconv f (fun _ ↦ h1) (fun _ ↦ h2)
    μ (fun _ ↦ t) z0 ω k).1
  let zHat := fun k ω ↦ (zoegOnlineStates Y hne hcomp hconv f (fun _ ↦ h1) (fun _ ↦ h2)
    μ (fun _ ↦ t) z0 ω k).2
  let Dz := Real.sqrt ((n : ℝ) + Dy ^ 2)
  let Q : ℝ := L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2
  let C : ℝ := (h2 / 2 + h1) * Q + μ * (L0y : ℝ) * Real.sqrt m
  have hDz_nn : 0 ≤ Dz := Real.sqrt_nonneg _
  have hhm_zRef : ∀ k ≤ N, Measurable (zRef k) := fun k hk ↦ by
    obtain ⟨g, hmg, hgeq⟩ := hzRef_fac k hk
    exact (show zRef k = g ∘ zoegPreMap m (fun _ ↦ t) k from funext hgeq) ▸
      hmg.comp (measurable_zoegPreMap m (fun _ ↦ t) k)
  have hm_z (j : ℕ) : Measurable (z j) :=
    (measurable_zoegOnlineStates Y hne hcomp hconv hcont (fun _ ↦ h1) (fun _ ↦ h2)
      μ (fun _ ↦ t) z0 j).fst
  have hz_mem (j : ℕ) (ω) :=
    zoegOnlineStates_fst_mem Y hne hcomp hconv f (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) hz0 ω j
  have hdist_zRef {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ N) (hk₂ : k₂ ≤ N) (ω) :
      ‖zRef k₁ ω - zRef k₂ ω‖ ≤ Dz :=
    norm_sub_le_sqrt_add_sq_of_mem_prodSetLp hDy (hzRef_mem k₁ hk₁ ω) (hzRef_mem k₂ hk₂ ω)
  have hdist_zzRef {j k : ℕ} (hk : k ≤ N) (ω) : ‖z j ω - zRef k ω‖ ≤ Dz :=
    norm_sub_le_sqrt_add_sq_of_mem_prodSetLp hDy (hz_mem j ω) (hzRef_mem k hk ω)
  have hint_err (j k : ℕ) (hk : k ≤ N) : Integrable (fun ω ↦ ‖z j ω - zRef k ω‖ ^ 2) P :=
    integrable_bounded_r (((hm_z j).sub (hhm_zRef k hk)).norm.pow_const 2) (C := Dz ^ 2) fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hdist_zzRef hk ω) 2
  have hint_step (k : ℕ) (hk : k < N) : Integrable (fun ω ↦ ‖zRef (k + 1) ω - zRef k ω‖) P :=
    integrable_bounded_r ((hhm_zRef (k + 1) hk).sub (hhm_zRef k hk.le)).norm (C := Dz) fun ω ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact hdist_zRef hk hk.le ω
  have hstep (k : ℕ) (hk : k ≤ N) :=
    one_step_expected_lovaszGap_le hne hcomp hconv hY_comp.isBounded hcont k (hf k hk) (hlip k hk)
      (hgreedy k hk) (fun _ ↦ h1) (fun _ ↦ h2) hh1 hh2 hμ (fun _ ↦ t) ht hz0
      (hzRef_fac k hk) (hzRef_mem k hk)
  let E := fun k ↦ ∫ ω, ‖z k ω - zRef k ω‖ ^ 2 ∂P
  have hdrift_lt (k : ℕ) (hk : k < N) :
      2 * h2 * ∫ ω, (lovaszKernel (f k) (zHat k ω).fst (zRef k ω).snd -
          lovaszKernel (f k) (zRef k ω).fst (zHat k ω).snd) ∂P ≤
        (E k - E (k + 1)) + 3 * Dz * ∫ ω, ‖zRef (k + 1) ω - zRef k ω‖ ∂P + 2 * h2 * C := by
    have hs := hstep k hk.le
    dsimp only at hs
    have hpt : ∀ ω, ‖z (k + 1) ω - zRef (k + 1) ω‖ ^ 2 ≤
        ‖z (k + 1) ω - zRef k ω‖ ^ 2 + 3 * Dz * ‖zRef (k + 1) ω - zRef k ω‖ := fun ω ↦ by
      let a := ‖z (k + 1) ω - zRef k ω‖
      let b := ‖zRef (k + 1) ω - zRef k ω‖
      have ha : 0 ≤ a := norm_nonneg _
      have hb : 0 ≤ b := norm_nonneg _
      have haD : a ≤ Dz := hdist_zzRef hk.le ω
      have hbD : b ≤ Dz := hdist_zRef hk hk.le ω
      have htri : ‖z (k + 1) ω - zRef (k + 1) ω‖ ≤ a + b := by
        rw [show z (k + 1) ω - zRef (k + 1) ω =
          (z (k + 1) ω - zRef k ω) - (zRef (k + 1) ω - zRef k ω) by abel]
        exact norm_sub_le _ _
      have hsq : ‖z (k + 1) ω - zRef (k + 1) ω‖ ^ 2 ≤ (a + b) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcross : 2 * a * b + b * b ≤ 3 * Dz * b := by
        nlinarith [mul_le_mul_of_nonneg_right haD hb, mul_le_mul_of_nonneg_right hbD hb]
      linarith [show (a + b) ^ 2 = a ^ 2 + (2 * a * b + b * b) by ring]
    have hint_rhs : Integrable (fun ω ↦ ‖z (k + 1) ω - zRef k ω‖ ^ 2 +
        3 * Dz * ‖zRef (k + 1) ω - zRef k ω‖) P :=
      (hint_err (k + 1) k hk.le).add ((hint_step k hk).const_mul (3 * Dz))
    have hE_le : E (k + 1) ≤ ∫ ω, ‖z (k + 1) ω - zRef k ω‖ ^ 2 ∂P +
        3 * Dz * ∫ ω, ‖zRef (k + 1) ω - zRef k ω‖ ∂P := by
      refine (integral_mono (hint_err (k + 1) (k + 1) hk) hint_rhs hpt).trans_eq ?_
      change ∫ ω, ‖z (k + 1) ω - zRef k ω‖ ^ 2 + 3 * Dz * ‖zRef (k + 1) ω - zRef k ω‖ ∂P = _
      rw [integral_add (hint_err (k + 1) k hk.le) ((hint_step k hk).const_mul _),
        integral_const_mul]
    dsimp only [E, C, Q] at hE_le ⊢
    linarith
  have hdrift_N : 2 * h2 * ∫ ω, (lovaszKernel (f N) (zHat N ω).fst (zRef N ω).snd -
        lovaszKernel (f N) (zRef N ω).fst (zHat N ω).snd) ∂P ≤
      E N + 2 * h2 * C := by
    have hs := hstep N le_rfl
    dsimp only at hs
    have hnn : 0 ≤ ∫ ω, ‖z (N + 1) ω - zRef N ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [E, C, Q]
    linarith
  have hpath_eq : ∑ k ∈ Finset.range N, ∫ ω, ‖zRef (k + 1) ω - zRef k ω‖ ∂P =
      ∫ ω, pathLength (fun k ↦ zRef k ω) N ∂P := by
    simp_rw [pathLength_def]
    exact (integral_finset_sum_r (Finset.range N) fun k hk ↦
      hint_step k (Finset.mem_range.mp hk)).symm
  have hsum : 2 * h2 * ∑ k ∈ Finset.range (N + 1),
      ∫ ω, (lovaszKernel (f k) (zHat k ω).fst (zRef k ω).snd -
        lovaszKernel (f k) (zRef k ω).fst (zHat k ω).snd) ∂P ≤
      (∫ ω, ‖z0 - zRef 0 ω‖ ^ 2 ∂P) +
        3 * Dz * ∫ ω, pathLength (fun k ↦ zRef k ω) N ∂P + (N + 1 : ℝ) * (2 * h2 * C) := by
    rw [Finset.mul_sum, Finset.sum_range_succ]
    have hlt_sum : ∑ k ∈ Finset.range N, 2 * h2 *
        ∫ ω, (lovaszKernel (f k) (zHat k ω).fst (zRef k ω).snd -
          lovaszKernel (f k) (zRef k ω).fst (zHat k ω).snd) ∂P ≤
        (E 0 - E N) + 3 * Dz * ∫ ω, pathLength (fun k ↦ zRef k ω) N ∂P +
          (N : ℝ) * (2 * h2 * C) := by
      refine (Finset.sum_le_sum fun k hk ↦ hdrift_lt k (Finset.mem_range.mp hk)).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_range_sub' E N, ← Finset.mul_sum, hpath_eq,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hE0 : E 0 = ∫ ω, ‖z0 - zRef 0 ω‖ ^ 2 ∂P := by
      dsimp only [E, z]
      simp_rw [zoegOnlineStates_zero_fst]
    linarith [hlt_sum, hdrift_N, hE0]
  have hne0 : (N + 1 : ℝ) ≠ 0 := by positivity
  have hdiv := div_le_div_of_nonneg_right hsum (by positivity : 0 ≤ 2 * h2 * (N + 1 : ℝ))
  have hlhs : (2 * h2 * ∑ k ∈ Finset.range (N + 1),
      ∫ ω, (lovaszKernel (f k) (zHat k ω).fst (zRef k ω).snd -
        lovaszKernel (f k) (zRef k ω).fst (zHat k ω).snd) ∂P) / (2 * h2 * (N + 1 : ℝ)) =
      ((N + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + 1),
        ∫ ω, (lovaszKernel (f k) (zHat k ω).fst (zRef k ω).snd -
          lovaszKernel (f k) (zRef k ω).fst (zHat k ω).snd) ∂P := by
    field_simp [hh2.ne', hne0]
  have hrhs : ((∫ ω, ‖z0 - zRef 0 ω‖ ^ 2 ∂P) +
      3 * Dz * ∫ ω, pathLength (fun k ↦ zRef k ω) N ∂P + (N + 1 : ℝ) * (2 * h2 * C)) /
      (2 * h2 * (N + 1 : ℝ)) =
      ((∫ ω, ‖z0 - zRef 0 ω‖ ^ 2 ∂P) +
        3 * Dz * ∫ ω, pathLength (fun k ↦ zRef k ω) N ∂P) / (2 * h2 * (N + 1 : ℝ)) + C := by
    field_simp [hh2.ne', hne0]
  rw [hlhs, hrhs] at hdiv
  simpa only [C, Q, add_assoc] using hdiv

/-! ### Online restricted gap -/

private lemma integrable_lovaszKernel_pair {n m : ℕ} {Y : Set (Vec m)} (hY_comp : IsCompact Y)
    {f : ℕ → SFun n m} (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (h1 h2 μ : ℝ) (t : ℕ) (z0 : ZSp n m) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (k : ℕ) {w : (∀ _ : ℕ, ZoegStepSample m t) → ZSp n m}
    (hmw : Measurable w) (hw_mem : ∀ ω, w ω ∈ ProdZ (n := n) Y) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zHat := fun ω ↦ (zoegOnlineStates Y hne hcomp hconv f (fun _ ↦ h1) (fun _ ↦ h2)
      μ (fun _ ↦ t) z0 ω k).2
    Integrable (fun ω ↦ lovaszKernel (f k) (zHat ω).fst (w ω).snd -
      lovaszKernel (f k) (w ω).fst (zHat ω).snd) P := by
  dsimp only
  let zHat := fun ω ↦ (zoegOnlineStates Y hne hcomp hconv f (fun _ ↦ h1) (fun _ ↦ h2)
    μ (fun _ ↦ t) z0 ω k).2
  have hm_zHat : Measurable zHat :=
    (measurable_zoegOnlineStates Y hne hcomp hconv hcont (fun _ ↦ h1) (fun _ ↦ h2)
      μ (fun _ ↦ t) z0 k).snd
  have hzHat_mem (ω) : zHat ω ∈ ProdZ (n := n) Y :=
    zoegOnlineStates_snd_mem Y hne hcomp hconv f (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 ω k
  have hlov := continuous_lovaszKernel (hcont k)
  obtain ⟨M, hM⟩ := ((isCompact_unitHypercube n).prod hY_comp).exists_bound_of_continuousOn
    hlov.continuousOn
  have hm_fst : Measurable (fun z : ZSp n m ↦ z.fst) :=
    (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable
  have hm_snd : Measurable (fun z : ZSp n m ↦ z.snd) :=
    (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable
  refine integrable_bounded_r (C := M + M)
    ((hlov.measurable.comp ((hm_fst.comp hm_zHat).prodMk (hm_snd.comp hmw))).sub
      (hlov.measurable.comp ((hm_fst.comp hmw).prodMk (hm_snd.comp hm_zHat)))) fun ω ↦ ?_
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · simpa [Real.norm_eq_abs] using hM ((zHat ω).fst, (w ω).snd) ⟨(hzHat_mem ω).1, (hw_mem ω).2⟩
  · simpa [Real.norm_eq_abs] using hM ((w ω).fst, (zHat ω).snd) ⟨(hw_mem ω).1, (hzHat_mem ω).2⟩

/-- Theorem `th:on`: expected online restricted Lovász gap bound for `ZO-EG`
against any sequence `zStar k` in `[0, 1]^n × Y` (nonnegative when each `zStar k` is a saddle point
of `lovaszKernel (f k)`). -/
theorem th_on_restrictedGap {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (N : ℕ) {f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (hf : ∀ k ≤ N, IsSubmodularConcave (f k)) {L0y : ℝ≥0} {L0 : ℝ}
    (hlip : ∀ k ≤ N, IsLipschitzInSecond (f k) L0y)
    (hgreedy : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ‖canonicalGreedySubgrad (fun S ↦ f k S z.snd) z.fst‖ ≤ L0)
    {h1 h2 μ : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hμ : 0 < μ) {t : ℕ} (ht : 1 ≤ t)
    {Dy : ℝ} (hDy : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, dist y₁ y₂ ≤ Dy)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    {zStar : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hzStar : ∀ k ≤ N, zStar k ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (hsaddle : ∀ k ≤ N, IsSaddlePointOn (unitHypercube n) Y (lovaszKernel (f k))
      (zStar k).fst (zStar k).snd) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zHat := fun ω k ↦ (zoegOnlineStates Y hne hcomp hconv f (fun _ ↦ h1) (fun _ ↦ h2)
      μ (fun _ ↦ t) z0 ω k).2
    let Dz := Real.sqrt ((n : ℝ) + Dy ^ 2)
    0 ≤ ((N + 1 : ℝ)⁻¹) * ∫ ω, lovaszOnlineRestrictedGap f zStar (zHat ω) N ∂P ∧
      ((N + 1 : ℝ)⁻¹) * ∫ ω, lovaszOnlineRestrictedGap f zStar (zHat ω) N ∂P ≤
        (‖z0 - zStar 0‖ ^ 2 + 3 * Dz * pathLength zStar N) / (2 * h2 * (N + 1 : ℝ)) +
          (h2 / 2 + h1) * (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) +
          μ * (L0y : ℝ) * Real.sqrt m := by
  dsimp only
  let P := zoegMeasure m (fun _ ↦ t)
  let zHat := fun ω k ↦ (zoegOnlineStates Y hne hcomp hconv f (fun _ ↦ h1) (fun _ ↦ h2)
    μ (fun _ ↦ t) z0 ω k).2
  have hint_k (k : ℕ) (hk : k ≤ N) :
      Integrable (fun ω ↦ lovaszRestrictedGap (f k) (zStar k) (zHat ω k)) P := by
    simp_rw [lovaszRestrictedGap_def]
    exact integrable_lovaszKernel_pair hY_comp hcont h1 h2 μ t z0 hne hcomp hconv k
      measurable_const (fun _ ↦ hzStar k hk)
  have heq : ∫ ω, lovaszOnlineRestrictedGap f zStar (zHat ω) N ∂P =
      ∑ k ∈ Finset.range (N + 1),
        ∫ ω, (lovaszKernel (f k) (zHat ω k).fst (zStar k).snd -
          lovaszKernel (f k) (zStar k).fst (zHat ω k).snd) ∂P := by
    simp_rw [lovaszOnlineRestrictedGap_def, lovaszRestrictedGap_def]
    exact integral_finset_sum_r (Finset.range (N + 1)) fun k hk ↦ by
      simpa only [lovaszRestrictedGap_def] using
        hint_k k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hnonneg : 0 ≤ ((N + 1 : ℝ)⁻¹) * ∫ ω, lovaszOnlineRestrictedGap f zStar (zHat ω) N ∂P := by
    refine mul_nonneg (by positivity) ?_
    rw [heq]
    refine Finset.sum_nonneg fun k hk ↦ integral_nonneg fun ω ↦ ?_
    have hkN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hzH := zoegOnlineStates_snd_mem Y hne hcomp hconv f (fun _ ↦ h1) (fun _ ↦ h2)
      μ (fun _ ↦ t) z0 ω k
    exact sub_nonneg.mpr (hsaddle k hkN (zHat ω k).fst hzH.1 (zHat ω k).snd hzH.2)
  have hbd := sum_one_step_expected_lovaszGap_le hne hcomp hconv hY_comp N hcont hf hlip hgreedy
    hh1 hh2 hμ ht hDy hz0
    (fun k _ ↦ ⟨fun _ ↦ zStar k, measurable_const, fun _ ↦ rfl⟩)
    (fun k hk _ ↦ hzStar k hk)
  dsimp only at hbd
  have h0 : ∫ _ : ∀ j : ℕ, ZoegStepSample m t, ‖z0 - zStar 0‖ ^ 2 ∂P = ‖z0 - zStar 0‖ ^ 2 := by
    rw [integral_const, probReal_univ, one_smul]
  have hp : ∫ _ : ∀ j : ℕ, ZoegStepSample m t, pathLength zStar N ∂P = pathLength zStar N := by
    rw [integral_const, probReal_univ, one_smul]
  rw [h0, hp, ← heq] at hbd
  exact ⟨hnonneg, hbd⟩

/-- Specialization of `th_on_restrictedGap` with `L_0 = min {L0x, 4M}`
(`\label{th:on}`, `mm_subm_conc.tex:704–717`). -/
theorem th_on_restrictedGap_of_min {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (N : ℕ) {f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (hf : ∀ k ≤ N, IsSubmodularConcave (f k)) {L0y L0x : ℝ≥0} {M : ℝ}
    (hlip : ∀ k ≤ N, IsLipschitzInSecond (f k) L0y)
    (hlip_x : ∀ k ≤ N, ∀ y ∈ Y, LipschitzOnWith L0x (fun x ↦ lovaszKernel (f k) x y)
      (unitHypercube n))
    (hM : ∀ k ≤ N, ∀ x ∈ unitHypercube n, ∀ y ∈ Y, |lovaszKernel (f k) x y| ≤ M)
    {h1 h2 μ : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hμ : 0 < μ) {t : ℕ} (ht : 1 ≤ t)
    {Dy : ℝ} (hDy : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, dist y₁ y₂ ≤ Dy)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    {zStar : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hzStar : ∀ k ≤ N, zStar k ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (hsaddle : ∀ k ≤ N, IsSaddlePointOn (unitHypercube n) Y (lovaszKernel (f k))
      (zStar k).fst (zStar k).snd) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zHat := fun ω k ↦ (zoegOnlineStates Y hne hcomp hconv f (fun _ ↦ h1) (fun _ ↦ h2)
      μ (fun _ ↦ t) z0 ω k).2
    let Dz := Real.sqrt ((n : ℝ) + Dy ^ 2)
    let L0 := min (L0x : ℝ) (4 * M)
    0 ≤ ((N + 1 : ℝ)⁻¹) * ∫ ω, lovaszOnlineRestrictedGap f zStar (zHat ω) N ∂P ∧
      ((N + 1 : ℝ)⁻¹) * ∫ ω, lovaszOnlineRestrictedGap f zStar (zHat ω) N ∂P ≤
        (‖z0 - zStar 0‖ ^ 2 + 3 * Dz * pathLength zStar N) / (2 * h2 * (N + 1 : ℝ)) +
          (h2 / 2 + h1) * (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) +
          μ * (L0y : ℝ) * Real.sqrt m :=
  th_on_restrictedGap hne hcomp hconv hY_comp N hcont hf hlip
    (norm_canonicalGreedySubgrad_le_min_online N hf hlip_x hM) hh1 hh2 hμ ht hDy hz0
    hzStar hsaddle

/-- Discrete-saddle specialization of `th_on_restrictedGap` using threshold level sets
`S_k(τ) = levelSet (zHat ω k).fst τ`. -/
theorem th_on_restrictedGap_discrete {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (N : ℕ) {f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (hf : ∀ k ≤ N, IsSubmodularConcave (f k)) {L0y : ℝ≥0} {L0 : ℝ}
    (hlip : ∀ k ≤ N, IsLipschitzInSecond (f k) L0y)
    (hgreedy : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ‖canonicalGreedySubgrad (fun S ↦ f k S z.snd) z.fst‖ ≤ L0)
    {h1 h2 μ : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hμ : 0 < μ) {t : ℕ} (ht : 1 ≤ t)
    {Dy : ℝ} (hDy : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, dist y₁ y₂ ≤ Dy)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y)
    (SStar : ℕ → Finset (Fin n)) (yStar : ℕ → EuclideanSpace ℝ (Fin m))
    (hsaddle : ∀ k ≤ N, IsDiscreteSaddlePoint Y (f k) (SStar k) (yStar k)) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zHat := fun ω k ↦ (zoegOnlineStates Y hne hcomp hconv f (fun _ ↦ h1) (fun _ ↦ h2)
      μ (fun _ ↦ t) z0 ω k).2
    let zStar := fun k ↦ WithLp.toLp 2 (indicatorLp (SStar k), yStar k)
    let Dz := Real.sqrt ((n : ℝ) + Dy ^ 2)
    let randGap := fun ω ↦ ∫ τ in (0 : ℝ)..1,
      onlineRestrictedGap f SStar yStar (fun k ↦ levelSet (zHat ω k).fst τ)
        (fun k ↦ (zHat ω k).snd) N
    0 ≤ ((N + 1 : ℝ)⁻¹) * ∫ ω, randGap ω ∂P ∧
      ((N + 1 : ℝ)⁻¹) * ∫ ω, randGap ω ∂P ≤
        (‖z0 - zStar 0‖ ^ 2 + 3 * Dz * pathLength zStar N) / (2 * h2 * (N + 1 : ℝ)) +
          (h2 / 2 + h1) * (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) +
          μ * (L0y : ℝ) * Real.sqrt m := by
  dsimp only
  let zHat := fun ω k ↦ (zoegOnlineStates Y hne hcomp hconv f (fun _ ↦ h1) (fun _ ↦ h2)
    μ (fun _ ↦ t) z0 ω k).2
  let zStar := fun k ↦ WithLp.toLp 2 (indicatorLp (SStar k), yStar k)
  have hzStar : ∀ k ≤ N, zStar k ∈ ProdZ (n := n) Y := fun k hk ↦
    mem_prodSetLp_iff.mpr ⟨indicatorLp_mem_unitHypercube _, (isDiscreteSaddlePoint_iff.mp
      (hsaddle k hk)).1⟩
  have hsadL : ∀ k ≤ N, IsSaddlePointOn (unitHypercube n) Y (lovaszKernel (f k))
      (zStar k).fst (zStar k).snd := fun k hk ↦
    isSaddlePointOn_indicatorLp_of_isDiscreteSaddlePoint (hsaddle k hk)
  have hmain := th_on_restrictedGap hne hcomp hconv hY_comp N hcont hf hlip hgreedy hh1 hh2 hμ ht
    hDy hz0 hzStar hsadL
  dsimp only at hmain
  have hgap_eq (ω) : ∫ τ in (0 : ℝ)..1, onlineRestrictedGap f SStar yStar
      (fun k ↦ levelSet (zHat ω k).fst τ) (fun k ↦ (zHat ω k).snd) N =
      lovaszOnlineRestrictedGap f zStar (zHat ω) N := by
    simp_rw [onlineRestrictedGap_def, discreteRestrictedGap_def, lovaszOnlineRestrictedGap_def,
      lovaszRestrictedGap_def]
    have hi (k : ℕ) (_ : k ∈ Finset.range (N + 1)) : IntervalIntegrable
        (fun τ : ℝ ↦ f k (levelSet (zHat ω k).fst τ) (yStar k) - f k (SStar k) (zHat ω k).snd)
        volume 0 1 :=
      (intervalIntegrable_levelSet (fun S ↦ f k S (yStar k)) _ 0 1).sub intervalIntegrable_const
    rw [intervalIntegral_finset_sum_r (Finset.range (N + 1)) hi]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hzH := zoegOnlineStates_snd_mem Y hne hcomp hconv f (fun _ ↦ h1) (fun _ ↦ h2)
      μ (fun _ ↦ t) z0 ω k
    rw [intervalIntegral.integral_sub
        (intervalIntegrable_levelSet (fun S ↦ f k S (yStar k)) (zHat ω k).fst 0 1)
        intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul,
      ← lovaszKernel_eq_intervalIntegral (f k) hzH.1 (yStar k)]
    change lovaszKernel (f k) (zHat ω k).fst (zStar k).snd -
        f k (SStar k) (zHat ω k).snd =
      lovaszKernel (f k) (zHat ω k).fst (zStar k).snd -
        lovaszKernel (f k) (indicatorLp (SStar k)) (zHat ω k).snd
    rw [lovaszKernel_indicator]
  dsimp only [zHat, zStar] at hgap_eq
  simp_rw [hgap_eq]
  exact hmain

/-! ### Measurable best-response selector `\bar{z}_k` and online duality gap -/

/-- Canonical Borel-measurable best-response pair `\bar{z}_k(ω)` (`\label{th:on}`,
`mm_subm_conc.tex:726`): `x̄_k = lexArgmin_{x ∈ [0,1]^n} f_k^L(x, ŷ_k)` and
`ȳ_k = lexArgmax_{y ∈ Y} f_k^L(x̂_k, y)`. -/
noncomputable def onlineBestResponse {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (h1 h2 : ℕ → ℝ) (μ : ℝ) (t : ℕ → ℕ)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (k : ℕ) (ω : ∀ j : ℕ, ZoegStepSample m (t j)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  let zHat := fun ω' ↦ (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω' k).2
  let xBar := lexArgmin (unitHypercube n) (nonempty_unitHypercube n) (isCompact_unitHypercube n)
    (fun ω' x ↦ lovaszKernel (f k) x (zHat ω').snd)
    (fun _ ↦ ((continuous_lovaszKernel (hcont k)).comp
      (continuous_id.prodMk continuous_const)).continuousOn) ω
  let yBar := lexArgmax Y hne hY_comp
    (fun ω' y ↦ lovaszKernel (f k) (zHat ω').fst y)
    (fun _ ↦ ((continuous_lovaszKernel (hcont k)).comp
      (continuous_const.prodMk continuous_id)).continuousOn) ω
  WithLp.toLp 2 (xBar, yBar)

/-- Projection of `onlineBestResponse` onto the `x`-coordinate (`lexArgmin`). -/
theorem onlineBestResponse_fst {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (h1 h2 : ℕ → ℝ) (μ : ℝ) (t : ℕ → ℕ)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (k : ℕ) (ω : ∀ j : ℕ, ZoegStepSample m (t j)) :
    let zHat := fun ω' ↦ (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω' k).2
    (onlineBestResponse Y hne hcomp hconv hY_comp f hcont h1 h2 μ t z0 k ω).fst =
      lexArgmin (unitHypercube n) (nonempty_unitHypercube n) (isCompact_unitHypercube n)
        (fun ω' x ↦ lovaszKernel (f k) x (zHat ω').snd)
        (fun _ ↦ ((continuous_lovaszKernel (hcont k)).comp
          (continuous_id.prodMk continuous_const)).continuousOn) ω := (rfl)

/-- Projection of `onlineBestResponse` onto the `y`-coordinate (`lexArgmax`). -/
theorem onlineBestResponse_snd {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (h1 h2 : ℕ → ℝ) (μ : ℝ) (t : ℕ → ℕ)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (k : ℕ) (ω : ∀ j : ℕ, ZoegStepSample m (t j)) :
    let zHat := fun ω' ↦ (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω' k).2
    (onlineBestResponse Y hne hcomp hconv hY_comp f hcont h1 h2 μ t z0 k ω).snd =
      lexArgmax Y hne hY_comp
        (fun ω' y ↦ lovaszKernel (f k) (zHat ω').fst y)
        (fun _ ↦ ((continuous_lovaszKernel (hcont k)).comp
          (continuous_const.prodMk continuous_id)).continuousOn) ω := (rfl)

/-- `onlineBestResponse` stays in `[0, 1]^n × Y`. -/
theorem onlineBestResponse_mem {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (h1 h2 : ℕ → ℝ) (μ : ℝ) (t : ℕ → ℕ)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (k : ℕ) (ω : ∀ j : ℕ, ZoegStepSample m (t j)) :
    onlineBestResponse Y hne hcomp hconv hY_comp f hcont h1 h2 μ t z0 k ω ∈
      Optimization.prodSetLp (unitHypercube n) Y :=
  mem_prodSetLp_iff.mpr ⟨lexArgmin_mem _ _ _ _ _ ω, lexArgmax_mem _ _ _ _ _ ω⟩

/-- `lovaszDualityGap` at `zHat ω k` equals the `lovaszKernel` gap against
`onlineBestResponse`. -/
theorem lovaszDualityGap_eq_onlineBestResponse {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (h1 h2 : ℕ → ℝ) (μ : ℝ) (t : ℕ → ℕ)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (k : ℕ) (ω : ∀ j : ℕ, ZoegStepSample m (t j)) :
    let zHat := (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω k).2
    let barZ := onlineBestResponse Y hne hcomp hconv hY_comp f hcont h1 h2 μ t z0 k ω
    lovaszDualityGap Y (f k) zHat =
      lovaszKernel (f k) zHat.fst barZ.snd - lovaszKernel (f k) barZ.fst zHat.snd := by
  dsimp only [onlineBestResponse]
  let zHatFn := fun ω' ↦ (zoegOnlineStates Y hne hcomp hconv f h1 h2 μ t z0 ω' k).2
  let φx := fun ω' x ↦ lovaszKernel (f k) x (zHatFn ω').snd
  let hφx : ∀ ω', ContinuousOn (φx ω') (unitHypercube n) :=
    fun _ ↦ ((continuous_lovaszKernel (hcont k)).comp
      (continuous_id.prodMk continuous_const)).continuousOn
  let φy := fun ω' y ↦ lovaszKernel (f k) (zHatFn ω').fst y
  let hφy : ∀ ω', ContinuousOn (φy ω') Y :=
    fun _ ↦ ((continuous_lovaszKernel (hcont k)).comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hsup : IsGreatest ((fun y ↦ lovaszKernel (f k) (zHatFn ω).fst y) '' Y)
      (lovaszKernel (f k) (zHatFn ω).fst (lexArgmax Y hne hY_comp φy hφy ω)) :=
    ⟨⟨_, lexArgmax_mem _ _ _ φy hφy ω, rfl⟩,
      by rintro _ ⟨y, hy, rfl⟩; exact lexArgmax_isMaxOn _ _ _ φy hφy ω hy⟩
  have hinf : IsLeast ((fun x ↦ lovaszKernel (f k) x (zHatFn ω).snd) '' unitHypercube n)
      (lovaszKernel (f k) (lexArgmin (unitHypercube n) (nonempty_unitHypercube n)
        (isCompact_unitHypercube n) φx hφx ω) (zHatFn ω).snd) :=
    ⟨⟨_, lexArgmin_mem _ _ _ φx hφx ω, rfl⟩,
      by rintro _ ⟨x, hx, rfl⟩; exact lexArgmin_isMinOn _ _ _ φx hφx ω hx⟩
  rw [lovaszDualityGap_def, hsup.csSup_eq, hinf.csInf_eq]
  rfl

/-- `onlineBestResponse` factors measurably through `zoegPreMap m t k`. -/
theorem onlineBestResponse_factors_through_zoegPreMap {n m : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (h1 h2 : ℕ → ℝ) (μ : ℝ) (t : ℕ → ℕ)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) (k : ℕ) :
    ∃ g : ((∀ i : Fin k, ZoegStepSample m (t i)) × (Fin (t k) → EuclideanSpace ℝ (Fin m))) →
        WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      Measurable g ∧ ∀ ω, onlineBestResponse Y hne hcomp hconv hY_comp f hcont h1 h2 μ t z0 k ω =
        g (zoegPreMap m t k ω) := by
  obtain ⟨qHat, hm_qHat, hqeq⟩ :=
    zoegOnlineStates_snd_factors_through_zoegPreMap Y hne hcomp hconv hcont h1 h2 μ t z0 k
  have hm_fst : Measurable (fun z : ZSp n m ↦ z.fst) :=
    (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable
  have hm_snd : Measurable (fun z : ZSp n m ↦ z.snd) :=
    (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable
  let xPre := lexArgmin (unitHypercube n) (nonempty_unitHypercube n) (isCompact_unitHypercube n)
    (fun q x ↦ lovaszKernel (f k) x (qHat q).snd)
    (fun _ ↦ ((continuous_lovaszKernel (hcont k)).comp
      (continuous_id.prodMk continuous_const)).continuousOn)
  let yPre := lexArgmax Y hne hY_comp
    (fun q y ↦ lovaszKernel (f k) (qHat q).fst y)
    (fun _ ↦ ((continuous_lovaszKernel (hcont k)).comp
      (continuous_const.prodMk continuous_id)).continuousOn)
  have hm_x : Measurable xPre := measurable_lexArgmin (unitHypercube n) (nonempty_unitHypercube n)
    (isCompact_unitHypercube n) _ (fun x _ ↦ (continuous_lovaszKernel (hcont k)).measurable.comp
      (measurable_const.prodMk (hm_snd.comp hm_qHat))) _
  have hm_y : Measurable yPre := measurable_lexArgmax Y hne hY_comp _
    (fun y _ ↦ (continuous_lovaszKernel (hcont k)).measurable.comp
      ((hm_fst.comp hm_qHat).prodMk measurable_const)) _
  refine ⟨fun q ↦ WithLp.toLp 2 (xPre q, yPre q),
    (WithLp.prod_continuous_toLp 2 _ _).measurable.comp (hm_x.prodMk hm_y), fun ω ↦ ?_⟩
  dsimp only [onlineBestResponse]
  congr 1; ext1
  · exact lexArgmin_congr _ _ _ _ fun x _ ↦ by rw [hqeq ω]
  · exact lexArgmax_congr _ _ _ _ fun y _ ↦ by rw [hqeq ω]

/-- Nonnegativity of `lovaszDualityGap` on feasible points in `[0, 1]^n × Y`. -/
theorem lovaszDualityGap_nonneg_of_mem {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hY_comp : IsCompact Y) {f : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ S, Continuous (fun y ↦ f S y))
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz : z ∈ Optimization.prodSetLp (unitHypercube n) Y) :
    0 ≤ lovaszDualityGap Y f z := by
  rw [mem_prodSetLp_iff] at hz
  rw [lovaszDualityGap_def, sub_nonneg]
  have hba : BddAbove ((fun y ↦ lovaszKernel f z.fst y) '' Y) :=
    (hY_comp.image_of_continuousOn ((continuous_lovaszKernel hcont).comp
      (continuous_const.prodMk continuous_id)).continuousOn).bddAbove
  have hbb : BddBelow ((fun x ↦ lovaszKernel f x z.snd) '' unitHypercube n) :=
    ((isCompact_unitHypercube n).image_of_continuousOn ((continuous_lovaszKernel hcont).comp
      (continuous_id.prodMk continuous_const)).continuousOn).bddBelow
  exact (csInf_le hbb ⟨z.fst, hz.1, rfl⟩).trans (le_csSup hba ⟨z.snd, hz.2, rfl⟩)

/-- Equality `tauOnlineDualityGap` = `lovaszOnlineDualityGap` at `levelSet` of `zHat` iterates. -/
theorem tauOnlineDualityGap_eq_lovaszOnlineDualityGap {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    (f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {z : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz : ∀ k, (z k).fst ∈ unitHypercube n) (N : ℕ) :
    tauOnlineDualityGap Y f (fun k ↦ levelSet (z k).fst) (fun k ↦ (z k).snd) N =
      lovaszOnlineDualityGap Y f z N := by
  rw [tauOnlineDualityGap_def, lovaszOnlineDualityGap_def]
  exact Finset.sum_congr rfl fun k _ ↦ tauDualityGap_levelSet_eq_lovaszDualityGap Y (f k) (hz k)

/-- Theorem `th:on` (`\label{eq:eqon1}`, `mm_subm_conc.tex:726`): expected online duality gaps
(Lovász and threshold) bounded using expectations outside `\bar{e}_0^2` and `\bar{P}_N`. -/
theorem th_on_dualityGap {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (N : ℕ) {f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (hf : ∀ k ≤ N, IsSubmodularConcave (f k)) {L0y : ℝ≥0} {L0 : ℝ}
    (hlip : ∀ k ≤ N, IsLipschitzInSecond (f k) L0y)
    (hgreedy : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ‖canonicalGreedySubgrad (fun S ↦ f k S z.snd) z.fst‖ ≤ L0)
    {h1 h2 μ : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hμ : 0 < μ) {t : ℕ} (ht : 1 ≤ t)
    {Dy : ℝ} (hDy : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, dist y₁ y₂ ≤ Dy)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zHat := fun ω k ↦ (zoegOnlineStates Y hne hcomp hconv f (fun _ ↦ h1) (fun _ ↦ h2)
      μ (fun _ ↦ t) z0 ω k).2
    let barZ := fun k ω ↦ onlineBestResponse Y hne hcomp hconv hY_comp f hcont
      (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 k ω
    let Dz := Real.sqrt ((n : ℝ) + Dy ^ 2)
    let B := ((∫ ω, ‖z0 - barZ 0 ω‖ ^ 2 ∂P) +
        3 * Dz * ∫ ω, pathLength (fun k ↦ barZ k ω) N ∂P) / (2 * h2 * (N + 1 : ℝ)) +
      (h2 / 2 + h1) * (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) +
      μ * (L0y : ℝ) * Real.sqrt m
    0 ≤ ((N + 1 : ℝ)⁻¹) * ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P ∧
      ((N + 1 : ℝ)⁻¹) * ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P ≤ B ∧
      0 ≤ ((N + 1 : ℝ)⁻¹) * ∫ ω, tauOnlineDualityGap Y f (fun k ↦ levelSet (zHat ω k).fst)
        (fun k ↦ (zHat ω k).snd) N ∂P ∧
      ((N + 1 : ℝ)⁻¹) * ∫ ω, tauOnlineDualityGap Y f (fun k ↦ levelSet (zHat ω k).fst)
        (fun k ↦ (zHat ω k).snd) N ∂P ≤ B := by
  dsimp only
  let P := zoegMeasure m (fun _ ↦ t)
  let zHat := fun ω k ↦ (zoegOnlineStates Y hne hcomp hconv f (fun _ ↦ h1) (fun _ ↦ h2)
    μ (fun _ ↦ t) z0 ω k).2
  let barZ := fun k ω ↦ onlineBestResponse Y hne hcomp hconv hY_comp f hcont
    (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 k ω
  have hfac : ∀ k ≤ N, ∃ g : PreDom m (fun _ ↦ t) k → ZSp n m,
      Measurable g ∧ ∀ ω, barZ k ω = g (zoegPreMap m (fun _ ↦ t) k ω) := fun k _ ↦
    onlineBestResponse_factors_through_zoegPreMap Y hne hcomp hconv hY_comp f hcont
      (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 k
  have hmem : ∀ k ≤ N, ∀ ω, barZ k ω ∈ ProdZ (n := n) Y := fun k _ ω ↦
    onlineBestResponse_mem Y hne hcomp hconv hY_comp f hcont (fun _ ↦ h1) (fun _ ↦ h2)
      μ (fun _ ↦ t) z0 k ω
  have hhm (k : ℕ) (hk : k ≤ N) : Measurable (barZ k) := by
    obtain ⟨g, hmg, heq⟩ := hfac k hk
    exact (show barZ k = g ∘ zoegPreMap m (fun _ ↦ t) k from funext heq) ▸
      hmg.comp (measurable_zoegPreMap m (fun _ ↦ t) k)
  have hint_k (k : ℕ) (hk : k ≤ N) :
      Integrable (fun ω ↦ lovaszDualityGap Y (f k) (zHat ω k)) P := by
    have heq_k : (fun ω ↦ lovaszDualityGap Y (f k) (zHat ω k)) = fun ω ↦
        lovaszKernel (f k) (zHat ω k).fst (barZ k ω).snd -
          lovaszKernel (f k) (barZ k ω).fst (zHat ω k).snd := funext fun ω ↦
      lovaszDualityGap_eq_onlineBestResponse Y hne hcomp hconv hY_comp f hcont
        (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 k ω
    rw [heq_k]
    exact integrable_lovaszKernel_pair hY_comp hcont h1 h2 μ t z0 hne hcomp hconv k
      (hhm k hk) (hmem k hk)
  have hsum_eq : ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P =
      ∑ k ∈ Finset.range (N + 1),
        ∫ ω, (lovaszKernel (f k) (zHat ω k).fst (barZ k ω).snd -
          lovaszKernel (f k) (barZ k ω).fst (zHat ω k).snd) ∂P := by
    simp_rw [lovaszOnlineDualityGap_def]
    rw [integral_finset_sum_r (Finset.range (N + 1)) fun k hk ↦
      hint_k k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae (Eventually.of_forall fun ω ↦
      lovaszDualityGap_eq_onlineBestResponse Y hne hcomp hconv hY_comp f hcont
        (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 k ω)
  have hnonneg : 0 ≤ ((N + 1 : ℝ)⁻¹) * ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P := by
    refine mul_nonneg (by positivity) (integral_nonneg fun ω ↦ ?_)
    rw [lovaszOnlineDualityGap_def]
    exact Finset.sum_nonneg fun k _ ↦ lovaszDualityGap_nonneg_of_mem hY_comp (hcont k)
      (zoegOnlineStates_snd_mem Y hne hcomp hconv f (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 ω k)
  have hbd := sum_one_step_expected_lovaszGap_le hne hcomp hconv hY_comp N hcont hf hlip hgreedy
    hh1 hh2 hμ ht hDy hz0 hfac hmem
  dsimp only at hbd
  rw [← hsum_eq] at hbd
  have htau : (fun ω ↦ tauOnlineDualityGap Y f (fun k ↦ levelSet (zHat ω k).fst)
      (fun k ↦ (zHat ω k).snd) N) = fun ω ↦ lovaszOnlineDualityGap Y f (zHat ω) N :=
    funext fun ω ↦ tauOnlineDualityGap_eq_lovaszOnlineDualityGap f (fun k ↦
      (mem_prodSetLp_iff.mp (zoegOnlineStates_snd_mem Y hne hcomp hconv f
        (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 ω k)).1) N
  rw [htau]
  exact ⟨hnonneg, hbd, hnonneg, hbd⟩

/-! ### Square-root online duality-gap rates (`\label{eq:eqon2}`, `mm_subm_conc.tex:738`) -/

private lemma sqrt_rate_algebra {A B Q N1 h1 h2 μL : ℝ} (hAB : A ≤ B) (hBp : 0 < B)
    (hQp : 0 < Q) (hN1 : 0 < N1) (hh1 : h1 ≤ 1 / (Real.sqrt Q * Real.sqrt N1))
    (hh2 : h2 = Real.sqrt B / (Real.sqrt Q * Real.sqrt N1)) (hμL : μL ≤ 1 / Real.sqrt N1) :
    N1 * (A / (2 * h2 * N1) + (h2 / 2 + h1) * Q + μL) ≤
      Real.sqrt N1 * (1 + Real.sqrt Q * (1 + Real.sqrt B)) := by
  have hQp' : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQp
  have hNp' : 0 < Real.sqrt N1 := Real.sqrt_pos.mpr hN1
  have hBp' : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBp
  have hh2p : 0 < h2 := by rw [hh2]; positivity
  have hQQ : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt hQp.le
  have hNN : Real.sqrt N1 * Real.sqrt N1 = N1 := Real.mul_self_sqrt hN1.le
  have hBB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hBp.le
  have ht1 : A / (2 * h2 * N1) ≤ Real.sqrt B * Real.sqrt Q / (2 * Real.sqrt N1) := by
    refine (div_le_div_of_nonneg_right hAB (by positivity)).trans_eq ?_
    calc B / (2 * h2 * N1)
        = (Real.sqrt B * Real.sqrt B) /
            (2 * (Real.sqrt B / (Real.sqrt Q * Real.sqrt N1)) * (Real.sqrt N1 * Real.sqrt N1)) := by
          rw [hh2, hBB, hNN]
      _ = Real.sqrt B * Real.sqrt Q / (2 * Real.sqrt N1) := by
          field_simp [hQp'.ne', hNp'.ne', hBp'.ne']
  have ht2 : h2 / 2 * Q = Real.sqrt B * Real.sqrt Q / (2 * Real.sqrt N1) := by
    calc h2 / 2 * Q
        = (Real.sqrt B / (Real.sqrt Q * Real.sqrt N1)) / 2 * (Real.sqrt Q * Real.sqrt Q) := by
          rw [hh2, hQQ]
      _ = Real.sqrt B * Real.sqrt Q / (2 * Real.sqrt N1) := by
          field_simp [hQp'.ne', hNp'.ne']
  have ht3 : h1 * Q ≤ Real.sqrt Q / Real.sqrt N1 := by
    refine (mul_le_mul_of_nonneg_right hh1 hQp.le).trans_eq ?_
    calc (1 / (Real.sqrt Q * Real.sqrt N1)) * Q
        = (1 / (Real.sqrt Q * Real.sqrt N1)) * (Real.sqrt Q * Real.sqrt Q) := by rw [hQQ]
      _ = Real.sqrt Q / Real.sqrt N1 := by field_simp [hQp'.ne', hNp'.ne']
  have havg : A / (2 * h2 * N1) + (h2 / 2 + h1) * Q + μL ≤
      (1 + Real.sqrt Q * (1 + Real.sqrt B)) / Real.sqrt N1 := by
    calc A / (2 * h2 * N1) + (h2 / 2 + h1) * Q + μL
        = A / (2 * h2 * N1) + (h2 / 2 * Q + h1 * Q) + μL := by ring
      _ ≤ Real.sqrt B * Real.sqrt Q / (2 * Real.sqrt N1) +
            (Real.sqrt B * Real.sqrt Q / (2 * Real.sqrt N1) + Real.sqrt Q / Real.sqrt N1) +
            1 / Real.sqrt N1 :=
          add_le_add (add_le_add ht1 (add_le_add (ht2 ▸ le_rfl) ht3)) hμL
      _ = (1 + Real.sqrt Q * (1 + Real.sqrt B)) / Real.sqrt N1 := by
          field_simp [hNp'.ne']; ring
  calc N1 * (A / (2 * h2 * N1) + (h2 / 2 + h1) * Q + μL)
      ≤ N1 * ((1 + Real.sqrt Q * (1 + Real.sqrt B)) / Real.sqrt N1) :=
        mul_le_mul_of_nonneg_left havg hN1.le
    _ = (Real.sqrt N1 * Real.sqrt N1) *
          ((1 + Real.sqrt Q * (1 + Real.sqrt B)) / Real.sqrt N1) := by rw [hNN]
    _ = Real.sqrt N1 * (1 + Real.sqrt Q * (1 + Real.sqrt B)) := by
        field_simp [hNp'.ne']

/-- Explicit $O(\sqrt{N+1})$ rate for online `ZO-EG` (`\label{th:on}`, `mm_subm_conc.tex:738`):
for any `h_2`-independent bound `B > 0` satisfying `E[\bar{e}_0^2] + 3 D_z E[\bar{P}_N] ≤ B` at
the explicit step size `h_2 = √B / (√Q * √(N+1))`, both expected online duality gaps are bounded
by `√(N+1) * (1 + √Q * (1 + √B))`. -/
theorem th_on_sqrt_dualityGap_of_bound {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (N : ℕ) {f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (hf : ∀ k ≤ N, IsSubmodularConcave (f k)) {L0y : ℝ≥0} {L0 : ℝ}
    (hlip : ∀ k ≤ N, IsLipschitzInSecond (f k) L0y)
    (hgreedy : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ‖canonicalGreedySubgrad (fun S ↦ f k S z.snd) z.fst‖ ≤ L0)
    {Dy : ℝ} (hDy : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, dist y₁ y₂ ≤ Dy)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y) {t : ℕ} (ht : 1 ≤ t)
    {μ h1 h2 B : ℝ} (hμ_pos : 0 < μ)
    (hμL : μ * (L0y : ℝ) * Real.sqrt m ≤ 1 / Real.sqrt ((N : ℝ) + 1))
    (hh1_pos : 0 < h1)
    (hQ_pos : 0 < L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2)
    (hh1_le : h1 ≤ 1 / (Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) *
      Real.sqrt ((N : ℝ) + 1)))
    (hB_pos : 0 < B)
    (hAB : (∫ ω, ‖z0 - onlineBestResponse Y hne hcomp hconv hY_comp f hcont
        (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 0 ω‖ ^ 2 ∂zoegMeasure m (fun _ ↦ t)) +
      3 * Real.sqrt ((n : ℝ) + Dy ^ 2) * ∫ ω, pathLength (fun k ↦
        onlineBestResponse Y hne hcomp hconv hY_comp f hcont
          (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 k ω) N ∂zoegMeasure m (fun _ ↦ t) ≤ B)
    (hh2_eq : h2 = Real.sqrt B /
      (Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) * Real.sqrt ((N : ℝ) + 1))) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zHat := fun ω k ↦ (zoegOnlineStates Y hne hcomp hconv f (fun _ ↦ h1) (fun _ ↦ h2)
      μ (fun _ ↦ t) z0 ω k).2
    let Q := L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2
    let U := Real.sqrt ((N : ℝ) + 1) * (1 + Real.sqrt Q * (1 + Real.sqrt B))
    0 ≤ ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P ∧
      ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P ≤ U ∧
      0 ≤ ∫ ω, tauOnlineDualityGap Y f (fun k ↦ levelSet (zHat ω k).fst)
        (fun k ↦ (zHat ω k).snd) N ∂P ∧
      ∫ ω, tauOnlineDualityGap Y f (fun k ↦ levelSet (zHat ω k).fst)
        (fun k ↦ (zHat ω k).snd) N ∂P ≤ U := by
  dsimp only
  have hh2_pos : 0 < h2 := by rw [hh2_eq]; positivity
  have hgap := th_on_dualityGap hne hcomp hconv hY_comp N hcont hf hlip hgreedy hh1_pos hh2_pos
    hμ_pos ht hDy hz0
  dsimp only at hgap
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have halg := sqrt_rate_algebra hAB hB_pos hQ_pos hN1_pos hh1_le hh2_eq hμL
  have hmul : ∀ X : ℝ, 0 ≤ ((N : ℝ) + 1)⁻¹ * X → ((N : ℝ) + 1)⁻¹ * X ≤ _ →
      0 ≤ X ∧ X ≤ Real.sqrt ((N : ℝ) + 1) *
        (1 + Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) * (1 + Real.sqrt B)) :=
    fun X hX0 hX1 ↦ ⟨(mul_nonneg_iff_of_pos_left (by positivity)).mp hX0,
      ((mul_le_mul_of_nonneg_left hX1 hN1_pos.le).trans_eq'
        (by field_simp [hN1_pos.ne'])).trans halg⟩
  obtain ⟨h1a, h1b⟩ := hmul _ hgap.1 hgap.2.1
  obtain ⟨h2a, h2b⟩ := hmul _ hgap.2.2.1 hgap.2.2.2
  exact ⟨h1a, h1b, h2a, h2b⟩

/-- Theorem `th:on` (`\label{eq:eqon2}`, `mm_subm_conc.tex:733-745`, `arXiv:2601.21243v5`):
under a deterministic a.s. path-length bound `P_N(\bar{z}_0, \dots, \bar{z}_N) ≤ barP` and
`h_2 = √(D_z^2 + 3 D_z barP) / (√Q √(N+1))`, both expected online duality gaps are
`O(√(N+1))`. -/
theorem th_on_sqrt_dualityGap {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (N : ℕ) {f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (hf : ∀ k ≤ N, IsSubmodularConcave (f k)) {L0y : ℝ≥0} {L0 : ℝ}
    (hlip : ∀ k ≤ N, IsLipschitzInSecond (f k) L0y)
    (hgreedy : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ‖canonicalGreedySubgrad (fun S ↦ f k S z.snd) z.fst‖ ≤ L0)
    (hQ_pos : 0 < L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2)
    {Dy : ℝ} (hDy : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, dist y₁ y₂ ≤ Dy)
    (hDz_pos : 0 < (n : ℝ) + Dy ^ 2)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y) {t : ℕ} (ht : 1 ≤ t)
    {μ h1 h2 barP : ℝ} (hμ_pos : 0 < μ)
    (hμL : μ * (L0y : ℝ) * Real.sqrt m ≤ 1 / Real.sqrt ((N : ℝ) + 1))
    (hh1_pos : 0 < h1)
    (hh1_le : h1 ≤ 1 / (Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) *
      Real.sqrt ((N : ℝ) + 1)))
    (hbarP : 0 ≤ barP)
    (hbarP_ae : ∀ᵐ ω ∂zoegMeasure m (fun _ ↦ t), pathLength (fun k ↦
      onlineBestResponse Y hne hcomp hconv hY_comp f hcont
        (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 k ω) N ≤ barP)
    (hh2_eq : h2 = Real.sqrt (((n : ℝ) + Dy ^ 2) +
        3 * Real.sqrt ((n : ℝ) + Dy ^ 2) * barP) /
      (Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) * Real.sqrt ((N : ℝ) + 1))) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zHat := fun ω k ↦ (zoegOnlineStates Y hne hcomp hconv f (fun _ ↦ h1) (fun _ ↦ h2)
      μ (fun _ ↦ t) z0 ω k).2
    let Q := L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2
    let Dz := Real.sqrt ((n : ℝ) + Dy ^ 2)
    let B := Dz ^ 2 + 3 * Dz * barP
    let U :=
      Real.sqrt ((N : ℝ) + 1) * (1 + Real.sqrt Q * (1 + Real.sqrt B))
    0 ≤ ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P ∧
      ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P ≤ U ∧
      0 ≤ ∫ ω, tauOnlineDualityGap Y f
        (fun k ↦ levelSet (zHat ω k).fst) (fun k ↦ (zHat ω k).snd) N ∂P ∧
      ∫ ω, tauOnlineDualityGap Y f
        (fun k ↦ levelSet (zHat ω k).fst) (fun k ↦ (zHat ω k).snd) N ∂P ≤ U := by
  let P := zoegMeasure m (fun _ ↦ t)
  let barZ := fun k ω ↦ onlineBestResponse Y hne hcomp hconv hY_comp f hcont
    (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 k ω
  let Dz := Real.sqrt ((n : ℝ) + Dy ^ 2)
  let B := Dz ^ 2 + 3 * Dz * barP
  have hDz_sq : Dz ^ 2 = (n : ℝ) + Dy ^ 2 := Real.sq_sqrt hDz_pos.le
  have hB_eq : B = ((n : ℝ) + Dy ^ 2) + 3 * Real.sqrt ((n : ℝ) + Dy ^ 2) * barP := by
    dsimp only [B, Dz]; rw [hDz_sq]
  have hB_pos : 0 < B := by
    rw [hB_eq]
    have hnonneg : 0 ≤ 3 * Real.sqrt ((n : ℝ) + Dy ^ 2) * barP := by positivity
    linarith
  have hmem (k : ℕ) (ω) : barZ k ω ∈ Optimization.prodSetLp (unitHypercube n) Y :=
    onlineBestResponse_mem Y hne hcomp hconv hY_comp f hcont
      (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 k ω
  have hm (k : ℕ) : Measurable (barZ k) := by
    obtain ⟨g, hmg, heq⟩ := onlineBestResponse_factors_through_zoegPreMap Y hne hcomp hconv
      hY_comp f hcont (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 k
    exact (show barZ k = g ∘ zoegPreMap m (fun _ ↦ t) k from funext heq) ▸
      hmg.comp (measurable_zoegPreMap m (fun _ ↦ t) k)
  have hpt0 (ω) : ‖z0 - barZ 0 ω‖ ^ 2 ≤ (n : ℝ) + Dy ^ 2 := by
    calc ‖z0 - barZ 0 ω‖ ^ 2
        ≤ Dz ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le_sqrt_add_sq_of_mem_prodSetLp hDy hz0 (hmem 0 ω)) 2
      _ = (n : ℝ) + Dy ^ 2 := hDz_sq
  have hptP (ω) : pathLength (fun k ↦ barZ k ω) N ≤ (N : ℝ) * Dz := by
    rw [pathLength_def]
    calc ∑ k ∈ Finset.range N, ‖barZ (k + 1) ω - barZ k ω‖
        ≤ ∑ _k ∈ Finset.range N, Dz := Finset.sum_le_sum fun k _ ↦
          norm_sub_le_sqrt_add_sq_of_mem_prodSetLp hDy (hmem (k + 1) ω) (hmem k ω)
      _ = (N : ℝ) * Dz := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hint0 : Integrable (fun ω ↦ ‖z0 - barZ 0 ω‖ ^ 2) P :=
    integrable_bounded_r ((measurable_const.sub (hm 0)).norm.pow_const 2) fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact hpt0 ω
  have hm_path : Measurable (fun ω ↦ pathLength (fun k ↦ barZ k ω) N) := by
    simp_rw [pathLength_def]
    exact Finset.measurable_sum _ fun k _ ↦ ((hm (k + 1)).sub (hm k)).norm
  have hpath_nn (ω) : 0 ≤ pathLength (fun k ↦ barZ k ω) N := by
    rw [pathLength_def]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hintP : Integrable (fun ω ↦ pathLength (fun k ↦ barZ k ω) N) P :=
    integrable_bounded_r hm_path fun ω ↦ by
      rw [abs_of_nonneg (hpath_nn ω)]; exact hptP ω
  have hI0 : ∫ ω, ‖z0 - barZ 0 ω‖ ^ 2 ∂P ≤ (n : ℝ) + Dy ^ 2 :=
    (integral_mono hint0 (integrable_const _) hpt0).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have hIP : ∫ ω, pathLength (fun k ↦ barZ k ω) N ∂P ≤ barP :=
    (integral_mono_ae hintP (integrable_const barP) hbarP_ae).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have hAB : (∫ ω, ‖z0 - barZ 0 ω‖ ^ 2 ∂P) +
      3 * Dz * ∫ ω, pathLength (fun k ↦ barZ k ω) N ∂P ≤ B := by
    calc (∫ ω, ‖z0 - barZ 0 ω‖ ^ 2 ∂P) + 3 * Dz * ∫ ω, pathLength (fun k ↦ barZ k ω) N ∂P
        ≤ ((n : ℝ) + Dy ^ 2) + 3 * Dz * barP :=
          add_le_add hI0 (mul_le_mul_of_nonneg_left hIP (by positivity))
      _ = B := by dsimp only [B]; rw [hDz_sq]
  have hh2_eq' : h2 = Real.sqrt B /
      (Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) * Real.sqrt ((N : ℝ) + 1)) := by
    rw [hB_eq]; exact hh2_eq
  exact th_on_sqrt_dualityGap_of_bound hne hcomp hconv hY_comp N hcont hf hlip hgreedy hDy hz0 ht
    hμ_pos hμL hh1_pos hQ_pos hh1_le hB_pos hAB hh2_eq'

/-- Unconditional diameter-bounded online rate (`\label{th:on}`, `mm_subm_conc.tex:738`): setting
the explicit `h_2`-independent diameter bound `B = (3 N + 1)(n + D_y^2) + 1` avoids the `h_2 = 0`
degeneracy and implicit `h_2` dependence, yielding `0 ≤ E[Dual-Gap] ≤ √(N+1) *
(1 + √Q * (1 + √B))` (`O((N + 1) D_z)`). -/
theorem th_on_sqrt_dualityGap_uncond {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (N : ℕ) {f : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (hf : ∀ k ≤ N, IsSubmodularConcave (f k)) {L0y : ℝ≥0} {L0 : ℝ}
    (hlip : ∀ k ≤ N, IsLipschitzInSecond (f k) L0y)
    (hgreedy : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ‖canonicalGreedySubgrad (fun S ↦ f k S z.snd) z.fst‖ ≤ L0)
    (hQ_pos : 0 < L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2)
    {Dy : ℝ} (hDy : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, dist y₁ y₂ ≤ Dy)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y) {t : ℕ} (ht : 1 ≤ t)
    {μ h1 h2 : ℝ} (hμ_pos : 0 < μ)
    (hμL : μ * (L0y : ℝ) * Real.sqrt m ≤ 1 / Real.sqrt ((N : ℝ) + 1))
    (hh1_pos : 0 < h1)
    (hh1_le : h1 ≤ 1 / (Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) *
      Real.sqrt ((N : ℝ) + 1)))
    (hh2_eq : h2 = Real.sqrt ((3 * (N : ℝ) + 1) * ((n : ℝ) + Dy ^ 2) + 1) /
      (Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) * Real.sqrt ((N : ℝ) + 1))) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zHat := fun ω k ↦ (zoegOnlineStates Y hne hcomp hconv f (fun _ ↦ h1) (fun _ ↦ h2)
      μ (fun _ ↦ t) z0 ω k).2
    let Q := L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2
    let B := (3 * (N : ℝ) + 1) * ((n : ℝ) + Dy ^ 2) + 1
    let U := Real.sqrt ((N : ℝ) + 1) * (1 + Real.sqrt Q * (1 + Real.sqrt B))
    0 ≤ ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P ∧
      ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P ≤ U ∧
      0 ≤ ∫ ω, tauOnlineDualityGap Y f (fun k ↦ levelSet (zHat ω k).fst)
        (fun k ↦ (zHat ω k).snd) N ∂P ∧
      ∫ ω, tauOnlineDualityGap Y f (fun k ↦ levelSet (zHat ω k).fst)
        (fun k ↦ (zHat ω k).snd) N ∂P ≤ U := by
  let P := zoegMeasure m (fun _ ↦ t)
  let barZ := fun k ω ↦ onlineBestResponse Y hne hcomp hconv hY_comp f hcont
    (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 k ω
  let Dz := Real.sqrt ((n : ℝ) + Dy ^ 2)
  let B := (3 * (N : ℝ) + 1) * ((n : ℝ) + Dy ^ 2) + 1
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hmem (k : ℕ) (ω) : barZ k ω ∈ Optimization.prodSetLp (unitHypercube n) Y :=
    onlineBestResponse_mem Y hne hcomp hconv hY_comp f hcont
      (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 k ω
  have hm (k : ℕ) : Measurable (barZ k) := by
    obtain ⟨g, hmg, heq⟩ := onlineBestResponse_factors_through_zoegPreMap Y hne hcomp hconv
      hY_comp f hcont (fun _ ↦ h1) (fun _ ↦ h2) μ (fun _ ↦ t) z0 k
    exact (show barZ k = g ∘ zoegPreMap m (fun _ ↦ t) k from funext heq) ▸
      hmg.comp (measurable_zoegPreMap m (fun _ ↦ t) k)
  have hDz_sq : Dz ^ 2 = (n : ℝ) + Dy ^ 2 := Real.sq_sqrt (by positivity)
  have hpt0 (ω) : ‖z0 - barZ 0 ω‖ ^ 2 ≤ (n : ℝ) + Dy ^ 2 := by
    calc ‖z0 - barZ 0 ω‖ ^ 2
        ≤ Dz ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le_sqrt_add_sq_of_mem_prodSetLp hDy hz0 (hmem 0 ω)) 2
      _ = (n : ℝ) + Dy ^ 2 := hDz_sq
  have hptP (ω) : pathLength (fun k ↦ barZ k ω) N ≤ (N : ℝ) * Dz := by
    rw [pathLength_def]
    calc ∑ k ∈ Finset.range N, ‖barZ (k + 1) ω - barZ k ω‖
        ≤ ∑ _k ∈ Finset.range N, Dz := Finset.sum_le_sum fun k _ ↦
          norm_sub_le_sqrt_add_sq_of_mem_prodSetLp hDy (hmem (k + 1) ω) (hmem k ω)
      _ = (N : ℝ) * Dz := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hint0 : Integrable (fun ω ↦ ‖z0 - barZ 0 ω‖ ^ 2) P :=
    integrable_bounded_r ((measurable_const.sub (hm 0)).norm.pow_const 2) fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact hpt0 ω
  have hm_path : Measurable (fun ω ↦ pathLength (fun k ↦ barZ k ω) N) := by
    simp_rw [pathLength_def]
    exact Finset.measurable_sum _ fun k _ ↦ ((hm (k + 1)).sub (hm k)).norm
  have hpath_nn (ω) : 0 ≤ pathLength (fun k ↦ barZ k ω) N := by
    rw [pathLength_def]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hintP : Integrable (fun ω ↦ pathLength (fun k ↦ barZ k ω) N) P :=
    integrable_bounded_r hm_path fun ω ↦ by
      rw [abs_of_nonneg (hpath_nn ω)]; exact hptP ω
  have hI0 : ∫ ω, ‖z0 - barZ 0 ω‖ ^ 2 ∂P ≤ (n : ℝ) + Dy ^ 2 :=
    (integral_mono hint0 (integrable_const _) hpt0).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have hIP : ∫ ω, pathLength (fun k ↦ barZ k ω) N ∂P ≤ (N : ℝ) * Dz :=
    (integral_mono hintP (integrable_const _) hptP).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have hAB : (∫ ω, ‖z0 - barZ 0 ω‖ ^ 2 ∂P) +
      3 * Dz * ∫ ω, pathLength (fun k ↦ barZ k ω) N ∂P ≤ B := by
    calc (∫ ω, ‖z0 - barZ 0 ω‖ ^ 2 ∂P) + 3 * Dz * ∫ ω, pathLength (fun k ↦ barZ k ω) N ∂P
        ≤ ((n : ℝ) + Dy ^ 2) + 3 * Dz * ((N : ℝ) * Dz) :=
          add_le_add hI0 (mul_le_mul_of_nonneg_left hIP (by positivity))
      _ = (n : ℝ) + Dy ^ 2 + 3 * (N : ℝ) * Dz ^ 2 := by ring
      _ = (3 * (N : ℝ) + 1) * ((n : ℝ) + Dy ^ 2) := by rw [hDz_sq]; ring
      _ ≤ B := by dsimp only [B]; linarith
  exact th_on_sqrt_dualityGap_of_bound hne hcomp hconv hY_comp N hcont hf hlip hgreedy hDy hz0 ht
    hμ_pos hμL hh1_pos hQ_pos hh1_le hB_pos hAB hh2_eq

end Papers.arxiv_2601_21243
