module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Feik, Nicolas Lanzetti, Saverio
   Bolognani, Florian Dörfler, Dario Paccagnan, "Strategically Robust Aggregative Games",
   arXiv:2604.23669 (v1), https://arxiv.org/abs/2604.23669. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2604_23669.Existence

/-!
# EV Charging: Coordination via Strategic Robustification

Section III of *Strategically Robust Aggregative Games* (`arXiv:2604.23669v1`): Section III-A
(`evChargingGame`, SRWE existence, large-$\sigma_{\max}$ invariance, `caseStudyEVGame`),
Sections III-B & III-C (`evSocialCost`, `evPriceOfAnarchy`, `twoRegimeEVGame`, optimal cost
$\frac{27}{4}c$, WE $\mathrm{PoA}(0)=4/3$, Case-1 erratum at $\varepsilon=6/5$ with
$\mathrm{PoA}=76/75$, and sharp coordination $\mathrm{PoA}=1$ at $\varepsilon^*=3/2$).
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Papers.arxiv_2604_23669

/-! ### 1. Euclidean Space and Worst-Case Integral Helpers -/
private lemma euclidean_norm_rpow_two {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ (2 : ℝ) = ∑ k : Fin n, (x k) ^ 2 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
private lemma isCompact_euclidean_box {n : ℕ} (a b : Fin n → ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | ∀ k, x k ∈ Icc (a k) (b k)} := by
  suffices h : {x : EuclideanSpace ℝ (Fin n) | ∀ k, x k ∈ Icc (a k) (b k)} =
      WithLp.toLp 2 '' pi univ fun k ↦ Icc (a k) (b k) from
    h ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  ext; exact ⟨fun hx ↦ ⟨_, fun k _ ↦ hx k, rfl⟩, fun ⟨_, hy, rfl⟩ k ↦ hy k trivial⟩
private lemma convex_euclidean_box {n : ℕ} (a b : Fin n → ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin n) | ∀ k, x k ∈ Icc (a k) (b k)} :=
  fun _ hx _ hy _ _ hu hv huv k ↦ convex_Icc (a k) (b k) (hx k) (hy k) hu hv huv
private lemma integral_norm_sub_le_of_mem_ambiguitySet {n : ℕ}
    {Xσ : Set (EuclideanSpace ℝ (Fin n))} (hXσ : IsCompact Xσ) {p ε : ℝ} (hp : 1 ≤ p)
    (hε : 0 < ε) {σ : EuclideanSpace ℝ (Fin n)} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ ∈ ambiguitySet Xσ p ε σ) : ∫ s, ‖s - σ‖ ∂μ ≤ ε := by
  obtain ⟨hμp, hint⟩ := (mem_ambiguitySet_iff_integral_le hXσ hp hε.le).mp hμ
  have := hμp.1
  rcases eq_or_lt_of_le hp with rfl | hp_gt; · simpa using hint
  have hpq := Real.HolderConjugate.conjExponent hp_gt
  have hsub : Continuous fun s : EuclideanSpace ℝ (Fin n) ↦ ‖s - σ‖ :=
    (continuous_id.sub continuous_const).norm
  have h_p := integrable_of_mem_probMeasuresOn hXσ hμp
    (hsub.rpow_const fun _ ↦ Or.inr (zero_lt_one.trans hp_gt).le)
  refine (div_le_one hε).mp ?_
  calc (∫ s, ‖s - σ‖ ∂μ) / ε = ∫ s, ‖s - σ‖ / ε ∂μ := (integral_div ε _).symm
    _ ≤ ∫ s, ((‖s - σ‖ ^ p / ε ^ p) / p + 1 / p.conjExponent) ∂μ := integral_mono
        (integrable_of_mem_probMeasuresOn hXσ hμp (hsub.div_const ε))
        (((h_p.div_const _).div_const _).add (integrable_const _)) fun s ↦ by
          simpa [mul_one, Real.div_rpow (norm_nonneg _) hε.le, Real.one_rpow] using
            Real.young_inequality_of_nonneg (div_nonneg (norm_nonneg _) hε.le) zero_le_one hpq
    _ = ((∫ s, ‖s - σ‖ ^ p ∂μ) / ε ^ p) / p + 1 / p.conjExponent := by
        rw [integral_add ((h_p.div_const _).div_const _) (integrable_const _)]; simp [integral_div]
    _ ≤ ((ε ^ p) / ε ^ p) / p + 1 / p.conjExponent := by gcongr
    _ = 1 := by rw [div_self (Real.rpow_pos_of_pos hε p).ne', one_div, one_div,
        (Real.holderConjugate_iff.mp hpq).2]

/-! ### 2. Section III-A: EV Charging Game Formulation -/
/-- Player $i$'s action set $\{x^i \in [0, \bar{x}^i] : \sum_k x_k^i \ge \theta^i\}$. -/
def evActionSet {N n : ℕ} (xBar : Fin N → Fin n → ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x_i | (∀ k, x_i k ∈ Icc 0 (xBar i k)) ∧ θ i ≤ ∑ k, x_i k}
lemma evActionSet_def {N n : ℕ} (xBar : Fin N → Fin n → ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    evActionSet xBar θ i = {x_i | (∀ k, x_i k ∈ Icc 0 (xBar i k)) ∧ θ i ≤ ∑ k, x_i k} := by rfl
@[simp, grind =] lemma mem_evActionSet_iff {N n : ℕ} {xBar : Fin N → Fin n → ℝ} {θ : Fin N → ℝ}
    {i : Fin N} {x_i : EuclideanSpace ℝ (Fin n)} : x_i ∈ evActionSet xBar θ i ↔
      (∀ k, x_i k ∈ Icc 0 (xBar i k)) ∧ θ i ≤ ∑ k, x_i k := by rfl
/-- Electricity unit price $p_k(\sigma_k) := (\sigma_k + d_k) / \kappa_k$. -/
def evPrice {n : ℕ} (d κ : Fin n → ℝ) (k : Fin n) (σ_k : ℝ) : ℝ := (σ_k + d k) / κ k
lemma evPrice_def {n : ℕ} (d κ : Fin n → ℝ) (k : Fin n) (σ_k : ℝ) :
    evPrice d κ k σ_k = (σ_k + d k) / κ k := by rfl
/-- Normalized aggregate charging profile $\sigma_k(x) := \frac{1}{N} \sum_{i=1}^N x_k^i$. -/
def evAggregate (N n : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k ↦ (1 / (N : ℝ)) * ∑ i : Fin N, x i k)
lemma evAggregate_def (N n : ℕ) : evAggregate N n = fun x : Fin N → EuclideanSpace ℝ (Fin n) ↦
    WithLp.toLp 2 (fun k ↦ (1 / (N : ℝ)) * ∑ i : Fin N, x i k) := by rfl
@[simp, grind =] lemma evAggregate_apply (N n : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin n))
    (k : Fin n) : evAggregate N n x k = (1 / (N : ℝ)) * ∑ i : Fin N, x i k := by rfl
theorem continuous_evAggregate (N n : ℕ) : Continuous (evAggregate N n) :=
  (evAggregate_def N n).symm ▸ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
    continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      (PiLp.continuous_apply 2 _ k).comp (continuous_apply i)))
/-- Player charging cost $J^i(x^i, \sigma) := \sum_{k=1}^n x_k^i p_k(\sigma_k)$. -/
def evCost {n : ℕ} (d κ : Fin n → ℝ) (x_i σ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin n, x_i k * evPrice d κ k (σ k)
lemma evCost_def {n : ℕ} (d κ : Fin n → ℝ) (x_i σ : EuclideanSpace ℝ (Fin n)) :
    evCost d κ x_i σ = ∑ k : Fin n, x_i k * evPrice d κ k (σ k) := by rfl
/-- The $N$-player, $n$-period EV charging aggregative game of Section III-A. -/
def evChargingGame {N n : ℕ} (xBar : Fin N → Fin n → ℝ) (θ : Fin N → ℝ) (d κ : Fin n → ℝ) :
    AggregativeGame N (EuclideanSpace ℝ (Fin n)) :=
  ⟨evActionSet xBar θ, evAggregate N n, fun _ x_i σ ↦ evCost d κ x_i σ⟩
lemma evChargingGame_def {N n : ℕ} (xBar : Fin N → Fin n → ℝ) (θ : Fin N → ℝ) (d κ : Fin n → ℝ) :
    evChargingGame xBar θ d κ =
      ⟨evActionSet xBar θ, evAggregate N n, fun _ x_i σ ↦ evCost d κ x_i σ⟩ := by rfl
@[simp] lemma evChargingGame_actionSet {N n : ℕ} (xBar : Fin N → Fin n → ℝ) (θ : Fin N → ℝ)
    (d κ : Fin n → ℝ) (i : Fin N) :
    (evChargingGame xBar θ d κ).actionSet i = evActionSet xBar θ i := by rfl
@[simp] lemma evChargingGame_aggregate {N n : ℕ} (xBar : Fin N → Fin n → ℝ) (θ : Fin N → ℝ)
    (d κ : Fin n → ℝ) : (evChargingGame xBar θ d κ).aggregate = evAggregate N n := by rfl
@[simp] lemma evChargingGame_cost {N n : ℕ} (xBar : Fin N → Fin n → ℝ) (θ : Fin N → ℝ)
    (d κ : Fin n → ℝ) (i : Fin N) (x_i σ : EuclideanSpace ℝ (Fin n)) :
    (evChargingGame xBar θ d κ).cost i x_i σ = evCost d κ x_i σ := by rfl
/-- Box aggregate space $\mathcal{X}_\sigma := [0, \sigma_{\max}]^n$. -/
def evBoxAggregateSpace (n : ℕ) (σ_max : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {σ | ∀ k : Fin n, σ k ∈ Icc 0 σ_max}
lemma evBoxAggregateSpace_def (n : ℕ) (σ_max : ℝ) :
    evBoxAggregateSpace n σ_max = {σ | ∀ k : Fin n, σ k ∈ Icc 0 σ_max} := by rfl
@[simp, grind =] lemma mem_evBoxAggregateSpace_iff {n : ℕ} {σ_max : ℝ}
    {σ : EuclideanSpace ℝ (Fin n)} :
    σ ∈ evBoxAggregateSpace n σ_max ↔ ∀ k : Fin n, σ k ∈ Icc 0 σ_max := by rfl
theorem isCompact_evBoxAggregateSpace (n : ℕ) (σ_max : ℝ) :
    IsCompact (evBoxAggregateSpace n σ_max) :=
  (evBoxAggregateSpace_def n σ_max).symm ▸ isCompact_euclidean_box (fun _ ↦ 0) (fun _ ↦ σ_max)
theorem convex_evBoxAggregateSpace (n : ℕ) (σ_max : ℝ) : Convex ℝ (evBoxAggregateSpace n σ_max) :=
  (evBoxAggregateSpace_def n σ_max).symm ▸ convex_euclidean_box (fun _ ↦ 0) (fun _ ↦ σ_max)
theorem nonempty_evBoxAggregateSpace (n : ℕ) {σ_max : ℝ} (hσ_max : 0 ≤ σ_max) :
    (evBoxAggregateSpace n σ_max).Nonempty := ⟨0, fun _ ↦ ⟨le_rfl, hσ_max⟩⟩
theorem evActionSet_nonempty {N n : ℕ} {xBar : Fin N → Fin n → ℝ} {θ : Fin N → ℝ}
    (hxBar : ∀ i k, 0 ≤ xBar i k) (hθ : ∀ i, θ i ≤ ∑ k, xBar i k) (i : Fin N) :
    (evActionSet xBar θ i).Nonempty := ⟨WithLp.toLp 2 (xBar i), fun k ↦ ⟨hxBar i k, le_rfl⟩, hθ i⟩
theorem evActionSet_compact {N n : ℕ} (xBar : Fin N → Fin n → ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    IsCompact (evActionSet xBar θ i) := (evActionSet_def xBar θ i).symm ▸
  (isCompact_euclidean_box (fun _ ↦ 0) (xBar i)).inter_right (isClosed_le continuous_const
    (continuous_finsetSum Finset.univ fun k _ ↦ PiLp.continuous_apply 2 _ k))
theorem evActionSet_convex {N n : ℕ} (xBar : Fin N → Fin n → ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    Convex ℝ (evActionSet xBar θ i) := fun x hx y hy a b ha hb hab ↦
  ⟨convex_euclidean_box (fun _ ↦ 0) (xBar i) hx.1 hy.1 ha hb hab, by
    rw [show ∑ k : Fin n, (a • x + b • y) k = a * ∑ k, x k + b * ∑ k, y k by
      simp [Finset.mul_sum, ← Finset.sum_add_distrib]]
    nlinarith [hx.2, hy.2, show a * θ i + b * θ i = θ i by rw [← add_mul, hab, one_mul]]⟩
theorem convexOn_evCost {n : ℕ} (d κ : Fin n → ℝ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (hS : Convex ℝ S) (σ : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ S (fun x_i ↦ evCost d κ x_i σ) := ⟨hS, fun x _ y _ a b _ _ _ ↦ by
  simp only [evCost_def, evPrice_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)⟩
theorem continuous_evCost {n : ℕ} (d κ : Fin n → ℝ) : Continuous
    (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ evCost d κ q.1 q.2) := by
  simp_rw [evCost_def, evPrice_def]; exact continuous_finsetSum Finset.univ fun k _ ↦
    ((PiLp.continuous_apply 2 _ k).comp continuous_fst).mul
      ((((PiLp.continuous_apply 2 _ k).comp continuous_snd).add continuous_const).div_const _)
/-- `evChargingGame` satisfies `IsConvexAggregativeGame`. -/
theorem isConvexAggregativeGame_evChargingGame {N n : ℕ} {xBar : Fin N → Fin n → ℝ}
    {θ : Fin N → ℝ} (d κ : Fin n → ℝ) (hxBar : ∀ i k, 0 ≤ xBar i k)
    (hθ : ∀ i, θ i ≤ ∑ k, xBar i k) : IsConvexAggregativeGame (evChargingGame xBar θ d κ) :=
  ⟨evActionSet_nonempty hxBar hθ, evActionSet_compact xBar θ, evActionSet_convex xBar θ,
    fun i σ ↦ convexOn_evCost d κ (evActionSet xBar θ i) (evActionSet_convex xBar θ i) σ,
    (continuous_evAggregate N n).continuousOn, fun _ ↦ continuous_evCost d κ⟩
/-- `evBoxAggregateSpace n σ_max` satisfies `IsCompactAggregateSpace`. -/
theorem isCompactAggregateSpace_evBoxAggregateSpace {N n : ℕ} (xBar : Fin N → Fin n → ℝ)
    (θ : Fin N → ℝ) (d κ : Fin n → ℝ) {σ_max : ℝ}
    (hub : ∀ k : Fin n, (1 / (N : ℝ)) * (∑ i : Fin N, xBar i k) ≤ σ_max) :
    IsCompactAggregateSpace (evChargingGame xBar θ d κ) (evBoxAggregateSpace n σ_max) :=
  ⟨isCompact_evBoxAggregateSpace n σ_max, fun _ ⟨x, hx, hagg⟩ k ↦ hagg ▸ by
    rw [AggregativeGame.mem_jointActionSet_iff] at hx
    simp only [evChargingGame_aggregate, evAggregate_apply, mem_Icc]
    exact ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ((hx i).1 k).1),
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ((hx i).1 k).2)
        (by positivity)).trans (hub k)⟩⟩
/-- Existence of a pure strategically robust Wardrop equilibrium for `evChargingGame`. -/
theorem exists_evChargingGame_isStrategicallyRobustWardropEquilibrium {N n : ℕ}
    {xBar : Fin N → Fin n → ℝ} {θ : Fin N → ℝ} (d κ : Fin n → ℝ) (hxBar : ∀ i k, 0 ≤ xBar i k)
    (hθ : ∀ i, θ i ≤ ∑ k, xBar i k) {σ_max p ε : ℝ} (hub : ∀ k : Fin n, (1 / (N : ℝ)) *
      (∑ i : Fin N, xBar i k) ≤ σ_max) (hp : 1 ≤ p) (hε : 0 ≤ ε) :
    ∃ xW : Fin N → EuclideanSpace ℝ (Fin n),
      (evChargingGame xBar θ d κ).IsStrategicallyRobustWardropEquilibrium
        (evBoxAggregateSpace n σ_max) p ε xW :=
  (evChargingGame xBar θ d κ).exists_isStrategicallyRobustWardropEquilibrium
    (isConvexAggregativeGame_evChargingGame d κ hxBar hθ)
    (isCompactAggregateSpace_evBoxAggregateSpace xBar θ d κ hub) hp hε

/-! ### 3. Closed-Form Worst-Case/Dual Cost and Large-$\sigma_{\max}$ Invariance -/
private lemma affine_worstCaseCost_eq {N n : ℕ}
    (G : AggregativeGame N (EuclideanSpace ℝ (Fin n))) (α β : Fin n → ℝ) (hα : ∀ k, 0 ≤ α k)
    (i : Fin N) (x_i : EuclideanSpace ℝ (Fin n)) (hx_nn : ∀ k, 0 ≤ x_i k)
    (hcost : ∀ σ', G.cost i x_i σ' = ∑ k : Fin n, x_i k * (α k * σ' k + β k))
    {σ_max p ε : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε) {σ : EuclideanSpace ℝ (Fin n)}
    (hσ : σ ∈ evBoxAggregateSpace n σ_max)
    (h_large : ∀ k : Fin n, x_i k * α k ≠ 0 → σ k + ε ≤ σ_max) :
    G.worstCaseCost (evBoxAggregateSpace n σ_max) p ε i x_i σ =
      G.cost i x_i σ + ε * √(∑ k : Fin n, (x_i k * α k) ^ 2) := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos; · simp [G.worstCaseCost_zero hσ hp i x_i]
  let Xσ := evBoxAggregateSpace n σ_max; let g := WithLp.toLp 2 (fun k ↦ x_i k * α k)
  have hXσ := isCompact_evBoxAggregateSpace n σ_max
  have hg_norm : ‖g‖ = √(∑ k : Fin n, (x_i k * α k) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs])
  have hcost_cont : Continuous (G.cost i x_i) := (funext hcost : G.cost i x_i = _) ▸
    continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul
      ((continuous_const.mul (PiLp.continuous_apply 2 _ k)).add continuous_const)
  have h_ub_mu : ∀ μ ∈ ambiguitySet Xσ p ε σ,
      G.expectedCost i x_i μ ≤ G.cost i x_i σ + ε * ‖g‖ := fun μ hμ ↦ by
    have := hμ.1.1; have hn : Integrable (fun s ↦ ‖s - σ‖) μ :=
      integrable_of_mem_probMeasuresOn hXσ hμ.1 (continuous_id.sub continuous_const).norm
    have h1 : G.expectedCost i x_i μ ≤ ∫ s, (G.cost i x_i σ + ‖g‖ * ‖s - σ‖) ∂μ :=
      integral_mono (integrable_of_mem_probMeasuresOn hXσ hμ.1 hcost_cont)
        ((integrable_const (G.cost i x_i σ)).add (hn.const_mul ‖g‖)) fun s ↦ by
          have hd : G.cost i x_i s - G.cost i x_i σ = inner ℝ g (s - σ) := by
            rw [hcost s, hcost σ, ← Finset.sum_sub_distrib, PiLp.inner_apply]
            exact Finset.sum_congr rfl fun k _ ↦ by
              change x_i k * (α k * s k + β k) - x_i k * (α k * σ k + β k) =
                (s k - σ k) * (x_i k * α k); ring
          linarith [real_inner_le_norm g (s - σ)]
    rw [integral_add (integrable_const _) (hn.const_mul _), integral_const, integral_const_mul,
      probReal_univ, one_smul] at h1
    nlinarith [integral_norm_sub_le_of_mem_ambiguitySet hXσ hp hε_pos hμ, norm_nonneg g]
  have hbdd : BddAbove (G.expectedCost i x_i '' ambiguitySet Xσ p ε σ) :=
    ⟨G.cost i x_i σ + ε * ‖g‖, fun _ ⟨μ, hμ, h⟩ ↦ h ▸ h_ub_mu μ hμ⟩
  let S : ℝ := ∑ k : Fin n, (x_i k * α k) ^ 2
  rw [← hg_norm, AggregativeGame.worstCaseCost_def]; refine le_antisymm
    (csSup_le ((ambiguitySet_nonempty hσ p ε).image _) fun _ ⟨μ, hμ, h⟩ ↦ h ▸ h_ub_mu μ hμ) ?_
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun k _ ↦ sq_nonneg (x_i k * α k) : 0 ≤ S) with
    hS0 | hS_pos
  · rw [show ‖g‖ = 0 by rw [hg_norm, ← hS0, Real.sqrt_zero], mul_zero, add_zero,
      ← G.expectedCost_dirac i x_i σ]
    exact le_csSup hbdd (mem_image_of_mem _ (dirac_mem_ambiguitySet hσ p))
  · have hrt_pos : 0 < √S := Real.sqrt_pos.mpr hS_pos
    let t := ε / √S; let σ_hat : EuclideanSpace ℝ (Fin n) := σ + t • g
    have ht : 0 ≤ t := div_nonneg hε_pos.le hrt_pos.le
    have hσ_hat_mem : σ_hat ∈ Xσ := fun k ↦ ⟨add_nonneg (hσ k).1 (mul_nonneg ht
        (mul_nonneg (hx_nn k) (hα k))), by
      by_cases h0 : x_i k * α k = 0; · simp [σ_hat, g, h0, (hσ k).2]
      have := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (Finset.single_le_sum
        (fun j _ ↦ sq_nonneg (x_i j * α j)) (Finset.mem_univ k))) ht).trans
          (div_mul_cancel₀ ε hrt_pos.ne').le
      dsimp [σ_hat, g]; linarith [h_large k h0]⟩
    have hdist : ‖σ_hat - σ‖ ≤ ε := by
      rw [show σ_hat - σ = t • g by simp [σ_hat], norm_smul, Real.norm_of_nonneg ht, hg_norm]
      exact (div_mul_cancel₀ ε hrt_pos.ne').le
    have hexp : G.expectedCost i x_i (Measure.dirac σ_hat) = G.cost i x_i σ + ε * ‖g‖ := by
      rw [AggregativeGame.expectedCost_dirac, hcost σ_hat, hcost σ, hg_norm]
      have hdiff : ∑ k, x_i k * (α k * σ_hat k + β k) - ∑ k, x_i k * (α k * σ k + β k) =
          t * S := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp [σ_hat, g]; ring
      have := Real.mul_self_sqrt hS_pos.le; nlinarith [div_mul_cancel₀ ε hrt_pos.ne']
    exact hexp ▸ le_csSup hbdd (mem_image_of_mem _
      (dirac_mem_ambiguitySet_of_dist_le hp hε_pos.le hσ_hat_mem hdist))
/-- Closed-form worst-case cost for `evChargingGame` when $\sigma_k+\varepsilon\le\sigma_{\max}$. -/
theorem evChargingGame_worstCaseCost_eq_of_sufficiently_large_sigma_max {N n : ℕ}
    {xBar : Fin N → Fin n → ℝ} {θ : Fin N → ℝ} {d κ : Fin n → ℝ} {σ_max p ε : ℝ}
    (hκ : ∀ k : Fin n, 0 < κ k) (hp : 1 ≤ p) (hε : 0 ≤ ε) (i : Fin N)
    {x_i : EuclideanSpace ℝ (Fin n)} (hx_i : x_i ∈ evActionSet xBar θ i)
    {σ : EuclideanSpace ℝ (Fin n)} (hσ : σ ∈ evBoxAggregateSpace n σ_max)
    (h_large : ∀ k : Fin n, σ k + ε ≤ σ_max) :
    (evChargingGame xBar θ d κ).worstCaseCost (evBoxAggregateSpace n σ_max) p ε i x_i σ =
      evCost d κ x_i σ + ε * √(∑ k : Fin n, (x_i k / κ k) ^ 2) := by
  simpa [div_eq_mul_inv] using affine_worstCaseCost_eq (evChargingGame xBar θ d κ)
    (fun k ↦ (κ k)⁻¹) (fun k ↦ d k / κ k) (fun k ↦ inv_nonneg.mpr (hκ k).le) i x_i
    (fun k ↦ (hx_i.1 k).1) (fun σ' ↦ by
      simp only [evChargingGame_cost, evCost_def, evPrice_def]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring) hp hε hσ (fun k _ ↦ h_large k)
/-- Equilibrium-level invariance of `evChargingGame` for large $\sigma_{\max}$. -/
theorem evChargingGame_isStrategicallyRobustWardropEquilibrium_iff_of_sufficiently_large_sigma_max
    {N n : ℕ} (xBar : Fin N → Fin n → ℝ) (θ : Fin N → ℝ) (d κ : Fin n → ℝ)
    (hκ : ∀ k : Fin n, 0 < κ k) {p ε σ_max₁ σ_max₂ : ℝ} (hp : 1 ≤ p) (hε : 0 ≤ ε)
    (h₁₂ : σ_max₁ ≤ σ_max₂) (h_large : ∀ k : Fin n, (1 / (N : ℝ)) * (∑ j : Fin N, xBar j k) +
      ε ≤ σ_max₁) (xW : Fin N → EuclideanSpace ℝ (Fin n)) :
    (evChargingGame xBar θ d κ).IsStrategicallyRobustWardropEquilibrium
        (evBoxAggregateSpace n σ_max₁) p ε xW ↔
      (evChargingGame xBar θ d κ).IsStrategicallyRobustWardropEquilibrium
        (evBoxAggregateSpace n σ_max₂) p ε xW := by
  simp only [AggregativeGame.isStrategicallyRobustWardropEquilibrium_def]
  refine and_congr_right fun hxW ↦ ?_; rw [AggregativeGame.mem_jointActionSet_iff] at hxW
  have hσ_large₁ (k : Fin n) : (evChargingGame xBar θ d κ).aggregate xW k + ε ≤ σ_max₁ := by
    simp only [evChargingGame_aggregate, evAggregate_apply]
    linarith [mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
      ((hxW j).1 k).2) (by positivity : 0 ≤ (1 : ℝ) / N), h_large k]
  have hσ₁ : (evChargingGame xBar θ d κ).aggregate xW ∈ evBoxAggregateSpace n σ_max₁ := fun k ↦
    ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ((hxW j).1 k).1),
      by linarith [hσ_large₁ k]⟩
  have hσ₂ : _ ∈ evBoxAggregateSpace n σ_max₂ := fun k ↦ ⟨(hσ₁ k).1, (hσ₁ k).2.trans h₁₂⟩
  refine forall_congr' fun i ↦ forall₂_congr fun x_i hx_i ↦ ?_
  have hw (s) := @evChargingGame_worstCaseCost_eq_of_sufficiently_large_sigma_max N n xBar θ d κ s
    p ε hκ hp hε i
  rw [hw σ_max₁ (hxW i) hσ₁ hσ_large₁, hw σ_max₁ hx_i hσ₁ hσ_large₁,
    hw σ_max₂ (hxW i) hσ₂ fun k ↦ (hσ_large₁ k).trans h₁₂,
    hw σ_max₂ hx_i hσ₂ fun k ↦ (hσ_large₁ k).trans h₁₂]
/-- Closed-form $p = 2$ dual augmented cost for `evChargingGame`. -/
theorem evChargingGame_augmentedCost_eq_closed_form {N n : ℕ}
    {xBar : Fin N → Fin n → ℝ} {θ : Fin N → ℝ} {d κ : Fin n → ℝ}
    (hκ : ∀ k : Fin n, 0 < κ k) {σ_max : ℝ} (ε : ℝ) (i : Fin N)
    {x_i : EuclideanSpace ℝ (Fin n)} (hx_i : x_i ∈ evActionSet xBar θ i)
    {σ : EuclideanSpace ℝ (Fin n)} (hσ : σ ∈ evBoxAggregateSpace n σ_max) {lam : ℝ}
    (hlam : 0 < lam) (h_large : ∀ k : Fin n, σ k + x_i k / (2 * lam * κ k) ≤ σ_max) :
    (evChargingGame xBar θ d κ).augmentedCost (evBoxAggregateSpace n σ_max) 2 ε i (x_i, lam) σ =
      evCost d κ x_i σ + (∑ k : Fin n, (x_i k) ^ 2 / (4 * lam * (κ k) ^ 2)) +
        lam * (ε ^ (2 : ℝ)) := by
  rw [AggregativeGame.augmentedCost_def]; congr 1; dsimp only
  let σ_star := WithLp.toLp 2 (fun k ↦ σ k + x_i k / (2 * lam * κ k))
  have hσ_star_mem : σ_star ∈ evBoxAggregateSpace n σ_max := fun k ↦ ⟨add_nonneg (hσ k).1
    (div_nonneg (hx_i.1 k).1 (mul_nonneg (mul_nonneg zero_le_two hlam.le) (hκ k).le)), h_large k⟩
  let M : ℝ := evCost d κ x_i σ + ∑ k : Fin n, (x_i k) ^ 2 / (4 * lam * (κ k) ^ 2)
  let g (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
    (evChargingGame xBar θ d κ).cost i x_i s - lam * ‖σ - s‖ ^ (2 : ℝ)
  have hg_id (s) : g s = M - lam * ∑ k : Fin n, (s k - σ_star k) ^ 2 := by
    simp only [g, M, evChargingGame_cost, evCost_def, evPrice_def, euclidean_norm_rpow_two,
      Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have := (hκ k).ne'; have := hlam.ne'; dsimp [σ_star]; field_simp; ring
  have hg_le (s) : g s ≤ M := by
    rw [hg_id]; linarith [mul_nonneg hlam.le
      (Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ sq_nonneg (s k - σ_star k))]
  change sSup (g '' evBoxAggregateSpace n σ_max) = M
  exact le_antisymm (csSup_le ⟨g σ_star, mem_image_of_mem g hσ_star_mem⟩ fun _ ⟨s, _, hs⟩ ↦
    hs ▸ hg_le s) ((show g σ_star = M by simp [hg_id]) ▸ le_csSup
      ⟨M, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hg_le s⟩ (mem_image_of_mem g hσ_star_mem))
/-- Invariance of the $p = 2$ dual augmented cost with respect to large $\sigma_{\max}$. -/
theorem evChargingGame_augmentedCost_eq_of_sufficiently_large_sigma_max {N n : ℕ}
    {xBar : Fin N → Fin n → ℝ} {θ : Fin N → ℝ} {d κ : Fin n → ℝ}
    (hκ : ∀ k : Fin n, 0 < κ k) {σ_max₁ σ_max₂ : ℝ} (h₁₂ : σ_max₁ ≤ σ_max₂) (ε : ℝ) (i : Fin N)
    {x_i : EuclideanSpace ℝ (Fin n)} (hx_i : x_i ∈ evActionSet xBar θ i)
    {σ : EuclideanSpace ℝ (Fin n)} (hσ : σ ∈ evBoxAggregateSpace n σ_max₁)
    {lam : ℝ} (hlam : 0 < lam) (h_large : ∀ k : Fin n, σ k + x_i k / (2 * lam * κ k) ≤ σ_max₁) :
    (evChargingGame xBar θ d κ).augmentedCost (evBoxAggregateSpace n σ_max₁) 2 ε i (x_i, lam) σ =
      (evChargingGame xBar θ d κ).augmentedCost
        (evBoxAggregateSpace n σ_max₂) 2 ε i (x_i, lam) σ := by
  have hσ₂ : σ ∈ evBoxAggregateSpace n σ_max₂ := fun k ↦ ⟨(hσ k).1, (hσ k).2.trans h₁₂⟩
  rw [evChargingGame_augmentedCost_eq_closed_form hκ ε i hx_i hσ hlam h_large,
    evChargingGame_augmentedCost_eq_closed_form hκ ε i hx_i hσ₂ hlam fun k ↦ (h_large k).trans h₁₂]

/-! ### 4. Section III-A Concrete Case Study ($N = 100$, $n = 24$) -/
/-- Noon-indexed upper bound: `2` on overnight hours 5pm–10am (`5 ≤ k.val ≤ 22`), `0` elsewhere. -/
def caseStudyUpperBound : Fin 24 → ℝ := fun k ↦ if 5 ≤ k.val ∧ k.val ≤ 22 then 2 else 0
lemma caseStudyUpperBound_def :
    caseStudyUpperBound = fun k : Fin 24 ↦ if 5 ≤ k.val ∧ k.val ≤ 22 then 2 else 0 := by rfl
@[simp] lemma caseStudyUpperBound_apply (k : Fin 24) :
    caseStudyUpperBound k = if 5 ≤ k.val ∧ k.val ≤ 22 then 2 else 0 := by rfl
/-- Section III-A case-study EV game ($N = 100$, $n = 24$, $\theta^i = 9$, $\kappa_k = 1$). -/
def caseStudyEVGame (d : Fin 24 → ℝ) : AggregativeGame 100 (EuclideanSpace ℝ (Fin 24)) :=
  evChargingGame (fun _ ↦ caseStudyUpperBound) (fun _ ↦ 9) d (fun _ ↦ 1)
lemma caseStudyEVGame_def (d : Fin 24 → ℝ) : caseStudyEVGame d =
    evChargingGame (fun _ ↦ caseStudyUpperBound) (fun _ ↦ 9) d (fun _ ↦ 1) := by rfl
@[simp] lemma caseStudyEVGame_actionSet (d : Fin 24 → ℝ) (i : Fin 100) :
    (caseStudyEVGame d).actionSet i =
      evActionSet (fun _ : Fin 100 ↦ caseStudyUpperBound) (fun _ : Fin 100 ↦ 9) i := by rfl
@[simp] lemma caseStudyEVGame_aggregate (d : Fin 24 → ℝ) :
    (caseStudyEVGame d).aggregate = evAggregate 100 24 := by rfl
@[simp] lemma caseStudyEVGame_cost (d : Fin 24 → ℝ) (i : Fin 100)
    (x_i σ : EuclideanSpace ℝ (Fin 24)) :
    (caseStudyEVGame d).cost i x_i σ = evCost d (fun _ ↦ 1) x_i σ := by rfl
private lemma caseStudyUpperBound_nonneg (k : Fin 24) : 0 ≤ caseStudyUpperBound k := by
  rw [caseStudyUpperBound_apply]; split_ifs <;> norm_num
private lemma nine_le_sum_caseStudyUpperBound : (9 : ℝ) ≤ ∑ k : Fin 24, caseStudyUpperBound k := by
  have h : (∑ k : Fin 24, if 5 ≤ k.val ∧ k.val ≤ 22 then (2 : ℝ) else 0) = 36 := by
    rw [← Finset.sum_filter]; norm_num [show (Finset.univ.filter fun k : Fin 24 ↦
      5 ≤ k.val ∧ k.val ≤ 22).card = 18 by decide]
  simpa [caseStudyUpperBound_def] using h.ge.trans' (by norm_num)
private lemma caseStudyUpperBound_agg_le (N : ℕ) {σ_max : ℝ} (hσ_max : 2 ≤ σ_max) (k : Fin 24) :
    (1 / (N : ℝ)) * ∑ _i : Fin N, caseStudyUpperBound k ≤ σ_max := by
  rw [caseStudyUpperBound_apply]; split_ifs
  · by_cases hN : (N : ℝ) = 0; · simp [hN]; linarith
    simp [Finset.sum_const, nsmul_eq_mul]; field_simp; exact hσ_max
  · simp; linarith
theorem isConvexAggregativeGame_caseStudyEVGame (d : Fin 24 → ℝ) :
    IsConvexAggregativeGame (caseStudyEVGame d) :=
  isConvexAggregativeGame_evChargingGame d (fun _ ↦ 1)
    (fun _ k ↦ caseStudyUpperBound_nonneg k) (fun _ ↦ nine_le_sum_caseStudyUpperBound)
theorem exists_caseStudyEV_strategicallyRobustWardropEquilibrium (d : Fin 24 → ℝ)
    {σ_max p ε : ℝ} (hσ_max : 2 ≤ σ_max) (hp : 1 ≤ p) (hε : 0 ≤ ε) :
    ∃ xW : Fin 100 → EuclideanSpace ℝ (Fin 24),
      (caseStudyEVGame d).IsStrategicallyRobustWardropEquilibrium
        (evBoxAggregateSpace 24 σ_max) p ε xW :=
  exists_evChargingGame_isStrategicallyRobustWardropEquilibrium d (fun _ ↦ 1)
    (fun _ k ↦ caseStudyUpperBound_nonneg k) (fun _ ↦ nine_le_sum_caseStudyUpperBound)
    (caseStudyUpperBound_agg_le 100 hσ_max) hp hε

/-! ### 5. Sections III-B & III-C: Social Cost and Price of Anarchy -/
/-- Social cost $\mathrm{SC}(\sigma) := \sum_k (\alpha_k(\sigma_k+d_k)+\beta_k)(\sigma_k+d_k)$. -/
def evSocialCost {n : ℕ} (α β d : Fin n → ℝ) (σ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin n, (α k * (σ k + d k) + β k) * (σ k + d k)
lemma evSocialCost_def {n : ℕ} (α β d : Fin n → ℝ) (σ : EuclideanSpace ℝ (Fin n)) :
    evSocialCost α β d σ = ∑ k : Fin n, (α k * (σ k + d k) + β k) * (σ k + d k) := by rfl
theorem continuous_evSocialCost {n : ℕ} (α β d : Fin n → ℝ) : Continuous (evSocialCost α β d) :=
  (funext (evSocialCost_def α β d) : evSocialCost α β d = _) ▸
    continuous_finsetSum Finset.univ fun k _ ↦ ((continuous_const.mul
      ((PiLp.continuous_apply 2 _ k).add continuous_const)).add continuous_const).mul
        ((PiLp.continuous_apply 2 _ k).add continuous_const)
theorem evSocialCost_zero_baseDemand_eq_avg_cost {N n : ℕ} (α β : Fin n → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    evSocialCost α β 0 (evAggregate N n x) =
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ k : Fin n, x i k * (α k * (evAggregate N n x k) + β k) := by
  rw [evSocialCost_def, Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Pi.zero_apply, add_zero, ← Finset.sum_mul, evAggregate_apply]; ring
/-- Price of Anarchy of a profile $x_W$ with respect to `evSocialCost α β d`. -/
def evPriceOfAnarchy {N n : ℕ} (α β d : Fin n → ℝ)
    (G : AggregativeGame N (EuclideanSpace ℝ (Fin n))) (xW : Fin N → EuclideanSpace ℝ (Fin n)) :
    ℝ := evSocialCost α β d (G.aggregate xW) / sInf (evSocialCost α β d '' G.aggregateImage)
lemma evPriceOfAnarchy_def {N n : ℕ} (α β d : Fin n → ℝ)
    (G : AggregativeGame N (EuclideanSpace ℝ (Fin n))) (xW : Fin N → EuclideanSpace ℝ (Fin n)) :
    evPriceOfAnarchy α β d G xW = evSocialCost α β d (G.aggregate xW) /
      sInf (evSocialCost α β d '' G.aggregateImage) := by rfl
theorem one_le_evPriceOfAnarchy {N n : ℕ} (α β d : Fin n → ℝ)
    (G : AggregativeGame N (EuclideanSpace ℝ (Fin n))) {xW : Fin N → EuclideanSpace ℝ (Fin n)}
    (hxW : xW ∈ G.jointActionSet) (hbdd : BddBelow (evSocialCost α β d '' G.aggregateImage))
    (hpos : 0 < sInf (evSocialCost α β d '' G.aggregateImage)) :
    1 ≤ evPriceOfAnarchy α β d G xW :=
  (evPriceOfAnarchy_def α β d G xW).symm ▸ (one_le_div hpos).mpr
    (csInf_le hbdd (mem_image_of_mem _ (G.aggregate_mem_aggregateImage hxW)))
theorem evPriceOfAnarchy_eq_one_iff {N n : ℕ} (α β d : Fin n → ℝ)
    (G : AggregativeGame N (EuclideanSpace ℝ (Fin n)))
    (hpos : 0 < sInf (evSocialCost α β d '' G.aggregateImage))
    (xW : Fin N → EuclideanSpace ℝ (Fin n)) : evPriceOfAnarchy α β d G xW = 1 ↔
      evSocialCost α β d (G.aggregate xW) = sInf (evSocialCost α β d '' G.aggregateImage) :=
  div_eq_one_iff_eq hpos.ne'

/-! ### 6. Section III-C: $N$-Player, $n = 24$ Two-Regime EV Game -/
/-- Upper charging bound for the 24-hour two-regime EV game (`2` on `5 ≤ k.val ≤ 22`). -/
def twoRegimeUpperBound : Fin 24 → ℝ := caseStudyUpperBound
lemma twoRegimeUpperBound_def : twoRegimeUpperBound =
    fun k : Fin 24 ↦ if 5 ≤ k.val ∧ k.val ≤ 22 then 2 else 0 := by rfl
@[simp] lemma twoRegimeUpperBound_apply (k : Fin 24) :
    twoRegimeUpperBound k = if 5 ≤ k.val ∧ k.val ≤ 22 then 2 else 0 := by rfl
/-- Price slope $\alpha_k$: $c$ on linear-price hours 2am–10am (`14 ≤ k.val ≤ 22`). -/
def twoRegimeAlpha (c : ℝ) : Fin 24 → ℝ := fun k ↦ if 14 ≤ k.val ∧ k.val ≤ 22 then c else 0
lemma twoRegimeAlpha_def (c : ℝ) :
    twoRegimeAlpha c = fun k : Fin 24 ↦ if 14 ≤ k.val ∧ k.val ≤ 22 then c else 0 := by rfl
@[simp] lemma twoRegimeAlpha_apply (c : ℝ) (k : Fin 24) :
    twoRegimeAlpha c k = if 14 ≤ k.val ∧ k.val ≤ 22 then c else 0 := by rfl
/-- Price intercept $\beta_k$: $c$ on constant-price hours 5pm–1am (`5 ≤ k.val ≤ 13`). -/
def twoRegimeBeta (c : ℝ) : Fin 24 → ℝ := fun k ↦ if 5 ≤ k.val ∧ k.val ≤ 13 then c else 0
lemma twoRegimeBeta_def (c : ℝ) :
    twoRegimeBeta c = fun k : Fin 24 ↦ if 5 ≤ k.val ∧ k.val ≤ 13 then c else 0 := by rfl
@[simp] lemma twoRegimeBeta_apply (c : ℝ) (k : Fin 24) :
    twoRegimeBeta c k = if 5 ≤ k.val ∧ k.val ≤ 13 then c else 0 := by rfl
/-- Player cost $J^i(x^i, \sigma) = \sum_{k=0}^{23} x_k^i (\alpha_k \sigma_k + \beta_k)$. -/
def twoRegimeEVCost (c : ℝ) (x_i σ : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  ∑ k : Fin 24, x_i k * (twoRegimeAlpha c k * σ k + twoRegimeBeta c k)
lemma twoRegimeEVCost_def (c : ℝ) (x_i σ : EuclideanSpace ℝ (Fin 24)) : twoRegimeEVCost c x_i σ =
    ∑ k : Fin 24, x_i k * (twoRegimeAlpha c k * σ k + twoRegimeBeta c k) := by rfl
/-- The $N$-player, $n = 24$ two-regime EV charging game of Section III-C. -/
def twoRegimeEVGame (N : ℕ) (c : ℝ) : AggregativeGame N (EuclideanSpace ℝ (Fin 24)) :=
  ⟨evActionSet (fun _ ↦ twoRegimeUpperBound) (fun _ ↦ 9), evAggregate N 24,
    fun _ x_i σ ↦ twoRegimeEVCost c x_i σ⟩
lemma twoRegimeEVGame_def (N : ℕ) (c : ℝ) : twoRegimeEVGame N c = ⟨evActionSet
    (fun _ ↦ twoRegimeUpperBound) (fun _ ↦ 9), evAggregate N 24,
    fun _ x_i σ ↦ twoRegimeEVCost c x_i σ⟩ := by rfl
@[simp] lemma twoRegimeEVGame_actionSet (N : ℕ) (c : ℝ) (i : Fin N) :
    (twoRegimeEVGame N c).actionSet i =
      evActionSet (fun _ : Fin N ↦ twoRegimeUpperBound) (fun _ : Fin N ↦ 9) i := by rfl
@[simp] lemma twoRegimeEVGame_aggregate (N : ℕ) (c : ℝ) :
    (twoRegimeEVGame N c).aggregate = evAggregate N 24 := by rfl
@[simp] lemma twoRegimeEVGame_cost (N : ℕ) (c : ℝ) (i : Fin N)
    (x_i σ : EuclideanSpace ℝ (Fin 24)) :
    (twoRegimeEVGame N c).cost i x_i σ = twoRegimeEVCost c x_i σ := by rfl
/-- Standard Wardrop equilibrium profile ($\varepsilon = 0$): `1` on $B$ (`14 ≤ k.val ≤ 22`). -/
def twoRegimeEVStdProfile (N : ℕ) : Fin N → EuclideanSpace ℝ (Fin 24) :=
  fun _ ↦ WithLp.toLp 2 fun k ↦ if 14 ≤ k.val ∧ k.val ≤ 22 then 1 else 0
lemma twoRegimeEVStdProfile_def (N : ℕ) : twoRegimeEVStdProfile N =
    fun _ ↦ WithLp.toLp 2 fun k : Fin 24 ↦ if 14 ≤ k.val ∧ k.val ≤ 22 then 1 else 0 := by rfl
@[simp] lemma twoRegimeEVStdProfile_apply (N : ℕ) (i : Fin N) (k : Fin 24) :
    twoRegimeEVStdProfile N i k = if 14 ≤ k.val ∧ k.val ≤ 22 then 1 else 0 := by rfl
/-- Socially optimal profile: `1/2` on $A \cup B$ (`5 ≤ k.val ≤ 22`). -/
def twoRegimeEVOptProfile (N : ℕ) : Fin N → EuclideanSpace ℝ (Fin 24) :=
  fun _ ↦ WithLp.toLp 2 fun k ↦ if 5 ≤ k.val ∧ k.val ≤ 22 then 1 / 2 else 0
lemma twoRegimeEVOptProfile_def (N : ℕ) : twoRegimeEVOptProfile N =
    fun _ ↦ WithLp.toLp 2 fun k : Fin 24 ↦ if 5 ≤ k.val ∧ k.val ≤ 22 then 1 / 2 else 0 := by rfl
@[simp] lemma twoRegimeEVOptProfile_apply (N : ℕ) (i : Fin N) (k : Fin 24) :
    twoRegimeEVOptProfile N i k = if 5 ≤ k.val ∧ k.val ≤ 22 then 1 / 2 else 0 := by rfl
/-- Symmetric SRWE family ($\varepsilon \in [0, 3/2]$): $\varepsilon/3$ on $A$,
$1 - \varepsilon/3$ on $B$, $0$ on $D$. -/
def twoRegimeEVSymProfile (N : ℕ) (ε : ℝ) : Fin N → EuclideanSpace ℝ (Fin 24) := fun _ ↦
  WithLp.toLp 2 fun k ↦ if 5 ≤ k.val ∧ k.val ≤ 13 then ε / 3
    else if 14 ≤ k.val ∧ k.val ≤ 22 then 1 - ε / 3 else 0
lemma twoRegimeEVSymProfile_def (N : ℕ) (ε : ℝ) : twoRegimeEVSymProfile N ε = fun _ ↦
    WithLp.toLp 2 fun k : Fin 24 ↦ if 5 ≤ k.val ∧ k.val ≤ 13 then ε / 3
      else if 14 ≤ k.val ∧ k.val ≤ 22 then 1 - ε / 3 else 0 := by rfl
@[simp] lemma twoRegimeEVSymProfile_apply (N : ℕ) (ε : ℝ) (i : Fin N) (k : Fin 24) :
    twoRegimeEVSymProfile N ε i k = if 5 ≤ k.val ∧ k.val ≤ 13 then ε / 3
      else if 14 ≤ k.val ∧ k.val ≤ 22 then 1 - ε / 3 else 0 := by rfl

private def twoRegimeA : Finset (Fin 24) := Finset.univ.filter fun k ↦ 5 ≤ k.val ∧ k.val ≤ 13
private def twoRegimeB : Finset (Fin 24) := Finset.univ.filter fun k ↦ 14 ≤ k.val ∧ k.val ≤ 22
private lemma twoRegimeA_card : twoRegimeA.card = 9 := by decide
private lemma twoRegimeB_card : twoRegimeB.card = 9 := by decide
private lemma sum_eq_A_add_B {f : Fin 24 → ℝ}
    (hfD : ∀ k : Fin 24, ¬ (5 ≤ k.val ∧ k.val ≤ 22) → f k = 0) :
    ∑ k : Fin 24, f k = ∑ k ∈ twoRegimeA, f k + ∑ k ∈ twoRegimeB, f k := by
  rw [twoRegimeA, twoRegimeB, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h1 : 5 ≤ k.val ∧ k.val ≤ 13; · simp [h1, show ¬ (14 ≤ k.val ∧ k.val ≤ 22) by omega]
  by_cases h2 : 14 ≤ k.val ∧ k.val ≤ 22; · simp [h1, h2]
  simp [h1, h2, hfD k (by omega)]
private lemma sym_mem_B {N : ℕ} (ε : ℝ) (i : Fin N) {k : Fin 24} (hk : k ∈ twoRegimeB) :
    twoRegimeEVSymProfile N ε i k = 1 - ε / 3 := by
  rw [twoRegimeB, Finset.mem_filter] at hk; simp [hk.2, show ¬ (5 ≤ k.val ∧ k.val ≤ 13) by omega]
private lemma sum_A_sym {N : ℕ} (ε : ℝ) (i : Fin N) :
    ∑ k ∈ twoRegimeA, twoRegimeEVSymProfile N ε i k = 3 * ε := by
  rw [Finset.sum_congr rfl (g := fun _ ↦ ε / 3) fun k hk ↦ by
    rw [twoRegimeA, Finset.mem_filter] at hk; simp [hk.2], Finset.sum_const, twoRegimeA_card]
  norm_num; ring
private lemma twoRegime_aggregate_sym {N : ℕ} (hN : 0 < N) (ε : ℝ) :
    evAggregate N 24 (twoRegimeEVSymProfile N ε) = twoRegimeEVSymProfile N ε ⟨0, hN⟩ := by
  ext k; have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [evAggregate_apply, nsmul_eq_mul]; field_simp
private lemma twoRegime_agg_sym_le {N : ℕ} (hN : 0 < N) {σ_max ε₂ ε : ℝ}
    (h : 1 - ε₂ / 3 + ε ≤ σ_max) (k : Fin 24) (hk : 14 ≤ k.val ∧ k.val ≤ 22) :
    evAggregate N 24 (twoRegimeEVSymProfile N ε₂) k + ε ≤ σ_max := by
  rw [twoRegime_aggregate_sym hN]; simp [hk, show ¬ (5 ≤ k.val ∧ k.val ≤ 13) by omega]; linarith
private lemma twoRegimeEVSymProfile_zero (N : ℕ) :
    twoRegimeEVSymProfile N 0 = twoRegimeEVStdProfile N := by
  ext i k; simp only [twoRegimeEVSymProfile_apply, twoRegimeEVStdProfile_apply]
  split_ifs <;> first | omega | norm_num
private lemma twoRegimeEVSymProfile_three_halves (N : ℕ) :
    twoRegimeEVSymProfile N (3 / 2) = twoRegimeEVOptProfile N := by
  ext i k; simp only [twoRegimeEVSymProfile_apply, twoRegimeEVOptProfile_apply]
  split_ifs <;> first | omega | norm_num
private lemma twoRegimeEVCost_eq_sums (c : ℝ) (x_i σ : EuclideanSpace ℝ (Fin 24)) :
    twoRegimeEVCost c x_i σ =
      c * (∑ k ∈ twoRegimeA, x_i k) + c * (∑ k ∈ twoRegimeB, x_i k * σ k) := by
  rw [twoRegimeEVCost_def, sum_eq_A_add_B fun k hk ↦ by
      rw [twoRegimeAlpha_apply, twoRegimeBeta_apply]; split_ifs <;> first | omega | simp,
    Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k hk ↦ ?_
  · rw [twoRegimeA, Finset.mem_filter] at hk
    rw [twoRegimeAlpha_apply, twoRegimeBeta_apply]; split_ifs <;> first | omega | ring
  · rw [twoRegimeB, Finset.mem_filter] at hk
    rw [twoRegimeAlpha_apply, twoRegimeBeta_apply]; split_ifs <;> first | omega | ring
private lemma twoRegime_action_sum_eq {N : ℕ} {i : Fin N} {x_i : EuclideanSpace ℝ (Fin 24)}
    (hx_i : x_i ∈ evActionSet (fun _ : Fin N ↦ twoRegimeUpperBound) (fun _ : Fin N ↦ 9) i) :
    ∑ k ∈ twoRegimeA, x_i k + ∑ k ∈ twoRegimeB, x_i k = ∑ k : Fin 24, x_i k :=
  (sum_eq_A_add_B fun k hk ↦ by have h := hx_i.1 k; simp [hk] at h; linarith).symm
private lemma twoRegimeSymProfile_mem_jointActionSet (N : ℕ) (c : ℝ) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 3) :
    twoRegimeEVSymProfile N ε ∈ (twoRegimeEVGame N c).jointActionSet := by
  refine AggregativeGame.mem_jointActionSet_iff.mpr fun i ↦ ⟨fun k ↦ ?_, ?_⟩
  · simp only [twoRegimeEVSymProfile_apply, twoRegimeUpperBound_apply, mem_Icc]
    split_ifs <;> first | omega | exact ⟨by linarith, by linarith⟩
  · have hB : ∑ k ∈ twoRegimeB, twoRegimeEVSymProfile N ε i k = 9 - 3 * ε := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ 1 - ε / 3) fun k hk ↦ sym_mem_B ε i hk,
        Finset.sum_const, twoRegimeB_card]; norm_num; ring
    rw [sum_eq_A_add_B fun k hk ↦ by simp [show ¬ (5 ≤ k.val ∧ k.val ≤ 13) by omega,
        show ¬ (14 ≤ k.val ∧ k.val ≤ 22) by omega], sum_A_sym, hB]; linarith
private lemma twoRegimeEVCost_sym_sym (c ε₁ ε₂ : ℝ) {N : ℕ} (i j : Fin N) :
    twoRegimeEVCost c (twoRegimeEVSymProfile N ε₁ i) (twoRegimeEVSymProfile N ε₂ j) =
      c * (3 * ε₁ + (3 - ε₁) * (3 - ε₂)) := by
  have hB : ∑ k ∈ twoRegimeB,
      twoRegimeEVSymProfile N ε₁ i k * twoRegimeEVSymProfile N ε₂ j k = (3 - ε₁) * (3 - ε₂) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 - ε₁ / 3) * (1 - ε₂ / 3)) fun k hk ↦ by
      rw [sym_mem_B ε₁ i hk, sym_mem_B ε₂ j hk], Finset.sum_const, twoRegimeB_card]; norm_num; ring
  rw [twoRegimeEVCost_eq_sums, sum_A_sym, hB]; ring
private lemma twoRegime_socialCost_eq (c : ℝ) (σ : EuclideanSpace ℝ (Fin 24)) :
    evSocialCost (twoRegimeAlpha c) (twoRegimeBeta c) 0 σ = twoRegimeEVCost c σ σ :=
  Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.zero_apply, add_zero]; ring
private lemma twoRegimeEVGame_socialCost_sym_eq {N : ℕ} (hN : 0 < N) (c ε : ℝ) :
    evSocialCost (twoRegimeAlpha c) (twoRegimeBeta c) 0
        ((twoRegimeEVGame N c).aggregate (twoRegimeEVSymProfile N ε)) =
      c * (9 - 3 * ε + ε ^ 2) := by
  rw [twoRegimeEVGame_aggregate, twoRegime_aggregate_sym hN, twoRegime_socialCost_eq,
    twoRegimeEVCost_sym_sym]; ring
/-- `twoRegimeEVGame N c` satisfies `IsConvexAggregativeGame`. -/
theorem isConvexAggregativeGame_twoRegimeEVGame (N : ℕ) (c : ℝ) :
    IsConvexAggregativeGame (twoRegimeEVGame N c) :=
  ⟨fun i ↦ twoRegimeEVGame_actionSet N c i ▸ evActionSet_nonempty
      (fun _ ↦ caseStudyUpperBound_nonneg) (fun _ ↦ nine_le_sum_caseStudyUpperBound) i,
    fun i ↦ twoRegimeEVGame_actionSet N c i ▸ evActionSet_compact _ _ i,
    fun i ↦ twoRegimeEVGame_actionSet N c i ▸ evActionSet_convex _ _ i,
    fun i _ ↦ ⟨twoRegimeEVGame_actionSet N c i ▸ evActionSet_convex _ _ i,
      fun x _ y _ a b _ _ _ ↦ by
        simp only [twoRegimeEVGame_cost, twoRegimeEVCost_def, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)⟩,
    (continuous_evAggregate N 24).continuousOn, fun _ ↦ by
      simp_rw [twoRegimeEVGame_cost, twoRegimeEVCost_def]
      exact continuous_finsetSum Finset.univ fun k _ ↦
        ((PiLp.continuous_apply 2 _ k).comp continuous_fst).mul ((continuous_const.mul
          ((PiLp.continuous_apply 2 _ k).comp continuous_snd)).add continuous_const)⟩
/-- `evBoxAggregateSpace 24 σ_max` satisfies `IsCompactAggregateSpace` for `σ_max ≥ 2`. -/
theorem isCompactAggregateSpace_twoRegimeEVGame (N : ℕ) (c : ℝ) {σ_max : ℝ}
    (hσ_max : 2 ≤ σ_max) :
    IsCompactAggregateSpace (twoRegimeEVGame N c) (evBoxAggregateSpace 24 σ_max) :=
  let h := isCompactAggregateSpace_evBoxAggregateSpace (fun _ : Fin N ↦ twoRegimeUpperBound)
    (fun _ ↦ 9) 0 (fun _ ↦ 1) (caseStudyUpperBound_agg_le N hσ_max)
  ⟨h.isCompact, h.aggregateImage_subset⟩
/-- Closed-form worst-case cost in `twoRegimeEVGame N c`. -/
theorem twoRegimeEVGame_worstCaseCost_eq {N : ℕ} {c σ_max p ε : ℝ} (hc : 0 ≤ c) (hp : 1 ≤ p)
    (hε : 0 ≤ ε) (i : Fin N) {x_i : EuclideanSpace ℝ (Fin 24)}
    (hx_i : x_i ∈ (twoRegimeEVGame N c).actionSet i) {σ : EuclideanSpace ℝ (Fin 24)}
    (hσ : σ ∈ evBoxAggregateSpace 24 σ_max)
    (h_large : ∀ k : Fin 24, 14 ≤ k.val ∧ k.val ≤ 22 → σ k + ε ≤ σ_max) :
    (twoRegimeEVGame N c).worstCaseCost (evBoxAggregateSpace 24 σ_max) p ε i x_i σ =
      twoRegimeEVCost c x_i σ + ε * c * √(∑ k : Fin 24,
        if 14 ≤ k.val ∧ k.val ≤ 22 then (x_i k) ^ 2 else 0) := by
  have heq := affine_worstCaseCost_eq (twoRegimeEVGame N c) (twoRegimeAlpha c) (twoRegimeBeta c)
    (fun k ↦ by rw [twoRegimeAlpha_apply]; split_ifs <;> linarith) i x_i (fun k ↦ (hx_i.1 k).1)
    (fun _ ↦ rfl) hp hε hσ fun k hk ↦ h_large k (by_contra fun hnot ↦ hk (by simp [hnot]))
  have hsum_sq : (∑ k : Fin 24, (x_i k * twoRegimeAlpha c k) ^ 2) =
      c ^ 2 * ∑ k : Fin 24, if 14 ≤ k.val ∧ k.val ≤ 22 then (x_i k) ^ 2 else 0 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [twoRegimeAlpha_apply]; split_ifs <;> ring
  rw [heq, twoRegimeEVGame_cost, hsum_sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]; ring
private lemma twoRegime_worstCase_sym {N : ℕ} (hN : 0 < N) {c σ_max p ε₁ ε₂ ε : ℝ}
    (hc : 0 ≤ c) (hp : 1 ≤ p) (hε : 0 ≤ ε) (hσ_max : 2 ≤ σ_max) (hε₁₀ : 0 ≤ ε₁)
    (hε₁₃ : ε₁ ≤ 3) (hε₂₀ : 0 ≤ ε₂) (hε₂₃ : ε₂ ≤ 3) (hlarge : 1 - ε₂ / 3 + ε ≤ σ_max)
    (i : Fin N) : (twoRegimeEVGame N c).worstCaseCost (evBoxAggregateSpace 24 σ_max) p ε i
      (twoRegimeEVSymProfile N ε₁ i) ((twoRegimeEVGame N c).aggregate
        (twoRegimeEVSymProfile N ε₂)) = c * (3 * ε₁ + (3 - ε₁) * (3 - ε₂) + ε * (3 - ε₁)) := by
  have hsqB : (∑ k : Fin 24, if 14 ≤ k.val ∧ k.val ≤ 22 then
      (twoRegimeEVSymProfile N ε₁ i k) ^ 2 else 0) = (3 - ε₁) ^ 2 := by
    rw [← Finset.sum_filter, ← twoRegimeB, Finset.sum_congr rfl (g := fun _ ↦ (1 - ε₁ / 3) ^ 2)
      fun k hk ↦ by rw [sym_mem_B ε₁ i hk], Finset.sum_const, twoRegimeB_card]; norm_num; ring
  rw [twoRegimeEVGame_worstCaseCost_eq hc hp hε i ((AggregativeGame.mem_jointActionSet_iff.mp
      (twoRegimeSymProfile_mem_jointActionSet N c hε₁₀ hε₁₃)) i)
      ((isCompactAggregateSpace_twoRegimeEVGame N c hσ_max).aggregate_mem
        (twoRegimeSymProfile_mem_jointActionSet N c hε₂₀ hε₂₃))
      (twoRegime_agg_sym_le hN hlarge), twoRegimeEVGame_aggregate, twoRegime_aggregate_sym hN,
    twoRegimeEVCost_sym_sym, hsqB, Real.sqrt_sq (by linarith)]; ring
/-- Minimum social cost in `twoRegimeEVGame N c` is $\frac{27}{4}c$. -/
theorem twoRegimeEVGame_sInf_socialCost_eq {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 ≤ c) :
    sInf (evSocialCost (twoRegimeAlpha c) (twoRegimeBeta c) 0 ''
      (twoRegimeEVGame N c).aggregateImage) = (27 / 4) * c := by
  have hlb : ∀ σ ∈ (twoRegimeEVGame N c).aggregateImage,
      (27 / 4) * c ≤ evSocialCost (twoRegimeAlpha c) (twoRegimeBeta c) 0 σ := by
    rintro _ ⟨x, hx, rfl⟩; rw [AggregativeGame.mem_jointActionSet_iff] at hx
    rw [twoRegimeEVGame_aggregate, twoRegime_socialCost_eq, twoRegimeEVCost_eq_sums]
    have h1 : 9 ≤ ∑ k ∈ twoRegimeA, evAggregate N 24 x k +
        ∑ k ∈ twoRegimeB, evAggregate N 24 x k := by
      simp only [evAggregate_apply, ← Finset.mul_sum, ← mul_add, one_div]
      rw [Finset.sum_comm (s := twoRegimeA), Finset.sum_comm (s := twoRegimeB),
        ← Finset.sum_add_distrib, le_inv_mul_iff₀ (Nat.cast_pos.mpr hN), mul_comm]
      exact (by simp [mul_comm] : (9 : ℝ) * N = ∑ _ : Fin N, (9 : ℝ)) ▸ Finset.sum_le_sum
        fun i _ ↦ (twoRegime_action_sum_eq (twoRegimeEVGame_actionSet N c i ▸ hx i)).symm ▸
          (hx i).2
    have hid : 0 ≤ ∑ k ∈ twoRegimeB, (evAggregate N 24 x k - 1 / 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      twoRegimeB_card, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul] at hid
    simp only [sq] at hid; nlinarith
  have hmem : (27 / 4) * c ∈ evSocialCost (twoRegimeAlpha c) (twoRegimeBeta c) 0 ''
      (twoRegimeEVGame N c).aggregateImage :=
    ⟨_, (twoRegimeEVGame N c).aggregate_mem_aggregateImage (twoRegimeEVSymProfile_three_halves N ▸
      twoRegimeSymProfile_mem_jointActionSet N c (by norm_num) (by norm_num)), by
        rw [← twoRegimeEVSymProfile_three_halves, twoRegimeEVGame_socialCost_sym_eq hN c _]; ring⟩
  exact le_antisymm (csInf_le ⟨_, fun _ ⟨σ, hσ, h⟩ ↦ h ▸ hlb σ hσ⟩ hmem)
    (le_csInf ⟨_, hmem⟩ fun _ ⟨σ, hσ, h⟩ ↦ h ▸ hlb σ hσ)
/-- Symmetric SRWE family for $0 \le \varepsilon \le 3/2$. -/
theorem isStrategicallyRobustWardropEquilibrium_twoRegimeEVSymProfile {N : ℕ} (hN : 0 < N)
    {c σ_max p ε : ℝ} (hc : 0 ≤ c) (hσ_max : 2 ≤ σ_max) (hp : 1 ≤ p)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 3 / 2) :
    (twoRegimeEVGame N c).IsStrategicallyRobustWardropEquilibrium
      (evBoxAggregateSpace 24 σ_max) p ε (twoRegimeEVSymProfile N ε) := by
  have hmem := twoRegimeSymProfile_mem_jointActionSet N c hε₀ (by linarith)
  refine ⟨hmem, fun i x_i hx_i ↦ ?_⟩
  rw [twoRegime_worstCase_sym hN hc hp hε₀ hσ_max hε₀ (by linarith) hε₀ (by linarith)
      (by linarith) i, twoRegimeEVGame_worstCaseCost_eq hc hp hε₀ i hx_i
      ((isCompactAggregateSpace_twoRegimeEVGame N c hσ_max).aggregate_mem hmem)
      (twoRegime_agg_sym_le hN (by linarith))]
  rw [twoRegimeEVGame_actionSet] at hx_i
  have hB_cost : ∑ k ∈ twoRegimeB, x_i k * twoRegimeEVSymProfile N ε ⟨0, hN⟩ k =
      (1 - ε / 3) * ∑ k ∈ twoRegimeB, x_i k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by rw [sym_mem_B ε ⟨0, hN⟩ hk]; ring
  have hcs : ∑ k ∈ twoRegimeB, x_i k ≤ 3 * √(∑ k ∈ twoRegimeB, (x_i k) ^ 2) :=
    (Real.le_sqrt_of_sq_le (by simpa [Finset.sum_const, twoRegimeB_card] using
      Finset.sum_mul_sq_le_sq_mul_sq twoRegimeB (fun _ ↦ (1 : ℝ)) x_i)).trans_eq (by
        rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)])
  rw [twoRegimeEVGame_aggregate, twoRegime_aggregate_sym hN, twoRegimeEVCost_eq_sums, hB_cost,
    show (∑ k : Fin 24, if 14 ≤ k.val ∧ k.val ≤ 22 then (x_i k) ^ 2 else 0) =
      ∑ k ∈ twoRegimeB, (x_i k) ^ 2 by rw [twoRegimeB, Finset.sum_filter]]
  nlinarith [mul_nonneg hε₀ hc, (twoRegime_action_sum_eq hx_i).symm ▸ hx_i.2]
theorem isStrategicallyRobustWardropEquilibrium_zero_twoRegimeEVStdProfile {N : ℕ} (hN : 0 < N)
    {c σ_max p : ℝ} (hc : 0 ≤ c) (hσ_max : 2 ≤ σ_max) (hp : 1 ≤ p) :
    (twoRegimeEVGame N c).IsStrategicallyRobustWardropEquilibrium
      (evBoxAggregateSpace 24 σ_max) p 0 (twoRegimeEVStdProfile N) :=
  twoRegimeEVSymProfile_zero N ▸ isStrategicallyRobustWardropEquilibrium_twoRegimeEVSymProfile
    hN hc hσ_max hp le_rfl (by norm_num)
/-- Standard Wardrop equilibrium ($\varepsilon = 0$): `twoRegimeEVStdProfile N`. -/
theorem isWardropEquilibrium_twoRegimeEVStdProfile {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 ≤ c) :
    (twoRegimeEVGame N c).IsWardropEquilibrium (twoRegimeEVStdProfile N) :=
  ((twoRegimeEVGame N c).isStrategicallyRobustWardropEquilibrium_zero_iff
    (isCompactAggregateSpace_twoRegimeEVGame N c le_rfl).aggregateImage_subset le_rfl _).mp
    (isStrategicallyRobustWardropEquilibrium_zero_twoRegimeEVStdProfile hN hc le_rfl le_rfl)
/-- Price of Anarchy of `twoRegimeEVStdProfile N` is $4/3$. -/
theorem twoRegimeEVGame_priceOfAnarchy_std_eq {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 < c) :
    evPriceOfAnarchy (twoRegimeAlpha c) (twoRegimeBeta c) 0
      (twoRegimeEVGame N c) (twoRegimeEVStdProfile N) = 4 / 3 := by
  rw [evPriceOfAnarchy_def, ← twoRegimeEVSymProfile_zero, twoRegimeEVGame_socialCost_sym_eq hN c 0,
    twoRegimeEVGame_sInf_socialCost_eq hN hc.le]; field_simp [hc.ne']; norm_num
/-- **Case-1 Source Erratum**: `twoRegimeEVOptProfile N` fails SRWE at $\varepsilon = 6/5$. -/
theorem not_isStrategicallyRobustWardropEquilibrium_twoRegimeEVOptProfile_six_fifths {N : ℕ}
    (hN : 0 < N) {c σ_max : ℝ} (hc : 0 < c) (hσ_max : 2 ≤ σ_max) :
    ¬ (twoRegimeEVGame N c).IsStrategicallyRobustWardropEquilibrium
      (evBoxAggregateSpace 24 σ_max) 2 (6 / 5) (twoRegimeEVOptProfile N) := by
  intro hsr; let i₀ : Fin N := ⟨0, hN⟩
  have hle := hsr.2 i₀ (twoRegimeEVStdProfile N i₀) (twoRegimeEVSymProfile_zero N ▸
    (AggregativeGame.mem_jointActionSet_iff.mp
      (twoRegimeSymProfile_mem_jointActionSet N c le_rfl (by norm_num))) i₀)
  rw [← twoRegimeEVSymProfile_three_halves, ← twoRegimeEVSymProfile_zero,
    twoRegime_worstCase_sym hN hc.le (by norm_num) (by norm_num) hσ_max (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) i₀, twoRegime_worstCase_sym hN hc.le (by norm_num)
      (by norm_num) hσ_max le_rfl (by norm_num) (by norm_num) (by norm_num) (by linarith) i₀]
    at hle; linarith
/-- At $\varepsilon = 6/5$, the symmetric SRWE has $\mathrm{PoA} = 76/75 > 1$. -/
theorem twoRegimeEVGame_priceOfAnarchy_sym_six_fifths_eq {N : ℕ} (hN : 0 < N) {c : ℝ}
    (hc : 0 < c) : evPriceOfAnarchy (twoRegimeAlpha c) (twoRegimeBeta c) 0
      (twoRegimeEVGame N c) (twoRegimeEVSymProfile N (6 / 5)) = 76 / 75 := by
  rw [evPriceOfAnarchy_def, twoRegimeEVGame_socialCost_sym_eq hN c (6 / 5),
    twoRegimeEVGame_sInf_socialCost_eq hN hc.le]; field_simp [hc.ne']; norm_num
/-- **Sharp repair at $\varepsilon^* = 3/2$**: `twoRegimeEVOptProfile N` is a pure SRWE. -/
theorem isStrategicallyRobustWardropEquilibrium_twoRegimeEVOptProfile {N : ℕ} (hN : 0 < N)
    {c σ_max p : ℝ} (hc : 0 ≤ c) (hσ_max : 2 ≤ σ_max) (hp : 1 ≤ p) :
    (twoRegimeEVGame N c).IsStrategicallyRobustWardropEquilibrium
      (evBoxAggregateSpace 24 σ_max) p (3 / 2) (twoRegimeEVOptProfile N) :=
  twoRegimeEVSymProfile_three_halves N ▸
    isStrategicallyRobustWardropEquilibrium_twoRegimeEVSymProfile
      hN hc hσ_max hp (by norm_num) le_rfl
/-- At $\varepsilon^* = 3/2$, `twoRegimeEVOptProfile N` achieves $\mathrm{PoA} = 1 < 4/3$. -/
theorem twoRegimeEVGame_priceOfAnarchy_opt_eq_one {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 < c) :
    evPriceOfAnarchy (twoRegimeAlpha c) (twoRegimeBeta c) 0
        (twoRegimeEVGame N c) (twoRegimeEVOptProfile N) = 1 ∧
      evPriceOfAnarchy (twoRegimeAlpha c) (twoRegimeBeta c) 0
          (twoRegimeEVGame N c) (twoRegimeEVOptProfile N) <
        evPriceOfAnarchy (twoRegimeAlpha c) (twoRegimeBeta c) 0
          (twoRegimeEVGame N c) (twoRegimeEVStdProfile N) := by
  suffices h1 : evPriceOfAnarchy (twoRegimeAlpha c) (twoRegimeBeta c) 0
      (twoRegimeEVGame N c) (twoRegimeEVOptProfile N) = 1 from
    ⟨h1, by rw [h1, twoRegimeEVGame_priceOfAnarchy_std_eq hN hc]; norm_num⟩
  rw [evPriceOfAnarchy_def, ← twoRegimeEVSymProfile_three_halves,
    twoRegimeEVGame_socialCost_sym_eq hN c (3 / 2),
    twoRegimeEVGame_sInf_socialCost_eq hN hc.le]; field_simp [hc.ne']; norm_num

/-- Every player $i$ gets strictly lower nominal cost $\frac{27}{4}c < 9c$ at optimal profile. -/
theorem twoRegimeEVGame_nominal_cost_opt_lt_std {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 < c)
    (i : Fin N) : (twoRegimeEVGame N c).cost i (twoRegimeEVOptProfile N i)
        ((twoRegimeEVGame N c).aggregate (twoRegimeEVOptProfile N)) = (27 / 4) * c ∧
      (twoRegimeEVGame N c).cost i (twoRegimeEVStdProfile N i)
        ((twoRegimeEVGame N c).aggregate (twoRegimeEVStdProfile N)) = 9 * c ∧
      (twoRegimeEVGame N c).cost i (twoRegimeEVOptProfile N i)
        ((twoRegimeEVGame N c).aggregate (twoRegimeEVOptProfile N)) <
      (twoRegimeEVGame N c).cost i (twoRegimeEVStdProfile N i)
        ((twoRegimeEVGame N c).aggregate (twoRegimeEVStdProfile N)) := by
  simp only [twoRegimeEVGame_cost, twoRegimeEVGame_aggregate,
    ← twoRegimeEVSymProfile_three_halves, ← twoRegimeEVSymProfile_zero,
    twoRegime_aggregate_sym hN, twoRegimeEVCost_sym_sym]
  exact ⟨by ring, by ring, by linarith⟩
/-- Concrete $N = 100$, $c = 3/20$ instantiation of the Case-1 erratum at $\varepsilon = 6/5$. -/
theorem twoRegimeEV_caseStudy_refutation_at_six_fifths {σ_max : ℝ} (hσ_max : 2 ≤ σ_max) :
    ¬ (twoRegimeEVGame 100 (3 / 20)).IsStrategicallyRobustWardropEquilibrium
        (evBoxAggregateSpace 24 σ_max) 2 (6 / 5) (twoRegimeEVOptProfile 100) ∧
      (twoRegimeEVGame 100 (3 / 20)).IsStrategicallyRobustWardropEquilibrium
        (evBoxAggregateSpace 24 σ_max) 2 (6 / 5) (twoRegimeEVSymProfile 100 (6 / 5)) ∧
      evPriceOfAnarchy (twoRegimeAlpha (3 / 20)) (twoRegimeBeta (3 / 20)) 0
        (twoRegimeEVGame 100 (3 / 20)) (twoRegimeEVSymProfile 100 (6 / 5)) = 76 / 75 :=
  ⟨not_isStrategicallyRobustWardropEquilibrium_twoRegimeEVOptProfile_six_fifths
      (by decide) (by norm_num) hσ_max,
    isStrategicallyRobustWardropEquilibrium_twoRegimeEVSymProfile
      (by decide) (by norm_num) hσ_max (by norm_num) (by norm_num) (by norm_num),
    twoRegimeEVGame_priceOfAnarchy_sym_six_fifths_eq (by decide) (by norm_num)⟩
/-- Universal Case-1 refutation: for any $0 \le \varepsilon < 3/2$, no SRWE (even asymmetric)
of `twoRegimeEVGame N c` achieves $\mathrm{PoA} = 1$. -/
theorem twoRegimeEVGame_priceOfAnarchy_ne_one_of_lt_three_halves {N : ℕ} (hN : 0 < N)
    {c σ_max p ε : ℝ} (hc : 0 < c) (hσ_max : 2 ≤ σ_max) (hp : 1 ≤ p)
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 3 / 2) {xW : Fin N → EuclideanSpace ℝ (Fin 24)}
    (hsr : (twoRegimeEVGame N c).IsStrategicallyRobustWardropEquilibrium
      (evBoxAggregateSpace 24 σ_max) p ε xW) :
    evPriceOfAnarchy (twoRegimeAlpha c) (twoRegimeBeta c) 0 (twoRegimeEVGame N c) xW ≠ 1 := by
  intro hpoa
  have hinf : 0 < sInf (evSocialCost (twoRegimeAlpha c) (twoRegimeBeta c) 0 ''
      (twoRegimeEVGame N c).aggregateImage) := by
    rw [twoRegimeEVGame_sInf_socialCost_eq hN hc.le]; positivity
  have hsc : evSocialCost (twoRegimeAlpha c) (twoRegimeBeta c) 0
      ((twoRegimeEVGame N c).aggregate xW) = (27 / 4) * c :=
    ((evPriceOfAnarchy_eq_one_iff (twoRegimeAlpha c) (twoRegimeBeta c) 0
      (twoRegimeEVGame N c) hinf xW).mp hpoa).trans
        (twoRegimeEVGame_sInf_socialCost_eq hN hc.le)
  let σ : EuclideanSpace ℝ (Fin 24) := (twoRegimeEVGame N c).aggregate xW
  have hxW := AggregativeGame.mem_jointActionSet_iff.mp hsr.1
  have hsum9 : 9 ≤ ∑ k ∈ twoRegimeA, σ k + ∑ k ∈ twoRegimeB, σ k := by
    simp only [σ, twoRegimeEVGame_aggregate, evAggregate_apply, ← Finset.mul_sum, ← mul_add,
      one_div]
    rw [Finset.sum_comm (s := twoRegimeA), Finset.sum_comm (s := twoRegimeB),
      ← Finset.sum_add_distrib, le_inv_mul_iff₀ (Nat.cast_pos.mpr hN), mul_comm]
    exact (by simp [mul_comm] : (9 : ℝ) * N = ∑ _ : Fin N, (9 : ℝ)) ▸ Finset.sum_le_sum
      fun i _ ↦ (twoRegime_action_sum_eq (twoRegimeEVGame_actionSet N c i ▸ hxW i)).symm ▸
        (hxW i).2
  have hsc_id : evSocialCost (twoRegimeAlpha c) (twoRegimeBeta c) 0 σ =
      c * (∑ k ∈ twoRegimeA, σ k + ∑ k ∈ twoRegimeB, (σ k) ^ 2) := by
    rw [twoRegime_socialCost_eq, twoRegimeEVCost_eq_sums]; simp_rw [sq]; ring
  have hgap : (∑ k ∈ twoRegimeA, σ k + ∑ k ∈ twoRegimeB, σ k - 9) +
      ∑ k ∈ twoRegimeB, (σ k - 1 / 2) ^ 2 = 0 := by
    have hsB_nonneg : 0 ≤ ∑ k ∈ twoRegimeB, (σ k - 1 / 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hmul : c * ((∑ k ∈ twoRegimeA, σ k + ∑ k ∈ twoRegimeB, σ k - 9) +
        ∑ k ∈ twoRegimeB, (σ k - 1 / 2) ^ 2) = 0 := by
      have hid := show ∑ k ∈ twoRegimeB, (σ k - 1 / 2) ^ 2 =
          ∑ k ∈ twoRegimeB, (σ k) ^ 2 - ∑ k ∈ twoRegimeB, σ k + 9 / 4 by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          twoRegimeB_card, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
      rw [hid]; nlinarith [hsc, hsc_id]
    exact (mul_eq_zero.mp hmul).resolve_left hc.ne'
  have hB_sq_zero : ∑ k ∈ twoRegimeB, (σ k - 1 / 2) ^ 2 = 0 := by
    nlinarith [Finset.sum_nonneg fun (k : Fin 24) (_ : k ∈ twoRegimeB) ↦ sq_nonneg (σ k - 1 / 2)]
  have hσ_B : ∀ k ∈ twoRegimeB, σ k = 1 / 2 := fun k hk ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hB_sq_zero k hk
    linarith [sq_eq_zero_iff.mp h0]
  have hsumB : ∑ k ∈ twoRegimeB, σ k = 9 / 2 := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 / 2 : ℝ)) hσ_B, Finset.sum_const, twoRegimeB_card]
    norm_num
  have hsumA_pos : 0 < ∑ k ∈ twoRegimeA, σ k := by linarith
  have hex_i : ∃ i₀ : Fin N, 0 < ∑ k ∈ twoRegimeA, xW i₀ k := by
    by_contra! hle
    have hsum_le : ∑ k ∈ twoRegimeA, σ k ≤ 0 := by
      simp only [σ, twoRegimeEVGame_aggregate, evAggregate_apply, ← Finset.mul_sum]
      rw [Finset.sum_comm (s := twoRegimeA)]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Finset.sum_nonpos fun i _ ↦ hle i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_i
  have hstd_mem : twoRegimeEVStdProfile N i₀ ∈ (twoRegimeEVGame N c).actionSet i₀ :=
    twoRegimeEVSymProfile_zero N ▸ (AggregativeGame.mem_jointActionSet_iff.mp
      (twoRegimeSymProfile_mem_jointActionSet N c le_rfl (by norm_num))) i₀
  have hle := hsr.2 i₀ (twoRegimeEVStdProfile N i₀) hstd_mem
  have hσ_mem : σ ∈ evBoxAggregateSpace 24 σ_max :=
    (isCompactAggregateSpace_twoRegimeEVGame N c hσ_max).aggregate_mem hsr.1
  have hlarge : ∀ k : Fin 24, 14 ≤ k.val ∧ k.val ≤ 22 → σ k + ε ≤ σ_max := fun k hk ↦ by
    have hkb : k ∈ twoRegimeB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    rw [hσ_B k hkb]; linarith
  rw [twoRegimeEVGame_worstCaseCost_eq hc.le hp hε₀ i₀ (hxW i₀) hσ_mem hlarge,
    twoRegimeEVGame_worstCaseCost_eq hc.le hp hε₀ i₀ hstd_mem hσ_mem hlarge] at hle
  have hB_xW : ∑ k ∈ twoRegimeB, xW i₀ k * σ k = (1 / 2) * ∑ k ∈ twoRegimeB, xW i₀ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by rw [hσ_B k hk]; ring
  have hB_std : ∑ k ∈ twoRegimeB, twoRegimeEVStdProfile N i₀ k * σ k = 9 / 2 := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 / 2 : ℝ)) fun k hk ↦ by
      rw [hσ_B k hk]; rw [twoRegimeB, Finset.mem_filter] at hk; simp [hk.2],
      Finset.sum_const, twoRegimeB_card]
    norm_num
  have hA_std : ∑ k ∈ twoRegimeA, twoRegimeEVStdProfile N i₀ k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [twoRegimeA, Finset.mem_filter] at hk
    simp [show ¬ (14 ≤ k.val ∧ k.val ≤ 22) by omega]
  have hsq_std : (∑ k : Fin 24, if 14 ≤ k.val ∧ k.val ≤ 22 then
      (twoRegimeEVStdProfile N i₀ k) ^ 2 else 0) = 9 := by
    rw [← Finset.sum_filter, ← twoRegimeB, Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun k hk ↦ by
      rw [twoRegimeB, Finset.mem_filter] at hk; simp [hk.2], Finset.sum_const, twoRegimeB_card]
    norm_num
  have hcs : ∑ k ∈ twoRegimeB, xW i₀ k ≤ 3 * √(∑ k ∈ twoRegimeB, (xW i₀ k) ^ 2) :=
    (Real.le_sqrt_of_sq_le (by simpa [Finset.sum_const, twoRegimeB_card] using
      Finset.sum_mul_sq_le_sq_mul_sq twoRegimeB (fun _ ↦ (1 : ℝ)) (xW i₀))).trans_eq (by
        rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)])
  rw [twoRegimeEVCost_eq_sums, twoRegimeEVCost_eq_sums, hB_xW, hA_std, hB_std, hsq_std,
    show √(9 : ℝ) = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    show (∑ k : Fin 24, if 14 ≤ k.val ∧ k.val ≤ 22 then (xW i₀ k) ^ 2 else 0) =
      ∑ k ∈ twoRegimeB, (xW i₀ k) ^ 2 by rw [twoRegimeB, Finset.sum_filter]] at hle
  have h9_xW : 9 ≤ ∑ k ∈ twoRegimeA, xW i₀ k + ∑ k ∈ twoRegimeB, xW i₀ k :=
    (twoRegime_action_sum_eq (twoRegimeEVGame_actionSet N c i₀ ▸ hxW i₀)).symm ▸ (hxW i₀).2
  have hb_nonneg : 0 ≤ ∑ k ∈ twoRegimeB, xW i₀ k :=
    Finset.sum_nonneg fun k _ ↦ ((hxW i₀).1 k).1
  nlinarith [mul_nonneg hε₀ hc.le, mul_pos hc hi₀, mul_lt_mul_of_pos_left hε₁ (mul_pos hc hi₀)]
/-- No SRWE of `twoRegimeEVGame 100 (3 / 20)` at $\varepsilon = 6/5$ achieves $\mathrm{PoA} = 1$. -/
theorem twoRegimeEV_caseStudy_no_poA_one_six_fifths {σ_max : ℝ} (hσ_max : 2 ≤ σ_max)
    {xW : Fin 100 → EuclideanSpace ℝ (Fin 24)}
    (hsr : (twoRegimeEVGame 100 (3 / 20)).IsStrategicallyRobustWardropEquilibrium
      (evBoxAggregateSpace 24 σ_max) 2 (6 / 5) xW) :
    evPriceOfAnarchy (twoRegimeAlpha (3 / 20)) (twoRegimeBeta (3 / 20)) 0
      (twoRegimeEVGame 100 (3 / 20)) xW ≠ 1 :=
  twoRegimeEVGame_priceOfAnarchy_ne_one_of_lt_three_halves (by decide) (by norm_num) hσ_max
    (by norm_num) (by norm_num) (by norm_num) hsr
/-- Concrete $N = 100$, $c = 3/20$ instantiation of the sharp repair at $\varepsilon^* = 3/2$. -/
theorem twoRegimeEV_caseStudy_coordination_at_three_halves {σ_max : ℝ} (hσ_max : 2 ≤ σ_max) :
    (twoRegimeEVGame 100 (3 / 20)).IsStrategicallyRobustWardropEquilibrium
        (evBoxAggregateSpace 24 σ_max) 2 (3 / 2) (twoRegimeEVOptProfile 100) ∧
      evPriceOfAnarchy (twoRegimeAlpha (3 / 20)) (twoRegimeBeta (3 / 20)) 0
        (twoRegimeEVGame 100 (3 / 20)) (twoRegimeEVOptProfile 100) = 1 ∧
      ∀ i : Fin 100, (twoRegimeEVGame 100 (3 / 20)).cost i (twoRegimeEVOptProfile 100 i)
          ((twoRegimeEVGame 100 (3 / 20)).aggregate (twoRegimeEVOptProfile 100)) <
        (twoRegimeEVGame 100 (3 / 20)).cost i (twoRegimeEVStdProfile 100 i)
          ((twoRegimeEVGame 100 (3 / 20)).aggregate (twoRegimeEVStdProfile 100)) :=
  ⟨isStrategicallyRobustWardropEquilibrium_twoRegimeEVOptProfile
      (by decide) (by norm_num) hσ_max (by norm_num),
    (twoRegimeEVGame_priceOfAnarchy_opt_eq_one (by decide) (by norm_num)).1,
    fun i ↦ (twoRegimeEVGame_nominal_cost_opt_lt_std (by decide) (by norm_num) i).2.2⟩
end Papers.arxiv_2604_23669
end
end
