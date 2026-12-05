module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raúl Fierro, Gastón Vergara-Hermosilla,
   "Remarks on a Liouville-type theorem by Chae and Wolf for stationary Navier-Stokes
   equations", arXiv:2609.06013v1, https://arxiv.org/abs/2609.06013. Original paper copyright
   (c) 2026 Raúl Fierro, Gaston Vergara-Hermosilla, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06013.Defs
public import Papers.arxiv_2609_06013.Weights

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Logarithmic and Iterated-Logarithmic Admissible Weights

This module constructs and verifies the single-logarithm power family
$\omega_\beta(t) = [\log(2 + t^{-1})]^{-\beta}$ ($\beta \in (0, 1]$), its Chae–Wolf specialization
$\omega_1(t) = [\log(2 + t^{-1})]^{-1}$ together with an explicit three-dimensional vector field
witnessing that Chae–Wolf weighted integrability is strictly weaker than unweighted $L^{9/2}$
integrability on $\mathbb{R}^3$, and the hierarchy of $k$-nested iterated-logarithmic weights
$\omega_k(t) = L_k(t)^{-1}$ ($k \ge 1$). Every family is shown to satisfy `IsAdmissibleWeight`
and to vanish as $t \to 0^+$.

All declarations in this module rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_06013.omegaBeta`, `Papers.arxiv_2609_06013.isAdmissibleWeight_omegaBeta`,
  `Papers.arxiv_2609_06013.tendsto_omegaBeta_zero`: single-logarithm power weights
  $\omega_\beta(t) = [\log(2 + t^{-1})]^{-\beta}$ for $\beta \in (0, 1]$.
* `Papers.arxiv_2609_06013.chaeWolfWeight`,
  `Papers.arxiv_2609_06013.isAdmissibleWeight_chaeWolfWeight`,
  `Papers.arxiv_2609_06013.tendsto_chaeWolfWeight_zero`,
  `Papers.arxiv_2609_06013.exists_weighted_chaeWolf_integrable_not_l92`: the Chae–Wolf weight
  ($\beta = 1$) and an explicit vector field $v : \mathbb{R}^3 \to \mathbb{R}^3$ with
  $\int \|v\|^{9/2} \omega_{\mathrm{CW}}(\|v\|) < \infty$ and $\int \|v\|^{9/2} = \infty$.
* `Papers.arxiv_2609_06013.nestedLogL`, `Papers.arxiv_2609_06013.omegaNestedLog`,
  `Papers.arxiv_2609_06013.isAdmissibleWeight_omegaNestedLog`,
  `Papers.arxiv_2609_06013.tendsto_omegaNestedLog_zero`: $k$-nested iterated-logarithmic
  weights for $k \ge 1$.

## Source correspondence

* `v1.tex` (`arXiv:2609.06013v1`):
  * Section 1, eq. `\eqref{chae-wolf.assumption}` (lines 259–270) & `Remark \ref{rmk33}`
    (lines 385–392): `chaeWolfWeight`, `isAdmissibleWeight_chaeWolfWeight`,
    `tendsto_chaeWolfWeight_zero`, `exists_weighted_chaeWolf_integrable_not_l92`.
  * Section 1, `Remark \ref{rmk11}` (lines 304–345) & Subsection 4.1 (`\ref{subsec.4.1}`,
    lines 768–789): `omegaBeta`, `isAdmissibleWeight_omegaBeta`, `tendsto_omegaBeta_zero`.
  * Section 1, `Remark \ref{rmk11}` (lines 326–345) & Subsection 4.2 (`\ref{subsec.4.2}`,
    lines 791–965): `nestedLogL`, `omegaNestedLog`, `isAdmissibleWeight_omegaNestedLog`,
    `tendsto_omegaNestedLog_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06013

open Filter MeasureTheory Set Topology

/-! ### Power-Logarithmic Weights $\omega_\beta(t) = [\log(2 + t^{-1})]^{-\beta}$ -/

/-- Power-logarithmic weight $\omega_\beta(t) := [\log(2 + t^{-1})]^{-\beta}$. -/
def omegaBeta (β t : ℝ) : ℝ := (Real.log (2 + 1 / t)) ^ (-β)

/-- Function-level formula for `omegaBeta`. -/
theorem omegaBeta_def (β : ℝ) : omegaBeta β = fun t ↦ (Real.log (2 + 1 / t)) ^ (-β) := by rfl

/-- Pointwise evaluation formula for `omegaBeta`. -/
@[simp]
theorem omegaBeta_apply (β t : ℝ) : omegaBeta β t = (Real.log (2 + 1 / t)) ^ (-β) := by rfl

private lemma log_two_add_inv_gt_log_two {t : ℝ} (ht : 0 < t) :
    Real.log 2 < Real.log (2 + 1 / t) :=
  Real.log_lt_log two_pos (lt_add_of_pos_right 2 (div_pos one_pos ht))

private lemma log_two_add_inv_pos {t : ℝ} (ht : 0 < t) : 0 < Real.log (2 + 1 / t) :=
  lt_trans (Real.log_pos one_lt_two) (log_two_add_inv_gt_log_two ht)

private lemma one_le_log_inv_of_lt_exp_neg_one {t : ℝ} (ht_pos : 0 < t)
    (ht_exp : t < Real.exp (-1)) : 1 ≤ Real.log (1 / t) := by
  rw [one_div, Real.log_inv, le_neg, show (-1 : ℝ) = Real.log (Real.exp (-1)) from
    (Real.log_exp _).symm]
  exact Real.log_le_log ht_pos ht_exp.le

private lemma log_two_add_inv_le_log_inv {t : ℝ} (ht_pos : 0 < t)
    (ht_exp : t < Real.exp (-1)) :
    Real.log (2 + 1 / t) ≤ (1 + Real.log 3) * Real.log (1 / t) := by
  have ht1 : t ≤ 1 := ht_exp.le.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have h_id : 2 + 1 / t = (1 / t) * (1 + 2 * t) := by field_simp [ht_pos.ne']; ring
  have h_log3 : Real.log (1 + 2 * t) ≤ Real.log 3 :=
    Real.log_le_log (by positivity) (by linarith)
  have h_log1t_ge : 1 ≤ Real.log (1 / t) := one_le_log_inv_of_lt_exp_neg_one ht_pos ht_exp
  calc Real.log (2 + 1 / t)
      = Real.log (1 / t) + Real.log (1 + 2 * t) := by
          rw [h_id, Real.log_mul (by positivity) (by positivity)]
    _ ≤ Real.log (1 / t) + Real.log 3 := add_le_add_right h_log3 _
    _ ≤ Real.log (1 / t) + Real.log 3 * Real.log (1 / t) := by
          gcongr
          exact le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) h_log1t_ge
    _ = (1 + Real.log 3) * Real.log (1 / t) := by ring

/-- For every exponent $\beta \in (0, 1]$, the power-logarithmic weight $\omega_\beta$ satisfies
`IsAdmissibleWeight`. -/
theorem isAdmissibleWeight_omegaBeta {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    IsAdmissibleWeight (omegaBeta β) := by
  have hlog_cont : ContinuousOn (fun t : ℝ ↦ Real.log (2 + 1 / t)) (Set.Ioi 0) := by
    intro t (ht : 0 < t)
    exact ((continuousAt_const.add (continuousAt_const.div continuousAt_id ht.ne')).log
      (by positivity : (2 + 1 / t : ℝ) ≠ 0)).continuousWithinAt
  have hcont : ContinuousOn (omegaBeta β) (Set.Ioi 0) := fun t ht ↦
    (hlog_cont t ht).rpow_const (Or.inl (log_two_add_inv_pos ht).ne')
  have hpos : ∀ ⦃t : ℝ⦄, 0 < t → 0 < omegaBeta β t := fun t ht ↦
    Real.rpow_pos_of_pos (log_two_add_inv_pos ht) _
  have hmono : MonotoneOn (omegaBeta β) (Set.Ioi 0) := by
    intro a (ha : 0 < a) b (hb : 0 < b) hab
    have hlog_anti : Real.log (2 + 1 / b) ≤ Real.log (2 + 1 / a) :=
      Real.log_le_log (by positivity) (add_le_add_right (one_div_le_one_div_of_le ha hab) 2)
    have h_pos_b := log_two_add_inv_pos hb
    have h_pos_a := log_two_add_inv_pos ha
    rw [omegaBeta_apply, omegaBeta_apply, Real.rpow_neg h_pos_a.le, Real.rpow_neg h_pos_b.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h_pos_b β)
      (Real.rpow_le_rpow h_pos_b.le hlog_anti hβ₀.le)
  have hbdd : ∃ Cω : ℝ, 0 < Cω ∧ ∀ ⦃t : ℝ⦄, 0 < t → omegaBeta β t ≤ Cω := by
    refine ⟨(Real.log 2) ^ (-β), Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _, fun t ht ↦ ?_⟩
    have h_pos_t := log_two_add_inv_pos ht
    have h_pos_2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [omegaBeta_apply, Real.rpow_neg h_pos_t.le, Real.rpow_neg h_pos_2.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h_pos_2 β)
      (Real.rpow_le_rpow h_pos_2.le (log_two_add_inv_gt_log_two ht).le hβ₀.le)
  have hg : ∃ C t₀ : ℝ, 0 < C ∧ t₀ ∈ Set.Ioo 0 1 ∧
      ∀ ⦃t : ℝ⦄, 0 < t → t < t₀ → (omegaBeta β t)⁻¹ ≤ C * Real.log (1 / t) := by
    refine ⟨(1 + Real.log 3) ^ β, Real.exp (-1), by positivity,
      ⟨Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num)⟩, fun t ht_pos ht_exp ↦ ?_⟩
    have h_pos_t := log_two_add_inv_pos ht_pos
    have h_log1t_ge := one_le_log_inv_of_lt_exp_neg_one ht_pos ht_exp
    have h_pow_le : (Real.log (1 / t)) ^ β ≤ Real.log (1 / t) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h_log1t_ge hβ₁
    rw [omegaBeta_apply, Real.rpow_neg h_pos_t.le, inv_inv]
    calc (Real.log (2 + 1 / t)) ^ β
        ≤ ((1 + Real.log 3) * Real.log (1 / t)) ^ β :=
          Real.rpow_le_rpow h_pos_t.le (log_two_add_inv_le_log_inv ht_pos ht_exp) hβ₀.le
      _ = (1 + Real.log 3) ^ β * (Real.log (1 / t)) ^ β :=
          Real.mul_rpow (by positivity) (by linarith)
      _ ≤ (1 + Real.log 3) ^ β * Real.log (1 / t) := by gcongr
  exact ⟨hcont, hpos, hmono, hbdd, hg⟩

/-- For every $\beta > 0$, the power-logarithmic weight $\omega_\beta(t)$ converges to $0$ as
$t \to 0^+$. -/
theorem tendsto_omegaBeta_zero {β : ℝ} (hβ : 0 < β) :
    Tendsto (omegaBeta β) (𝓝[>] 0) (𝓝 0) := by
  have h_inv : Tendsto (fun t : ℝ ↦ 1 / t) (𝓝[>] 0) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hpow : Tendsto (fun u : ℝ ↦ u ^ (-β)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hβ
  exact hpow.comp (Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop h_inv))

/-! ### Chae–Wolf Weight ($\beta = 1$) and Strict Separation from $L^{9/2}(\mathbb{R}^3)$ -/

/-- The Chae–Wolf logarithmic weight $\omega_{\mathrm{CW}}(t) := [\log(2 + t^{-1})]^{-1}$,
obtained as the $\beta = 1$ specialization of `omegaBeta`. -/
def chaeWolfWeight : ℝ → ℝ := omegaBeta 1

/-- Function-level formula identifying `chaeWolfWeight` with `omegaBeta 1`. -/
theorem chaeWolfWeight_def : chaeWolfWeight = omegaBeta 1 := by rfl

/-- Pointwise evaluation formula for `chaeWolfWeight`. -/
@[simp]
theorem chaeWolfWeight_apply (t : ℝ) : chaeWolfWeight t = (Real.log (2 + 1 / t))⁻¹ := by
  rw [chaeWolfWeight, omegaBeta_apply, Real.rpow_neg_one]

/-- The Chae–Wolf logarithmic weight satisfies `IsAdmissibleWeight`. -/
theorem isAdmissibleWeight_chaeWolfWeight : IsAdmissibleWeight chaeWolfWeight :=
  isAdmissibleWeight_omegaBeta one_pos le_rfl

/-- The Chae–Wolf logarithmic weight converges to $0$ as $t \to 0^+$. -/
theorem tendsto_chaeWolfWeight_zero : Tendsto chaeWolfWeight (𝓝[>] 0) (𝓝 0) :=
  tendsto_omegaBeta_zero one_pos

/-- Existence of an a.e.-strongly-measurable three-dimensional vector field $v$ on $\mathbb{R}^3$
whose Chae–Wolf logarithmically weighted $9/2$-power is integrable while $\|v\|^{9/2}$ itself is
not integrable, demonstrating that Chae–Wolf weighted integrability is strictly weaker than
membership in $L^{9/2}(\mathbb{R}^3)$. -/
theorem exists_weighted_chaeWolf_integrable_not_l92 :
    ∃ v : Vec3 → Vec3,
      AEStronglyMeasurable v volume ∧
      Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ) * chaeWolfWeight ‖v x‖) volume ∧
      ¬ Integrable (fun x ↦ ‖v x‖ ^ (9 / 2 : ℝ)) volume := by
  classical
  let S : ℕ → Set Vec3 := fun k ↦ annulusAR ((2 : ℝ) ^ (k + 2))
  let V : ℕ → ℝ := fun k ↦ volume.real (S k)
  let c : ℕ → ℝ := fun k ↦ (((k : ℝ) + 2) * V k) ^ (-2 / 9 : ℝ)
  let e₀ : Vec3 := EuclideanSpace.single 0 (1 : ℝ)
  let v : Vec3 → Vec3 := fun x ↦ if h : ∃ k : ℕ, x ∈ S k then c h.choose • e₀ else 0
  have hR_pos : ∀ k : ℕ, 0 < (2 : ℝ) ^ (k + 2) := fun k ↦ by positivity
  have hS_meas : ∀ k : ℕ, MeasurableSet (S k) := fun k ↦ measurableSet_annulusAR _
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    have helper : ∀ {a b : ℕ}, a < b → Disjoint (S a) (S b) := fun {a b} hab ↦
      disjoint_annulusAR_of_le ((pow_le_pow_right₀ one_le_two (by omega)).trans_eq
        (by ring : (2 : ℝ) ^ (b + 1) = (2 : ℝ) ^ (b + 2) / 2))
    exact (lt_or_gt_of_ne hij).elim helper fun hgt ↦ (helper hgt).symm
  have hV_pos : ∀ k : ℕ, 0 < V k := fun k ↦ volume_real_annulusAR_pos (hR_pos k)
  have hc_pos : ∀ k : ℕ, 0 < c k := fun k ↦
    Real.rpow_pos_of_pos (mul_pos (by positivity) (hV_pos k)) _
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hv_on : ∀ {k : ℕ} {x : Vec3}, x ∈ S k → v x = c k • e₀ := by
    intro k x hx
    have hex : ∃ j : ℕ, x ∈ S j := ⟨k, hx⟩
    have hchoose_eq : hex.choose = k := by
      by_contra hne
      exact Set.disjoint_left.mp (hS_disj hne) hex.choose_spec hx
    simp only [v, hex, ↓reduceDIte, hchoose_eq]
  have hv_norm_on : ∀ {k : ℕ} {x : Vec3}, x ∈ S k → ‖v x‖ = c k := fun hx ↦ by
    rw [hv_on hx, norm_smul, Real.norm_of_nonneg (hc_pos _).le, he₀_norm, mul_one]
  have hv_off : ∀ {x : Vec3}, x ∉ ⋃ k : ℕ, S k → v x = 0 := by
    intro x hx
    have hnot : ¬ ∃ k : ℕ, x ∈ S k := by simpa [Set.mem_iUnion] using hx
    simp only [v, hnot, ↓reduceDIte]
  have hv_meas : AEStronglyMeasurable v volume := by
    let vApprox : ℕ → Vec3 → Vec3 := fun N ↦
      ∑ k ∈ Finset.range N, (S k).indicator (fun _ : Vec3 ↦ c k • e₀)
    have hvApprox_meas : ∀ N : ℕ, AEStronglyMeasurable (vApprox N) volume := fun N ↦
      Finset.aestronglyMeasurable_sum (Finset.range N) fun k _ ↦
        aestronglyMeasurable_const.indicator (hS_meas k)
    refine aestronglyMeasurable_of_tendsto_ae atTop hvApprox_meas
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : ∃ k : ℕ, x ∈ S k
    · obtain ⟨k₀, hk₀⟩ := hx
      have hev : (fun N ↦ vApprox N x) =ᶠ[atTop] fun _ ↦ v x := by
        filter_upwards [eventually_ge_atTop (k₀ + 1)] with N hN
        simp only [vApprox, Finset.sum_apply, hv_on hk₀]
        rw [Finset.sum_eq_single k₀]
        · exact Set.indicator_of_mem hk₀ _
        · intro k _ hk_ne
          exact Set.indicator_of_notMem (Set.disjoint_left.mp (hS_disj hk_ne.symm) hk₀) _
        · exact fun hk₀_not ↦ absurd (Finset.mem_range.mpr (by omega)) hk₀_not
      exact tendsto_const_nhds.congr' hev.symm
    · have hx_off : x ∉ ⋃ k : ℕ, S k := by simpa [Set.mem_iUnion] using hx
      have heq : (fun N ↦ vApprox N x) = fun _ ↦ (0 : Vec3) := by
        funext N
        simp only [vApprox, Finset.sum_apply]
        exact Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (fun hm ↦ hx ⟨k, hm⟩) _
      rw [heq, hv_off hx_off]
      exact tendsto_const_nhds
  have hlintegral_shell : ∀ (Φ : ℝ → ℝ), Φ 0 = 0 → (∀ k : ℕ, 0 ≤ Φ (c k)) →
      (∀ x : Vec3, 0 ≤ Φ ‖v x‖) ∧
        (∫⁻ x, ENNReal.ofReal (Φ ‖v x‖) ∂volume =
          ∑' k : ℕ, ENNReal.ofReal (Φ (c k) * V k)) := by
    intro Φ hΦ0 hΦ_nn
    have hnn : ∀ x : Vec3, 0 ≤ Φ ‖v x‖ := fun x ↦ by
      by_cases hx : x ∈ ⋃ k : ℕ, S k
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
        exact (hv_norm_on hk).symm ▸ hΦ_nn k
      · rw [hv_off hx, norm_zero, hΦ0]
    have hind : (⋃ k : ℕ, S k).indicator (fun x ↦ ENNReal.ofReal (Φ ‖v x‖)) =
        fun x ↦ ENNReal.ofReal (Φ ‖v x‖) := by
      ext x
      by_cases hx : x ∈ ⋃ k : ℕ, S k
      · exact Set.indicator_of_mem hx _
      · rw [Set.indicator_of_notMem hx, hv_off hx, norm_zero, hΦ0, ENNReal.ofReal_zero]
    refine ⟨hnn, ?_⟩
    rw [← hind, lintegral_indicator (MeasurableSet.iUnion hS_meas),
      lintegral_iUnion hS_meas hS_disj]
    refine tsum_congr fun k ↦ ?_
    have hcongr : Set.EqOn (fun x ↦ ENNReal.ofReal (Φ ‖v x‖))
        (fun _ ↦ ENNReal.ofReal (Φ (c k))) (S k) :=
      fun x hx ↦ by dsimp only; rw [hv_norm_on hx]
    rw [setLIntegral_congr_fun (hS_meas k) hcongr, setLIntegral_const,
      ← ofReal_measureReal (volume_annulusAR_ne_top _), ← ENNReal.ofReal_mul (hΦ_nn k)]
  have hc92_mul_V : ∀ k : ℕ, c k ^ (9 / 2 : ℝ) * V k = 1 / ((k : ℝ) + 2) := by
    intro k
    have hbase : 0 < ((k : ℝ) + 2) * V k := mul_pos (by positivity) (hV_pos k)
    calc c k ^ (9 / 2 : ℝ) * V k
        = (((k : ℝ) + 2) * V k) ^ ((-2 / 9 : ℝ) * (9 / 2 : ℝ)) * V k := by
          rw [← Real.rpow_mul hbase.le]
      _ = (((k : ℝ) + 2) * V k)⁻¹ * V k := by norm_num [Real.rpow_neg_one]
      _ = 1 / ((k : ℝ) + 2) := by
          have hVk_ne : V k ≠ 0 := (hV_pos k).ne'
          have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hVk_ne, hk2_ne]
  have hA_ge_one : 1 ≤ annulusAvgConst⁻¹ := by
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hconst_le : annulusAvgConst ≤ 1 := by
      rw [annulusAvgConst_def]
      have hinv : ((4 / 3) * Real.pi)⁻¹ ≤ (8 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      linarith
    simpa using inv_anti₀ annulusAvgConst_pos hconst_le
  have hlog_ck_lower : ∀ k : ℕ,
      (2 * Real.log 2 / 3) * ((k : ℝ) + 2) ≤ Real.log (2 + 1 / c k) := by
    intro k
    have hVk_ge : ((2 : ℝ) ^ (k + 2)) ^ 3 ≤ V k := by
      simpa [V, S, volume_real_annulusAR (hR_pos k)] using
        le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (k + 2)) ^ 3) hA_ge_one
    have hkV_ge : (2 : ℝ) ^ (3 * (k + 2)) ≤ ((k : ℝ) + 2) * V k := by
      rw [mul_comm 3 (k + 2), pow_mul]
      simpa using mul_le_mul (by linarith : (1 : ℝ) ≤ (k : ℝ) + 2) hVk_ge
        (by positivity) (by positivity)
    have hlog_kV : (3 * ((k : ℝ) + 2)) * Real.log 2 ≤ Real.log (((k : ℝ) + 2) * V k) := by
      have hlog_pow : Real.log ((2 : ℝ) ^ (3 * (k + 2))) = (3 * ((k : ℝ) + 2)) * Real.log 2 := by
        rw [Real.log_pow]; push_cast; ring
      exact hlog_pow ▸ Real.log_le_log (by positivity) hkV_ge
    have hlog_inv_ck : Real.log (1 / c k) = (2 / 9 : ℝ) * Real.log (((k : ℝ) + 2) * V k) := by
      rw [one_div, Real.log_inv, Real.log_rpow (mul_pos (by positivity) (hV_pos k))]; ring
    calc (2 * Real.log 2 / 3) * ((k : ℝ) + 2)
        = (2 / 9 : ℝ) * ((3 * ((k : ℝ) + 2)) * Real.log 2) := by ring
      _ ≤ (2 / 9 : ℝ) * Real.log (((k : ℝ) + 2) * V k) := by gcongr
      _ = Real.log (1 / c k) := hlog_inv_ck.symm
      _ ≤ Real.log (2 + 1 / c k) := Real.log_le_log (div_pos one_pos (hc_pos k)) (by linarith)
  refine ⟨v, hv_meas, ?_, ?_⟩
  · let Φ₂ : ℝ → ℝ := fun t ↦ t ^ (9 / 2 : ℝ) * chaeWolfWeight t
    have hΦ₂0 : Φ₂ 0 = 0 := by simp [Φ₂, Real.zero_rpow (by norm_num : (9 / 2 : ℝ) ≠ 0)]
    have hΦ₂_nn : ∀ k : ℕ, 0 ≤ Φ₂ (c k) := fun k ↦
      mul_nonneg (Real.rpow_nonneg (hc_pos k).le _)
        (isAdmissibleWeight_chaeWolfWeight.nonneg (hc_pos k))
    obtain ⟨hnn₂, hlint₂⟩ := hlintegral_shell Φ₂ hΦ₂0 hΦ₂_nn
    have hm₂ : AEStronglyMeasurable (fun x ↦ Φ₂ ‖v x‖) volume :=
      isAdmissibleWeight_chaeWolfWeight.aestronglyMeasurable_rpow_mul
        (by norm_num : (0 : ℝ) < 9 / 2) hv_meas
    have hdom_sum : Summable (fun k : ℕ ↦ (3 / (2 * Real.log 2)) * (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹) :=
      ((summable_nat_add_iff 2).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left _
    have hterm_sum : Summable (fun k : ℕ ↦ Φ₂ (c k) * V k) := by
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hΦ₂_nn k) (hV_pos k).le)
        (fun k ↦ ?_) hdom_sum
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hinv_le : (Real.log (2 + 1 / c k))⁻¹ ≤
          ((2 * Real.log 2 / 3) * ((k : ℝ) + 2))⁻¹ :=
        inv_anti₀ (by positivity) (hlog_ck_lower k)
      calc Φ₂ (c k) * V k
          = (c k ^ (9 / 2 : ℝ) * V k) * chaeWolfWeight (c k) := by simp only [Φ₂]; ring
        _ = (1 / ((k : ℝ) + 2)) * (Real.log (2 + 1 / c k))⁻¹ := by
            rw [hc92_mul_V k, chaeWolfWeight_apply]
        _ ≤ (1 / ((k : ℝ) + 2)) * ((2 * Real.log 2 / 3) * ((k : ℝ) + 2))⁻¹ := by gcongr
        _ = (3 / (2 * Real.log 2)) * (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ := by
            push_cast
            have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
            field_simp [hlog2.ne', hk2_ne]
    have hlt_top : ∫⁻ x, ENNReal.ofReal (Φ₂ ‖v x‖) ∂volume < ⊤ := by
      rw [hlint₂, ← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ mul_nonneg (hΦ₂_nn k) (hV_pos k).le) hterm_sum]
      exact ENNReal.ofReal_lt_top
    exact ⟨hm₂, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn₂)).mpr hlt_top⟩
  · intro hint
    let Φ₁ : ℝ → ℝ := fun t ↦ t ^ (9 / 2 : ℝ)
    have hΦ₁0 : Φ₁ 0 = 0 := Real.zero_rpow (by norm_num : (9 / 2 : ℝ) ≠ 0)
    have hΦ₁_nn : ∀ k : ℕ, 0 ≤ Φ₁ (c k) := fun k ↦ Real.rpow_nonneg (hc_pos k).le _
    obtain ⟨hnn₁, hlint₁⟩ := hlintegral_shell Φ₁ hΦ₁0 hΦ₁_nn
    have hlt_top : ∫⁻ x, ENNReal.ofReal (Φ₁ ‖v x‖) ∂volume < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn₁)).mp hint.hasFiniteIntegral
    rw [hlint₁] at hlt_top
    have hsum_harm : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) := by
      refine summable_of_sum_range_le
        (c := (∑' k : ℕ, ENNReal.ofReal (Φ₁ (c k) * V k)).toReal)
        (fun k ↦ by positivity) (fun N ↦ ?_)
      have hle_enn : ENNReal.ofReal (∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 2)) ≤
          ∑' k : ℕ, ENNReal.ofReal (Φ₁ (c k) * V k) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity),
          Finset.sum_congr rfl (g := fun k ↦ ENNReal.ofReal (Φ₁ (c k) * V k))
            fun k _ ↦ by rw [hc92_mul_V k]]
        exact sum_le_tsum (Finset.range N)
      have htoReal := ENNReal.toReal_mono hlt_top.ne hle_enn
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ by positivity)] at htoReal
    have hshift : Summable (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ))⁻¹) :=
      hsum_harm.congr fun k ↦ by push_cast; rw [one_div]
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 2).mp hshift)

/-! ### Iterated / Nested Logarithmic Weights $\omega_k(t) = L_k(t)^{-1}$ -/

/-- Recursive nested-logarithm tower $L_0(t) = 1 / t$ and $L_{j+1}(t) = \log(2 + L_j(t))$. -/
def nestedLogL : ℕ → ℝ → ℝ
  | 0, t => 1 / t
  | j + 1, t => Real.log (2 + nestedLogL j t)

/-- Base-level evaluation of `nestedLogL` at index $0$. -/
@[simp]
theorem nestedLogL_zero (t : ℝ) : nestedLogL 0 t = 1 / t := by rfl

/-- Recursive step evaluation of `nestedLogL` at index $j + 1$. -/
@[simp]
theorem nestedLogL_succ (j : ℕ) (t : ℝ) :
    nestedLogL (j + 1) t = Real.log (2 + nestedLogL j t) := by rfl

/-- Iterated-logarithmic weight $\omega_k(t) := L_k(t)^{-1}$ formed from $k$ nested logarithms. -/
def omegaNestedLog (k : ℕ) (t : ℝ) : ℝ := (nestedLogL k t)⁻¹

/-- Function-level formula for `omegaNestedLog`. -/
theorem omegaNestedLog_def (k : ℕ) : omegaNestedLog k = fun t ↦ (nestedLogL k t)⁻¹ := by rfl

/-- Pointwise evaluation formula for `omegaNestedLog`. -/
@[simp]
theorem omegaNestedLog_apply (k : ℕ) (t : ℝ) : omegaNestedLog k t = (nestedLogL k t)⁻¹ := by rfl

/-- Constant limit sequence $c_0 = 0$, $c_{j+1} = \log(2 + c_j)$ describing $\lim_{t \to \infty}
L_j(t)$. -/
private def nestedLogLimit : ℕ → ℝ
  | 0 => 0
  | j + 1 => Real.log (2 + nestedLogLimit j)

private lemma nestedLogLimit_nonneg (j : ℕ) : 0 ≤ nestedLogLimit j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact Real.log_nonneg (by linarith)

private lemma nestedLogLimit_pos {j : ℕ} (hj : 1 ≤ j) : 0 < nestedLogLimit j := by
  cases j with
  | zero => omega
  | succ j => exact Real.log_pos (by linarith [nestedLogLimit_nonneg j])

private lemma nestedLogL_pos (j : ℕ) {t : ℝ} (ht : 0 < t) : 0 < nestedLogL j t := by
  induction j with
  | zero => exact div_pos one_pos ht
  | succ j ih => exact Real.log_pos (by linarith)

private lemma nestedLogL_strictAntiOn (j : ℕ) : StrictAntiOn (nestedLogL j) (Set.Ioi 0) := by
  induction j with
  | zero =>
      intro a (ha : 0 < a) b (_hb : 0 < b) hab
      simpa only [nestedLogL_zero, one_div] using inv_strictAnti₀ ha hab
  | succ j ih =>
      intro a (ha : 0 < a) b (hb : 0 < b) hab
      exact Real.log_lt_log (by linarith [nestedLogL_pos j hb])
        (add_lt_add_right (ih ha hb hab) 2)

private lemma nestedLogL_continuousOn (j : ℕ) : ContinuousOn (nestedLogL j) (Set.Ioi 0) := by
  induction j with
  | zero =>
      intro t (ht : 0 < t)
      exact (continuousAt_const.div continuousAt_id ht.ne').continuousWithinAt
  | succ j ih =>
      intro t (ht : 0 < t)
      refine ContinuousWithinAt.log (continuousWithinAt_const.add (ih t ht)) ?_
      linarith [nestedLogL_pos j ht]

private lemma tendsto_nestedLogL_nhdsGT_zero (j : ℕ) :
    Tendsto (nestedLogL j) (𝓝[>] 0) atTop := by
  induction j with
  | zero =>
      have h0 : nestedLogL 0 = fun t : ℝ ↦ t⁻¹ := funext fun t ↦ by rw [nestedLogL_zero, one_div]
      exact h0 ▸ tendsto_inv_nhdsGT_zero
  | succ j ih => exact Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop ih)

private lemma tendsto_nestedLogL_atTop (j : ℕ) :
    Tendsto (nestedLogL j) atTop (𝓝 (nestedLogLimit j)) := by
  induction j with
  | zero =>
      have h0 : nestedLogL 0 = fun t : ℝ ↦ t⁻¹ := funext fun t ↦ by rw [nestedLogL_zero, one_div]
      rw [h0, nestedLogLimit]
      exact tendsto_inv_atTop_zero
  | succ j ih =>
      have hne : (2 : ℝ) + nestedLogLimit j ≠ 0 := by linarith [nestedLogLimit_nonneg j]
      exact ((continuousAt_const.add continuousAt_id).log (by simpa using hne)).tendsto.comp ih

private lemma nestedLogLimit_lt_nestedLogL (j : ℕ) {t : ℝ} (ht : 0 < t) :
    nestedLogLimit j < nestedLogL j t := by
  have hanti := nestedLogL_strictAntiOn j
  have ht1_pos : (0 : ℝ) < t + 1 := add_pos ht one_pos
  have hle : nestedLogLimit j ≤ nestedLogL j (t + 1) := by
    refine le_of_tendsto (tendsto_nestedLogL_atTop j) ?_
    filter_upwards [eventually_ge_atTop (t + 1)] with s hs
    exact hanti.antitoneOn (Set.mem_Ioi.mpr ht1_pos) (Set.mem_Ioi.mpr (ht1_pos.trans_le hs)) hs
  exact lt_of_le_of_lt hle (hanti (Set.mem_Ioi.mpr ht) (Set.mem_Ioi.mpr ht1_pos) (lt_add_one t))

private lemma log_two_add_le_self {x : ℝ} (hx : 2 ≤ x) : Real.log (2 + x) ≤ x := by
  rw [Real.log_le_iff_le_exp (by linarith)]
  have hexp2 : Real.exp 2 * Real.exp (x - 2) = Real.exp x := by rw [← Real.exp_add]; ring_nf
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hsq : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hxm : 1 + (x - 2) ≤ Real.exp (x - 2) := by linarith [Real.add_one_le_exp (x - 2)]
  calc 2 + x
      ≤ 4 * (1 + (x - 2)) := by linarith
    _ ≤ Real.exp 2 * Real.exp (x - 2) := mul_le_mul he2 hxm (by linarith) (by positivity)
    _ = Real.exp x := hexp2

/-- For every integer $k \ge 1$, the $k$-nested iterated-logarithmic weight $\omega_k$ satisfies
`IsAdmissibleWeight`. -/
theorem isAdmissibleWeight_omegaNestedLog {k : ℕ} (hk : 1 ≤ k) :
    IsAdmissibleWeight (omegaNestedLog k) := by
  have hcont : ContinuousOn (omegaNestedLog k) (Set.Ioi 0) :=
    (nestedLogL_continuousOn k).inv₀ fun t ht ↦ (nestedLogL_pos k ht).ne'
  have hpos : ∀ ⦃t : ℝ⦄, 0 < t → 0 < omegaNestedLog k t := fun t ht ↦
    inv_pos.mpr (nestedLogL_pos k ht)
  have hmono : MonotoneOn (omegaNestedLog k) (Set.Ioi 0) := fun a ha b hb hab ↦
    inv_anti₀ (nestedLogL_pos k hb) ((nestedLogL_strictAntiOn k).antitoneOn ha hb hab)
  have hbdd : ∃ Cω : ℝ, 0 < Cω ∧ ∀ ⦃t : ℝ⦄, 0 < t → omegaNestedLog k t ≤ Cω :=
    ⟨(nestedLogLimit k)⁻¹, inv_pos.mpr (nestedLogLimit_pos hk), fun _ ht ↦
      inv_anti₀ (nestedLogLimit_pos hk) (nestedLogLimit_lt_nestedLogL k ht).le⟩
  have hg : ∃ C t₀ : ℝ, 0 < C ∧ t₀ ∈ Set.Ioo 0 1 ∧
      ∀ ⦃t : ℝ⦄, 0 < t → t < t₀ → (omegaNestedLog k t)⁻¹ ≤ C * Real.log (1 / t) := by
    have hex_s : ∀ j : ℕ, ∃ s : ℝ, 0 < s ∧ ∀ ⦃t : ℝ⦄, 0 < t → t < s → 2 ≤ nestedLogL j t := by
      intro j
      have h := (tendsto_nestedLogL_nhdsGT_zero j).eventually (eventually_ge_atTop (2 : ℝ))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
      obtain ⟨s, hs, hbs⟩ := h
      exact ⟨s, hs, fun t ht0 hts ↦ hbs (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht0]) ht0⟩
    choose s hs_pos hs_bd using hex_s
    let S : ℝ := (Finset.range k).inf' (Finset.nonempty_range_iff.mpr (by omega)) s
    have hS_pos : 0 < S := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hs_pos j
    let t₀ : ℝ := min S (Real.exp (-1))
    have ht₀_pos : 0 < t₀ := lt_min hS_pos (Real.exp_pos (-1))
    have ht₀_lt1 : t₀ < 1 := (min_le_right _ _).trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
    refine ⟨1 + Real.log 3, t₀, by positivity, ⟨ht₀_pos, ht₀_lt1⟩, fun t ht_pos ht_lt ↦ ?_⟩
    have ht_exp : t < Real.exp (-1) := ht_lt.trans_le (min_le_right _ _)
    have hstep : ∀ j : ℕ, j ≤ k → 1 ≤ j → nestedLogL j t ≤ nestedLogL 1 t := by
      intro j hjk hj1
      induction j with
      | zero => omega
      | succ j ih =>
          rcases eq_or_lt_of_le hj1 with h1 | hj2
          · rw [show j + 1 = 1 by omega]
          · have hts : t < s j := ht_lt.trans_le ((min_le_left _ _).trans
              (Finset.inf'_le s (Finset.mem_range.mpr (by omega))))
            exact (log_two_add_le_self (hs_bd j ht_pos hts)).trans (ih (by omega) (by omega))
    rw [omegaNestedLog_apply, inv_inv]
    exact (hstep k le_rfl hk).trans (log_two_add_inv_le_log_inv ht_pos ht_exp)
  exact ⟨hcont, hpos, hmono, hbdd, hg⟩

/-- For every $k \in \mathbb{N}$, the iterated-logarithmic weight $\omega_k(t)$ converges to $0$
as $t \to 0^+$. -/
theorem tendsto_omegaNestedLog_zero (k : ℕ) :
    Tendsto (omegaNestedLog k) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_nestedLogL_nhdsGT_zero k).inv_tendsto_atTop

end Papers.arxiv_2609_06013
