module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Attila Lovas and Marcell Tukora,
"Robust Nonparametric Methods for α-Mixing Sequences via Median-of-Means",
arXiv:2610.15974 (v1), https://arxiv.org/abs/2610.15974. Original paper copyright
(c) 2026 Attila Lovas and Marcell Tukora, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_15974.Defs

/-!
# Asymptotic Decay Rates of Rio's Exponential-Plus-Mixing Bound

Formalizes the polynomial lag schedule `rioPolyLag`, the geometric lag schedule `rioGeomLag`, and
their $O((KB)^{-a} \log^a(KB))$ and $O(\kappa^{\sqrt{KB}})$ decay rates (`arXiv:2610.15974v1`,
Corollary 2.5 and Remark 2.9).

## Main declarations

* `Papers.«arxiv-2610.15974».rioPolyLag`, `Papers.«arxiv-2610.15974».rioBound_rioPolyLag_isBigO`
* `Papers.«arxiv-2610.15974».rioGeomLag`, `Papers.«arxiv-2610.15974».rioBound_rioGeomLag_isBigO`
* `Papers.«arxiv-2610.15974».tendsto_rioBound_atTop_zero`

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`), Section 2
(`\label{cor:specmix}`, `\label{rem:decrate}`).

-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

section RioBoundAsymptotics

/-- Lag schedule $q = \lfloor c_\Delta K \log^{-1}(K B) \rfloor$ with
$c_\Delta = \frac{\Delta \log(1 + \Delta / 7)}{7 a}$ balancing the exponential and polynomial
mixing terms of `Papers.«arxiv-2610.15974».rioBound`. -/
noncomputable def rioPolyLag (Δ a : ℝ) (B K : ℕ) : ℕ :=
  ⌊(Δ * Real.log (1 + Δ / 7) / (7 * a)) * (K : ℝ) / Real.log ((K * B : ℕ) : ℝ)⌋₊

/-- Definitional equality for `Papers.«arxiv-2610.15974».rioPolyLag`. -/
lemma rioPolyLag_def (Δ a : ℝ) (B : ℕ) :
    rioPolyLag Δ a B = fun K : ℕ ↦
      ⌊(Δ * Real.log (1 + Δ / 7) / (7 * a)) * (K : ℝ) / Real.log ((K * B : ℕ) : ℝ)⌋₊ :=
  rfl

@[simp, grind =]
lemma rioPolyLag_apply (Δ a : ℝ) (B K : ℕ) :
    rioPolyLag Δ a B K =
      ⌊(Δ * Real.log (1 + Δ / 7) / (7 * a)) * (K : ℝ) / Real.log ((K * B : ℕ) : ℝ)⌋₊ :=
  rfl

private lemma log_le_two_mul_sqrt {y : ℝ} (hy : 1 ≤ y) : Real.log y ≤ 2 * Real.sqrt y := by
  have hs_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by linarith)
  have hlog : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [← Real.sq_sqrt (by linarith : 0 ≤ y), Real.log_pow]; norm_num
  linarith [Real.log_le_sub_one_of_pos hs_pos]

private lemma tendsto_log_mul_natCast_atTop {B : ℕ} (hB : 1 ≤ B) :
    Tendsto (fun K : ℕ ↦ Real.log ((K * B : ℕ) : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  refine fun L ↦ Filter.eventually_atTop.mpr ⟨⌈Real.exp L⌉₊ + 1, fun K hK ↦ ?_⟩
  have hKB : Real.exp L ≤ ((K * B : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans <| (show (⌈Real.exp L⌉₊ : ℝ) ≤ (K : ℝ) by exact_mod_cast (by omega)).trans
      (by exact_mod_cast Nat.le_mul_of_pos_right K (by omega : 0 < B))
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos L) hKB

private lemma tendsto_div_log_mul_natCast_atTop {B : ℕ} (hB : 1 ≤ B) :
    Tendsto (fun K : ℕ ↦ (K : ℝ) / Real.log ((K * B : ℕ) : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  let R : ℝ := max 0 (2 * (B : ℝ) * M)
  refine Filter.eventually_atTop.mpr ⟨max 2 ⌈R ^ 2⌉₊, fun K hK ↦ ?_⟩
  have hK2 : 2 ≤ K := (le_max_left 2 _).trans hK
  have hKR : R ^ 2 ≤ (K : ℝ) :=
    (Nat.le_ceil (R ^ 2)).trans (by exact_mod_cast (le_max_right 2 _).trans hK)
  set y : ℝ := ((K * B : ℕ) : ℝ)
  have hy_eq : y = (K : ℝ) * (B : ℝ) := Nat.cast_mul K B
  have hy2 : 2 ≤ y := by dsimp only [y]; exact_mod_cast Nat.mul_le_mul hK2 hB
  have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by linarith)
  have hKy : (K : ℝ) ≤ y := by
    dsimp only [y]; exact_mod_cast Nat.le_mul_of_pos_right K (by omega : 0 < B)
  have h2BM : 2 * (B : ℝ) * M ≤ Real.sqrt y :=
    (le_max_right 0 _).trans <| (Real.sqrt_sq (le_max_left 0 _)).symm.trans_le <|
      (Real.sqrt_le_sqrt hKR).trans (Real.sqrt_le_sqrt hKy)
  have hdiv : (K : ℝ) / (2 * Real.sqrt y) = Real.sqrt y / (2 * (B : ℝ)) := by
    have hsq : Real.sqrt y * Real.sqrt y = (K : ℝ) * (B : ℝ) :=
      (Real.mul_self_sqrt (by linarith)).trans hy_eq
    field_simp [hsqrt_pos.ne', hB_pos.ne']; linarith
  calc
    M ≤ Real.sqrt y / (2 * (B : ℝ)) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    _ = (K : ℝ) / (2 * Real.sqrt y) := hdiv.symm
    _ ≤ (K : ℝ) / Real.log y :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg K) hlog_pos (log_le_two_mul_sqrt (by linarith))

/-- Eventual admissibility of `Papers.«arxiv-2610.15974».rioPolyLag`: for `0 < a`, `1 ≤ B`, and `0 <
Δ`,
eventually as `K → ∞` we have `1 < rioPolyLag Δ a B K` and
`(rioPolyLag Δ a B K : ℝ) ≤ (2 / 7) * K * Δ`. -/
theorem eventually_rioPolyLag_admissible {Δ a : ℝ} {B : ℕ}
    (ha : 0 < a) (hB : 1 ≤ B) (hΔ : 0 < Δ) :
    ∀ᶠ K : ℕ in atTop,
      1 < rioPolyLag Δ a B K ∧ (rioPolyLag Δ a B K : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) * Δ := by
  set c_Δ : ℝ := Δ * Real.log (1 + Δ / 7) / (7 * a)
  have hlog_pos : 0 < Real.log (1 + Δ / 7) := Real.log_pos (by linarith)
  have hc_pos : 0 < c_Δ := by positivity
  have hgrow := (tendsto_div_log_mul_natCast_atTop hB).eventually (eventually_ge_atTop (2 / c_Δ))
  have hlog_large := (tendsto_log_mul_natCast_atTop hB).eventually
    (eventually_ge_atTop (max 1 (c_Δ / ((2 / 7 : ℝ) * Δ))))
  filter_upwards [hgrow, hlog_large] with K hK_grow hK_log
  rw [rioPolyLag_apply]
  set L : ℝ := Real.log ((K * B : ℕ) : ℝ)
  set x : ℝ := c_Δ * (K : ℝ) / L
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hK_log)
  have hx_ge2 : 2 ≤ x := by
    rw [show x = c_Δ * ((K : ℝ) / L) from mul_div_assoc _ _ _]
    calc (2 : ℝ) = c_Δ * (2 / c_Δ) := by field_simp [hc_pos.ne']
      _ ≤ c_Δ * ((K : ℝ) / L) := mul_le_mul_of_nonneg_left hK_grow hc_pos.le
  have hq_ge2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx_ge2)
  have hcL : c_Δ / L ≤ (2 / 7 : ℝ) * Δ := by
    rw [div_le_iff₀ hL_pos]
    have h2 := mul_le_mul_of_nonneg_left ((le_max_right 1 _).trans hK_log)
      (by positivity : 0 ≤ (2 / 7 : ℝ) * Δ)
    rwa [mul_div_cancel₀ _ (by positivity)] at h2
  refine ⟨by omega, (Nat.floor_le (by linarith)).trans ?_⟩
  calc x = (c_Δ / L) * (K : ℝ) := by dsimp only [x]; ring
    _ ≤ ((2 / 7 : ℝ) * Δ) * (K : ℝ) := mul_le_mul_of_nonneg_right hcL (Nat.cast_nonneg K)
    _ = (2 / 7 : ℝ) * (K : ℝ) * Δ := by ring

private lemma log_rio_ratio_ge {Δ : ℝ} (hΔ : 0 < Δ) {K q : ℕ} (hK : 0 < K) (hqK : q ≤ K) :
    Real.log (1 + (2 / 7 : ℝ) * Δ * (K : ℝ) / ((K : ℝ) + (q : ℝ))) ≥
      Real.log (1 + Δ / 7) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKq_le : (K : ℝ) + (q : ℝ) ≤ 2 * (K : ℝ) := by
    have : (q : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hqK; linarith
  have hfrac : Δ / 7 ≤ (2 / 7 : ℝ) * Δ * (K : ℝ) / ((K : ℝ) + (q : ℝ)) := by
    calc Δ / 7 = (2 / 7 : ℝ) * Δ * (K : ℝ) / (2 * (K : ℝ)) := by field_simp [hK_pos.ne']
      _ ≤ (2 / 7 : ℝ) * Δ * (K : ℝ) / ((K : ℝ) + (q : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hKq_le
  exact Real.log_le_log (by positivity) (by linarith)

private lemma isBigO_of_eventually_le {α : Type*} {l : Filter α} {f g h : α → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hle : ∀ᶠ x in l, f x ≤ g x) (hg : g =O[l] h) : f =O[l] h := by
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans hg
  filter_upwards [hle] with x hx
  rw [one_mul, Real.norm_of_nonneg (hf_nn x), Real.norm_of_nonneg ((hf_nn x).trans hx)]
  exact hx

/-- Polynomial decay rate of `Papers.«arxiv-2610.15974».rioBound` along
`Papers.«arxiv-2610.15974».rioPolyLag`:
if `0 < a`, `1 ≤ B`, `0 < Δ`, and `αseq =O[atTop] (fun n ↦ n ^ (-a))`, then
`K ↦ rioBound K (rioPolyLag Δ a B K) Δ (αseq (rioPolyLag Δ a B K * B))` is
`O((K * B) ^ (-a) * (log (K * B)) ^ a)` as `K → ∞`. -/
theorem rioBound_rioPolyLag_isBigO {Δ a : ℝ} {B : ℕ} {αseq : ℕ → ℝ}
    (ha : 0 < a) (hB : 1 ≤ B) (hΔ : 0 < Δ)
    (hα : αseq =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-a)) :
    (fun K : ℕ ↦ rioBound K (rioPolyLag Δ a B K) Δ (αseq (rioPolyLag Δ a B K * B)))
      =O[atTop]
    (fun K : ℕ ↦ ((K * B : ℕ) : ℝ) ^ (-a) * (Real.log ((K * B : ℕ) : ℝ)) ^ a) := by
  obtain ⟨C₀, hC₀_ev⟩ := Asymptotics.isBigO_iff.mp hα
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hC₀_ev
  set Cα : ℝ := max 0 C₀
  set logΔ : ℝ := Real.log (1 + Δ / 7)
  have hlogΔ_pos : 0 < logΔ := Real.log_pos (by linarith)
  set c_Δ : ℝ := Δ * logΔ / (7 * a)
  have hc_pos : 0 < c_Δ := by positivity
  have hgrow := (tendsto_div_log_mul_natCast_atTop hB).eventually
    (eventually_ge_atTop (max (2 / c_Δ) ((2 * (M₀ : ℝ) + 2) / c_Δ)))
  have hlog_ev := (tendsto_log_mul_natCast_atTop hB).eventually (eventually_ge_atTop (max 1 c_Δ))
  refine Asymptotics.isBigO_iff.mpr ⟨4 + (28 / Δ) * Cα * (c_Δ / 2) ^ (-a), ?_⟩
  filter_upwards [hgrow, hlog_ev, eventually_ge_atTop 1] with K hK_grow hK_log hK1
  set n : ℝ := ((K * B : ℕ) : ℝ)
  set L : ℝ := Real.log n
  set q : ℕ := rioPolyLag Δ a B K
  set x : ℝ := c_Δ * (K : ℝ) / L
  have hn_eq : n = (K : ℝ) * (B : ℝ) := Nat.cast_mul K B
  have hn_pos : 0 < n := by rw [hn_eq]; positivity
  have hL_ge1 : 1 ≤ L := (le_max_left 1 _).trans hK_log
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hx_eq : x = c_Δ * ((K : ℝ) / L) := mul_div_assoc _ _ _
  have hx_ge2 : 2 ≤ x := by
    rw [hx_eq]
    calc (2 : ℝ) = c_Δ * (2 / c_Δ) := by field_simp [hc_pos.ne']
      _ ≤ c_Δ * ((K : ℝ) / L) :=
        mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hK_grow) hc_pos.le
  have hq_le_x : (q : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_half_le_q : (1 / 2 : ℝ) * x ≤ (q : ℝ) := by
    have hlt : x < (q : ℝ) + 1 := Nat.lt_floor_add_one x; linarith
  have hq_pos_real : 0 < (q : ℝ) := by linarith
  have hq_le_K : q ≤ K := by
    have hcL : c_Δ / L ≤ 1 := (div_le_one hL_pos).mpr ((le_max_right 1 _).trans hK_log)
    have hcx : x ≤ (K : ℝ) := by
      calc x = (c_Δ / L) * (K : ℝ) := by dsimp only [x]; ring
        _ ≤ 1 * (K : ℝ) := mul_le_mul_of_nonneg_right hcL (Nat.cast_nonneg K)
        _ = (K : ℝ) := one_mul _
    exact Nat.cast_le.mp (hq_le_x.trans hcx)
  have hexp_term :
      4 * Real.exp (-(Δ * (K : ℝ)) / (7 * (q : ℝ)) *
          Real.log (1 + (2 / 7 : ℝ) * Δ * (K : ℝ) / ((K : ℝ) + (q : ℝ)))) ≤
        4 * (n ^ (-a) * L ^ a) := by
    have hlog_ge : logΔ ≤ Real.log (1 + (2 / 7 : ℝ) * Δ * (K : ℝ) / ((K : ℝ) + (q : ℝ))) :=
      log_rio_ratio_ge hΔ hK1 hq_le_K
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have hcoef_ge : a * L ≤
        (Δ * (K : ℝ)) / (7 * (q : ℝ)) *
          Real.log (1 + (2 / 7 : ℝ) * Δ * (K : ℝ) / ((K : ℝ) + (q : ℝ))) := by
      have h1 : (Δ * (K : ℝ)) / (7 * x) ≤ (Δ * (K : ℝ)) / (7 * (q : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have h2 : a * L = (Δ * (K : ℝ)) / (7 * x) * logΔ := by
        dsimp only [x, c_Δ]
        field_simp [hK_pos.ne', hL_pos.ne', ha.ne', hlogΔ_pos.ne', hΔ.ne']
      rw [h2]; exact mul_le_mul h1 hlog_ge hlogΔ_pos.le (by positivity)
    have hexp_le :
        Real.exp (-(Δ * (K : ℝ)) / (7 * (q : ℝ)) *
            Real.log (1 + (2 / 7 : ℝ) * Δ * (K : ℝ) / ((K : ℝ) + (q : ℝ)))) ≤ n ^ (-a) := by
      rw [Real.rpow_def_of_pos hn_pos (-a), neg_div, neg_mul, show L * (-a) = -(a * L) by ring]
      exact Real.exp_le_exp.mpr (neg_le_neg hcoef_ge)
    have hLa_ge1 : 1 ≤ L ^ a := Real.one_le_rpow hL_ge1 ha.le
    calc 4 * Real.exp (-(Δ * (K : ℝ)) / (7 * (q : ℝ)) *
            Real.log (1 + (2 / 7 : ℝ) * Δ * (K : ℝ) / ((K : ℝ) + (q : ℝ))))
        ≤ 4 * (n ^ (-a) * 1) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hexp_le (by norm_num)
      _ ≤ 4 * (n ^ (-a) * L ^ a) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hLa_ge1 (Real.rpow_nonneg hn_pos.le _)) (by norm_num)
  have hqB_ge_M0 : M₀ ≤ q * B := by
    have h1 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hK_grow) hc_pos.le
    rw [mul_div_cancel₀ _ hc_pos.ne'] at h1
    have hx_M0 : (M₀ : ℝ) + 1 ≤ (1 / 2 : ℝ) * x := by rw [hx_eq]; linarith
    exact (Nat.cast_le.mp (by linarith : (M₀ : ℝ) ≤ (q : ℝ))).trans
      (Nat.le_mul_of_pos_right q (by omega : 0 < B))
  have hmix_term :
      |(28 / Δ) * αseq (q * B)| ≤
        (28 / Δ) * Cα * (c_Δ / 2) ^ (-a) * (n ^ (-a) * L ^ a) := by
    have hα_bd := hM₀ (q * B) hqB_ge_M0
    have hqB_pos : 0 < ((q * B : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; have : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega); positivity
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hqB_pos.le _)] at hα_bd
    have hα_bd' : |αseq (q * B)| ≤ Cα * ((q * B : ℕ) : ℝ) ^ (-a) :=
      hα_bd.trans (mul_le_mul_of_nonneg_right (le_max_right 0 C₀) (Real.rpow_nonneg hqB_pos.le _))
    have hqB_lower : (c_Δ / 2) * (n / L) ≤ ((q * B : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      calc (c_Δ / 2) * (n / L) = ((1 / 2 : ℝ) * x) * (B : ℝ) := by dsimp only [x]; rw [hn_eq]; ring
        _ ≤ (q : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_right hx_half_le_q (Nat.cast_nonneg B)
    have hrpow_le : ((q * B : ℕ) : ℝ) ^ (-a) ≤ (c_Δ / 2) ^ (-a) * (n ^ (-a) * L ^ a) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hqB_lower (by linarith)).trans_eq ?_
      rw [div_eq_mul_inv n L, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hn_pos.le (by positivity), ← Real.rpow_neg_one L,
        ← Real.rpow_mul hL_pos.le, show (-1 : ℝ) * (-a) = a by ring]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 28 / Δ)]
    calc (28 / Δ) * |αseq (q * B)|
        ≤ (28 / Δ) * (Cα * ((q * B : ℕ) : ℝ) ^ (-a)) :=
          mul_le_mul_of_nonneg_left hα_bd' (by positivity)
      _ ≤ (28 / Δ) * (Cα * ((c_Δ / 2) ^ (-a) * (n ^ (-a) * L ^ a))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrpow_le (le_max_left 0 C₀)) (by positivity)
      _ = (28 / Δ) * Cα * (c_Δ / 2) ^ (-a) * (n ^ (-a) * L ^ a) := by ring
  have hrhs_nn : 0 ≤ n ^ (-a) * L ^ a :=
    mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hL_pos.le _)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nn, rioBound_apply]
  refine ((abs_add_le _ _).trans ?_).trans ((add_le_add hexp_term hmix_term).trans_eq (by ring))
  rw [abs_of_pos (by positivity)]

/-- Lag schedule $q = \lfloor \sqrt{K / B} \rfloor$ balancing the exponential and geometric-mixing
terms of `Papers.«arxiv-2610.15974».rioBound`. -/
noncomputable def rioGeomLag (B K : ℕ) : ℕ :=
  ⌊Real.sqrt ((K : ℝ) / (B : ℝ))⌋₊

/-- Definitional equality for `Papers.«arxiv-2610.15974».rioGeomLag`. -/
lemma rioGeomLag_def (B : ℕ) :
    rioGeomLag B = fun K : ℕ ↦ ⌊Real.sqrt ((K : ℝ) / (B : ℝ))⌋₊ :=
  rfl

@[simp, grind =]
lemma rioGeomLag_apply (B K : ℕ) :
    rioGeomLag B K = ⌊Real.sqrt ((K : ℝ) / (B : ℝ))⌋₊ :=
  rfl

/-- Eventual admissibility of `Papers.«arxiv-2610.15974».rioGeomLag`: for `1 ≤ B` and `0 < Δ`,
eventually
as `K → ∞` we have `1 < rioGeomLag B K` and `(rioGeomLag B K : ℝ) ≤ (2 / 7) * K * Δ`. -/
theorem eventually_rioGeomLag_admissible {Δ : ℝ} {B : ℕ} (hB : 1 ≤ B) (hΔ : 0 < Δ) :
    ∀ᶠ K : ℕ in atTop,
      1 < rioGeomLag B K ∧ (rioGeomLag B K : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) * Δ := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  let c : ℝ := (2 / 7 : ℝ) * Δ
  have hc_pos : 0 < c := by positivity
  refine Filter.eventually_atTop.mpr ⟨max (4 * B) ⌈(1 / c) ^ 2⌉₊, fun K hK ↦ ?_⟩
  rw [rioGeomLag_apply]
  have hK_4B : 4 * (B : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_max_left (4 * B) _).trans hK
  have hKB_ge4 : (2 : ℝ) ^ 2 ≤ (K : ℝ) / (B : ℝ) := by
    have := (le_div_iff₀ hB_pos).mpr hK_4B; linarith
  have hsqrt_ge2 : 2 ≤ Real.sqrt ((K : ℝ) / (B : ℝ)) := by
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using Real.sqrt_le_sqrt hKB_ge4
  have hq_ge2 : 2 ≤ ⌊Real.sqrt ((K : ℝ) / (B : ℝ))⌋₊ :=
    Nat.le_floor (by exact_mod_cast hsqrt_ge2)
  have hK_c : (1 / c) ^ 2 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right (4 * B) _).trans hK)
  have hsqrtK_ge : 1 / c ≤ Real.sqrt (K : ℝ) := by
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ 1 / c)] using Real.sqrt_le_sqrt hK_c
  have hc_sqrtK : 1 ≤ c * Real.sqrt (K : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hsqrtK_ge hc_pos.le
    rwa [mul_one_div_cancel hc_pos.ne'] at h1
  refine ⟨by omega, (Nat.floor_le (Real.sqrt_nonneg _)).trans ?_⟩
  calc Real.sqrt ((K : ℝ) / (B : ℝ))
      ≤ Real.sqrt (K : ℝ) := Real.sqrt_le_sqrt (div_le_self (Nat.cast_nonneg K) hB_ge1)
    _ ≤ (c * Real.sqrt (K : ℝ)) * Real.sqrt (K : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc_sqrtK (Real.sqrt_nonneg _)
    _ = (2 / 7 : ℝ) * (K : ℝ) * Δ := by
        rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg K)]; dsimp only [c]; ring

/-- Sub-exponential $O(\kappa^{\sqrt{K B}})$ decay rate of `Papers.«arxiv-2610.15974».rioBound`
along
`Papers.«arxiv-2610.15974».rioGeomLag`: if `1 ≤ B`, `0 < Δ`, `ρ ∈ (0, 1)`, and
`αseq =O[atTop] (fun n ↦ ρ ^ n)`, there exists `κ ∈ (0, 1)` such that
`K ↦ rioBound K (rioGeomLag B K) Δ (αseq (rioGeomLag B K * B))` is `O(κ ^ √(K * B))` as `K → ∞`. -/
theorem rioBound_rioGeomLag_isBigO {Δ ρ : ℝ} {B : ℕ} {αseq : ℕ → ℝ}
    (hB : 1 ≤ B) (hΔ : 0 < Δ) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hα : αseq =O[atTop] fun n : ℕ ↦ ρ ^ n) :
    ∃ κ ∈ Ioo (0 : ℝ) 1,
      (fun K : ℕ ↦ rioBound K (rioGeomLag B K) Δ (αseq (rioGeomLag B K * B)))
        =O[atTop]
      (fun K : ℕ ↦ κ ^ Real.sqrt ((K * B : ℕ) : ℝ)) := by
  obtain ⟨C₀, hC₀_ev⟩ := Asymptotics.isBigO_iff.mp hα
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hC₀_ev
  set Cα : ℝ := max 0 C₀
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  set c₁ : ℝ := Δ * Real.log (1 + Δ / 7) / 7
  have hlogΔ_pos : 0 < Real.log (1 + Δ / 7) := Real.log_pos (by linarith)
  have hc₁_pos : 0 < c₁ := by positivity
  let κ : ℝ := max (Real.exp (-c₁)) (ρ ^ (1 / 2 : ℝ))
  have hκ₂_pos : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ.1 _
  have hκ_pos : 0 < κ := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  have hκ_lt1 : κ < 1 := max_lt (Real.exp_lt_one_iff.mpr (by linarith))
    (Real.rpow_lt_one hρ.1.le hρ.2 (by norm_num))
  refine ⟨κ, ⟨hκ_pos, hκ_lt1⟩, Asymptotics.isBigO_iff.mpr ⟨4 + (28 / Δ) * Cα, ?_⟩⟩
  refine Filter.eventually_atTop.mpr ⟨max (4 * B) (4 * M₀ ^ 2 * B + 1), fun K hK ↦ ?_⟩
  have hK_4B : 4 * (B : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_max_left (4 * B) _).trans hK
  have hK_pos_nat : 0 < K := lt_of_lt_of_le (by omega : 0 < 4 * B) ((le_max_left _ _).trans hK)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos_nat
  set n : ℝ := ((K * B : ℕ) : ℝ)
  have hn_eq : n = (K : ℝ) * (B : ℝ) := Nat.cast_mul K B
  set s : ℝ := Real.sqrt ((K : ℝ) / (B : ℝ))
  set q : ℕ := rioGeomLag B K
  have hs_ge2 : 2 ≤ s := by
    have h4 : (2 : ℝ) ^ 2 ≤ (K : ℝ) / (B : ℝ) := by
      have := (le_div_iff₀ hB_pos).mpr hK_4B; linarith
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using Real.sqrt_le_sqrt h4
  have hq_le_s : (q : ℝ) ≤ s := Nat.floor_le (Real.sqrt_nonneg _)
  have hs_half_le_q : (1 / 2 : ℝ) * s ≤ (q : ℝ) := by
    have hlt : s < (q : ℝ) + 1 := Nat.lt_floor_add_one s; linarith
  have hq_pos : 0 < (q : ℝ) := by linarith
  have hq_le_K : q ≤ K := by
    have hs_le_K : s ≤ (K : ℝ) :=
      (by nlinarith : s ≤ s * s).trans
        ((Real.mul_self_sqrt (by positivity)).trans_le (div_le_self hK_pos.le hB_ge1))
    exact Nat.cast_le.mp (hq_le_s.trans hs_le_K)
  have hK_div_s : (K : ℝ) / s = Real.sqrt n := by
    have hs_pos : 0 < s := by linarith
    have hsq_eq : ((K : ℝ) / s) ^ 2 = n := by
      rw [div_pow, sq s, Real.mul_self_sqrt (by positivity), hn_eq]
      field_simp [hB_pos.ne', hK_pos.ne']
    rw [← hsq_eq, Real.sqrt_sq (by positivity)]
  have hexp_term :
      4 * Real.exp (-(Δ * (K : ℝ)) / (7 * (q : ℝ)) *
          Real.log (1 + (2 / 7 : ℝ) * Δ * (K : ℝ) / ((K : ℝ) + (q : ℝ)))) ≤
        4 * κ ^ Real.sqrt n := by
    have hlog_ge := log_rio_ratio_ge hΔ hK_pos_nat hq_le_K
    have h1 : (Δ * (K : ℝ)) / (7 * s) ≤ (Δ * (K : ℝ)) / (7 * (q : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h2 : c₁ * Real.sqrt n = (Δ * (K : ℝ)) / (7 * s) * Real.log (1 + Δ / 7) := by
      rw [← hK_div_s]; dsimp only [c₁]; ring
    have hcoef_ge : c₁ * Real.sqrt n ≤
        (Δ * (K : ℝ)) / (7 * (q : ℝ)) *
          Real.log (1 + (2 / 7 : ℝ) * Δ * (K : ℝ) / ((K : ℝ) + (q : ℝ))) := by
      rw [h2]; exact mul_le_mul h1 hlog_ge hlogΔ_pos.le (by positivity)
    have hexp_le :
        Real.exp (-(Δ * (K : ℝ)) / (7 * (q : ℝ)) *
            Real.log (1 + (2 / 7 : ℝ) * Δ * (K : ℝ) / ((K : ℝ) + (q : ℝ)))) ≤
          (Real.exp (-c₁)) ^ Real.sqrt n := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _) (Real.sqrt n), Real.log_exp,
        neg_div, neg_mul, show -c₁ * Real.sqrt n = -(c₁ * Real.sqrt n) by ring]
      exact Real.exp_le_exp.mpr (neg_le_neg hcoef_ge)
    exact mul_le_mul_of_nonneg_left
      (hexp_le.trans (Real.rpow_le_rpow (Real.exp_pos _).le (le_max_left _ _) (Real.sqrt_nonneg _)))
      (by norm_num)
  have hsB_eq : s * (B : ℝ) = Real.sqrt n := by
    have hsq : (s * (B : ℝ)) ^ 2 = n := by
      rw [mul_pow, sq s, Real.mul_self_sqrt (by positivity), hn_eq]; field_simp [hB_pos.ne']
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hqB_ge_half_sqrt : (1 / 2 : ℝ) * Real.sqrt n ≤ ((q * B : ℕ) : ℝ) := by
    rw [Nat.cast_mul, ← hsB_eq]
    calc (1 / 2 : ℝ) * (s * (B : ℝ)) = ((1 / 2 : ℝ) * s) * (B : ℝ) := by ring
      _ ≤ (q : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_right hs_half_le_q hB_pos.le
  have hqB_ge_M0 : M₀ ≤ q * B := by
    have hK_M0 : 4 * (M₀ : ℝ) ^ 2 * (B : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast ((Nat.le_succ _).trans ((le_max_right (4 * B) _).trans hK))
    have hn_M0 : (2 * (M₀ : ℝ)) ^ 2 ≤ n := by
      rw [hn_eq]; calc
        (2 * (M₀ : ℝ)) ^ 2 ≤ 4 * (M₀ : ℝ) ^ 2 * (B : ℝ) * (B : ℝ) := by
          have : 1 ≤ (B : ℝ) * (B : ℝ) := by nlinarith
          nlinarith [sq_nonneg (M₀ : ℝ)]
        _ ≤ (K : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_right hK_M0 hB_pos.le
    have hsqrt_M0 : 2 * (M₀ : ℝ) ≤ Real.sqrt n := by
      simpa only [Real.sqrt_sq (by positivity : 0 ≤ 2 * (M₀ : ℝ))] using Real.sqrt_le_sqrt hn_M0
    exact Nat.cast_le.mp (by linarith : (M₀ : ℝ) ≤ ((q * B : ℕ) : ℝ))
  have hmix_term : |(28 / Δ) * αseq (q * B)| ≤ (28 / Δ) * Cα * κ ^ Real.sqrt n := by
    have hα_bd := hM₀ (q * B) hqB_ge_M0
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hρ.1.le _)] at hα_bd
    have hα_bd' : |αseq (q * B)| ≤ Cα * ρ ^ (q * B) :=
      hα_bd.trans (mul_le_mul_of_nonneg_right (le_max_right 0 C₀) (pow_nonneg hρ.1.le _))
    have hpow_le : ρ ^ (q * B) ≤ κ ^ Real.sqrt n := by
      rw [← Real.rpow_natCast ρ (q * B)]
      calc ρ ^ ((q * B : ℕ) : ℝ) ≤ ρ ^ ((1 / 2 : ℝ) * Real.sqrt n) :=
            Real.rpow_le_rpow_of_exponent_ge hρ.1 hρ.2.le hqB_ge_half_sqrt
        _ = (ρ ^ (1 / 2 : ℝ)) ^ Real.sqrt n := Real.rpow_mul hρ.1.le _ _
        _ ≤ κ ^ Real.sqrt n :=
            Real.rpow_le_rpow hκ₂_pos.le (le_max_right _ _) (Real.sqrt_nonneg _)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 28 / Δ)]
    calc (28 / Δ) * |αseq (q * B)| ≤ (28 / Δ) * (Cα * ρ ^ (q * B)) :=
          mul_le_mul_of_nonneg_left hα_bd' (by positivity)
      _ ≤ (28 / Δ) * (Cα * κ ^ Real.sqrt n) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow_le (le_max_left 0 C₀)) (by positivity)
      _ = (28 / Δ) * Cα * κ ^ Real.sqrt n := by ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hκ_pos.le _), rioBound_apply]
  refine ((abs_add_le _ _).trans ?_).trans ((add_le_add hexp_term hmix_term).trans_eq (by ring))
  rw [abs_of_pos (by positivity)]

/-- Sequential vanishing of `Papers.«arxiv-2610.15974».rioBound`: if `0 < Δ`, `αseq → 0`,
`(K m : ℝ) / (q m : ℝ) → ∞`, and `q m * B m → ∞` along a filter `l`, then
`rioBound (K m) (q m) Δ (αseq (q m * B m)) → 0` along `l`. -/
theorem tendsto_rioBound_atTop_zero {ι : Type*} {l : Filter ι}
    {Δ : ℝ} (hΔ : 0 < Δ) {αseq : ℕ → ℝ} (hα : Tendsto αseq atTop (nhds 0))
    {K q B : ι → ℕ}
    (hKq : Tendsto (fun m ↦ (K m : ℝ) / (q m : ℝ)) l atTop)
    (hqB : Tendsto (fun m ↦ q m * B m) l atTop) :
    Tendsto (fun m ↦ rioBound (K m) (q m) Δ (αseq (q m * B m))) l (nhds 0) := by
  set c : ℝ := Δ * Real.log (1 + Δ / 7) / 7
  have hlog_pos : 0 < Real.log (1 + Δ / 7) := Real.log_pos (by linarith)
  have hc_pos : 0 < c := by positivity
  have hexp_zero :
      Tendsto (fun m ↦ 4 * Real.exp (-(Δ * (K m : ℝ)) / (7 * (q m : ℝ)) *
        Real.log (1 + (2 / 7 : ℝ) * Δ * (K m : ℝ) / ((K m : ℝ) + (q m : ℝ))))) l (nhds 0) := by
    have hupper_zero :
        Tendsto (fun m ↦ 4 * Real.exp (-c * ((K m : ℝ) / (q m : ℝ)))) l (nhds 0) := by
      have hneg : Tendsto (fun m ↦ -c * ((K m : ℝ) / (q m : ℝ))) l atBot :=
        (tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hc_pos hKq)).congr
          fun _ ↦ (neg_mul _ _).symm
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hupper_zero
    filter_upwards [hKq.eventually (eventually_ge_atTop 1)] with m hm1
    have hq_ne : (q m : ℝ) ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at hm1; norm_num at hm1
    have hq_pos : 0 < (q m : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) hq_ne.symm
    have hq_le_K : q m ≤ K m := Nat.cast_le.mp ((one_le_div hq_pos).mp hm1)
    have hK_pos_nat : 0 < K m := lt_of_lt_of_le (Nat.cast_pos.mp hq_pos) hq_le_K
    have hlog_ge := log_rio_ratio_ge hΔ hK_pos_nat hq_le_K
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hprod : c * ((K m : ℝ) / (q m : ℝ)) ≤
        (Δ * (K m : ℝ)) / (7 * (q m : ℝ)) *
          Real.log (1 + (2 / 7 : ℝ) * Δ * (K m : ℝ) / ((K m : ℝ) + (q m : ℝ))) := by
      rw [show c * ((K m : ℝ) / (q m : ℝ)) =
        (Δ * (K m : ℝ)) / (7 * (q m : ℝ)) * Real.log (1 + Δ / 7) by dsimp only [c]; ring]
      exact mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    rw [neg_div, neg_mul, show -c * ((K m : ℝ) / (q m : ℝ)) =
      -(c * ((K m : ℝ) / (q m : ℝ))) by ring]
    exact neg_le_neg hprod
  have hmix_zero : Tendsto (fun m ↦ (28 / Δ) * αseq (q m * B m)) l (nhds 0) := by
    simpa using tendsto_const_nhds.mul (hα.comp hqB)
  simpa only [rioBound_apply, add_zero] using hexp_zero.add hmix_zero

end RioBoundAsymptotics

end Papers.arxiv_2610_15974
