module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Blanco-Romero, Florina Almenares
   Mendoza, Carlos García Rubio, Celeste Campo, Daniel Díaz Sánchez, "On the Practical
   Feasibility of Harvest-Now, Decrypt-Later Attacks", arXiv:2603.01091,
   https://arxiv.org/abs/2603.01091. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2603_01091.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Defense-in-Depth: Rekeying Multipliers, Record Padding, and Axis Asymmetry

This module formalizes and proves the analytical defense-in-depth theorems from Section 6
(`sec:mitigation`, `eq:E-eff`, `eq:padded-record`, `main.tex:359-455`) of Blanco-Romero et al.,
*On the Practical Feasibility of Harvest-Now, Decrypt-Later Attacks* (`arXiv:2603.01091`):

- Full and partial-decryption quantum rekeying multipliers `E(P, R) = ⌈P / R⌉` and
  `E_eff(P, L, R) = ⌈min(L, P) / R⌉` (`eq:E-eff`, `main.tex:394-410`): collapse to `1` for
  `0 < min(L, P) ≤ R`, monotonicity/antitonicity, SSH effective-threshold degradation,
  uniform wire-overhead upper bound `H_rekey / R` and limit, and two-axis workload composability
  `E · T_q` (`main.tex:415-431`),
- TLS 1.3 block-aligned record padding (`eq:padded-record`, `main.tex:438-452`): exact
  natural-number ceiling formula, block alignment, sandwich bounds `[p + 1 + r + t, p + b + r + t]`,
  small-payload inflation, and large-transfer asymptotic negligibility whenever `b ∣ (M_app + 1)`,
- Structural economic asymmetry between storage-axis inflation (cost-ratio invariant) and
  quantum-axis rekeying (unbounded quantum-to-wire leverage as `P → +∞`, `main.tex:362, 454, 490`).
-/

public section

namespace Papers.arxiv_2603_01091

open Filter Topology

/-! ## Section 6.3: Rekeying Quantum Cost Multipliers (`eq:E-eff`) -/

/-- Sandwich bounds for the full-transcript quantum multiplier `E(P, R) = ⌈P / R⌉`:
`P / R ≤ E(P, R) < P / R + 1` for `P > 0` and `R > 0` (`main.tex:288, 394`). -/
theorem quantumMultiplier_bounds {P R : ℝ} (hP : 0 < P) (hR : 0 < R) :
    P / R ≤ (quantumMultiplier P R : ℝ) ∧ (quantumMultiplier P R : ℝ) < P / R + 1 := by
  rw [quantumMultiplier_eq_ceil]
  exact ⟨Nat.le_ceil (P / R), Nat.ceil_lt_add_one (div_nonneg hP.le hR.le)⟩

/-- At least one key exchange is required for any positive payload `P > 0` and positive rekey
budget `R > 0`. -/
theorem one_le_quantumMultiplier {P R : ℝ} (hP : 0 < P) (hR : 0 < R) :
    1 ≤ quantumMultiplier P R := by
  rw [quantumMultiplier_eq_ceil]
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hP hR)).ne'

/-- The partial-decryption multiplier `E_eff(P, L, R)` never exceeds the full-transcript multiplier
`E(P, R)` (`eq:E-eff`, `main.tex:398-401`). -/
theorem effectiveQuantumMultiplier_le_quantumMultiplier (P L : ℝ) {R : ℝ} (hR : 0 < R) :
    effectiveQuantumMultiplier P L R ≤ quantumMultiplier P R := by
  rw [effectiveQuantumMultiplier_eq_ceil, quantumMultiplier_eq_ceil]
  exact Nat.ceil_mono (div_le_div_of_nonneg_right (min_le_right L P) hR.le)

/-- When the target length covers the entire session (`P ≤ L`), `E_eff(P, L, R) = E(P, R)`. -/
theorem effectiveQuantumMultiplier_eq_quantumMultiplier_of_le {P L : ℝ} (hPL : P ≤ L) (R : ℝ) :
    effectiveQuantumMultiplier P L R = quantumMultiplier P R := by
  rw [effectiveQuantumMultiplier_eq_ceil, quantumMultiplier_eq_ceil, min_eq_right hPL]

/-- In the prefix-extraction regime (`L ≤ P`), `E_eff(P, L, R) = ⌈L / R⌉` (`main.tex:408`). -/
theorem effectiveQuantumMultiplier_eq_prefix_of_le {P L : ℝ} (hLP : L ≤ P) (R : ℝ) :
    effectiveQuantumMultiplier P L R = Nat.ceil (L / R) := by
  rw [effectiveQuantumMultiplier_eq_ceil, min_eq_left hLP]

/-- **Partial-decryption collapse theorem (`eq:E-eff`, `main.tex:403, 408`).**
Whenever `0 < L`, `0 < P`, and the rekey threshold satisfies `L ≤ R` (or more generally
`min L P ≤ R`), the effective quantum multiplier collapses to `E_eff(P, L, R) = 1`, providing no
rekeying amplification against prefix extraction. -/
theorem effectiveQuantumMultiplier_eq_one_of_le {P L R : ℝ}
    (hP : 0 < P) (hL : 0 < L) (hR : min L P ≤ R) :
    effectiveQuantumMultiplier P L R = 1 := by
  have hmin_pos : 0 < min L P := lt_min hL hP
  have hR_pos : 0 < R := lt_of_lt_of_le hmin_pos hR
  rw [effectiveQuantumMultiplier_eq_ceil]
  have hle : Nat.ceil (min L P / R) ≤ 1 := by
    rw [Nat.ceil_le, Nat.cast_one]
    exact (div_le_one hR_pos).mpr hR
  have hge : 1 ≤ Nat.ceil (min L P / R) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hmin_pos hR_pos)).ne'
  omega

/-- Corollary of collapse directly under `L ≤ R` (`main.tex:403`). -/
theorem effectiveQuantumMultiplier_eq_one_of_target_le {P L R : ℝ}
    (hP : 0 < P) (hL : 0 < L) (hLR : L ≤ R) :
    effectiveQuantumMultiplier P L R = 1 :=
  effectiveQuantumMultiplier_eq_one_of_le hP hL (le_trans (min_le_left L P) hLR)

/-- Sandwich bounds for `E_eff(P, L, R)`: `min(L, P) / R ≤ E_eff < min(L, P) / R + 1`
(`eq:E-eff`, `main.tex:398-401`). -/
theorem effectiveQuantumMultiplier_bounds {P L R : ℝ} (hP : 0 < P) (hL : 0 < L) (hR : 0 < R) :
    min L P / R ≤ (effectiveQuantumMultiplier P L R : ℝ) ∧
      (effectiveQuantumMultiplier P L R : ℝ) < min L P / R + 1 := by
  rw [effectiveQuantumMultiplier_eq_ceil]
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (div_nonneg (lt_min hL hP).le hR.le)⟩

/-- Monotonicity of `E_eff(P, L, R)` in payload `P` and target length `L`, and antitonicity in
rekey threshold `R` (`sec:mit-rekey`, `main.tex:394-408`). -/
theorem effectiveQuantumMultiplier_mono {P₁ P₂ L₁ L₂ R₁ R₂ : ℝ}
    (hP₁ : 0 ≤ P₁) (hL₁ : 0 ≤ L₁) (hR₁ : 0 < R₁)
    (hP : P₁ ≤ P₂) (hL : L₁ ≤ L₂) (hR : R₁ ≤ R₂) :
    effectiveQuantumMultiplier P₁ L₁ R₂ ≤ effectiveQuantumMultiplier P₂ L₂ R₁ := by
  rw [effectiveQuantumMultiplier_eq_ceil, effectiveQuantumMultiplier_eq_ceil]
  have hmin_nonneg : 0 ≤ min L₁ P₁ := le_min hL₁ hP₁
  have hmin_le : min L₁ P₁ ≤ min L₂ P₂ := min_le_min hL hP
  have hdiv : min L₁ P₁ / R₂ ≤ min L₂ P₂ / R₁ :=
    le_trans (div_le_div_of_nonneg_left hmin_nonneg hR₁ hR)
      (div_le_div_of_nonneg_right hmin_le hR₁.le)
  exact Nat.ceil_mono hdiv

/-- **SSH effective-threshold degradation (`sec:mit-ssh-rekey`, `main.tex:415-423`).**
Because OpenSSH counts encrypted transport packets rather than bare application payload, the
effective threshold satisfies `R_eff ≥ R_nom > 0`, lowering the achieved multiplier
`E(P, R_eff) ≤ E(P, R_nom)`. When `R_eff = 2 · R_nom` (`main.tex:422`), the multiplier drops by at
most a factor of `2`: `E(P, R_nom) ≤ 2 · E(P, 2 · R_nom)`. -/
theorem ssh_effective_rekey_threshold_bounds {P Rnom Reff : ℝ}
    (hP : 0 ≤ P) (hRnom : 0 < Rnom) (hReff : Rnom ≤ Reff) :
    quantumMultiplier P Reff ≤ quantumMultiplier P Rnom := by
  rw [quantumMultiplier_eq_ceil, quantumMultiplier_eq_ceil]
  exact Nat.ceil_mono (div_le_div_of_nonneg_left hP hRnom hReff)

/-- Factor-2 ceiling bound when `R_eff = 2 · R_nom` (`main.tex:422`). -/
theorem ssh_double_threshold_multiplier_bound (P : ℝ) {Rnom : ℝ} (hRnom : 0 < Rnom) :
    quantumMultiplier P Rnom ≤ 2 * quantumMultiplier P (2 * Rnom) := by
  rw [quantumMultiplier_eq_ceil, quantumMultiplier_eq_ceil]
  rw [Nat.ceil_le, Nat.cast_mul, Nat.cast_ofNat]
  have hle : P / (2 * Rnom) ≤ (Nat.ceil (P / (2 * Rnom)) : ℝ) := Nat.le_ceil _
  have hEq : P / Rnom = 2 * (P / (2 * Rnom)) := by field_simp [hRnom.ne']
  linarith

/-- **Uniform per-rekey wire-overhead upper bound (`main.tex:394, 403, 417`).**
Across every positive session payload `P > 0`, the relative handshake overhead added by `E - 1`
mid-session rekeys of size `H_rekey > 0` every `R > 0` bytes is strictly bounded by `H_rekey / R`.
In particular, driving `R` down to `H_rekey` pushes overhead toward `100%` (`main.tex:403`),
whereas `R ≫ H_rekey` keeps wire overhead negligible (`main.tex:417`). -/
theorem rekeyOverheadRatio_lt_div {P R Hrekey : ℝ}
    (hP : 0 < P) (hR : 0 < R) (hH : 0 < Hrekey) :
    rekeyOverheadRatio P R Hrekey < Hrekey / R := by
  rw [rekeyOverheadRatio_eq_div]
  have hge : 1 ≤ quantumMultiplier P R := one_le_quantumMultiplier hP hR
  rw [Nat.cast_sub hge, Nat.cast_one]
  have hlt : (quantumMultiplier P R : ℝ) - 1 < P / R := by
    linarith [(quantumMultiplier_bounds hP hR).2]
  have hmul : ((quantumMultiplier P R : ℝ) - 1) * Hrekey < (P / R) * Hrekey :=
    mul_lt_mul_of_pos_right hlt hH
  have hdiv := div_lt_div_of_pos_right hmul hP
  have hrewrite : (P / R) * Hrekey / P = Hrekey / R := by field_simp [hP.ne', hR.ne']
  linarith

/-- Nonnegativity of `rekeyOverheadRatio` for positive payload and nonnegative rekey size. -/
theorem rekeyOverheadRatio_nonneg {P R Hrekey : ℝ} (hP : 0 < P) (hH : 0 ≤ Hrekey) :
    0 ≤ rekeyOverheadRatio P R Hrekey := by
  rw [rekeyOverheadRatio_eq_div]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hH) hP.le

/-- **Asymptotic limit of per-rekey wire overhead (`main.tex:403, 417`).**
As session payload `P → +∞`, the relative handshake overhead from rekeying every `R > 0` bytes
converges to `H_rekey / R`. -/
theorem tendsto_rekeyOverheadRatio (R Hrekey : ℝ) (hR : 0 < R) (hH : 0 ≤ Hrekey) :
    Tendsto (fun P ↦ rekeyOverheadRatio P R Hrekey) atTop (𝓝 (Hrekey / R)) := by
  have hlow : Tendsto (fun P : ℝ ↦ Hrekey / R - Hrekey / P) atTop (𝓝 (Hrekey / R - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    rw [rekeyOverheadRatio_eq_div]
    have hge : 1 ≤ quantumMultiplier P R := one_le_quantumMultiplier hP hR
    rw [Nat.cast_sub hge, Nat.cast_one]
    have hceil : P / R - 1 ≤ (quantumMultiplier P R : ℝ) - 1 := by
      linarith [(quantumMultiplier_bounds hP hR).1]
    have hmul : (P / R - 1) * Hrekey ≤ ((quantumMultiplier P R : ℝ) - 1) * Hrekey :=
      mul_le_mul_of_nonneg_right hceil hH
    have hdiv := div_le_div_of_nonneg_right hmul hP.le
    have hrewrite : (P / R - 1) * Hrekey / P = Hrekey / R - Hrekey / P := by
      field_simp [hP.ne', hR.ne']
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    rcases hH.eq_or_lt with rfl | hHpos
    · simp only [rekeyOverheadRatio_eq_div, mul_zero, zero_div, le_refl]
    · exact (rekeyOverheadRatio_lt_div hP hR hHpos).le

/-- **Orthogonal two-axis quantum workload composability (`sec:mit-quantum-cost`,
`main.tex:287, 429`).** Scaling rekeying frequency by `k₁` and per-instance Shor time by `k₂`
multiplies total session quantum workload `E · T_q` by `k₁ · k₂`. -/
theorem quantumWorkload_composable (E k₁ : ℕ) (Tq k₂ : ℝ) :
    quantumWorkload (k₁ * E) (k₂ * Tq) = (k₁ : ℝ) * k₂ * quantumWorkload E Tq := by
  rw [quantumWorkload_eq_mul, quantumWorkload_eq_mul, Nat.cast_mul]
  ring

/-- Concrete SSH latency example (`main.tex:429`): with `E = 37` rekey epochs and `T_q = 1` hour
per 256-bit ECDLP instance, full transcript decryption takes `37` hours (between 1 and 2 days). -/
theorem ssh_rekey_latency_example :
    24 < quantumWorkload 37 1 ∧ quantumWorkload 37 1 < 48 := by
  rw [quantumWorkload_eq_mul]
  norm_num

/-! ## Section 6.4: TLS 1.3 Record Padding (`eq:padded-record`, `main.tex:433-455`) -/

private lemma ceil_add_one_div_eq_natDiv (p b : ℕ) (hb : 0 < b) :
    Nat.ceil (((p : ℝ) + 1) / (b : ℝ)) = (p + b) / b := by
  have hb_real : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hle : Nat.ceil (((p : ℝ) + 1) / (b : ℝ)) ≤ (p + b) / b := by
    rw [Nat.ceil_le, div_le_iff₀ hb_real]
    have hnat : p + 1 ≤ ((p + b) / b) * b := by
      have hmod := Nat.div_add_mod (p + b) b
      have hrem : (p + b) % b < b := Nat.mod_lt (p + b) hb
      rw [mul_comm] at hmod
      omega
    exact_mod_cast hnat
  have hge : (p + b) / b ≤ Nat.ceil (((p : ℝ) + 1) / (b : ℝ)) := by
    have hceil_lt : ((p : ℝ) + 1) / (b : ℝ) ≤ (Nat.ceil (((p : ℝ) + 1) / (b : ℝ)) : ℝ) :=
      Nat.le_ceil _
    rw [div_le_iff₀ hb_real] at hceil_lt
    have hnat : p + 1 ≤ Nat.ceil (((p : ℝ) + 1) / (b : ℝ)) * b := by exact_mod_cast hceil_lt
    have hnat' : p + b < (Nat.ceil (((p : ℝ) + 1) / (b : ℝ)) + 1) * b := by
      nlinarith
    have hdiv_lt : (p + b) / b < Nat.ceil (((p : ℝ) + 1) / (b : ℝ)) + 1 :=
      (Nat.div_lt_iff_lt_mul hb).mpr hnat'
    omega
  omega

/-- Exact natural-number form of `eq:padded-record`: for `b > 0`,
`⌈(p + 1) / b⌉ · b + r + t = ((p + b) / b) · b + r + t`. -/
theorem paddedRecordLength_eq_natDiv (p : ℕ) {b : ℕ} (hb : 0 < b) (r t : ℕ) :
    paddedRecordLength p b r t = ((p + b) / b) * b + r + t := by
  rw [paddedRecordLength_eq_ceil, ceil_add_one_div_eq_natDiv p b hb]

/-- The encrypted inner payload length `L_pad - r - t` is an exact multiple of block size `b`
(`eq:padded-record`, `main.tex:438-442`). -/
theorem paddedRecordLength_block_aligned (p : ℕ) {b : ℕ} (hb : 0 < b) (r t : ℕ) :
    b ∣ (paddedRecordLength p b r t - r - t) := by
  rw [paddedRecordLength_eq_natDiv p hb r t]
  have hsub : ((p + b) / b) * b + r + t - r - t = ((p + b) / b) * b := by omega
  rw [hsub]
  exact dvd_mul_left b _

/-- **Exact sandwich bounds for padded TLS 1.3 record wire length (`eq:padded-record`,
`main.tex:439-443`).** For every block size `b > 0`, padding adds between `0` and `b - 1` bytes
beyond the unpadded record size `p + 1 + r + t`. -/
theorem paddedRecordLength_bounds (p : ℕ) {b : ℕ} (hb : 0 < b) (r t : ℕ) :
    p + 1 + r + t ≤ paddedRecordLength p b r t ∧
      paddedRecordLength p b r t ≤ p + b + r + t := by
  rw [paddedRecordLength_eq_natDiv p hb r t]
  have hmod := Nat.div_add_mod (p + b) b
  have hrem : (p + b) % b < b := Nat.mod_lt (p + b) hb
  rw [mul_comm] at hmod
  omega

/-- For any single small record `p < b` (`b > 0`), padding expands the encrypted inner length to
exactly one full block `b`, giving wire length `b + r + t` (`main.tex:445, 450`). -/
theorem paddedRecordLength_small_payload {p b : ℕ} (hpb : p < b) (r t : ℕ) :
    paddedRecordLength p b r t = b + r + t := by
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le p) hpb
  rw [paddedRecordLength_eq_natDiv p hb r t]
  have hdiv : (p + b) / b = 1 := by
    have h1 : 1 * b ≤ p + b := by omega
    have h2 : p + b < 2 * b := by omega
    have hge : 1 ≤ (p + b) / b := (Nat.le_div_iff_mul_le hb).mpr h1
    have hlt : (p + b) / b < 2 := (Nat.div_lt_iff_lt_mul hb).mpr h2
    omega
  rw [hdiv, one_mul]

/-- **Zero-waste full-record padding theorem (`sec:mit-padding`, `main.tex:450`).**
Whenever block size `b > 0` divides `M_app + 1`, a full record carrying `M_app` plaintext bytes
(plus the 1-byte inner content type) already fills an exact multiple of `b`, so padding adds zero
bytes: `L_pad(M_app, b, r, t) = M_app + 1 + r + t`. -/
theorem paddedRecordLength_eq_unpadded_of_dvd {Mapp b : ℕ} (hb : 0 < b) (hdvd : b ∣ Mapp + 1)
    (r t : ℕ) :
    paddedRecordLength Mapp b r t = Mapp + 1 + r + t := by
  rcases hdvd with ⟨k, hk⟩
  rw [paddedRecordLength_eq_natDiv Mapp hb r t]
  have hdiv : (Mapp + b) / b = k := by
    have hsum : Mapp + b = k * b + (b - 1) := by
      rw [mul_comm] at hk
      omega
    have h1 : k * b ≤ Mapp + b := by omega
    have h2 : Mapp + b < (k + 1) * b := by
      have : (k + 1) * b = k * b + b := by ring
      omega
    have hge : k ≤ (Mapp + b) / b := (Nat.le_div_iff_mul_le hb).mpr h1
    have hlt : (Mapp + b) / b < k + 1 := (Nat.div_lt_iff_lt_mul hb).mpr h2
    omega
  rw [hdiv, mul_comm, ← hk]

/-- Concrete TLS 1.3 full-record invariance across the paper's entire block-size sweep
`b ∈ {1, 256, 1024, 4096, 16384}` at `M_app = 16383 = 2¹⁴ - 1`, `r = 5`, `t = 16`
(`main.tex:445, 450`): every block size yields identical full-record wire length `16405` B. -/
theorem tls13_fullRecord_padding_sweep :
    paddedRecordLength 16383 1 5 16 = 16405 ∧
      paddedRecordLength 16383 256 5 16 = 16405 ∧
      paddedRecordLength 16383 1024 5 16 = 16405 ∧
      paddedRecordLength 16383 4096 5 16 = 16405 ∧
      paddedRecordLength 16383 16384 5 16 = 16405 ∧
      paddedRecordLength 100 16384 5 16 = 16405 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact paddedRecordLength_eq_unpadded_of_dvd (by norm_num) (by decide) 5 16
  · exact paddedRecordLength_eq_unpadded_of_dvd (by norm_num) (by decide) 5 16
  · exact paddedRecordLength_eq_unpadded_of_dvd (by norm_num) (by decide) 5 16
  · exact paddedRecordLength_eq_unpadded_of_dvd (by norm_num) (by decide) 5 16
  · exact paddedRecordLength_eq_unpadded_of_dvd (by norm_num) (by decide) 5 16
  · exact paddedRecordLength_small_payload (by norm_num) 5 16

/-- **Large-transfer asymptotic negligibility of record padding (`sec:mit-padding`, Fig. 5,
`main.tex:450`).** Whenever `b > 0` divides `M_app + 1`, the padded session overhead ratio
`paddedSessionStorage(H, P, M_app, b, r, t) / P` converges as `P → ∞` to the unpadded framing
asymptote `framingAsymptote (1 + r + t) M_app`, completely independent of the padding block size
`b`. -/
theorem tendsto_paddedSessionOverhead_asymptote (H Mapp b r t : ℕ)
    (hM : 0 < Mapp) (hb : 0 < b) (hdvd : b ∣ Mapp + 1) :
    Tendsto (fun P : ℕ ↦ (paddedSessionStorage H P Mapp b r t : ℝ) / (P : ℝ)) atTop
      (𝓝 (framingAsymptote ((1 + r + t : ℕ) : ℝ) (Mapp : ℝ))) := by
  have hM_real : (0 : ℝ) < (Mapp : ℝ) := Nat.cast_pos.mpr hM
  have hfull : paddedRecordLength Mapp b r t = Mapp + 1 + r + t :=
    paddedRecordLength_eq_unpadded_of_dvd hb hdvd r t
  set L := framingAsymptote ((1 + r + t : ℕ) : ℝ) (Mapp : ℝ) with hL_def
  have hL_eq : L = ((Mapp + 1 + r + t : ℕ) : ℝ) / (Mapp : ℝ) := by
    rw [hL_def, framingAsymptote_eq_one_add]
    push_cast
    field_simp [hM_real.ne']
    ring
  set C_lo : ℝ := -((Mapp + 1 + r + t : ℕ) : ℝ)
  set C_hi : ℝ := ((H + Mapp + b + r + t : ℕ) : ℝ)
  have hlow : Tendsto (fun P : ℕ ↦ L + C_lo / (P : ℝ)) atTop (𝓝 (L + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hlow
  have hhigh : Tendsto (fun P : ℕ ↦ L + C_hi / (P : ℝ)) atTop (𝓝 (L + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hhigh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with P hP
    have hP_real : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
    rw [paddedSessionStorage_eq_add, hfull]
    have hdiv_ge : (P : ℝ) / (Mapp : ℝ) - 1 ≤ ((P / Mapp : ℕ) : ℝ) := by
      have hmod := Nat.div_add_mod P Mapp
      have hrem : P % Mapp < Mapp := Nat.mod_lt P hM
      have hnat : P < (P / Mapp + 1) * Mapp := by
        rw [mul_comm] at hmod
        have : (P / Mapp + 1) * Mapp = P / Mapp * Mapp + Mapp := by ring
        omega
      have hreal : (P : ℝ) < (((P / Mapp : ℕ) : ℝ) + 1) * (Mapp : ℝ) := by exact_mod_cast hnat
      have hdiv_lt : (P : ℝ) / (Mapp : ℝ) < ((P / Mapp : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ hM_real).mpr hreal
      linarith
    have hstor_ge : ((P / Mapp : ℕ) : ℝ) * ((Mapp + 1 + r + t : ℕ) : ℝ) ≤
        ((H + (P / Mapp) * (Mapp + 1 + r + t) +
          if P % Mapp = 0 then 0 else paddedRecordLength (P % Mapp) b r t : ℕ) : ℝ) := by
      have hnat : (P / Mapp) * (Mapp + 1 + r + t) ≤
          H + (P / Mapp) * (Mapp + 1 + r + t) +
            if P % Mapp = 0 then 0 else paddedRecordLength (P % Mapp) b r t := by omega
      exact_mod_cast hnat
    have hmul : ((P : ℝ) / (Mapp : ℝ) - 1) * ((Mapp + 1 + r + t : ℕ) : ℝ) ≤
        ((P / Mapp : ℕ) : ℝ) * ((Mapp + 1 + r + t : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hdiv_ge (Nat.cast_nonneg _)
    have hcomb := div_le_div_of_nonneg_right (le_trans hmul hstor_ge) hP_real.le
    have hrewrite :
        ((P : ℝ) / (Mapp : ℝ) - 1) * ((Mapp + 1 + r + t : ℕ) : ℝ) / (P : ℝ) =
          L + C_lo / (P : ℝ) := by
      rw [hL_eq]
      dsimp only [C_lo]
      field_simp [hP_real.ne', hM_real.ne']
      ring
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with P hP
    have hP_real : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
    rw [paddedSessionStorage_eq_add, hfull]
    have hrem_bound :
        (if P % Mapp = 0 then 0 else paddedRecordLength (P % Mapp) b r t) ≤
          Mapp + b + r + t := by
      split_ifs
      · omega
      · have hle := (paddedRecordLength_bounds (P % Mapp) hb r t).2
        have hlt : P % Mapp < Mapp := Nat.mod_lt P hM
        omega
    have hdiv_le : ((P / Mapp : ℕ) : ℝ) ≤ (P : ℝ) / (Mapp : ℝ) := by
      rw [le_div_iff₀ hM_real]
      have hnat : (P / Mapp) * Mapp ≤ P := Nat.div_mul_le_self P Mapp
      exact_mod_cast hnat
    have hstor_le :
        ((H + (P / Mapp) * (Mapp + 1 + r + t) +
          if P % Mapp = 0 then 0 else paddedRecordLength (P % Mapp) b r t : ℕ) : ℝ) ≤
          ((P / Mapp : ℕ) : ℝ) * ((Mapp + 1 + r + t : ℕ) : ℝ) + C_hi := by
      dsimp only [C_hi]
      have hnat :
          H + (P / Mapp) * (Mapp + 1 + r + t) +
            (if P % Mapp = 0 then 0 else paddedRecordLength (P % Mapp) b r t) ≤
            (P / Mapp) * (Mapp + 1 + r + t) + (H + Mapp + b + r + t) := by omega
      exact_mod_cast hnat
    have hmul : ((P / Mapp : ℕ) : ℝ) * ((Mapp + 1 + r + t : ℕ) : ℝ) ≤
        ((P : ℝ) / (Mapp : ℝ)) * ((Mapp + 1 + r + t : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg _)
    have hcomb := div_le_div_of_nonneg_right (le_trans hstor_le (add_le_add hmul le_rfl))
      hP_real.le
    have hrewrite :
        (((P : ℝ) / (Mapp : ℝ)) * ((Mapp + 1 + r + t : ℕ) : ℝ) + C_hi) / (P : ℝ) =
          L + C_hi / (P : ℝ) := by
      rw [hL_eq]
      field_simp [hP_real.ne', hM_real.ne']
    linarith

/-! ## Section 6: Economic Asymmetry of Storage vs. Quantum Axes (`main.tex:362, 454, 490`) -/

/-- **Storage-axis symmetry (`sec:mitigation`, `sec:mit-padding`, `main.tex:362, 454`).**
Inflating wire volume `S > 0` by any factor `λ > 0` multiplies both the defender's bandwidth cost
`c_def · S` and the adversary's archival cost `c_adv · S` identically, keeping their cost ratio
strictly invariant at `c_def / c_adv`. -/
theorem storageInflation_costRatio_invariant {cDef cAdv S lam : ℝ}
    (hcAdv : cAdv ≠ 0) (hS : S ≠ 0) (hlam : lam ≠ 0) :
    (cDef * (lam * S)) / (cAdv * (lam * S)) = cDef / cAdv := by
  field_simp [hcAdv, hS, hlam]

/-- **Unbounded leverage of quantum-axis rekeying (`sec:mitigation`, `main.tex:362, 417, 490`).**
Unlike storage inflation, ephemeral rekeying every `R > 0` bytes with per-rekey handshake size
`H_rekey ≥ 0` drives the ratio of quantum multiplier `E(P, R)` to wire-inflation factor
`1 + rekeyOverheadRatio(P, R, H_rekey)` to `+∞` as session payload `P → +∞`. -/
theorem rekeying_quantum_to_wire_leverage_tendsto_atTop (R Hrekey : ℝ)
    (hR : 0 < R) (hH : 0 ≤ Hrekey) :
    Tendsto (fun P : ℝ ↦ (quantumMultiplier P R : ℝ) / (1 + rekeyOverheadRatio P R Hrekey))
      atTop atTop := by
  have hdenom_pos : 0 < 1 + Hrekey / R := by
    have : 0 ≤ Hrekey / R := div_nonneg hH hR.le
    linarith
  have hcoeff_pos : 0 < (R * (1 + Hrekey / R))⁻¹ := inv_pos.mpr (mul_pos hR hdenom_pos)
  have hlow : Tendsto (fun P : ℝ ↦ (R * (1 + Hrekey / R))⁻¹ * P) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hcoeff_pos tendsto_id
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
  have hnum : P / R ≤ (quantumMultiplier P R : ℝ) := (quantumMultiplier_bounds hP hR).1
  have hden_pos : 0 < 1 + rekeyOverheadRatio P R Hrekey := by
    have hnn := rekeyOverheadRatio_nonneg (R := R) hP hH
    linarith
  have hden_le : 1 + rekeyOverheadRatio P R Hrekey ≤ 1 + Hrekey / R := by
    rcases hH.eq_or_lt with rfl | hHpos
    · simp only [rekeyOverheadRatio_eq_div, mul_zero, zero_div, le_refl]
    · linarith [rekeyOverheadRatio_lt_div hP hR hHpos]
  have hstep1 : (P / R) / (1 + Hrekey / R) ≤ (P / R) / (1 + rekeyOverheadRatio P R Hrekey) :=
    div_le_div_of_nonneg_left (div_nonneg hP.le hR.le) hden_pos hden_le
  have hstep2 : (P / R) / (1 + rekeyOverheadRatio P R Hrekey) ≤
      (quantumMultiplier P R : ℝ) / (1 + rekeyOverheadRatio P R Hrekey) :=
    div_le_div_of_nonneg_right hnum hden_pos.le
  have hrewrite : (R * (1 + Hrekey / R))⁻¹ * P = (P / R) / (1 + Hrekey / R) := by
    field_simp [hR.ne', hdenom_pos.ne']
  linarith

end Papers.arxiv_2603_01091

end
