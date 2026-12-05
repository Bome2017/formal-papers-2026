module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Tan, Zhen Zhang, Qing-Long Zhou, "Metric
   Poissonian Pair Correlation Property Part 1: The Case \(n+\log n\)", arXiv:2610.22836 (v2),
   https://arxiv.org/abs/2610.22836. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.Basic
public import Mathlib.Analysis.Fourier.FourierTransform

/-!
# Sequence, Gap, Energy, and Dyadic Sum Definitions for $n + \log n$

Foundational definitions and structural identities (`arXiv:2610.22836v2`, `MPPC_n+_logn_.tex`) for
the metric Poissonian pair correlation analysis of the sequence $a_n = n + \log n$:

- The sequence `Papers.arxiv_2610_22836.seqNAddLog` ($a_n = n + \log n$) and continuous-variable
  gap function `Papers.arxiv_2610_22836.gapNAddLog` ($\Delta_h(x) = h + \log(1 + h/x)$), together
  with strict monotonicity, unit-gap separation, and linear enclosure bounds
  ($h < \Delta_h(x) \le 2h$).
- The dyadic box approximate additive energy set `Papers.arxiv_2610_22836.localEnergySet`
  ($\mathcal{E}_{J,H}(\gamma)$, written with parameter $P$ for $J$) and global approximate additive
  energy set `Papers.arxiv_2610_22836.approxEnergySet` ($\mathcal{E}_N(\gamma)$).
- The finite set of dyadic powers `Papers.arxiv_2610_22836.dyadicPowers` ($\{2^k \le M\}$), its
  logarithmic cardinality bounds, pairwise disjointness of dyadic intervals $[H, 2H)$, and exact
  partition of $\{1, \dots, M\}$.
- Dyadic gap blocks `Papers.arxiv_2610_22836.gapBlock` ($\mathcal{B}_H$), the real-input Fourier
  integral `Papers.arxiv_2610_22836.fourierReal` ($\widehat{g}(\xi)$), dyadic block exponential
  sums `Papers.arxiv_2610_22836.dyadicBlockSum` ($R_{H,J}^{\ast\ast}(g;\alpha)$), the truncated
  nonzero-frequency sum `Papers.arxiv_2610_22836.truncFreqErrorSum` ($R_N^{\ast}(g,\alpha)$) and
  its dyadic decomposition, and the Mellin Dirichlet sums
  `Papers.arxiv_2610_22836.freqDirichletSum` ($D_J(t)$) and
  `Papers.arxiv_2610_22836.gapDirichletSum` ($Z_H(t)$).

## Main declarations

- `Papers.arxiv_2610_22836.seqNAddLog`, `Papers.arxiv_2610_22836.strictMonoOn_seqNAddLog`,
  `Papers.arxiv_2610_22836.one_lt_seqNAddLog_sub`: the sequence $n + \log n$, strict monotonicity
  on $[1, \infty)$, and strict lower bound $> 1$ for positive index differences.
- `Papers.arxiv_2610_22836.gapNAddLog`, `Papers.arxiv_2610_22836.gapNAddLog_natCast_eq_sub`,
  `Papers.arxiv_2610_22836.lt_gapNAddLog`, `Papers.arxiv_2610_22836.gapNAddLog_le_two_mul`: gap
  function $\Delta_h(x) = h + \log(1 + h/x)$, exact difference identity
  $a_{n+h} - a_n = \Delta_h(n)$, and $h < \Delta_h(x) \le 2h$.
- `Papers.arxiv_2610_22836.localEnergySet`, `Papers.arxiv_2610_22836.approxEnergySet`: dyadic
  local four-point energy set $\mathcal{E}_{J,H}(\gamma)$ and global four-point energy set
  $\mathcal{E}_N(\gamma)$.
- `Papers.arxiv_2610_22836.dyadicPowers`, `Papers.arxiv_2610_22836.mem_dyadicPowers_iff`,
  `Papers.arxiv_2610_22836.one_le_of_mem_dyadicPowers`,
  `Papers.arxiv_2610_22836.card_dyadicPowers_le`,
  `Papers.arxiv_2610_22836.card_dyadicPowers_le_three_mul_log`,
  `Papers.arxiv_2610_22836.pairwiseDisjoint_Ico_dyadicPowers`,
  `Papers.arxiv_2610_22836.biUnion_dyadicPowers_Ico_filter`: dyadic powers
  $\{1, 2, 4, \dots\} \cap [1, M]$ and exact dyadic interval decomposition of $\{1, \dots, M\}$.
- `Papers.arxiv_2610_22836.gapBlock`, `Papers.arxiv_2610_22836.card_gapBlock_le`,
  `Papers.arxiv_2610_22836.gapNAddLog_mem_Icc_of_mem_gapBlock`: dyadic gap block $\mathcal{B}_H$,
  its $NH$ cardinality bound, and the range enclosure $[H, 4H]$.
- `Papers.arxiv_2610_22836.fourierReal`, `Papers.arxiv_2610_22836.fourierReal_zero`,
  `Papers.arxiv_2610_22836.fourierReal_eq_fourierIntegral`,
  `Papers.arxiv_2610_22836.fourierReal_im_of_even`,
  `Papers.arxiv_2610_22836.fourierReal_neg_of_even`: Fourier transform $\widehat{g}(\xi)$ of a
  real-valued function and symmetry/reality properties when $g$ is even.
- `Papers.arxiv_2610_22836.dyadicBlockSum`, `Papers.arxiv_2610_22836.truncFreqErrorSum`,
  `Papers.arxiv_2610_22836.truncFreqErrorSum_eq_sum_dyadicBlockSum`,
  `Papers.arxiv_2610_22836.freqDirichletSum`, `Papers.arxiv_2610_22836.gapDirichletSum`,
  `Papers.arxiv_2610_22836.norm_gapDirichletSum_le`: localized exponential and Dirichlet sums
  $R_{H,J}^{\ast\ast}$, $R_N^{\ast}$, $D_J$, and $Z_H$.

## Source correspondence

- Section 2 (`sec:energy`, equation (2.1)): `Papers.arxiv_2610_22836.seqNAddLog`,
  `Papers.arxiv_2610_22836.gapNAddLog`, `Papers.arxiv_2610_22836.localEnergySet`, and
  `Papers.arxiv_2610_22836.dyadicPowers`.
- Section 2 (equation (2.2)): `Papers.arxiv_2610_22836.approxEnergySet` and
  `Papers.arxiv_2610_22836.mem_approxEnergySet`.
- Section 3 (`sec:reduction`, equations (3.1)–(3.2)): `Papers.arxiv_2610_22836.fourierReal`,
  `Papers.arxiv_2610_22836.gapBlock`, `Papers.arxiv_2610_22836.dyadicBlockSum`,
  `Papers.arxiv_2610_22836.truncFreqErrorSum`,
  `Papers.arxiv_2610_22836.truncFreqErrorSum_eq_sum_dyadicBlockSum`,
  `Papers.arxiv_2610_22836.freqDirichletSum`, and `Papers.arxiv_2610_22836.gapDirichletSum`.
-/

@[expose] public section

open scoped FourierTransform

namespace Papers.arxiv_2610_22836

/-! ### The sequence $a_n = n + \log n$ and gap function $\Delta_h(x)$ -/

/-- The sequence $a_n = n + \log n$ for $n \in \mathbb{N}$. -/
noncomputable def seqNAddLog (n : ℕ) : ℝ :=
  (n : ℝ) + Real.log (n : ℝ)

/-- Definitional formula for `Papers.arxiv_2610_22836.seqNAddLog`. -/
theorem seqNAddLog_def (n : ℕ) : seqNAddLog n = (n : ℝ) + Real.log (n : ℝ) :=
  rfl

@[simp, grind =]
theorem seqNAddLog_apply (n : ℕ) : seqNAddLog n = (n : ℝ) + Real.log (n : ℝ) :=
  rfl

/-- Strict monotonicity of $n \mapsto n + \log n$ on $\{n \in \mathbb{N} : 1 \le n\}$. -/
theorem strictMonoOn_seqNAddLog : StrictMonoOn seqNAddLog (Set.Ici 1) := by
  intro n hn m _ hnm
  have hn1 : 1 ≤ n := hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hnm_cast : (n : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hnm
  rw [seqNAddLog_def, seqNAddLog_def]
  exact add_lt_add hnm_cast (Real.log_lt_log hn_pos hnm_cast)

/-- Every positive difference $a_m - a_n$ with $1 \le n < m$ strictly exceeds $1$. -/
theorem one_lt_seqNAddLog_sub {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    1 < seqNAddLog m - seqNAddLog n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnm_cast : (n : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hnm
  have hnm1 : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hnm
  have hlog : Real.log (n : ℝ) < Real.log (m : ℝ) := Real.log_lt_log hn_pos hnm_cast
  rw [seqNAddLog_def, seqNAddLog_def]
  linarith

/-- The continuous-argument gap function $\Delta_h(x) = h + \log(1 + h / x)$. -/
noncomputable def gapNAddLog (h : ℕ) (x : ℝ) : ℝ :=
  (h : ℝ) + Real.log (1 + (h : ℝ) / x)

/-- Definitional formula for `Papers.arxiv_2610_22836.gapNAddLog`. -/
theorem gapNAddLog_def (h : ℕ) (x : ℝ) :
    gapNAddLog h x = (h : ℝ) + Real.log (1 + (h : ℝ) / x) :=
  rfl

@[simp, grind =]
theorem gapNAddLog_apply (h : ℕ) (x : ℝ) :
    gapNAddLog h x = (h : ℝ) + Real.log (1 + (h : ℝ) / x) :=
  rfl

/-- At positive integer arguments $n \ge 1$, $\Delta_h(n) = a_{n+h} - a_n$. -/
theorem gapNAddLog_natCast_eq_sub {n : ℕ} (hn : 1 ≤ n) (h : ℕ) :
    gapNAddLog h (n : ℝ) = seqNAddLog (n + h) - seqNAddLog n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnh_pos : (0 : ℝ) < ((n + h : ℕ) : ℝ) := by positivity
  have hdiv : 1 + (h : ℝ) / (n : ℝ) = ((n + h : ℕ) : ℝ) / (n : ℝ) := by
    push_cast
    field_simp [hn_pos.ne']
  rw [gapNAddLog_def, seqNAddLog_def, seqNAddLog_def, hdiv,
    Real.log_div hnh_pos.ne' hn_pos.ne']
  push_cast
  ring

/-- For $h \ge 1$ and $x > 0$, the gap $\Delta_h(x)$ strictly exceeds $h$. -/
theorem lt_gapNAddLog {h : ℕ} {x : ℝ} (hh : 1 ≤ h) (hx : 0 < x) :
    (h : ℝ) < gapNAddLog h x := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hquot : 0 < (h : ℝ) / x := div_pos hh_pos hx
  have hlog : 0 < Real.log (1 + (h : ℝ) / x) := Real.log_pos (by linarith)
  rw [gapNAddLog_def]
  linarith

/-- For $x \ge 1$, the gap $\Delta_h(x)$ is at most $2h$. -/
theorem gapNAddLog_le_two_mul {h : ℕ} {x : ℝ} (hx : 1 ≤ x) :
    gapNAddLog h x ≤ 2 * (h : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hh_nonneg : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have hdiv_nonneg : 0 ≤ (h : ℝ) / x := div_nonneg hh_nonneg hx_pos.le
  have hlog : Real.log (1 + (h : ℝ) / x) ≤ (h : ℝ) / x := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + (h : ℝ) / x)
    linarith
  have hdiv_le : (h : ℝ) / x ≤ (h : ℝ) := div_le_self hh_nonneg hx
  rw [gapNAddLog_def]
  linarith

/-! ### Local and global approximate additive energy sets -/

/-- Dyadic local four-point energy set $\mathcal{E}_{J,H}(\gamma)$ (written with parameter $P$ for
$J$) consisting of quadruples $(n, h_1, m, h_2)$ with $n, m \in [P, 2P)$, $h_1, h_2 \in [H, 2H)$,
and $|\Delta_{h_1}(n) - \Delta_{h_2}(m)| \le \gamma$. -/
noncomputable def localEnergySet (P H : ℕ) (γ : ℝ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.Ico P (2 * P) ×ˢ
    (Finset.Ico H (2 * H) ×ˢ (Finset.Ico P (2 * P) ×ˢ Finset.Ico H (2 * H)))).filter
    fun q ↦ |gapNAddLog q.2.1 (q.1 : ℝ) - gapNAddLog q.2.2.2 (q.2.2.1 : ℝ)| ≤ γ

/-- Definitional formula for `Papers.arxiv_2610_22836.localEnergySet`. -/
theorem localEnergySet_def (P H : ℕ) (γ : ℝ) :
    localEnergySet P H γ =
      (Finset.Ico P (2 * P) ×ˢ
        (Finset.Ico H (2 * H) ×ˢ (Finset.Ico P (2 * P) ×ˢ Finset.Ico H (2 * H)))).filter
        fun q ↦ |gapNAddLog q.2.1 (q.1 : ℝ) - gapNAddLog q.2.2.2 (q.2.2.1 : ℝ)| ≤ γ :=
  rfl

@[simp, grind =]
theorem mem_localEnergySet {P H : ℕ} {γ : ℝ} {q : ℕ × ℕ × ℕ × ℕ} :
    q ∈ localEnergySet P H γ ↔
      P ≤ q.1 ∧ q.1 < 2 * P ∧ H ≤ q.2.1 ∧ q.2.1 < 2 * H ∧
        P ≤ q.2.2.1 ∧ q.2.2.1 < 2 * P ∧ H ≤ q.2.2.2 ∧ q.2.2.2 < 2 * H ∧
        |gapNAddLog q.2.1 (q.1 : ℝ) - gapNAddLog q.2.2.2 (q.2.2.1 : ℝ)| ≤ γ := by
  simp only [localEnergySet_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
  tauto

/-- Global approximate additive energy set $\mathcal{E}_N(\gamma)$ consisting of quadruples
$(n_1, n_2, n_3, n_4) \in \{1, \dots, N\}^4$ with
$|a_{n_1} - a_{n_2} + a_{n_3} - a_{n_4}| < \gamma$. -/
noncomputable def approxEnergySet (N : ℕ) (γ : ℝ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 N ×ˢ
    (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N))).filter
    fun q ↦ |seqNAddLog q.1 - seqNAddLog q.2.1 + seqNAddLog q.2.2.1 - seqNAddLog q.2.2.2| < γ

/-- Definitional formula for `Papers.arxiv_2610_22836.approxEnergySet`. -/
theorem approxEnergySet_def (N : ℕ) (γ : ℝ) :
    approxEnergySet N γ =
      (Finset.Icc 1 N ×ˢ
        (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N))).filter
        fun q ↦
          |seqNAddLog q.1 - seqNAddLog q.2.1 + seqNAddLog q.2.2.1 - seqNAddLog q.2.2.2| < γ :=
  rfl

@[simp, grind =]
theorem mem_approxEnergySet {N : ℕ} {γ : ℝ} {q : ℕ × ℕ × ℕ × ℕ} :
    q ∈ approxEnergySet N γ ↔
      1 ≤ q.1 ∧ q.1 ≤ N ∧ 1 ≤ q.2.1 ∧ q.2.1 ≤ N ∧
        1 ≤ q.2.2.1 ∧ q.2.2.1 ≤ N ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ N ∧
        |seqNAddLog q.1 - seqNAddLog q.2.1 + seqNAddLog q.2.2.1 - seqNAddLog q.2.2.2| < γ := by
  simp only [approxEnergySet_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  tauto

/-! ### Dyadic powers and exact dyadic partitions -/

/-- The finite set of dyadic powers $\{2^k : k \in \mathbb{N},\; 2^k \le M\}$ up to $M$. -/
def dyadicPowers (M : ℕ) : Finset ℕ :=
  if M = 0 then ∅ else (Finset.range (Nat.log 2 M + 1)).image (2 ^ ·)

/-- Definitional formula for `Papers.arxiv_2610_22836.dyadicPowers`. -/
theorem dyadicPowers_def (M : ℕ) :
    dyadicPowers M = if M = 0 then ∅ else (Finset.range (Nat.log 2 M + 1)).image (2 ^ ·) :=
  rfl

@[simp, grind =]
theorem dyadicPowers_zero : dyadicPowers 0 = ∅ :=
  rfl

/-- Explicit `Finset.image` representation of `Papers.arxiv_2610_22836.dyadicPowers` when $M \ge
1$. -/
theorem dyadicPowers_eq_image {M : ℕ} (hM : 1 ≤ M) :
    dyadicPowers M = (Finset.range (Nat.log 2 M + 1)).image (2 ^ ·) := by
  simp [dyadicPowers_def, Nat.ne_of_gt hM]

/-- Membership characterization for `Papers.arxiv_2610_22836.dyadicPowers` when $M \ge 1$: $H$
belongs to `dyadicPowers M` if and only if $H$ is a power of $2$ satisfying $H \le M$. -/
theorem mem_dyadicPowers_iff {M H : ℕ} (hM : 1 ≤ M) :
    H ∈ dyadicPowers M ↔ (∃ k : ℕ, H = 2 ^ k) ∧ H ≤ M := by
  rw [dyadicPowers_eq_image hM, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    refine ⟨⟨k, rfl⟩, ?_⟩
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr hk |>.trans
      (Nat.pow_log_le_self 2 (Nat.ne_of_gt hM))
  · rintro ⟨⟨k, rfl⟩, hle⟩
    refine ⟨k, ?_, rfl⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (Nat.ne_of_gt hM)).mpr hle

@[simp, grind =]
theorem mem_dyadicPowers {M H : ℕ} :
    H ∈ dyadicPowers M ↔ (∃ k : ℕ, H = 2 ^ k) ∧ H ≤ M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [dyadicPowers_zero, Finset.notMem_empty, Nat.le_zero, false_iff, not_and]
    rintro ⟨k, rfl⟩
    exact pow_ne_zero k (by decide)
  · exact mem_dyadicPowers_iff hM

/-- Every dyadic power $H \in \mathrm{dyadicPowers}(M)$ satisfies $1 \le H$. -/
theorem one_le_of_mem_dyadicPowers {M H : ℕ} (hH : H ∈ dyadicPowers M) : 1 ≤ H := by
  obtain ⟨⟨k, rfl⟩, -⟩ := mem_dyadicPowers.mp hH
  exact Nat.one_le_pow k 2 (by decide)

/-- Every dyadic power $H \in \mathrm{dyadicPowers}(M)$ satisfies $H \le M$. -/
theorem le_of_mem_dyadicPowers {M H : ℕ} (hH : H ∈ dyadicPowers M) : H ≤ M :=
  (mem_dyadicPowers.mp hH).2

/-- Exact cardinality of `Papers.arxiv_2610_22836.dyadicPowers` for $M \ge 1$. -/
theorem card_dyadicPowers {M : ℕ} (hM : 1 ≤ M) :
    (dyadicPowers M).card = Nat.log 2 M + 1 := by
  rw [dyadicPowers_eq_image hM, Finset.card_image_of_injective _
    (Nat.pow_right_injective (by decide : 2 ≤ 2)), Finset.card_range]

/-- Summing a function over `dyadicPowers M` for $M \ge 1$ rewrites to summing over exponents
$0 \le k \le \lfloor \log_2 M \rfloor$. -/
theorem sum_dyadicPowers {β : Type*} [AddCommMonoid β] {M : ℕ} (hM : 1 ≤ M) (f : ℕ → β) :
    ∑ H ∈ dyadicPowers M, f H = ∑ k ∈ Finset.range (Nat.log 2 M + 1), f (2 ^ k) := by
  rw [dyadicPowers_eq_image hM, Finset.sum_image]
  intro a _ b _ hab
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hab

/-- Logarithmic upper bound $\#\mathrm{dyadicPowers}(M) \le 1 + \frac{\log M}{\log 2}$ for
$M \ge 1$. -/
theorem card_dyadicPowers_le {M : ℕ} (hM : 1 ≤ M) :
    ((dyadicPowers M).card : ℝ) ≤ 1 + Real.log (M : ℝ) / Real.log 2 := by
  rw [card_dyadicPowers hM, Nat.cast_add, Nat.cast_one, add_comm]
  gcongr
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [le_div_iff₀ hlog2_pos]
  have hpow : (2 : ℝ) ^ Nat.log 2 M ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hM)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 M := by positivity
  have hlog := Real.log_le_log hpow_pos hpow
  rwa [Real.log_pow] at hlog

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  linarith

/-- Convenient logarithmic cardinality bound $\#\mathrm{dyadicPowers}(M) \le 3 \log(2M)$ for
$M \ge 1$. -/
theorem card_dyadicPowers_le_three_mul_log {M : ℕ} (hM : 1 ≤ M) :
    ((dyadicPowers M).card : ℝ) ≤ 3 * Real.log (2 * (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have h2M_gt : 1 < 2 * (M : ℝ) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
    linarith
  have hlog2M_pos : 0 < Real.log (2 * (M : ℝ)) := Real.log_pos h2M_gt
  calc ((dyadicPowers M).card : ℝ)
      ≤ 1 + Real.log (M : ℝ) / Real.log 2 := card_dyadicPowers_le hM
    _ = Real.log (2 * (M : ℝ)) / Real.log 2 := by
        rw [Real.log_mul two_ne_zero hM_pos.ne', add_div, div_self hlog2_pos.ne']
    _ ≤ 3 * Real.log (2 * (M : ℝ)) := by
        rw [div_le_iff₀ hlog2_pos]
        nlinarith

/-- The dyadic intervals $[H, 2H)$ are pairwise disjoint as $H$ ranges over
`dyadicPowers M`. -/
theorem pairwiseDisjoint_Ico_dyadicPowers (M : ℕ) :
    (dyadicPowers M : Set ℕ).PairwiseDisjoint (fun H ↦ Finset.Ico H (2 * H)) := by
  intro H₁ hH₁ H₂ hH₂ hne
  rw [Finset.mem_coe, mem_dyadicPowers] at hH₁ hH₂
  obtain ⟨⟨k₁, rfl⟩, -⟩ := hH₁
  obtain ⟨⟨k₂, rfl⟩, -⟩ := hH₂
  have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (h ▸ rfl)
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [Finset.mem_Ico] at hx₁ hx₂
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · have hle : 2 * 2 ^ k₁ ≤ 2 ^ k₂ := by
      rw [mul_comm, ← Nat.pow_succ]
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr hlt
    omega
  · have hle : 2 * 2 ^ k₂ ≤ 2 ^ k₁ := by
      rw [mul_comm, ← Nat.pow_succ]
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr hgt
    omega

/-- The truncated dyadic intervals $[H, 2H) \cap [0, M]$ over $H \in \mathrm{dyadicPowers}(M)$ are
pairwise disjoint. -/
theorem pairwiseDisjoint_Ico_filter_dyadicPowers (M : ℕ) :
    (dyadicPowers M : Set ℕ).PairwiseDisjoint
      (fun H ↦ (Finset.Ico H (2 * H)).filter (· ≤ M)) := by
  intro H₁ hH₁ H₂ hH₂ hne
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (pairwiseDisjoint_Ico_dyadicPowers M hH₁ hH₂ hne)

/-- The truncated dyadic intervals $[H, 2H) \cap \{0, \dots, M\}$ for
$H \in \mathrm{dyadicPowers}(M)$ partition $\{1, \dots, M\}$. -/
theorem biUnion_dyadicPowers_Ico_filter (M : ℕ) :
    (dyadicPowers M).biUnion (fun H ↦ (Finset.Ico H (2 * H)).filter (· ≤ M)) =
      Finset.Icc 1 M := by
  ext x
  rw [Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨H, hH, hx⟩
    rw [Finset.mem_filter, Finset.mem_Ico] at hx
    have hH1 : 1 ≤ H := one_le_of_mem_dyadicPowers hH
    omega
  · rintro ⟨hx1, hxM⟩
    refine ⟨2 ^ Nat.log 2 x, ?_, ?_⟩
    · rw [mem_dyadicPowers]
      exact ⟨⟨Nat.log 2 x, rfl⟩,
        (Nat.pow_log_le_self 2 (Nat.ne_of_gt hx1)).trans hxM⟩
    · rw [Finset.mem_filter, Finset.mem_Ico]
      have hlo : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (Nat.ne_of_gt hx1)
      have hhi : x < 2 * 2 ^ Nat.log 2 x := by
        rw [mul_comm, ← Nat.pow_succ]
        exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
      exact ⟨⟨hlo, hhi⟩, hxM⟩

/-- Summing over $\{1, \dots, M\}$ decomposes into a double sum over dyadic scales
$H \in \mathrm{dyadicPowers}(M)$ and truncated blocks $[H, 2H) \cap \{0, \dots, M\}$. -/
theorem sum_Icc_eq_sum_dyadicPowers {β : Type*} [AddCommMonoid β] (M : ℕ) (f : ℕ → β) :
    ∑ x ∈ Finset.Icc 1 M, f x =
      ∑ H ∈ dyadicPowers M, ∑ x ∈ (Finset.Ico H (2 * H)).filter (· ≤ M), f x := by
  rw [← biUnion_dyadicPowers_Ico_filter M,
    Finset.sum_biUnion (pairwiseDisjoint_Ico_filter_dyadicPowers M)]

/-! ### Dyadic gap blocks $\mathcal{B}_H$ -/

/-- Dyadic gap block $\mathcal{B}_H = \{(n, h) \in \{1, \dots, N\} \times [H, 2H) : n + h \le N\}$.
-/
def gapBlock (N H : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 N ×ˢ Finset.Ico H (2 * H)).filter fun p ↦ p.1 + p.2 ≤ N)

/-- Definitional formula for `Papers.arxiv_2610_22836.gapBlock`. -/
theorem gapBlock_def (N H : ℕ) :
    gapBlock N H = ((Finset.Icc 1 N ×ˢ Finset.Ico H (2 * H)).filter fun p ↦ p.1 + p.2 ≤ N) :=
  rfl

@[simp, grind =]
theorem mem_gapBlock {N H : ℕ} {p : ℕ × ℕ} :
    p ∈ gapBlock N H ↔ 1 ≤ p.1 ∧ p.1 ≤ N ∧ H ≤ p.2 ∧ p.2 < 2 * H ∧ p.1 + p.2 ≤ N := by
  simp only [gapBlock_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico]
  tauto

/-- The cardinality of $\mathcal{B}_H$ is at most $NH$. -/
theorem card_gapBlock_le (N H : ℕ) : (gapBlock N H).card ≤ N * H := by
  calc (gapBlock N H).card
      ≤ (Finset.Icc 1 N ×ˢ Finset.Ico H (2 * H)).card := Finset.card_filter_le _ _
    _ = (Finset.Icc 1 N).card * (Finset.Ico H (2 * H)).card := Finset.card_product _ _
    _ = N * H := by
        rw [Nat.card_Icc, Nat.card_Ico]
        have h1 : N + 1 - 1 = N := by omega
        have h2 : 2 * H - H = H := by omega
        rw [h1, h2]

/-- On $\mathcal{B}_H$ with $H \ge 1$, every gap $\Delta_h(n)$ lies in $[H, 4H]$. -/
theorem gapNAddLog_mem_Icc_of_mem_gapBlock {N H n h : ℕ} (hp : (n, h) ∈ gapBlock N H)
    (hH : 1 ≤ H) :
    (H : ℝ) ≤ gapNAddLog h (n : ℝ) ∧ gapNAddLog h (n : ℝ) ≤ 4 * (H : ℝ) := by
  rw [mem_gapBlock] at hp
  obtain ⟨hn1, -, hhH, hh2H, -⟩ := hp
  have hh1 : 1 ≤ h := hH.trans hhH
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hH_le_h : (H : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hhH
  have hh_lt_2H : (h : ℝ) < 2 * (H : ℝ) := by exact_mod_cast hh2H
  have hlo : (h : ℝ) < gapNAddLog h (n : ℝ) := lt_gapNAddLog hh1 hn_pos
  have hhi : gapNAddLog h (n : ℝ) ≤ 2 * (h : ℝ) := gapNAddLog_le_two_mul hn_ge_one
  exact ⟨by linarith, by linarith⟩

/-- The dyadic gap blocks $\mathcal{B}_H$ for $H \in \mathrm{dyadicPowers}(N)$ are pairwise
disjoint. -/
theorem pairwiseDisjoint_gapBlock_dyadicPowers (N : ℕ) :
    (dyadicPowers N : Set ℕ).PairwiseDisjoint (gapBlock N) := by
  intro H₁ hH₁ H₂ hH₂ hne
  have hdisj := pairwiseDisjoint_Ico_dyadicPowers N hH₁ hH₂ hne
  rw [Function.onFun, Finset.disjoint_left] at hdisj ⊢
  intro p hp₁ hp₂
  rw [mem_gapBlock] at hp₁ hp₂
  exact hdisj (Finset.mem_Ico.mpr ⟨hp₁.2.2.1, hp₁.2.2.2.1⟩)
    (Finset.mem_Ico.mpr ⟨hp₂.2.2.1, hp₂.2.2.2.1⟩)

/-- The dyadic gap blocks $\mathcal{B}_H$ for $H \in \mathrm{dyadicPowers}(N)$ with $N \ge 1$
partition $\{(n, h) \in \{1, \dots, N\}^2 : n + h \le N\}$. -/
theorem biUnion_dyadicPowers_gapBlock {N : ℕ} (hN : 1 ≤ N) :
    (dyadicPowers N).biUnion (gapBlock N) =
      (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 + p.2 ≤ N) := by
  ext p
  rw [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨H, hH, hp⟩
    rw [mem_dyadicPowers_iff hN] at hH
    rw [mem_gapBlock] at hp
    obtain ⟨⟨k, rfl⟩, -⟩ := hH
    have hH1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    exact ⟨⟨⟨hp.1, hp.2.1⟩, ⟨hH1.trans hp.2.2.1, by omega⟩⟩, hp.2.2.2.2⟩
  · rintro ⟨⟨⟨hn1, hnN⟩, ⟨hh1, hhN⟩⟩, hsum⟩
    refine ⟨2 ^ Nat.log 2 p.2,
      (mem_dyadicPowers_iff hN).mpr ⟨⟨Nat.log 2 p.2, rfl⟩,
        (Nat.pow_log_le_self 2 (Nat.ne_of_gt hh1)).trans hhN⟩, ?_⟩
    rw [mem_gapBlock]
    refine ⟨hn1, hnN, Nat.pow_log_le_self 2 (Nat.ne_of_gt hh1), ?_, hsum⟩
    rw [mul_comm, ← Nat.pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) p.2

/-! ### Real-input Fourier transform $\widehat{g}(\xi)$ -/

/-- Fourier transform $\widehat{g}(\xi) = \int_{\mathbb{R}} g(u)\,e(-\xi u)\,du$ of a real-valued
function $g : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def fourierReal (g : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ u : ℝ, (g u : ℂ) * CircleMethod.stdExp (-ξ * u)

/-- Definitional formula for `Papers.arxiv_2610_22836.fourierReal`. -/
theorem fourierReal_def (g : ℝ → ℝ) (ξ : ℝ) :
    fourierReal g ξ = ∫ u : ℝ, (g u : ℂ) * CircleMethod.stdExp (-ξ * u) :=
  rfl

/-- At zero frequency, $\widehat{g}(0) = \int_{\mathbb{R}} g(u)\,du$. -/
@[simp, grind =]
theorem fourierReal_zero (g : ℝ → ℝ) :
    fourierReal g 0 = ((∫ u : ℝ, g u : ℝ) : ℂ) := by
  simp only [fourierReal_def, neg_zero, zero_mul, CircleMethod.stdExp_zero, mul_one]
  exact integral_ofReal

/-- Identification of `Papers.arxiv_2610_22836.fourierReal` with Mathlib's Fourier integral `𝓕`.
-/
theorem fourierReal_eq_fourierIntegral (g : ℝ → ℝ) (ξ : ℝ) :
    fourierReal g ξ = 𝓕 (fun u : ℝ ↦ (g u : ℂ)) ξ := by
  rw [fourierReal_def, Real.fourier_real_eq_integral_exp_smul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, CircleMethod.stdExp_def]
  congr 2
  push_cast
  ring

/-- Complex conjugation flips the frequency sign: $\overline{\widehat{g}(\xi)} = \widehat{g}(-\xi)$.
-/
theorem conj_fourierReal (g : ℝ → ℝ) (ξ : ℝ) :
    starRingEnd ℂ (fourierReal g ξ) = fourierReal g (-ξ) := by
  rw [fourierReal_def, fourierReal_def, ← integral_conj]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only [map_mul, Complex.conj_ofReal, ← Complex.star_def, CircleMethod.star_stdExp,
    neg_mul, neg_neg]

/-- For an even real-valued function $g$, the Fourier transform $\widehat{g}$ is even. -/
theorem fourierReal_neg_of_even {g : ℝ → ℝ} (hg : Function.Even g) (ξ : ℝ) :
    fourierReal g (-ξ) = fourierReal g ξ := by
  rw [fourierReal_def, fourierReal_def, ← MeasureTheory.integral_neg_eq_self]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [hg u]
  congr 2
  ring

/-- For an even real-valued function $g$, $\widehat{g}(\xi)$ has zero imaginary part for every
$\xi \in \mathbb{R}$. -/
theorem fourierReal_im_of_even {g : ℝ → ℝ} (hg : Function.Even g) (ξ : ℝ) :
    (fourierReal g ξ).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [conj_fourierReal, fourierReal_neg_of_even hg]

/-! ### Dyadic block exponential sums and Mellin Dirichlet sums -/

/-- Dyadic block exponential sum $R_{H,J}^{\ast\ast}(g;\alpha)$ over frequencies
$j \in [J, 2J) \cap \{1, \dots, N^2\}$ and gap pairs $(n, h) \in \mathcal{B}_H$. -/
noncomputable def dyadicBlockSum (g : ℝ → ℝ) (N H J : ℕ) (α : ℝ) : ℂ :=
  ∑ j ∈ (Finset.Ico J (2 * J)).filter (· ≤ N ^ 2),
    fourierReal g ((j : ℝ) / (N : ℝ)) *
      ∑ p ∈ gapBlock N H, CircleMethod.stdExp (α * (j : ℝ) * gapNAddLog p.2 (p.1 : ℝ))

/-- Definitional formula for `Papers.arxiv_2610_22836.dyadicBlockSum`. -/
theorem dyadicBlockSum_def (g : ℝ → ℝ) (N H J : ℕ) (α : ℝ) :
    dyadicBlockSum g N H J α =
      ∑ j ∈ (Finset.Ico J (2 * J)).filter (· ≤ N ^ 2),
        fourierReal g ((j : ℝ) / (N : ℝ)) *
          ∑ p ∈ gapBlock N H, CircleMethod.stdExp (α * (j : ℝ) * gapNAddLog p.2 (p.1 : ℝ)) :=
  rfl

/-- Continuity of the dyadic block exponential sum $\alpha \mapsto R_{H,J}^{\ast\ast}(g;\alpha)$.
-/
@[fun_prop]
theorem continuous_dyadicBlockSum (g : ℝ → ℝ) (N H J : ℕ) :
    Continuous (dyadicBlockSum g N H J) := by
  rw [show dyadicBlockSum g N H J = fun α ↦
      ∑ j ∈ (Finset.Ico J (2 * J)).filter (· ≤ N ^ 2),
        fourierReal g ((j : ℝ) / (N : ℝ)) *
          ∑ p ∈ gapBlock N H, CircleMethod.stdExp (α * (j : ℝ) * gapNAddLog p.2 (p.1 : ℝ)) from
    funext (dyadicBlockSum_def g N H J)]
  fun_prop

/-- Truncated nonzero-frequency exponential sum $R_N^{\ast}(g,\alpha)$ in the smoothed pair
correlation centering formula. -/
noncomputable def truncFreqErrorSum (g : ℝ → ℝ) (N : ℕ) (α : ℝ) : ℂ :=
  (4 / ((N : ℝ) ^ 2) : ℂ) *
    ∑ j ∈ Finset.Icc 1 (N ^ 2),
      fourierReal g ((j : ℝ) / (N : ℝ)) *
        ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 ≤ N),
          CircleMethod.stdExp (α * (j : ℝ) * gapNAddLog p.2 (p.1 : ℝ))

/-- Definitional formula for `Papers.arxiv_2610_22836.truncFreqErrorSum`. -/
theorem truncFreqErrorSum_def (g : ℝ → ℝ) (N : ℕ) (α : ℝ) :
    truncFreqErrorSum g N α =
      (4 / ((N : ℝ) ^ 2) : ℂ) *
        ∑ j ∈ Finset.Icc 1 (N ^ 2),
          fourierReal g ((j : ℝ) / (N : ℝ)) *
            ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 ≤ N),
              CircleMethod.stdExp (α * (j : ℝ) * gapNAddLog p.2 (p.1 : ℝ)) :=
  rfl

/-- Continuity of the truncated nonzero-frequency exponential sum
$\alpha \mapsto R_N^{\ast}(g,\alpha)$. -/
@[fun_prop]
theorem continuous_truncFreqErrorSum (g : ℝ → ℝ) (N : ℕ) :
    Continuous (truncFreqErrorSum g N) := by
  rw [show truncFreqErrorSum g N = fun α ↦
      (4 / ((N : ℝ) ^ 2) : ℂ) *
        ∑ j ∈ Finset.Icc 1 (N ^ 2),
          fourierReal g ((j : ℝ) / (N : ℝ)) *
            ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 ≤ N),
              CircleMethod.stdExp (α * (j : ℝ) * gapNAddLog p.2 (p.1 : ℝ)) from
    funext (truncFreqErrorSum_def g N)]
  fun_prop

/-- Exact dyadic decomposition
$R_N^{\ast}(g,\alpha) = \frac{4}{N^2} \sum_{H} \sum_{J} R_{H,J}^{\ast\ast}(g;\alpha)$ for
$N \ge 1$. -/
theorem truncFreqErrorSum_eq_sum_dyadicBlockSum (g : ℝ → ℝ) {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    truncFreqErrorSum g N α =
      (4 / ((N : ℝ) ^ 2) : ℂ) *
        ∑ H ∈ dyadicPowers N, ∑ J ∈ dyadicPowers (N ^ 2), dyadicBlockSum g N H J α := by
  rw [truncFreqErrorSum_def, sum_Icc_eq_sum_dyadicPowers (N ^ 2)]
  congr 1
  trans ∑ J ∈ dyadicPowers (N ^ 2), ∑ H ∈ dyadicPowers N, dyadicBlockSum g N H J α
  · refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hinner : ∀ j ∈ (Finset.Ico J (2 * J)).filter (· ≤ N ^ 2),
        fourierReal g ((j : ℝ) / (N : ℝ)) *
          ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 ≤ N),
            CircleMethod.stdExp (α * (j : ℝ) * gapNAddLog p.2 (p.1 : ℝ)) =
        ∑ H ∈ dyadicPowers N,
          fourierReal g ((j : ℝ) / (N : ℝ)) *
            ∑ p ∈ gapBlock N H,
              CircleMethod.stdExp (α * (j : ℝ) * gapNAddLog p.2 (p.1 : ℝ)) := by
      intro j _
      rw [← biUnion_dyadicPowers_gapBlock hN,
        Finset.sum_biUnion (pairwiseDisjoint_gapBlock_dyadicPowers N), Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    rfl
  · exact Finset.sum_comm

/-- Frequency Dirichlet polynomial $D_J(t) = \sum_{J \le j < 2J,\; j \le N^2} \widehat{g}(j/N)
j^{it}$. -/
noncomputable def freqDirichletSum (g : ℝ → ℝ) (N J : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ (Finset.Ico J (2 * J)).filter (· ≤ N ^ 2),
    fourierReal g ((j : ℝ) / (N : ℝ)) *
      Complex.exp (Complex.I * (t : ℂ) * (Real.log (j : ℝ) : ℂ))

/-- Definitional formula for `Papers.arxiv_2610_22836.freqDirichletSum`. -/
theorem freqDirichletSum_def (g : ℝ → ℝ) (N J : ℕ) (t : ℝ) :
    freqDirichletSum g N J t =
      ∑ j ∈ (Finset.Ico J (2 * J)).filter (· ≤ N ^ 2),
        fourierReal g ((j : ℝ) / (N : ℝ)) *
          Complex.exp (Complex.I * (t : ℂ) * (Real.log (j : ℝ) : ℂ)) :=
  rfl

/-- Continuity of the frequency Dirichlet polynomial $t \mapsto D_J(t)$. -/
@[fun_prop]
theorem continuous_freqDirichletSum (g : ℝ → ℝ) (N J : ℕ) :
    Continuous (freqDirichletSum g N J) := by
  rw [show freqDirichletSum g N J = fun t : ℝ ↦
      ∑ j ∈ (Finset.Ico J (2 * J)).filter (· ≤ N ^ 2),
        fourierReal g ((j : ℝ) / (N : ℝ)) *
          Complex.exp (Complex.I * (t : ℂ) * (Real.log (j : ℝ) : ℂ)) from
    funext (freqDirichletSum_def g N J)]
  fun_prop

/-- Gap Dirichlet polynomial $Z_H(t) = \sum_{(n, h) \in \mathcal{B}_H} \Delta_h(n)^{it}$. -/
noncomputable def gapDirichletSum (N H : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ gapBlock N H,
    Complex.exp (Complex.I * (t : ℂ) * (Real.log (gapNAddLog p.2 (p.1 : ℝ)) : ℂ))

/-- Definitional formula for `Papers.arxiv_2610_22836.gapDirichletSum`. -/
theorem gapDirichletSum_def (N H : ℕ) (t : ℝ) :
    gapDirichletSum N H t =
      ∑ p ∈ gapBlock N H,
        Complex.exp (Complex.I * (t : ℂ) * (Real.log (gapNAddLog p.2 (p.1 : ℝ)) : ℂ)) :=
  rfl

/-- Continuity of the gap Dirichlet polynomial $t \mapsto Z_H(t)$. -/
@[fun_prop]
theorem continuous_gapDirichletSum (N H : ℕ) :
    Continuous (gapDirichletSum N H) := by
  rw [show gapDirichletSum N H = fun t : ℝ ↦
      ∑ p ∈ gapBlock N H,
        Complex.exp (Complex.I * (t : ℂ) * (Real.log (gapNAddLog p.2 (p.1 : ℝ)) : ℂ)) from
    funext (gapDirichletSum_def N H)]
  fun_prop

/-- Trivial upper bound $|Z_H(t)| \le NH$ for the gap Dirichlet polynomial. -/
theorem norm_gapDirichletSum_le (N H : ℕ) (t : ℝ) :
    ‖gapDirichletSum N H t‖ ≤ (N * H : ℝ) := by
  rw [gapDirichletSum_def]
  calc ‖∑ p ∈ gapBlock N H,
        Complex.exp (Complex.I * (t : ℂ) * (Real.log (gapNAddLog p.2 (p.1 : ℝ)) : ℂ))‖
      ≤ ∑ p ∈ gapBlock N H,
          ‖Complex.exp (Complex.I * (t : ℂ) * (Real.log (gapNAddLog p.2 (p.1 : ℝ)) : ℂ))‖ :=
        norm_sum_le _ _
    _ = ∑ _p ∈ gapBlock N H, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [show Complex.I * (t : ℂ) * (Real.log (gapNAddLog p.2 (p.1 : ℝ)) : ℂ) =
          ((t * Real.log (gapNAddLog p.2 (p.1 : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
    _ = ((gapBlock N H).card : ℝ) := by simp
    _ ≤ ((N * H : ℕ) : ℝ) := Nat.cast_le.mpr (card_gapBlock_le N H)
    _ = (N * H : ℝ) := by push_cast; rfl

end Papers.arxiv_2610_22836
