module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Geller, Michal Misiurewicz, "Sparse
   metric spaces and sparse ends", arXiv:2606.12202, https://arxiv.org/abs/2606.12202. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12202.Defs
public import Papers.arxiv_2606_12202.SparseSpaces
public import Papers.arxiv_2606_12202.PrimesAndAsymptoticDim
public import Papers.arxiv_2606_12202.Section2Examples
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Section 2 Supplementary Remarks: Triple Exponential Space and Product Corollary

This module formalizes two supplementary remarks from Section 2 of William Geller and
Michał Misiurewicz, *Sparse metric spaces and sparse ends* (`arXiv:2606.12202v1`):

* **Triple exponential remark**: the space
  $X = \{0\} \cup \{2^{2^{2^n}} : n \ge 1\} \subset \mathbb{R}$ is sparse at infinity with
  $\lim_{R \to \infty} \frac{\log s(R)}{\log R} = \infty$, hence
  $\underline{\sigma}(X) = \overline{\sigma}(X) = \infty$.
* **Product asymptotic dimension zero vs. non-quasi-sparsity**: if $X$ and $Y$ are sparse at
  infinity, then $X \times Y$ has asymptotic dimension zero (both metrically and in the coarse
  hierarchy) while failing to be quasi-sparse.
-/

public section

namespace Papers.arxiv_2606_12202

open Set Filter Topology

/-! ### Triple Exponential Sequence Space with Infinite Sparsity Order -/

/-- The triple exponential sequence $u_k = 2^{2^{2^{k+1}}}$ indexing the positive points of
`tripleExpSpace`. -/
def tripleExpSeq (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 ^ (2 ^ (n + 1)))

theorem tripleExpSeq_def :
    tripleExpSeq = fun n : ℕ ↦ (2 : ℝ) ^ (2 ^ (2 ^ (n + 1))) := by
  rfl

@[simp]
theorem tripleExpSeq_apply (n : ℕ) :
    tripleExpSeq n = (2 : ℝ) ^ (2 ^ (2 ^ (n + 1))) := by
  rfl

/-- The triple exponential subspace $X = \{0\} \cup \{2^{2^{2^n}} : n \ge 1\} \subset \mathbb{R}$
having infinite sparsity order $\sigma(X) = \infty$. -/
def tripleExpSpace : Set ℝ :=
  {0} ∪ {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (2 : ℝ) ^ (2 ^ (2 ^ n))}

theorem tripleExpSpace_def :
    tripleExpSpace = {0} ∪ {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (2 : ℝ) ^ (2 ^ (2 ^ n))} := by
  rfl

@[simp]
theorem mem_tripleExpSpace_iff {x : ℝ} :
    x ∈ tripleExpSpace ↔ x = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ x = (2 : ℝ) ^ (2 ^ (2 ^ n)) := by
  rfl

private theorem tripleExpSpace_eq_union_range :
    tripleExpSpace = {0} ∪ range tripleExpSeq := by
  ext x
  simp only [mem_tripleExpSpace_iff, mem_union, mem_singleton_iff, mem_range, tripleExpSeq_apply]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), rfl⟩

private theorem zero_mem_tripleExpSpace : (0 : ℝ) ∈ tripleExpSpace :=
  mem_tripleExpSpace_iff.mpr (Or.inl rfl)

private theorem tripleExpSeq_mem_tripleExpSpace (k : ℕ) :
    tripleExpSeq k ∈ tripleExpSpace :=
  tripleExpSpace_eq_union_range ▸ Or.inr (mem_range_self k)

private theorem tripleExpSeq_pos (k : ℕ) : 0 < tripleExpSeq k := by
  rw [tripleExpSeq_apply]
  positivity

private theorem exp_sq_eq (k : ℕ) :
    2 ^ (2 ^ (k + 2)) = (2 ^ (2 ^ (k + 1))) ^ 2 := by
  rw [pow_succ, pow_mul]

private theorem exp_ge_four (k : ℕ) : 4 ≤ 2 ^ (2 ^ (k + 1)) := by
  have h1 : 2 ≤ 2 ^ (k + 1) := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (2 ^ (k + 1)) := Nat.pow_le_pow_right (by omega) h1

private theorem exp_add_one_le_succ (k : ℕ) :
    2 ^ (2 ^ (k + 1)) + 1 ≤ 2 ^ (2 ^ (k + 2)) := by
  rw [exp_sq_eq]
  have h4 := exp_ge_four k
  nlinarith

private theorem two_mul_tripleExpSeq_le_succ (k : ℕ) :
    2 * tripleExpSeq k ≤ tripleExpSeq (k + 1) := by
  rw [tripleExpSeq_apply, tripleExpSeq_apply]
  calc
    2 * (2 : ℝ) ^ (2 ^ (2 ^ (k + 1))) = (2 : ℝ) ^ (2 ^ (2 ^ (k + 1)) + 1) := by
      conv_rhs => rw [pow_succ']
    _ ≤ (2 : ℝ) ^ (2 ^ (2 ^ (k + 2))) :=
      pow_le_pow_right₀ one_le_two (exp_add_one_le_succ k)

private theorem tripleExpSeq_strictMono : StrictMono tripleExpSeq := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hpos := tripleExpSeq_pos k
  have h2 := two_mul_tripleExpSeq_le_succ k
  linarith

private theorem tripleExpSeq_gap_mono :
    Monotone (fun k : ℕ ↦ tripleExpSeq (k + 1) - tripleExpSeq k) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hpos := tripleExpSeq_pos k
  have h2 := two_mul_tripleExpSeq_le_succ (k + 1)
  linarith

private theorem nat_le_exp_tower (k : ℕ) : k ≤ 2 ^ (2 ^ (k + 1)) := by
  have h1 : k + 1 ≤ 2 ^ (k + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
  have h2 : 2 ^ (k + 1) ≤ 2 ^ (2 ^ (k + 1)) := Nat.le_of_lt (Nat.lt_two_pow_self)
  omega

private theorem nat_le_tripleExpSeq (k : ℕ) : (k : ℝ) ≤ tripleExpSeq k := by
  have h1 : k ≤ 2 ^ (2 ^ (2 ^ (k + 1))) :=
    (nat_le_exp_tower k).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have h2 : ((2 ^ (2 ^ (2 ^ (k + 1))) : ℕ) : ℝ) = tripleExpSeq k := by
    rw [tripleExpSeq_apply]
    push_cast
    rfl
  exact_mod_cast h2 ▸ (Nat.cast_le (α := ℝ)).mpr h1

private theorem tendsto_tripleExpSeq_atTop : Tendsto tripleExpSeq atTop atTop :=
  tendsto_atTop_mono nat_le_tripleExpSeq tendsto_natCast_atTop_atTop

private theorem tendsto_tripleExpSeq_gap_atTop :
    Tendsto (fun k : ℕ ↦ tripleExpSeq (k + 1) - tripleExpSeq k) atTop atTop := by
  refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_tripleExpSeq_atTop
  linarith [two_mul_tripleExpSeq_le_succ k]

private theorem tripleExpSpace_sparsityDistSet_and_func {N : ℕ} {R : ℝ}
    (hR0 : 0 < R) (hRN : R ≤ tripleExpSeq N) (hlt : ∀ m < N, tripleExpSeq m < R) :
    (sparsityDistSet (⟨0, zero_mem_tripleExpSpace⟩ : tripleExpSpace) R).Nonempty ∧
      sparsityFunc (⟨0, zero_mem_tripleExpSpace⟩ : tripleExpSpace) R =
        tripleExpSeq (N + 1) - tripleExpSeq N := by
  let x₀ : tripleExpSpace := ⟨0, zero_mem_tripleExpSpace⟩
  let p : tripleExpSpace := ⟨tripleExpSeq N, tripleExpSeq_mem_tripleExpSpace N⟩
  let q : tripleExpSpace := ⟨tripleExpSeq (N + 1), tripleExpSeq_mem_tripleExpSpace (N + 1)⟩
  have hnotball : ∀ k : ℕ, R ≤ tripleExpSeq k →
      (⟨tripleExpSeq k, tripleExpSeq_mem_tripleExpSpace k⟩ : tripleExpSpace) ∉
        Metric.ball x₀ R := by
    intro k hk
    rw [Metric.mem_ball, not_lt, Subtype.dist_eq, Real.dist_eq]
    change R ≤ |tripleExpSeq k - 0|
    rwa [sub_zero, abs_of_pos (tripleExpSeq_pos k)]
  have hpq_lt : tripleExpSeq N < tripleExpSeq (N + 1) :=
    tripleExpSeq_strictMono (Nat.lt_succ_self N)
  have hpq_dist : dist p q = tripleExpSeq (N + 1) - tripleExpSeq N := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |tripleExpSeq N - tripleExpSeq (N + 1)| = tripleExpSeq (N + 1) - tripleExpSeq N
    rw [abs_of_neg (sub_neg.mpr hpq_lt), neg_sub]
  have hmem : tripleExpSeq (N + 1) - tripleExpSeq N ∈ sparsityDistSet x₀ R :=
    mem_sparsityDistSet_iff.mpr
      ⟨p, q, hnotball N hRN, hnotball (N + 1) (hRN.trans hpq_lt.le),
        fun h ↦ hpq_lt.ne (congrArg Subtype.val h), hpq_dist.symm⟩
  have hne : (sparsityDistSet x₀ R).Nonempty := ⟨_, hmem⟩
  refine ⟨hne, le_antisymm ?_ ?_⟩
  · rw [sparsityFunc_def]
    exact csInf_le (bddBelow_sparsityDistSet x₀ R) hmem
  · rw [sparsityFunc_def]
    refine le_csInf hne fun d hd ↦ ?_
    rcases mem_sparsityDistSet_iff.mp hd with ⟨x, y, hx, hy, hxy, rfl⟩
    have h_index : ∀ z : tripleExpSpace, z ∉ Metric.ball x₀ R →
        ∃ k ≥ N, (z : ℝ) = tripleExpSeq k := by
      intro z hz
      rw [Metric.mem_ball, not_lt, Subtype.dist_eq, Real.dist_eq] at hz
      change R ≤ |(z : ℝ) - 0| at hz
      rw [sub_zero] at hz
      have hz' : (z : ℝ) ∈ ({0} ∪ range tripleExpSeq : Set ℝ) :=
        tripleExpSpace_eq_union_range ▸ z.2
      rcases hz' with hzero | ⟨k, hk⟩
      · rw [mem_singleton_iff.mp hzero, abs_zero] at hz
        linarith
      · refine ⟨k, ?_, hk.symm⟩
        by_contra! hlt_k
        rw [← hk, abs_of_pos (tripleExpSeq_pos k)] at hz
        linarith [hlt k hlt_k]
    obtain ⟨i, hiN, hxi⟩ := h_index x hx
    obtain ⟨j, hjN, hyj⟩ := h_index y hy
    have hij_ne : i ≠ j := fun h ↦ hxy (Subtype.ext (by rw [hxi, hyj, h]))
    rw [Subtype.dist_eq, Real.dist_eq, hxi, hyj]
    rcases hij_ne.lt_or_gt with hlt_ij | hgt_ij
    · rw [abs_of_neg (sub_neg.mpr (tripleExpSeq_strictMono hlt_ij)), neg_sub]
      have h1 := tripleExpSeq_gap_mono hiN
      have h2 := tripleExpSeq_strictMono.monotone (Nat.succ_le_of_lt hlt_ij)
      linarith
    · rw [abs_of_pos (sub_pos.mpr (tripleExpSeq_strictMono hgt_ij))]
      have h1 := tripleExpSeq_gap_mono hjN
      have h2 := tripleExpSeq_strictMono.monotone (Nat.succ_le_of_lt hgt_ij)
      linarith

private theorem exists_tripleExp_bracket {R : ℝ} (hR : tripleExpSeq 0 < R) :
    ∃ k : ℕ, tripleExpSeq k < R ∧ R ≤ tripleExpSeq (k + 1) := by
  classical
  have hex : ∃ m : ℕ, R ≤ tripleExpSeq (m + 1) :=
    ((tendsto_tripleExpSeq_atTop.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop R).exists
  let k : ℕ := Nat.find hex
  refine ⟨k, ?_, Nat.find_spec hex⟩
  rcases eq_or_ne k 0 with hk0 | hkne
  · exact hk0 ▸ hR
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkne
    exact hj ▸ not_le.mp (Nat.find_min hex (by omega))

/-- The triple exponential space `tripleExpSpace` is sparse at infinity. -/
theorem isSparseAtInfinity_tripleExpSpace : IsSparseAtInfinity tripleExpSpace := by
  let x₀ : tripleExpSpace := ⟨0, zero_mem_tripleExpSpace⟩
  rw [isSparseAtInfinity_iff]
  refine ⟨x₀, isSparseAtInfinityAt_iff.mpr ?_⟩
  have hne_pos : ∀ R > (0 : ℝ), (sparsityDistSet x₀ R).Nonempty := fun R hR0 ↦ by
    rcases le_or_gt R (tripleExpSeq 0) with hle | hgt
    · exact (tripleExpSpace_sparsityDistSet_and_func (N := 0) hR0 hle
        (fun m hm ↦ (Nat.not_lt_zero m hm).elim)).1
    · obtain ⟨k, hk_lt, hk_le⟩ := exists_tripleExp_bracket hgt
      exact (tripleExpSpace_sparsityDistSet_and_func (N := k + 1) hR0 hk_le
        (fun m hm ↦ (tripleExpSeq_strictMono.monotone (Nat.le_of_lt_succ hm)).trans_lt hk_lt)).1
  refine ⟨fun R ↦ (lt_or_ge 0 R).elim (hne_pos R) fun hR0 ↦
      (hne_pos 1 zero_lt_one).mono (sparsityDistSet_anti (hR0.trans zero_le_one)),
    tendsto_atTop_atTop.mpr fun M ↦ ?_⟩
  obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp tendsto_tripleExpSeq_gap_atTop M
  refine ⟨tripleExpSeq K + 1, fun R hR ↦ ?_⟩
  have hR_gt : tripleExpSeq 0 < R :=
    (tripleExpSeq_strictMono.monotone (Nat.zero_le K)).trans_lt (by linarith)
  obtain ⟨k, hk_lt, hk_le⟩ := exists_tripleExp_bracket hR_gt
  have hKk : K ≤ k :=
    Nat.le_of_lt_succ (tripleExpSeq_strictMono.lt_iff_lt.mp
      ((by linarith : tripleExpSeq K < R).trans_le hk_le))
  have hfunc := (tripleExpSpace_sparsityDistSet_and_func (N := k + 1)
    ((tripleExpSeq_pos 0).trans hR_gt) hk_le
    (fun m hm ↦ (tripleExpSeq_strictMono.monotone (Nat.le_of_lt_succ hm)).trans_lt hk_lt)).2
  rw [hfunc]
  exact hK (k + 1) (by omega)

private theorem tendsto_sparsityRatio_tripleExpSpace_zero :
    Tendsto (sparsityRatio (⟨0, zero_mem_tripleExpSpace⟩ : tripleExpSpace)) atTop atTop := by
  let x₀ : tripleExpSpace := ⟨0, zero_mem_tripleExpSpace⟩
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨K, hK⟩ := exists_nat_ge B
  refine ⟨tripleExpSeq K + 1, fun R hR ↦ ?_⟩
  have hR_gt0 : tripleExpSeq 0 < R :=
    (tripleExpSeq_strictMono.monotone (Nat.zero_le K)).trans_lt (by linarith)
  have hR1 : (1 : ℝ) < R := by
    have h0 : (1 : ℝ) < tripleExpSeq 0 := by rw [tripleExpSeq_apply]; norm_num
    linarith
  obtain ⟨k, hk_lt, hk_le⟩ := exists_tripleExp_bracket hR_gt0
  have hKk : K ≤ k := Nat.le_of_lt_succ
    (tripleExpSeq_strictMono.lt_iff_lt.mp ((by linarith : tripleExpSeq K < R).trans_le hk_le))
  have hfunc : sparsityFunc x₀ R = tripleExpSeq (k + 2) - tripleExpSeq (k + 1) :=
    (tripleExpSpace_sparsityDistSet_and_func (N := k + 1) (zero_lt_one.trans hR1) hk_le
      (fun m hm ↦ (tripleExpSeq_strictMono.monotone (Nat.le_of_lt_succ hm)).trans_lt hk_lt)).2
  set M : ℕ := 2 ^ (2 ^ (k + 2))
  have hM4 : 4 ≤ M := exp_ge_four (k + 1)
  have hM_sq : 2 ^ (2 ^ (k + 3)) = M ^ 2 := exp_sq_eq (k + 1)
  have hpow_le : (2 : ℝ) ^ (M ^ 2 - 1) ≤ tripleExpSeq (k + 2) - tripleExpSeq (k + 1) := by
    have h2 : 2 * tripleExpSeq (k + 1) ≤ tripleExpSeq (k + 2) :=
      two_mul_tripleExpSeq_le_succ (k + 1)
    have hhalf : (2 : ℝ) ^ (M ^ 2 - 1) * 2 = tripleExpSeq (k + 2) := by
      rw [tripleExpSeq_apply, hM_sq, ← pow_succ, Nat.sub_add_cancel (by nlinarith)]
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_num : ((M ^ 2 - 1 : ℕ) : ℝ) * Real.log 2 ≤
      Real.log (tripleExpSeq (k + 2) - tripleExpSeq (k + 1)) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow_le
  have hlog_den : Real.log R ≤ (M : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (zero_lt_one.trans hR1) hk_le
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hnat_bound : (M - 1) * M ≤ M ^ 2 - 1 := by
    have h1 : (M - 1) * M + M = M ^ 2 := by
      have hmul : (M - 1) * M + 1 * M = (M - 1 + 1) * M := (Nat.add_mul (M - 1) 1 M).symm
      rw [one_mul, Nat.sub_add_cancel (by omega)] at hmul
      simpa [sq] using hmul
    omega
  have hreal_bound : ((M - 1 : ℕ) : ℝ) ≤ ((M ^ 2 - 1 : ℕ) : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos]
    exact_mod_cast hnat_bound
  have hratio_ge : ((M - 1 : ℕ) : ℝ) ≤ sparsityRatio x₀ R := by
    rw [sparsityRatio_def, hfunc]
    calc
      ((M - 1 : ℕ) : ℝ) ≤ ((M ^ 2 - 1 : ℕ) : ℝ) / (M : ℝ) := hreal_bound
      _ = (((M ^ 2 - 1 : ℕ) : ℝ) * Real.log 2) / ((M : ℝ) * Real.log 2) := by
        rw [mul_div_mul_right _ _ hlog2.ne']
      _ ≤ Real.log (tripleExpSeq (k + 2) - tripleExpSeq (k + 1)) / ((M : ℝ) * Real.log 2) :=
        div_le_div_of_nonneg_right hlog_num (mul_pos hM_pos hlog2).le
      _ ≤ Real.log (tripleExpSeq (k + 2) - tripleExpSeq (k + 1)) / Real.log R := by
        refine div_le_div_of_nonneg_left ?_ (Real.log_pos hR1) hlog_den
        exact (mul_nonneg (Nat.cast_nonneg _) hlog2.le).trans hlog_num
  have hK_le_M : K ≤ M - 1 := by
    have hkM : k + 1 ≤ M := nat_le_exp_tower (k + 1)
    omega
  have hB_le : B ≤ ((M - 1 : ℕ) : ℝ) := hK.trans (Nat.cast_le.mpr hK_le_M)
  exact hB_le.trans hratio_ge

/-- The lower sparsity order of `tripleExpSpace` is $\underline{\sigma}(X) = \infty$ relative to
any basepoint $x_0 \in X$. -/
theorem lowerSparsityOrder_tripleExpSpace_eq_top (x₀ : tripleExpSpace) :
    lowerSparsityOrder x₀ = ⊤ := by
  let z₀ : tripleExpSpace := ⟨0, zero_mem_tripleExpSpace⟩
  rw [lowerSparsityOrder_eq_of_isSparseAtInfinity isSparseAtInfinity_tripleExpSpace x₀ z₀,
    lowerSparsityOrder_def]
  rw [eq_top_iff, le_liminf_iff]
  intro c hc
  induction c using EReal.rec with
  | bot => exact Eventually.of_forall fun R ↦ EReal.bot_lt_coe (sparsityRatio z₀ R)
  | top => exact (lt_irrefl (⊤ : EReal) hc).elim
  | coe r =>
    filter_upwards [tendsto_sparsityRatio_tripleExpSpace_zero.eventually_gt_atTop r] with R hR
    exact_mod_cast hR

/-- Relative to any basepoint $x_0$ of `tripleExpSpace`, the logarithmic sparsity ratio
$\frac{\log s(R)}{\log R}$ diverges to $+\infty$ as $R \to \infty$. -/
theorem tendsto_sparsityRatio_tripleExpSpace_atTop (x₀ : tripleExpSpace) :
    Tendsto (sparsityRatio x₀) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  have hlt : (B : EReal) < liminf (fun R : ℝ ↦ (sparsityRatio x₀ R : EReal)) atTop := by
    rw [← lowerSparsityOrder_def, lowerSparsityOrder_tripleExpSpace_eq_top x₀]
    exact EReal.coe_lt_top B
  have hev : ∀ᶠ R in atTop, (B : EReal) < (sparsityRatio x₀ R : EReal) :=
    eventually_lt_of_lt_liminf hlt
  rw [eventually_atTop] at hev
  rcases hev with ⟨R₀, hR₀⟩
  refine ⟨R₀, fun R hR ↦ ?_⟩
  have hltR : B < sparsityRatio x₀ R := by exact_mod_cast hR₀ R hR
  exact hltR.le

/-- The upper sparsity order of `tripleExpSpace` is $\overline{\sigma}(X) = \infty$ relative to
any basepoint $x_0 \in X$. -/
theorem upperSparsityOrder_tripleExpSpace_eq_top (x₀ : tripleExpSpace) :
    upperSparsityOrder x₀ = ⊤ := by
  rw [upperSparsityOrder_def, eq_top_iff]
  calc
    (⊤ : EReal) = lowerSparsityOrder x₀ := (lowerSparsityOrder_tripleExpSpace_eq_top x₀).symm
    _ = liminf (fun R : ℝ ↦ (sparsityRatio x₀ R : EReal)) atTop := lowerSparsityOrder_def x₀
    _ ≤ limsup (fun R : ℝ ↦ (sparsityRatio x₀ R : EReal)) atTop := liminf_le_limsup

/-! ### Product Asymptotic Dimension Zero vs. Non-Quasi-Sparsity -/

/-- If $X$ and $Y$ are sparse at infinity, then $X \times Y$ has asymptotic dimension zero while
failing to be quasi-sparse. -/
theorem corollary_2_18_prod_hasAsymptoticDimZero_and_not_quasiSparse {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hX : IsSparseAtInfinity X) (hY : IsSparseAtInfinity Y) :
    HasAsymptoticDimZero (X × Y) ∧ ¬IsQuasiSparse (X × Y) :=
  ⟨hX.hasAsymptoticDimZero.prod hY.hasAsymptoticDimZero,
    proposition_2_18_prod_not_quasiSparse hX hY⟩

/-- Coarse-hierarchy corollary: if $X$ and $Y$ are sparse at infinity, then $X \times Y$ has
coarse asymptotic dimension $0$ while failing to be quasi-sparse. -/
theorem corollary_2_18_prod_coarseAsymptoticDim_eq_zero_and_not_quasiSparse {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hX : IsSparseAtInfinity X) (hY : IsSparseAtInfinity Y) :
    @CoarseSpace.asymptoticDim (X × Y) (CoarseSpace.ofPseudoMetricSpace (X × Y)) = 0 ∧
      ¬IsQuasiSparse (X × Y) :=
  ⟨(hX.hasAsymptoticDimZero.prod hY.hasAsymptoticDimZero).coarseAsymptoticDim_eq_zero,
    proposition_2_18_prod_not_quasiSparse hX hY⟩

/-! ### Open-Ball and Bounded-Set Locally Finite Metric Space Equivalences (`sparse.tex:381–382`) -/

/-- A pseudometric space has finite closed balls if and only if every open ball is finite
(`sparse.tex:381–382`). -/
theorem forall_ball_finite_iff_isLocallyFiniteMetric {X : Type*} [PseudoMetricSpace X] :
    (∀ (x : X) (R : ℝ), (Metric.ball x R).Finite) ↔ IsLocallyFiniteMetric X := by
  rw [isLocallyFiniteMetric_iff]
  refine ⟨fun h x R ↦ (h x (max R 0 + 1)).subset fun y hy ↦ ?_,
    fun h x R ↦ (h x R).subset Metric.ball_subset_closedBall⟩
  rw [Metric.mem_closedBall] at hy
  rw [Metric.mem_ball]
  linarith [le_max_left R 0]

/-- A pseudometric space is locally finite (`IsLocallyFiniteMetric`) if and only if every
metric-bounded subset is finite (`sparse.tex:381–382`). -/
theorem forall_isBounded_finite_iff_isLocallyFiniteMetric {X : Type*} [PseudoMetricSpace X] :
    (∀ S : Set X, Bornology.IsBounded S → S.Finite) ↔ IsLocallyFiniteMetric X := by
  rw [isLocallyFiniteMetric_iff]
  refine ⟨fun h x R ↦ h _ Metric.isBounded_closedBall, fun h S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact Set.finite_empty
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨R, hSR⟩ := hS.subset_closedBall x
    exact (h x R).subset hSR

/-- Open-ball locally finite phrasing (`sparse.tex:380–382`): every quasi-sparse pseudometric space
whose open balls are finite is finitely sparse. -/
theorem IsQuasiSparse.isFinitelySparse_of_forall_ball_finite
    {X : Type*} [PseudoMetricSpace X] (hqs : IsQuasiSparse X)
    (hball : ∀ (x : X) (R : ℝ), (Metric.ball x R).Finite) :
    IsFinitelySparse X :=
  hqs.isFinitelySparse_of_isLocallyFiniteMetric
    (forall_ball_finite_iff_isLocallyFiniteMetric.mp hball)

end Papers.arxiv_2606_12202
