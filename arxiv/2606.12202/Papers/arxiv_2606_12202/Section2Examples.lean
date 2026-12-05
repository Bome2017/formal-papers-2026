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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Section 2 Examples: Sequence Spaces, Shift Invariance, Substitutions, and Finite Sparsity

This module formalizes the concrete examples and remarks in Section 2 of William Geller and
Michał Misiurewicz, *Sparse metric spaces and sparse ends* (`arXiv:2606.12202v1`):
* **Examples 2.1, 2.3, and 2.4 (`\label{n^q}`, `sparse.tex:179–248`)**:
  `powerSpace q` ($\sigma = 1 - 1/q$), `nLogNSpace` ($\sigma = 0$), and `doubleExpSpace b`
  ($\underline{\sigma} = b$, $\overline{\sigma} = b^2$).
* **Locally Finite Quasi-Sparse Converse and Example 2.14 (`sparse.tex:380–382, 428–429`)**:
  `IsLocallyFiniteMetric`, `IsQuasiSparse.isFinitelySparse_of_isLocallyFiniteMetric`,
  `isFinitelySparse_primeNatSpace`, and `isFinitelySparse_primeSpace`.
* **Example 2.10 (`\label{2shift}`, `sparse.tex:384–398`)**: left-shift orbit invariance of
  `IsSparseAtInfinity`, `IsQuasiSparse`, and `IsFinitelySparse` on `shiftSupport x`.
* **Examples 2.12 and 2.13 (`\label{cantor}`, `sparse.tex:407–423`)**:
  `cantorSubSet` and `sierpinskiSubSet`, both proved `IsFinitelySparse` and `¬IsQuasiSparse`.
-/

public section

namespace Papers.arxiv_2606_12202

open Set Filter Topology

/-! ### General Sparsity Theory for Real Sequence Spaces with Monotone Diverging Gaps -/
private theorem gap_le_sub_of_strictMono_of_monotone_gaps
    {u : ℕ → ℝ} (hmono : StrictMono u) (hgap : Monotone fun k : ℕ ↦ u (k + 1) - u k)
    {N i j : ℕ} (hNi : N ≤ i) (hij : i < j) : u (N + 1) - u N ≤ u j - u i := by
  have h1 := hgap hNi; have h2 := hmono.monotone (Nat.succ_le_of_lt hij); linarith
private theorem sparsityDistSet_nonempty_and_sparsityFunc_eq_gap
    {u : ℕ → ℝ} (h0 : 0 < u 0) (hmono : StrictMono u)
    (hgap : Monotone fun k : ℕ ↦ u (k + 1) - u k)
    {X : Set ℝ} (hX : X = {0} ∪ range u) (hx₀ : (0 : ℝ) ∈ X)
    {N : ℕ} {R : ℝ} (hR0 : 0 < R) (hRN : R ≤ u N) (hlt : ∀ m < N, u m < R) :
    (sparsityDistSet (⟨0, hx₀⟩ : X) R).Nonempty ∧
      sparsityFunc (⟨0, hx₀⟩ : X) R = u (N + 1) - u N := by
  let x₀ : X := ⟨0, hx₀⟩
  have hu_mem : ∀ k : ℕ, u k ∈ X := fun k ↦ hX ▸ Or.inr (mem_range_self k)
  have hu_pos : ∀ k : ℕ, 0 < u k := fun k ↦ h0.trans_le (hmono.monotone (Nat.zero_le k))
  let p : X := ⟨u N, hu_mem N⟩; let q : X := ⟨u (N + 1), hu_mem (N + 1)⟩
  have hnotball : ∀ k : ℕ, R ≤ u k → (⟨u k, hu_mem k⟩ : X) ∉ Metric.ball x₀ R := fun k hk ↦ by
    rw [Metric.mem_ball, not_lt, Subtype.dist_eq, Real.dist_eq]
    change R ≤ |u k - 0|; rwa [sub_zero, abs_of_pos (hu_pos k)]
  have hpq_lt : u N < u (N + 1) := hmono (Nat.lt_succ_self N)
  have hpq_dist : dist p q = u (N + 1) - u N := by
    rw [Subtype.dist_eq, Real.dist_eq]; change |u N - u (N + 1)| = u (N + 1) - u N
    rw [abs_of_neg (sub_neg.mpr hpq_lt), neg_sub]
  have hmem : u (N + 1) - u N ∈ sparsityDistSet x₀ R := mem_sparsityDistSet_iff.mpr
    ⟨p, q, hnotball N hRN, hnotball (N + 1) (hRN.trans hpq_lt.le),
      fun h ↦ hpq_lt.ne (congrArg Subtype.val h), hpq_dist.symm⟩
  have hne : (sparsityDistSet x₀ R).Nonempty := ⟨u (N + 1) - u N, hmem⟩
  refine ⟨hne, le_antisymm ?_ ?_⟩
  · rw [sparsityFunc_def]
    exact csInf_le (bddBelow_sparsityDistSet x₀ R) hmem
  rw [sparsityFunc_def]; refine le_csInf hne fun d hd ↦ ?_
  rcases mem_sparsityDistSet_iff.mp hd with ⟨x, y, hx, hy, hxy, rfl⟩
  have h_index : ∀ z : X, z ∉ Metric.ball x₀ R → ∃ k ≥ N, (z : ℝ) = u k := fun z hz ↦ by
    rw [Metric.mem_ball, not_lt, Subtype.dist_eq, Real.dist_eq] at hz
    change R ≤ |(z : ℝ) - 0| at hz; rw [sub_zero] at hz
    rcases (hX ▸ z.2 : (z : ℝ) ∈ {0} ∪ range u) with hzero | ⟨k, hk⟩
    · rw [mem_singleton_iff.mp hzero, abs_zero] at hz; linarith
    · refine ⟨k, ?_, hk.symm⟩
      by_contra! hlt_k; rw [← hk, abs_of_pos (hu_pos k)] at hz; linarith [hlt k hlt_k]
  obtain ⟨i, hiN, hxi⟩ := h_index x hx; obtain ⟨j, hjN, hyj⟩ := h_index y hy
  have hij_ne : i ≠ j := fun h ↦ hxy (Subtype.ext (by rw [hxi, hyj, h]))
  rw [Subtype.dist_eq, Real.dist_eq, hxi, hyj]
  rcases hij_ne.lt_or_gt with hlt_ij | hgt_ij
  · rw [abs_of_neg (sub_neg.mpr (hmono hlt_ij)), neg_sub]
    exact gap_le_sub_of_strictMono_of_monotone_gaps hmono hgap hiN hlt_ij
  · rw [abs_of_pos (sub_pos.mpr (hmono hgt_ij))]
    exact gap_le_sub_of_strictMono_of_monotone_gaps hmono hgap hjN hgt_ij
private theorem tendsto_seq_atTop_of_monotone_gaps
    {u : ℕ → ℝ} (hmono : StrictMono u) (hgap : Monotone fun k : ℕ ↦ u (k + 1) - u k) :
    Tendsto u atTop atTop := by
  have hle : ∀ k : ℕ, (k : ℝ) * (u 1 - u 0) + u 0 ≤ u k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => have := hgap (Nat.zero_le k); push_cast; linarith
  exact tendsto_atTop_mono hle ((tendsto_natCast_atTop_atTop.atTop_mul_const
    (sub_pos.mpr (hmono Nat.zero_lt_one))).atTop_add tendsto_const_nhds)
private theorem exists_mem_Ioc_of_gt_u_zero
    {u : ℕ → ℝ} (hmono : StrictMono u) (hgap : Monotone fun k : ℕ ↦ u (k + 1) - u k)
    {R : ℝ} (hR : u 0 < R) : ∃ k : ℕ, u k < R ∧ R ≤ u (k + 1) := by
  classical
  have hex : ∃ m : ℕ, R ≤ u (m + 1) := (((tendsto_seq_atTop_of_monotone_gaps hmono hgap).comp
    (tendsto_add_atTop_nat 1)).eventually_ge_atTop R).exists
  let k : ℕ := Nat.find hex; refine ⟨k, ?_, Nat.find_spec hex⟩
  rcases eq_or_ne k 0 with hk0 | hkne
  · exact hk0 ▸ hR
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkne
    exact hj ▸ not_le.mp (Nat.find_min hex (by omega))
private theorem exists_index_and_sparsityFunc_eq_of_gt_u
    {u : ℕ → ℝ} (h0 : 0 < u 0) (hmono : StrictMono u)
    (hgap : Monotone fun k : ℕ ↦ u (k + 1) - u k)
    {X : Set ℝ} (hX : X = {0} ∪ range u) (hx₀ : (0 : ℝ) ∈ X) {K : ℕ} {R : ℝ} (hR : u K < R) :
    ∃ k ≥ K, u k < R ∧ R ≤ u (k + 1) ∧
      sparsityFunc (⟨0, hx₀⟩ : X) R = u (k + 2) - u (k + 1) := by
  have huK_pos : 0 < u K := h0.trans_le (hmono.monotone (Nat.zero_le K))
  obtain ⟨k, hk_lt, hk_le⟩ := exists_mem_Ioc_of_gt_u_zero hmono hgap
    ((hmono.monotone (Nat.zero_le K)).trans_lt hR)
  exact ⟨k, Nat.le_of_lt_succ (hmono.lt_iff_lt.mp (hR.trans_le hk_le)), hk_lt, hk_le,
    (sparsityDistSet_nonempty_and_sparsityFunc_eq_gap h0 hmono hgap hX hx₀ (N := k + 1)
      (huK_pos.trans hR) hk_le fun m hm ↦ (hmono.monotone (Nat.le_of_lt_succ hm)).trans_lt hk_lt).2⟩
private theorem isSparseAtInfinity_of_monotone_gaps
    {u : ℕ → ℝ} (h0 : 0 < u 0) (hmono : StrictMono u)
    (hgap : Monotone fun k : ℕ ↦ u (k + 1) - u k)
    (htend : Tendsto (fun k : ℕ ↦ u (k + 1) - u k) atTop atTop)
    {X : Set ℝ} (hX : X = {0} ∪ range u) : IsSparseAtInfinity X := by
  have hx₀ : (0 : ℝ) ∈ X := hX ▸ Or.inl (mem_singleton 0); let x₀ : X := ⟨0, hx₀⟩
  rw [isSparseAtInfinity_iff]; refine ⟨x₀, isSparseAtInfinityAt_iff.mpr ?_⟩
  have hne_pos : ∀ R > (0 : ℝ), (sparsityDistSet x₀ R).Nonempty := fun R hR0 ↦ by
    rcases le_or_gt R (u 0) with hle | hgt
    · exact (sparsityDistSet_nonempty_and_sparsityFunc_eq_gap h0 hmono hgap hX hx₀
        (N := 0) hR0 hle (fun m hm ↦ (Nat.not_lt_zero m hm).elim)).1
    · obtain ⟨k, hk_lt, hk_le⟩ := exists_mem_Ioc_of_gt_u_zero hmono hgap hgt
      exact (sparsityDistSet_nonempty_and_sparsityFunc_eq_gap h0 hmono hgap hX hx₀ (N := k + 1)
        hR0 hk_le (fun m hm ↦ (hmono.monotone (Nat.le_of_lt_succ hm)).trans_lt hk_lt)).1
  refine ⟨fun R ↦ (lt_or_ge 0 R).elim (hne_pos R) fun hR0 ↦
      (hne_pos 1 zero_lt_one).mono (sparsityDistSet_anti (hR0.trans zero_le_one)),
    tendsto_atTop_atTop.mpr fun M ↦ ?_⟩
  obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp htend M; refine ⟨u K + 1, fun R hR ↦ ?_⟩
  obtain ⟨k, hKk, -, -, hfunc⟩ :=
    exists_index_and_sparsityFunc_eq_of_gt_u h0 hmono hgap hX hx₀ (K := K) (by linarith)
  rw [hfunc]; exact hK (k + 1) (by omega)
private theorem liminf_ereal_le_of_subseq {f : ℝ → ℝ} {r : ℕ → ℝ} {L : ℝ}
    (hr : Tendsto r atTop atTop) (hf : Tendsto (fun k : ℕ ↦ f (r k)) atTop (𝓝 L)) :
    liminf (fun R : ℝ ↦ (f R : EReal)) atTop ≤ (L : EReal) := by
  rw [liminf_le_iff]; intro c hc; induction c using EReal.rec with
  | bot => exact (not_lt_bot hc).elim
  | top => exact Frequently.of_forall fun R ↦ EReal.coe_lt_top (f R)
  | coe s =>
    rw [frequently_atTop]; intro R₀
    obtain ⟨K, hK⟩ := ((hf.eventually (gt_mem_nhds (by exact_mod_cast hc : L < s))).and
      (hr.eventually_ge_atTop R₀)).exists
    exact ⟨r K, hK.2, by exact_mod_cast hK.1⟩
private theorem le_limsup_ereal_of_subseq {f : ℝ → ℝ} {r : ℕ → ℝ} {L : ℝ}
    (hr : Tendsto r atTop atTop) (hf : Tendsto (fun k : ℕ ↦ f (r k)) atTop (𝓝 L)) :
    (L : EReal) ≤ limsup (fun R : ℝ ↦ (f R : EReal)) atTop := by
  rw [le_limsup_iff]; intro c hc; induction c using EReal.rec with
  | bot => exact Frequently.of_forall fun R ↦ EReal.bot_lt_coe (f R)
  | top => exact (not_top_lt hc).elim
  | coe s =>
    rw [frequently_atTop]; intro R₀
    obtain ⟨K, hK⟩ := ((hf.eventually (lt_mem_nhds (by exact_mod_cast hc : s < L))).and
      (hr.eventually_ge_atTop R₀)).exists
    exact ⟨r K, hK.2, by exact_mod_cast hK.1⟩
private theorem lowerSparsityOrder_eq_of_monotone_gaps
    {u : ℕ → ℝ} (h0 : 0 < u 0) (hmono : StrictMono u)
    (hgap : Monotone fun k : ℕ ↦ u (k + 1) - u k)
    (htend : Tendsto (fun k : ℕ ↦ u (k + 1) - u k) atTop atTop)
    {X : Set ℝ} (hX : X = {0} ∪ range u) {α : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ Real.log (u (k + 1) - u k) / Real.log (u k)) atTop (𝓝 α))
    (x₀ : X) : lowerSparsityOrder x₀ = (α : EReal) := by
  have hsparse := isSparseAtInfinity_of_monotone_gaps h0 hmono hgap htend hX
  have hzero_mem : (0 : ℝ) ∈ X := hX ▸ Or.inl (mem_singleton 0); let z₀ : X := ⟨0, hzero_mem⟩
  rw [lowerSparsityOrder_eq_of_isSparseAtInfinity hsparse x₀ z₀, lowerSparsityOrder_def]
  have hu_tend : Tendsto u atTop atTop := tendsto_seq_atTop_of_monotone_gaps hmono hgap
  refine le_antisymm (liminf_ereal_le_of_subseq hu_tend (hlim.congr fun k ↦ ?_)) ?_
  · have huk_pos : 0 < u k := h0.trans_le (hmono.monotone (Nat.zero_le k))
    have hfunc : sparsityFunc z₀ (u k) = u (k + 1) - u k :=
      (sparsityDistSet_nonempty_and_sparsityFunc_eq_gap h0 hmono hgap hX hzero_mem
        (N := k) huk_pos le_rfl (fun m hm ↦ hmono hm)).2
    rw [sparsityRatio_def, hfunc]
  · rw [le_liminf_iff]; intro c hc; induction c using EReal.rec with
    | bot => exact Eventually.of_forall fun R ↦ EReal.bot_lt_coe (sparsityRatio z₀ R)
    | top => exact (not_top_lt hc).elim
    | coe s =>
      have hsα : s < α := by exact_mod_cast hc
      have hev_k := (hu_tend.eventually_gt_atTop 1).and
        ((htend.eventually_ge_atTop 1).and (hlim.eventually (lt_mem_nhds hsα)))
      rw [eventually_atTop] at hev_k ⊢; rcases hev_k with ⟨K, hK⟩; refine ⟨u K + 1, fun R hR ↦ ?_⟩
      obtain ⟨k, hKk, -, hk_le, hfunc⟩ :=
        exists_index_and_sparsityFunc_eq_of_gt_u h0 hmono hgap hX hzero_mem (K := K) (by linarith)
      obtain ⟨hu1, hgap1, hslt⟩ := hK (k + 1) (by omega)
      have hR1 : 1 < R := (hK K le_rfl).1.trans (by linarith)
      have hratio_ge :
          Real.log (u (k + 2) - u (k + 1)) / Real.log (u (k + 1)) ≤ sparsityRatio z₀ R := by
        rw [sparsityRatio_def, hfunc]
        exact div_le_div_of_nonneg_left (Real.log_nonneg hgap1) (Real.log_pos hR1)
          (Real.log_le_log (zero_lt_one.trans hR1) hk_le)
      exact_mod_cast hslt.trans_le hratio_ge
private theorem tendsto_log_add_one_div_log_of_tendsto_atTop
    {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    Tendsto (fun k : ℕ ↦ Real.log (u k + 1) / Real.log (u k)) atTop (𝓝 1) := by
  have h_upper : Tendsto (fun k : ℕ ↦ 1 + Real.log 2 / Real.log (u k)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hu))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [hu.eventually_gt_atTop 1] with k hk
    rw [one_le_div (Real.log_pos hk)]; exact Real.log_le_log (zero_lt_one.trans hk) (by linarith)
  · filter_upwards [hu.eventually_gt_atTop 1] with k hk
    have hu_pos : 0 < u k := zero_lt_one.trans hk
    have hlog_pos : 0 < Real.log (u k) := Real.log_pos hk
    have hlog_le : Real.log (u k + 1) ≤ Real.log 2 + Real.log (u k) :=
      (Real.log_le_log (by linarith) (by linarith)).trans_eq (Real.log_mul two_pos.ne' hu_pos.ne')
    calc Real.log (u k + 1) / Real.log (u k)
        ≤ (Real.log 2 + Real.log (u k)) / Real.log (u k) :=
        div_le_div_of_nonneg_right hlog_le hlog_pos.le
      _ = 1 + Real.log 2 / Real.log (u k) := by rw [add_div, div_self hlog_pos.ne', add_comm]
private theorem upperSparsityOrder_eq_of_monotone_gaps
    {u : ℕ → ℝ} (h0 : 0 < u 0) (hmono : StrictMono u)
    (hgap : Monotone fun k : ℕ ↦ u (k + 1) - u k)
    (htend : Tendsto (fun k : ℕ ↦ u (k + 1) - u k) atTop atTop)
    {X : Set ℝ} (hX : X = {0} ∪ range u) {β : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ Real.log (u (k + 2) - u (k + 1)) / Real.log (u k)) atTop (𝓝 β))
    (x₀ : X) : upperSparsityOrder x₀ = (β : EReal) := by
  have hsparse := isSparseAtInfinity_of_monotone_gaps h0 hmono hgap htend hX
  have hzero_mem : (0 : ℝ) ∈ X := hX ▸ Or.inl (mem_singleton 0); let z₀ : X := ⟨0, hzero_mem⟩
  rw [upperSparsityOrder_eq_of_isSparseAtInfinity hsparse x₀ z₀, upperSparsityOrder_def]
  have hu_tend : Tendsto u atTop atTop := tendsto_seq_atTop_of_monotone_gaps hmono hgap
  refine le_antisymm ?_ ?_
  · rw [limsup_le_iff]; intro c hc; induction c using EReal.rec with
    | bot => exact (not_lt_bot hc).elim
    | top => exact Eventually.of_forall fun R ↦ EReal.coe_lt_top (sparsityRatio z₀ R)
    | coe s =>
      have hβs : β < s := by exact_mod_cast hc
      have hev_k := (hu_tend.eventually_gt_atTop 1).and
        ((htend.eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds hβs)))
      rw [eventually_atTop] at hev_k ⊢; rcases hev_k with ⟨K, hK⟩; refine ⟨u K + 1, fun R hR ↦ ?_⟩
      obtain ⟨k, hKk, hk_lt, -, hfunc⟩ :=
        exists_index_and_sparsityFunc_eq_of_gt_u h0 hmono hgap hX hzero_mem (K := K) (by linarith)
      obtain ⟨huk1, -, hlt_s⟩ := hK k hKk
      have hgap1 : 1 ≤ u (k + 2) - u (k + 1) := (hK (k + 1) (by omega)).2.1
      have hratio_le :
          sparsityRatio z₀ R ≤ Real.log (u (k + 2) - u (k + 1)) / Real.log (u k) := by
        rw [sparsityRatio_def, hfunc]
        exact div_le_div_of_nonneg_left (Real.log_nonneg hgap1) (Real.log_pos huk1)
          (Real.log_le_log (zero_lt_one.trans huk1) hk_lt.le)
      exact_mod_cast hratio_le.trans_lt hlt_s
  · refine le_limsup_ereal_of_subseq (r := fun k : ℕ ↦ u k + 1)
      (hu_tend.atTop_add tendsto_const_nhds) ?_
    have h_quot : Tendsto (fun k : ℕ ↦
        (Real.log (u (k + 2) - u (k + 1)) / Real.log (u k)) /
          (Real.log (u k + 1) / Real.log (u k))) atTop (𝓝 (β / 1)) :=
      hlim.div (tendsto_log_add_one_div_log_of_tendsto_atTop hu_tend) one_ne_zero
    rw [div_one] at h_quot; refine h_quot.congr' ?_
    filter_upwards [hu_tend.eventually_gt_atTop 1, htend.eventually_ge_atTop 1] with k huk1 _
    have hfunc : sparsityFunc z₀ (u k + 1) = u (k + 2) - u (k + 1) :=
      (sparsityDistSet_nonempty_and_sparsityFunc_eq_gap h0 hmono hgap hX hzero_mem
        (N := k + 1) (by linarith) (by linarith)
        (fun m hm ↦ (hmono.monotone (Nat.le_of_lt_succ hm)).trans_lt (lt_add_one (u k)))).2
    rw [sparsityRatio_def, hfunc, div_div_div_cancel_right₀ (Real.log_pos huk1).ne']
private theorem hasSparsityOrder_of_monotone_gaps
    {u : ℕ → ℝ} (h0 : 0 < u 0) (hmono : StrictMono u)
    (hgap : Monotone fun k : ℕ ↦ u (k + 1) - u k)
    (htend : Tendsto (fun k : ℕ ↦ u (k + 1) - u k) atTop atTop)
    {X : Set ℝ} (hX : X = {0} ∪ range u) {σ : ℝ}
    (hlim₁ : Tendsto (fun k : ℕ ↦ Real.log (u (k + 1) - u k) / Real.log (u k)) atTop (𝓝 σ))
    (hlim₂ : Tendsto (fun k : ℕ ↦ Real.log (u (k + 2) - u (k + 1)) / Real.log (u k))
      atTop (𝓝 σ)) : HasSparsityOrder X σ := by
  rw [hasSparsityOrder_iff]
  refine ⟨isSparseAtInfinity_of_monotone_gaps h0 hmono hgap htend hX, fun x₀ ↦ ?_⟩
  rw [hasSparsityOrderAt_iff_lower_and_upper]
  exact ⟨lowerSparsityOrder_eq_of_monotone_gaps h0 hmono hgap htend hX hlim₁ x₀,
    upperSparsityOrder_eq_of_monotone_gaps h0 hmono hgap htend hX hlim₂ x₀⟩

/-! ### Example 2.1 (`\label{n^q}`, `sparse.tex:179–205`): Power Space $X_q$ -/
private noncomputable def powerSeq (q : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ q
private theorem powerSpace_eq_zero_union_range_powerSeq (q : ℝ) :
    powerSpace q = {0} ∪ range (powerSeq q) := by
  ext x; simp only [mem_powerSpace_iff, mem_union, mem_singleton_iff, mem_range, powerSeq]
  refine or_congr_right ⟨fun ⟨n, hn1, hnx⟩ ↦ ⟨n - 1, ?_⟩,
    fun ⟨k, hkx⟩ ↦ ⟨k + 1, by omega, by push_cast; exact hkx.symm⟩⟩
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn1
  rw [hcast, hnx]
private theorem rpow_add_one_sub_bounds {q a : ℝ} (hq : 1 < q) (ha : 1 ≤ a) :
    q * a ^ (q - 1) ≤ (a + 1) ^ q - a ^ q ∧ (a + 1) ^ q - a ^ q ≤ q * (a + 1) ^ (q - 1) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha; have hq0 : 0 < q := zero_lt_one.trans hq
  have hsub0 : 0 ≤ q - 1 := sub_nonneg.mpr hq.le
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
    (fun t : ℝ ↦ q * t ^ (q - 1)) (lt_add_one a)
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq0.le)
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (ha0.trans hx.1).ne'))
  rw [add_sub_cancel_left, div_one] at hslope; rw [← hslope]
  exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha0.le hc.1.le hsub0) hq0.le,
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha0.trans hc.1).le hc.2.le hsub0) hq0.le⟩
private theorem powerSeq_pos {q : ℝ} : 0 < powerSeq q 0 := by dsimp [powerSeq]; norm_num
private theorem powerSeq_strictMono {q : ℝ} (hq : 1 < q) : StrictMono (powerSeq q) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    dsimp [powerSeq]; push_cast
    exact Real.rpow_lt_rpow (by positivity) (by linarith) (zero_lt_one.trans hq)
private theorem powerSeq_gap_monotone {q : ℝ} (hq : 1 < q) :
    Monotone fun k : ℕ ↦ powerSeq q (k + 1) - powerSeq q k :=
  monotone_nat_of_le_succ fun k ↦ by
    dsimp [powerSeq]; push_cast
    exact (rpow_add_one_sub_bounds hq (by linarith [Nat.cast_nonneg (α := ℝ) k])).2.trans
      (rpow_add_one_sub_bounds hq (by linarith [Nat.cast_nonneg (α := ℝ) k])).1
private theorem powerSeq_gap_tendsto {q : ℝ} (hq : 1 < q) :
    Tendsto (fun k : ℕ ↦ powerSeq q (k + 1) - powerSeq q k) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ by
      dsimp [powerSeq]; push_cast
      exact (rpow_add_one_sub_bounds hq (by linarith [Nat.cast_nonneg (α := ℝ) k])).1)
    (Filter.Tendsto.const_mul_atTop (zero_lt_one.trans hq)
      ((tendsto_rpow_atTop (sub_pos.mpr hq)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))

/-- **Example 2.1** (`\label{n^q}`, `sparse.tex:179–205`): For every $q > 1$, the power space $X_q
= \{0\} \cup \{n^q : n \ge 1\}$ is sparse at infinity. -/
theorem isSparseAtInfinity_powerSpace {q : ℝ} (hq : 1 < q) :
    IsSparseAtInfinity (powerSpace q) :=
  isSparseAtInfinity_of_monotone_gaps powerSeq_pos (powerSeq_strictMono hq)
    (powerSeq_gap_monotone hq) (powerSeq_gap_tendsto hq)
    (powerSpace_eq_zero_union_range_powerSeq q)
private theorem powerSeq_shift_log_ratio {q : ℝ} (hq : 1 < q) :
    Tendsto (fun k : ℕ ↦ Real.log (powerSeq q (k + 1)) / Real.log (powerSeq q k))
      atTop (𝓝 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hu : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine (tendsto_log_add_one_div_log_of_tendsto_atTop hu).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k _
  dsimp [powerSeq]; push_cast
  rw [Real.log_rpow (by positivity), Real.log_rpow (by positivity), mul_div_mul_left _ _ hq0.ne']
private theorem powerSeq_log_ratio_tendsto_lower {q : ℝ} (hq : 1 < q) :
    Tendsto (fun k : ℕ ↦ Real.log (powerSeq q (k + 1) - powerSeq q k) / Real.log (powerSeq q k))
      atTop (𝓝 (1 - 1 / q)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have h_eq_σ : (q - 1) / q = 1 - 1 / q := by rw [sub_div, div_self hq0.ne']
  have h_base : Tendsto
      (fun k : ℕ ↦ Real.log (q * ((k : ℝ) + 1) ^ (q - 1)) / Real.log (((k : ℝ) + 1) ^ q))
      atTop (𝓝 (1 - 1 / q)) := by
    have h1 := (example_2_1_log_ratio_limit hq).comp (tendsto_add_atTop_nat 1)
    rw [h_eq_σ] at h1; exact h1.congr fun k ↦ by dsimp [Function.comp]; push_cast; rfl
  have h_upper : Tendsto (fun k : ℕ ↦
      (Real.log (q * ((k : ℝ) + 1 + 1) ^ (q - 1)) / Real.log (((k : ℝ) + 1 + 1) ^ q)) *
        (Real.log (powerSeq q (k + 1)) / Real.log (powerSeq q k))) atTop (𝓝 (1 - 1 / q)) := by
    simpa only [mul_one] using ((h_base.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      dsimp [Function.comp]; push_cast; rfl).mul (powerSeq_shift_log_ratio hq)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_base h_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have ha : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk1 : (1 : ℝ) < (k : ℝ) + 1 := by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
    have hlog_pos : 0 < Real.log (powerSeq q k) := Real.log_pos (Real.one_lt_rpow hk1 hq0)
    dsimp [powerSeq] at hlog_pos ⊢; push_cast
    exact div_le_div_of_nonneg_right (Real.log_le_log
      (mul_pos hq0 (Real.rpow_pos_of_pos (by positivity) _)) (rpow_add_one_sub_bounds hq ha).1)
      hlog_pos.le
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have ha : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 := rpow_add_one_sub_bounds hq ha
    have hk1 : (1 : ℝ) < (k : ℝ) + 1 := by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
    have hlog_pos : 0 < Real.log (((k : ℝ) + 1) ^ q) := Real.log_pos (Real.one_lt_rpow hk1 hq0)
    have hlog_pos2 : 0 < Real.log (((k : ℝ) + 1 + 1) ^ q) :=
      Real.log_pos (Real.one_lt_rpow (by linarith) hq0)
    dsimp [powerSeq]; push_cast; rw [div_mul_div_cancel₀ hlog_pos2.ne']
    exact div_le_div_of_nonneg_right (Real.log_le_log
      ((mul_pos hq0 (Real.rpow_pos_of_pos (by positivity) _)).trans_le h1.1) h1.2) hlog_pos.le
private theorem powerSeq_log_ratio_tendsto_upper {q : ℝ} (hq : 1 < q) : Tendsto
      (fun k : ℕ ↦ Real.log (powerSeq q (k + 2) - powerSeq q (k + 1)) / Real.log (powerSeq q k))
      atTop (𝓝 (1 - 1 / q)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have h_shifted : Tendsto (fun k : ℕ ↦
      Real.log (powerSeq q (k + 2) - powerSeq q (k + 1)) / Real.log (powerSeq q (k + 1)))
      atTop (𝓝 (1 - 1 / q)) :=
    (powerSeq_log_ratio_tendsto_lower hq).comp (tendsto_add_atTop_nat 1)
  have h_prod : Tendsto (fun k : ℕ ↦
      (Real.log (powerSeq q (k + 2) - powerSeq q (k + 1)) / Real.log (powerSeq q (k + 1))) *
        (Real.log (powerSeq q (k + 1)) / Real.log (powerSeq q k))) atTop (𝓝 (1 - 1 / q)) := by
    simpa only [mul_one] using h_shifted.mul (powerSeq_shift_log_ratio hq)
  refine h_prod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k _
  have huk2 : 1 < powerSeq q (k + 1) := by
    dsimp [powerSeq]; push_cast; exact Real.one_lt_rpow (by linarith) hq0
  exact div_mul_div_cancel₀ (Real.log_pos huk2).ne'

/-- **Example 2.1** (`\label{n^q}`, `sparse.tex:179–205`): For every $q > 1$, the power space $X_q
= \{0\} \cup \{n^q : n \ge 1\}$ has sparsity order $\sigma(X_q) = 1 - 1 / q$. -/
theorem hasSparsityOrder_powerSpace {q : ℝ} (hq : 1 < q) :
    HasSparsityOrder (powerSpace q) (1 - 1 / q) :=
  hasSparsityOrder_of_monotone_gaps powerSeq_pos (powerSeq_strictMono hq)
    (powerSeq_gap_monotone hq) (powerSeq_gap_tendsto hq)
    (powerSpace_eq_zero_union_range_powerSeq q)
    (powerSeq_log_ratio_tendsto_lower hq) (powerSeq_log_ratio_tendsto_upper hq)

/-- **Example 2.1** (`\label{n^q}`, `sparse.tex:182–194`): For every $q > 1$ and basepoint $x_0
\in X_q$, $\underline{\sigma}(X_q) = 1 - 1 / q$. -/
theorem lowerSparsityOrder_powerSpace_eq {q : ℝ} (hq : 1 < q) (x₀ : powerSpace q) :
    lowerSparsityOrder x₀ = ((1 - 1 / q : ℝ) : EReal) :=
  ((hasSparsityOrder_iff.mp (hasSparsityOrder_powerSpace hq)).2 x₀).lowerSparsityOrder_eq

/-- **Example 2.1** (`\label{n^q}`, `sparse.tex:195–204`): For every $q > 1$ and basepoint $x_0
\in X_q$, $\overline{\sigma}(X_q) = 1 - 1 / q$. -/
theorem upperSparsityOrder_powerSpace_eq {q : ℝ} (hq : 1 < q) (x₀ : powerSpace q) :
    upperSparsityOrder x₀ = ((1 - 1 / q : ℝ) : EReal) :=
  ((hasSparsityOrder_iff.mp (hasSparsityOrder_powerSpace hq)).2 x₀).upperSparsityOrder_eq

/-- Contrast with Proposition 2.5 (`sparse.tex:319–324`): Coarse equivalence does not preserve
sparsity order. The spaces $X_2 = \{0\} \cup \{n^2 : n \ge 1\}$ and $X_3 = \{0\} \cup \{n^3 :
n \ge 1\}$ are coarsely equivalent via $n^2 \mapsto n^3$ with control functions $\rho_-(t) = t$
and $\rho_+(t) = t^2$, while $\sigma(X_2) = 1 / 2 \neq 2 / 3 = \sigma(X_3)$. -/
theorem exists_isCoarseEquivalenceMetric_powerSpace_two_three :
    (∃ φ : powerSpace 2 → powerSpace 3, IsCoarseEquivalenceMetric φ) ∧
      HasSparsityOrder (powerSpace 2) (1 / 2) ∧ HasSparsityOrder (powerSpace 3) (2 / 3) := by
  have hmem : ∀ (q : ℝ), (0 : ℝ) < q → ∀ n : ℕ, ((n : ℝ) ^ q) ∈ powerSpace q := fun q hq n ↦ by
    rw [mem_powerSpace_iff]; rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl (by simp [Real.zero_rpow hq.ne'])
    · exact Or.inr ⟨n, hn, rfl⟩
  have hex : ∀ (q : ℝ), (0 : ℝ) < q → ∀ x : powerSpace q, ∃ n : ℕ, (x : ℝ) = (n : ℝ) ^ q :=
    fun q hq x ↦ by
      rcases mem_powerSpace_iff.mp x.2 with hx0 | ⟨n, -, hn⟩
      · exact ⟨0, by rw [hx0]; simp [Real.zero_rpow hq.ne']⟩
      · exact ⟨n, hn⟩
  let idx : powerSpace 2 → ℕ := fun x ↦ (hex 2 (by norm_num) x).choose
  have hidx : ∀ x : powerSpace 2, (x : ℝ) = (idx x : ℝ) ^ 2 := fun x ↦ by
    have h := (hex 2 (by norm_num) x).choose_spec; rw [show ((idx x : ℝ) ^ (2 : ℝ)) =
      (idx x : ℝ) ^ 2 by norm_cast] at h; exact h
  let φ : powerSpace 2 → powerSpace 3 := fun x ↦ ⟨(idx x : ℝ) ^ (3 : ℝ), hmem 3 (by norm_num) _⟩
  refine ⟨⟨φ, ?_⟩, ?_, ?_⟩
  · rw [isCoarseEquivalenceMetric_iff, isCoarseEmbeddingMetric_def]
    refine ⟨⟨fun t ↦ t, fun t ↦ t ^ 2, monotoneOn_id,
      fun a ha _ _ hab ↦ pow_le_pow_left₀ ha hab 2, fun t ht ↦ ht, fun t _ ↦ sq_nonneg t,
      tendsto_id, tendsto_pow_atTop (by norm_num : 2 ≠ 0), fun x y ↦ ?_⟩, 0, le_rfl, fun y ↦ ?_⟩
    · rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      change |(x : ℝ) - (y : ℝ)| ≤ |(idx x : ℝ) ^ (3 : ℝ) - (idx y : ℝ) ^ (3 : ℝ)| ∧
        |(idx x : ℝ) ^ (3 : ℝ) - (idx y : ℝ) ^ (3 : ℝ)| ≤ |(x : ℝ) - (y : ℝ)| ^ 2
      have hcast3 : ∀ n : ℕ, ((n : ℝ) ^ (3 : ℝ)) = ((n : ℝ) ^ 3) := fun n ↦ by norm_cast
      rw [hidx x, hidx y, hcast3, hcast3]
      have h_ord : ∀ a b : ℕ, a ≤ b →
          (b : ℝ) ^ 2 - (a : ℝ) ^ 2 ≤ (b : ℝ) ^ 3 - (a : ℝ) ^ 3 ∧
          (b : ℝ) ^ 3 - (a : ℝ) ^ 3 ≤ ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) ^ 2 := fun a b hab ↦ by
        rcases eq_or_lt_of_le hab with rfl | hlt
        · norm_num
        · have hd : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
            have : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hlt; push_cast at this; linarith
          have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a; have hb1 : (1 : ℝ) ≤ b := by linarith
          have h1 : 0 ≤ ((b : ℝ) - a) * (((b : ℝ) - 1) * b + a * ((b : ℝ) - 1) + a * a) :=
            mul_nonneg (by linarith) (by nlinarith)
          have h2 : 0 ≤ ((b : ℝ) - (a : ℝ)) * ((((b : ℝ) - (a : ℝ)) - 1) *
              ((b : ℝ) + (a : ℝ)) ^ 2 + (a : ℝ) * (b : ℝ)) :=
            mul_nonneg (by linarith) (by nlinarith [sq_nonneg ((b : ℝ) + (a : ℝ))])
          exact ⟨by linarith, by linarith⟩
      have hpow : ∀ {a b : ℕ} (k : ℕ), a ≤ b → (a : ℝ) ^ k ≤ (b : ℝ) ^ k := fun k h ↦
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) k
      rcases le_total (idx x) (idx y) with hxy | hyx
      · rw [abs_sub_comm ((idx x : ℝ) ^ 2), abs_sub_comm ((idx x : ℝ) ^ 3),
          abs_of_nonneg (sub_nonneg.mpr (hpow 2 hxy)), abs_of_nonneg (sub_nonneg.mpr (hpow 3 hxy))]
        exact h_ord _ _ hxy
      · rw [abs_of_nonneg (sub_nonneg.mpr (hpow 2 hyx)),
          abs_of_nonneg (sub_nonneg.mpr (hpow 3 hyx))]; exact h_ord _ _ hyx
    · obtain ⟨n, hn⟩ := hex 3 (by norm_num) y
      let p : powerSpace 2 := ⟨(n : ℝ) ^ (2 : ℝ), hmem 2 (by norm_num) n⟩; refine ⟨p, ?_⟩
      have hsq : (idx p : ℝ) ^ 2 = (n : ℝ) ^ 2 := by simpa [p, Real.rpow_two] using (hidx p).symm
      have heq : idx p = n := by
        have h1 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have h2 : (0 : ℝ) ≤ (idx p : ℝ) := Nat.cast_nonneg (idx p)
        exact_mod_cast (by nlinarith : (idx p : ℝ) = (n : ℝ))
      rw [show φ p = y from Subtype.ext (by change ((idx p : ℝ) ^ (3 : ℝ)) = (y : ℝ); rw [heq, hn]),
        dist_self]
  · convert hasSparsityOrder_powerSpace (by norm_num : (1 : ℝ) < 2); norm_num
  · convert hasSparsityOrder_powerSpace (by norm_num : (1 : ℝ) < 3); norm_num

/-! ### Example 2.3 (`\label{nlogn}`, `sparse.tex:219–235`): $X = \{0\} \cup \{n \log n\}$ -/

/-- The subspace $X = \{0\} \cup \{n \log n : n \ge 1\} \subset \mathbb{R}$ of Example 2.3
(`\label{nlogn}`, `sparse.tex`, lines 219–235). -/
def nLogNSpace : Set ℝ :=
  {0} ∪ {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (n : ℝ) * Real.log (n : ℝ)}
theorem nLogNSpace_def :
    nLogNSpace = {0} ∪ {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (n : ℝ) * Real.log (n : ℝ)} := by rfl
@[simp]
theorem mem_nLogNSpace_iff {x : ℝ} :
    x ∈ nLogNSpace ↔ x = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ x = (n : ℝ) * Real.log (n : ℝ) := by rfl
private noncomputable def nLogNSeq (k : ℕ) : ℝ := ((k : ℝ) + 2) * Real.log ((k : ℝ) + 2)
private theorem nLogNSpace_eq_zero_union_range_nLogNSeq :
    nLogNSpace = {0} ∪ range nLogNSeq := by
  ext x; simp only [mem_nLogNSpace_iff, mem_union, mem_singleton_iff, mem_range, nLogNSeq]
  constructor
  · rintro (rfl | ⟨n, hn1, rfl⟩)
    · exact Or.inl rfl
    · rcases eq_or_ne n 1 with rfl | hne1
      · simp
      · refine Or.inr ⟨n - 2, ?_⟩
        rw [show ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) by
          exact_mod_cast Nat.sub_add_cancel (by omega : 2 ≤ n)]
  · rintro (rfl | ⟨k, rfl⟩); exacts [Or.inl rfl, Or.inr ⟨k + 2, by omega, by push_cast; rfl⟩]
private theorem mul_log_add_one_sub_bounds {a : ℝ} (ha : 1 ≤ a) :
    Real.log a + 1 ≤ (a + 1) * Real.log (a + 1) - a * Real.log a ∧
      (a + 1) * Real.log (a + 1) - a * Real.log a ≤ Real.log (a + 1) + 1 := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t * Real.log t)
    (fun t : ℝ ↦ Real.log t + 1) (lt_add_one a)
    (continuousOn_id.mul (Real.continuousOn_log.mono fun x hx ↦ (ha0.trans_le hx.1).ne'))
    fun x hx ↦ by
      have hx0 : 0 < x := ha0.trans hx.1
      have hd : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
        (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')
      rwa [one_mul, mul_inv_cancel₀ hx0.ne'] at hd
  rw [add_sub_cancel_left, div_one] at hslope; rw [← hslope]
  exact ⟨by linarith [Real.log_le_log ha0 hc.1.le],
    by linarith [Real.log_le_log (ha0.trans hc.1) hc.2.le]⟩
private theorem nLogNSeq_pos : 0 < nLogNSeq 0 := by
  dsimp [nLogNSeq]; norm_num; exact Real.log_pos one_lt_two
private theorem nLogNSeq_gap_bounds (k : ℕ) :
    Real.log ((k : ℝ) + 2) + 1 ≤ nLogNSeq (k + 1) - nLogNSeq k ∧
      nLogNSeq (k + 1) - nLogNSeq k ≤ Real.log ((k : ℝ) + 2 + 1) + 1 := by
  have hc : (k : ℝ) + 1 + 2 = (k : ℝ) + 2 + 1 := by ring
  dsimp [nLogNSeq]; push_cast; rw [hc]
  exact mul_log_add_one_sub_bounds (by linarith [Nat.cast_nonneg (α := ℝ) k])
private theorem nLogNSeq_strictMono : StrictMono nLogNSeq :=
  strictMono_nat_of_lt_succ fun k ↦ by
    linarith [(nLogNSeq_gap_bounds k).1, Real.log_nonneg
      (show (1 : ℝ) ≤ (k : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) k])]
private theorem nLogNSeq_gap_monotone : Monotone fun k : ℕ ↦ nLogNSeq (k + 1) - nLogNSeq k :=
  monotone_nat_of_le_succ fun k ↦ by
    have h2 := (nLogNSeq_gap_bounds (k + 1)).1; push_cast at h2
    rw [show (k : ℝ) + 1 + 2 = (k : ℝ) + 2 + 1 by ring] at h2
    exact (nLogNSeq_gap_bounds k).2.trans h2
private theorem nLogNSeq_gap_tendsto :
    Tendsto (fun k : ℕ ↦ nLogNSeq (k + 1) - nLogNSeq k) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ (nLogNSeq_gap_bounds k).1)
    ((Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_add tendsto_const_nhds)

/-- **Example 2.3** (`\label{nlogn}`, `sparse.tex:219–235`): The space $X = \{0\} \cup \{n \log n
: n \ge 1\}$ is sparse at infinity. -/
theorem isSparseAtInfinity_nLogNSpace : IsSparseAtInfinity nLogNSpace :=
  isSparseAtInfinity_of_monotone_gaps nLogNSeq_pos nLogNSeq_strictMono
    nLogNSeq_gap_monotone nLogNSeq_gap_tendsto nLogNSpace_eq_zero_union_range_nLogNSeq
private theorem log_le_two_mul_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * Real.sqrt u := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu)
  rw [Real.log_sqrt hu.le] at h1; linarith
private theorem nLogNSeq_large_estimates {k : ℕ} (hk : Nat.ceil (Real.exp 1) ≤ k) :
    1 ≤ Real.log ((k : ℝ) + 2) ∧ 1 < nLogNSeq k ∧
      1 ≤ nLogNSeq (k + 1) - nLogNSeq k ∧ 1 ≤ nLogNSeq (k + 2) - nLogNSeq (k + 1) := by
  have he : Real.exp 1 ≤ (k : ℝ) + 2 := by
    linarith [Nat.le_ceil (Real.exp 1), show (Nat.ceil (Real.exp 1) : ℝ) ≤ k by exact_mod_cast hk]
  have hlog : 1 ≤ Real.log ((k : ℝ) + 2) :=
    (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) he
  have huk1 : 1 < nLogNSeq k := by
    dsimp [nLogNSeq]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hg1 : 1 ≤ nLogNSeq (k + 1) - nLogNSeq k := by linarith [(nLogNSeq_gap_bounds k).1]
  exact ⟨hlog, huk1, hg1, hg1.trans (nLogNSeq_gap_monotone (Nat.le_succ k))⟩
private theorem nLogNSeq_log_ratio_tendsto_upper :
    Tendsto (fun k : ℕ ↦ Real.log (nLogNSeq (k + 2) - nLogNSeq (k + 1)) / Real.log (nLogNSeq k))
      atTop (𝓝 0) := by
  have h_upper : Tendsto (fun k : ℕ ↦ 4 / Real.sqrt (Real.log ((k : ℝ) + 2))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1))] with k hk
    obtain ⟨-, huk1, -, hg2⟩ := nLogNSeq_large_estimates hk
    exact div_nonneg (Real.log_nonneg hg2) (Real.log_pos huk1).le
  · filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1))] with k hk
    obtain ⟨hlog_ge1, -, -, hg2⟩ := nLogNSeq_large_estimates hk
    have hlog_pos : 0 < Real.log ((k : ℝ) + 2) := zero_lt_one.trans_le hlog_ge1
    have h_log_k4_le : Real.log (((k + 1 : ℕ) : ℝ) + 2 + 1) ≤ 2 * Real.log ((k : ℝ) + 2) := by
      have hsq : ((k + 1 : ℕ) : ℝ) + 2 + 1 ≤ ((k : ℝ) + 2) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      calc Real.log (((k + 1 : ℕ) : ℝ) + 2 + 1) ≤ Real.log (((k : ℝ) + 2) ^ 2) :=
          Real.log_le_log (by positivity) hsq
        _ = 2 * Real.log ((k : ℝ) + 2) := by rw [Real.log_pow]; norm_num
    have hgap_le : nLogNSeq (k + 2) - nLogNSeq (k + 1) ≤ 4 * Real.log ((k : ℝ) + 2) := by
      linarith [(nLogNSeq_gap_bounds (k + 1)).2]
    have hnum_le : Real.log (nLogNSeq (k + 2) - nLogNSeq (k + 1)) ≤
        4 * Real.sqrt (Real.log ((k : ℝ) + 2)) :=
      calc Real.log (nLogNSeq (k + 2) - nLogNSeq (k + 1))
          ≤ Real.log (4 * Real.log ((k : ℝ) + 2)) :=
          Real.log_le_log (zero_lt_one.trans_le hg2) hgap_le
        _ ≤ 2 * Real.sqrt (4 * Real.log ((k : ℝ) + 2)) := log_le_two_mul_sqrt (by positivity)
        _ = 4 * Real.sqrt (Real.log ((k : ℝ) + 2)) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq zero_le_two]; ring
    have hden_ge : Real.log ((k : ℝ) + 2) ≤ Real.log (nLogNSeq k) :=
      Real.log_le_log (by positivity) (le_mul_of_one_le_right (by positivity) hlog_ge1)
    have hsqrt_pos : 0 < Real.sqrt (Real.log ((k : ℝ) + 2)) := Real.sqrt_pos.mpr hlog_pos
    calc Real.log (nLogNSeq (k + 2) - nLogNSeq (k + 1)) / Real.log (nLogNSeq k)
        ≤ (4 * Real.sqrt (Real.log ((k : ℝ) + 2))) / Real.log (nLogNSeq k) :=
        div_le_div_of_nonneg_right hnum_le (hlog_pos.trans_le hden_ge).le
      _ ≤ (4 * Real.sqrt (Real.log ((k : ℝ) + 2))) / Real.log ((k : ℝ) + 2) :=
        div_le_div_of_nonneg_left (by positivity) hlog_pos hden_ge
      _ = 4 / Real.sqrt (Real.log ((k : ℝ) + 2)) := by
        rw [div_eq_div_iff hlog_pos.ne' hsqrt_pos.ne', mul_assoc, Real.mul_self_sqrt hlog_pos.le]
private theorem nLogNSeq_log_ratio_tendsto_lower :
    Tendsto (fun k : ℕ ↦ Real.log (nLogNSeq (k + 1) - nLogNSeq k) / Real.log (nLogNSeq k))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    nLogNSeq_log_ratio_tendsto_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1))] with k hk
    obtain ⟨-, huk1, hg1, -⟩ := nLogNSeq_large_estimates hk
    exact div_nonneg (Real.log_nonneg hg1) (Real.log_pos huk1).le
  · filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1))] with k hk
    obtain ⟨-, huk1, hg1, -⟩ := nLogNSeq_large_estimates hk; exact div_le_div_of_nonneg_right
      (Real.log_le_log (zero_lt_one.trans_le hg1) (nLogNSeq_gap_monotone (Nat.le_succ k)))
      (Real.log_pos huk1).le

/-- **Example 2.3** (`\label{nlogn}`, `sparse.tex:219–235`): The space $X = \{0\} \cup \{n \log n
: n \ge 1\}$ has sparsity order $\sigma(X) = 0$. -/
theorem hasSparsityOrder_nLogNSpace : HasSparsityOrder nLogNSpace 0 :=
  hasSparsityOrder_of_monotone_gaps nLogNSeq_pos nLogNSeq_strictMono
    nLogNSeq_gap_monotone nLogNSeq_gap_tendsto nLogNSpace_eq_zero_union_range_nLogNSeq
    nLogNSeq_log_ratio_tendsto_lower nLogNSeq_log_ratio_tendsto_upper

/-- **Example 2.3** (`\label{nlogn}`, `sparse.tex:219–235`): For every basepoint $x_0 \in X =
\{0\} \cup \{n \log n : n \ge 1\}$, $\underline{\sigma}(X) = 0$. -/
theorem lowerSparsityOrder_nLogNSpace_eq (x₀ : nLogNSpace) :
    lowerSparsityOrder x₀ = (0 : EReal) :=
  ((hasSparsityOrder_iff.mp hasSparsityOrder_nLogNSpace).2 x₀).lowerSparsityOrder_eq

/-- **Example 2.3** (`\label{nlogn}`, `sparse.tex:219–235`): For every basepoint $x_0 \in X =
\{0\} \cup \{n \log n : n \ge 1\}$, $\overline{\sigma}(X) = 0$. -/
theorem upperSparsityOrder_nLogNSpace_eq (x₀ : nLogNSpace) :
    upperSparsityOrder x₀ = (0 : EReal) :=
  ((hasSparsityOrder_iff.mp hasSparsityOrder_nLogNSpace).2 x₀).upperSparsityOrder_eq

/-! ### Example 2.4 (`sparse.tex:237–248`): Double Exponential Space $2^{b^n}$ -/

/-- The double exponential subspace $X = \{0\} \cup \{2^{b^n} : n \ge 1\} \subset \mathbb{R}$ of
Example 2.4 (`sparse.tex`, lines 237–248). -/
def doubleExpSpace (b : ℝ) : Set ℝ :=
  {0} ∪ {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (2 : ℝ) ^ (b ^ n)}
theorem doubleExpSpace_def (b : ℝ) :
    doubleExpSpace b = {0} ∪ {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (2 : ℝ) ^ (b ^ n)} := by rfl
@[simp]
theorem mem_doubleExpSpace_iff {b x : ℝ} :
    x ∈ doubleExpSpace b ↔ x = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ x = (2 : ℝ) ^ (b ^ n) := by rfl
private noncomputable def doubleExpSeq (b : ℝ) (k : ℕ) : ℝ := (2 : ℝ) ^ (b ^ (k + 1))
private theorem doubleExpSpace_eq_zero_union_range_doubleExpSeq (b : ℝ) :
    doubleExpSpace b = {0} ∪ range (doubleExpSeq b) := by
  ext x; simp only [mem_doubleExpSpace_iff, mem_union, mem_singleton_iff, mem_range, doubleExpSeq]
  exact or_congr_right ⟨fun ⟨n, hn1, hnx⟩ ↦ ⟨n - 1, by rw [Nat.sub_add_cancel hn1, hnx]⟩,
    fun ⟨k, hkx⟩ ↦ ⟨k + 1, by omega, hkx.symm⟩⟩
private theorem two_rpow_sub_bounds {r s : ℝ} (hrs : r < s) :
    Real.log 2 * (s - r) * (2 : ℝ) ^ r ≤ (2 : ℝ) ^ s - (2 : ℝ) ^ r ∧
      (2 : ℝ) ^ s - (2 : ℝ) ^ r ≤ Real.log 2 * (s - r) * (2 : ℝ) ^ s := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ (2 : ℝ) ^ t)
    (fun t : ℝ ↦ Real.log 2 * (2 : ℝ) ^ t) hrs
    (Continuous.continuousOn (Real.continuous_const_rpow two_pos.ne'))
    (fun x _ ↦ by simpa using (hasDerivAt_id x).const_rpow two_pos)
  have hsr_pos : 0 < s - r := sub_pos.mpr hrs
  have hdiff : (2 : ℝ) ^ s - (2 : ℝ) ^ r = Real.log 2 * (s - r) * (2 : ℝ) ^ c := by
    have := (eq_div_iff hsr_pos.ne').mp hslope; linarith
  rw [hdiff]; have hcoeff : 0 ≤ Real.log 2 * (s - r) := mul_nonneg hlog2.le hsr_pos.le
  exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hc.1.le) hcoeff,
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hc.2.le) hcoeff⟩
private theorem doubleExpSeq_pos (b : ℝ) : 0 < doubleExpSeq b 0 := by
  dsimp [doubleExpSeq]; positivity
private theorem doubleExpSeq_strictMono {b : ℝ} (hb : 1 < b) : StrictMono (doubleExpSeq b) :=
  strictMono_nat_of_lt_succ fun k ↦
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (pow_lt_pow_right₀ hb (Nat.lt_succ_self (k + 1)))
private theorem doubleExpSeq_gap_monotone {b : ℝ} (hb : 1 < b) :
    Monotone fun k : ℕ ↦ doubleExpSeq b (k + 1) - doubleExpSeq b k :=
  monotone_nat_of_le_succ fun k ↦ by
    have hrs1 : b ^ (k + 1) < b ^ (k + 2) := pow_lt_pow_right₀ hb (Nat.lt_succ_self (k + 1))
    have hrs2 : b ^ (k + 2) < b ^ (k + 3) := pow_lt_pow_right₀ hb (Nat.lt_succ_self (k + 2))
    have hsub_le : b ^ (k + 2) - b ^ (k + 1) ≤ b ^ (k + 3) - b ^ (k + 2) := by
      have h1 : b ^ (k + 2) - b ^ (k + 1) = (b - 1) * b ^ (k + 1) := by ring
      have h2 : b ^ (k + 3) - b ^ (k + 2) = (b - 1) * b ^ (k + 2) := by ring
      rw [h1, h2]; exact mul_le_mul_of_nonneg_left hrs1.le (sub_nonneg.mpr hb.le)
    have hmid : Real.log 2 * (b ^ (k + 2) - b ^ (k + 1)) * (2 : ℝ) ^ (b ^ (k + 2)) ≤
        Real.log 2 * (b ^ (k + 3) - b ^ (k + 2)) * (2 : ℝ) ^ (b ^ (k + 2)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsub_le (Real.log_pos one_lt_two).le) (by positivity)
    exact (two_rpow_sub_bounds hrs1).2.trans (hmid.trans (two_rpow_sub_bounds hrs2).1)
private theorem doubleExpSeq_gap_tendsto {b : ℝ} (hb : 1 < b) :
    Tendsto (fun k : ℕ ↦ doubleExpSeq b (k + 1) - doubleExpSeq b k) atTop atTop := by
  refine tendsto_atTop_mono (fun k ↦ ?_) (Filter.Tendsto.const_mul_atTop
    (mul_pos (Real.log_pos one_lt_two) (sub_pos.mpr hb))
    ((tendsto_pow_atTop_atTop_of_one_lt hb).comp (tendsto_add_atTop_nat 1)))
  have hrs : b ^ (k + 1) < b ^ (k + 2) := pow_lt_pow_right₀ hb (Nat.lt_succ_self (k + 1))
  have hdiff : b ^ (k + 2) - b ^ (k + 1) = (b - 1) * b ^ (k + 1) := by ring
  calc (Real.log 2 * (b - 1)) * b ^ (k + 1)
      = Real.log 2 * (b ^ (k + 2) - b ^ (k + 1)) * 1 := by rw [hdiff]; ring
    _ ≤ Real.log 2 * (b ^ (k + 2) - b ^ (k + 1)) * (2 : ℝ) ^ (b ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left (Real.one_le_rpow one_le_two (by positivity)) (by positivity)
    _ ≤ (2 : ℝ) ^ (b ^ (k + 2)) - (2 : ℝ) ^ (b ^ (k + 1)) := (two_rpow_sub_bounds hrs).1

/-- **Example 2.4** (`sparse.tex:237–248`): For every $b > 1$, the double exponential space $X =
\{0\} \cup \{2^{b^n} : n \ge 1\}$ is sparse at infinity. -/
theorem isSparseAtInfinity_doubleExpSpace {b : ℝ} (hb : 1 < b) :
    IsSparseAtInfinity (doubleExpSpace b) :=
  isSparseAtInfinity_of_monotone_gaps (doubleExpSeq_pos b) (doubleExpSeq_strictMono hb)
    (doubleExpSeq_gap_monotone hb) (doubleExpSeq_gap_tendsto hb)
    (doubleExpSpace_eq_zero_union_range_doubleExpSeq b)
private theorem doubleExpSeq_gap_half_sandwich {b : ℝ} (hb : 1 < b) : ∀ᶠ k : ℕ in atTop,
      (2 : ℝ) ^ (b ^ (k + 2)) / 2 ≤ doubleExpSeq b (k + 1) - doubleExpSeq b k ∧
        doubleExpSeq b (k + 1) - doubleExpSeq b k ≤ (2 : ℝ) ^ (b ^ (k + 2)) := by
  have hpow_tend : Tendsto (fun k : ℕ ↦ (b - 1) * b ^ (k + 1)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (sub_pos.mpr hb)
      ((tendsto_pow_atTop_atTop_of_one_lt hb).comp (tendsto_add_atTop_nat 1))
  filter_upwards [hpow_tend.eventually_ge_atTop 1] with k hk
  dsimp [doubleExpSeq]; refine ⟨?_, sub_le_self _ (by positivity)⟩
  have h1 : b ^ (k + 1) ≤ b ^ (k + 2) - 1 := by
    have : b ^ (k + 2) - b ^ (k + 1) = (b - 1) * b ^ (k + 1) := by ring
    linarith
  have hle : (2 : ℝ) ^ (b ^ (k + 1)) ≤ (2 : ℝ) ^ (b ^ (k + 2)) / 2 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two h1).trans_eq
      (by rw [Real.rpow_sub two_pos, Real.rpow_one])
  linarith
private theorem doubleExpSeq_log_ratio_tendsto_lower {b : ℝ} (hb : 1 < b) : Tendsto (fun k : ℕ ↦
        Real.log (doubleExpSeq b (k + 1) - doubleExpSeq b k) / Real.log (doubleExpSeq b k))
      atTop (𝓝 b) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_inv : Tendsto (fun k : ℕ ↦ b - (1 : ℝ) / b ^ (k + 1)) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := b)).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt hb).comp (tendsto_add_atTop_nat 1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_inv (example_2_4_lower_limit hb) ?_ ?_
  · filter_upwards [doubleExpSeq_gap_half_sandwich hb] with k hk
    have hb_pos : 0 < b ^ (k + 1) := pow_pos (zero_lt_one.trans hb) (k + 1)
    have hden_pos : 0 < Real.log (doubleExpSeq b k) := by
      dsimp [doubleExpSeq]; rw [Real.log_rpow two_pos]; exact mul_pos hb_pos hlog2
    have heq : b - 1 / b ^ (k + 1) =
        Real.log ((2 : ℝ) ^ (b ^ (k + 2)) / 2) / Real.log (doubleExpSeq b k) := by
      dsimp [doubleExpSeq]
      rw [Real.log_div (by positivity) two_pos.ne', Real.log_rpow two_pos, Real.log_rpow two_pos]
      have hpow : b ^ (k + 2) = b * b ^ (k + 1) := by ring
      rw [hpow]; field_simp [hb_pos.ne', hlog2.ne']
    rw [heq]; exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hk.1) hden_pos.le
  · filter_upwards [doubleExpSeq_gap_half_sandwich hb] with k hk
    have hb_pos : 0 < b ^ (k + 1) := pow_pos (zero_lt_one.trans hb) (k + 1)
    have hden_pos : 0 < Real.log (doubleExpSeq b k) := by
      dsimp [doubleExpSeq]; rw [Real.log_rpow two_pos]; exact mul_pos hb_pos hlog2
    have hgap_pos : 0 < doubleExpSeq b (k + 1) - doubleExpSeq b k :=
      (by positivity : 0 < (2 : ℝ) ^ (b ^ (k + 2)) / 2).trans_le hk.1
    have heq : Real.log ((2 : ℝ) ^ (b ^ (k + 2))) / Real.log (doubleExpSeq b k) =
        b ^ (k + 1) / b ^ k := by
      dsimp [doubleExpSeq]
      rw [Real.log_rpow two_pos, Real.log_rpow two_pos, mul_div_mul_right _ _ hlog2.ne']
      have h1 : b ^ (k + 2) = b * b ^ (k + 1) := by ring
      have h2 : b ^ (k + 1) = b * b ^ k := by ring
      rw [h1, mul_div_cancel_right₀ b hb_pos.ne', h2,
        mul_div_cancel_right₀ b (pow_ne_zero k (zero_lt_one.trans hb).ne')]
    rw [← heq]; exact div_le_div_of_nonneg_right (Real.log_le_log hgap_pos hk.2) hden_pos.le
private theorem doubleExpSeq_log_ratio_tendsto_upper {b : ℝ} (hb : 1 < b) : Tendsto (fun k : ℕ ↦
        Real.log (doubleExpSeq b (k + 2) - doubleExpSeq b (k + 1)) / Real.log (doubleExpSeq b k))
      atTop (𝓝 (b ^ 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_prod : Tendsto (fun k : ℕ ↦
      (Real.log (doubleExpSeq b (k + 2) - doubleExpSeq b (k + 1)) /
        Real.log (doubleExpSeq b (k + 1))) * b) atTop (𝓝 (b ^ 2)) := by
    rw [sq]; exact ((doubleExpSeq_log_ratio_tendsto_lower hb).comp
      (tendsto_add_atTop_nat 1)).mul tendsto_const_nhds
  refine h_prod.congr fun k ↦ ?_
  have hb_pos : 0 < b ^ (k + 1) := pow_pos (zero_lt_one.trans hb) (k + 1)
  dsimp [doubleExpSeq]; rw [Real.log_rpow two_pos, Real.log_rpow two_pos]
  have hpow : b ^ (k + 1 + 1) = b ^ (k + 1) * b := by ring
  rw [hpow]; field_simp [hb_pos.ne', hlog2.ne', (zero_lt_one.trans hb).ne']

/-- **Example 2.4** (`sparse.tex:237–242`): For every $b > 1$ and basepoint $x_0 \in X = \{0\}
\cup \{2^{b^n} : n \ge 1\}$, the lower sparsity order at infinity is $\underline{\sigma}(X) =
b$. -/
theorem lowerSparsityOrder_doubleExpSpace_eq {b : ℝ} (hb : 1 < b) (x₀ : doubleExpSpace b) :
    lowerSparsityOrder x₀ = (b : EReal) :=
  lowerSparsityOrder_eq_of_monotone_gaps (doubleExpSeq_pos b) (doubleExpSeq_strictMono hb)
    (doubleExpSeq_gap_monotone hb) (doubleExpSeq_gap_tendsto hb)
    (doubleExpSpace_eq_zero_union_range_doubleExpSeq b)
    (doubleExpSeq_log_ratio_tendsto_lower hb) x₀

/-- **Example 2.4** (`sparse.tex:243–248`): For every $b > 1$ and basepoint $x_0 \in X = \{0\}
\cup \{2^{b^n} : n \ge 1\}$, the upper sparsity order at infinity is $\overline{\sigma}(X) =
b^2$. -/
theorem upperSparsityOrder_doubleExpSpace_eq {b : ℝ} (hb : 1 < b) (x₀ : doubleExpSpace b) :
    upperSparsityOrder x₀ = ((b ^ 2 : ℝ) : EReal) :=
  upperSparsityOrder_eq_of_monotone_gaps (doubleExpSeq_pos b) (doubleExpSeq_strictMono hb)
    (doubleExpSeq_gap_monotone hb) (doubleExpSeq_gap_tendsto hb)
    (doubleExpSpace_eq_zero_union_range_doubleExpSeq b)
    (doubleExpSeq_log_ratio_tendsto_upper hb) x₀

/-! ### Locally Finite Quasi-Sparse Spaces and Example 2.14 Finite Sparsity
(`sparse.tex:380–382, 428–429`) -/

/-- A metric space $X$ is **locally finite** if every closed ball has finite cardinality
(`sparse.tex`, lines 381–382). -/
def IsLocallyFiniteMetric (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (x : X) (R : ℝ), (Metric.closedBall x R).Finite
theorem isLocallyFiniteMetric_def (X : Type*) [PseudoMetricSpace X] :
    IsLocallyFiniteMetric X = ∀ (x : X) (R : ℝ), (Metric.closedBall x R).Finite := by rfl
@[simp]
theorem isLocallyFiniteMetric_iff {X : Type*} [PseudoMetricSpace X] :
    IsLocallyFiniteMetric X ↔ ∀ (x : X) (R : ℝ), (Metric.closedBall x R).Finite := by rfl

/-- Converse remark (`sparse.tex:380–382`): every quasi-sparse locally finite metric space is
finitely sparse. -/
theorem IsQuasiSparse.isFinitelySparse_of_isLocallyFiniteMetric
    {X : Type*} [PseudoMetricSpace X] (hqs : IsQuasiSparse X) (hlf : IsLocallyFiniteMetric X) :
    IsFinitelySparse X := by
  classical
  rcases isQuasiSparse_iff.mp hqs with ⟨S, hS⟩
  rcases isSparseSkeleton_iff.mp hS with ⟨hS_sparse, A, hA0, hAdense⟩
  rcases isSparseAtInfinity_iff.mp hS_sparse with ⟨s₀, hs₀⟩
  have hs₀_tend : Tendsto (sparsityFunc s₀) atTop atTop := (isSparseAtInfinityAt_iff.mp hs₀).2
  let π : X → S := fun x ↦ ⟨Classical.choose (hAdense x), (Classical.choose_spec (hAdense x)).1⟩
  have hπ_dist : ∀ x : X, dist x (π x).1 ≤ A := fun x ↦ (Classical.choose_spec (hAdense x)).2
  let T : Set S := range π; let fibre : T → Set X := fun t ↦ {x : X | π x = t.1}
  have hfibre_fin : ∀ t : T, (fibre t).Finite := fun t ↦
    (hlf t.1.1 A).subset fun x hx ↦ Metric.mem_closedBall.mpr (hx ▸ hπ_dist x)
  have hX_count : Countable X := by
    rw [← countable_univ_iff]
    have hcov : (univ : Set X) = ⋃ k : ℕ, Metric.closedBall s₀.1 (k : ℝ) := by
      ext x; simp only [mem_univ, mem_iUnion, Metric.mem_closedBall, true_iff]
      exact ⟨Nat.ceil (dist x s₀.1), Nat.le_ceil _⟩
    exact hcov ▸ countable_iUnion fun k ↦ (hlf s₀.1 (k : ℝ)).countable
  have hT_count : Countable T := Set.countable_coe_iff.mpr (Set.countable_range π)
  have hT_inf : Infinite T := by
    rw [← not_finite_iff_infinite]; intro hT_fin
    have huniv_fibres : (univ : Set X) = ⋃ t : T, fibre t := by
      ext x; simp only [mem_univ, mem_iUnion, fibre, true_iff]
      exact ⟨⟨π x, mem_range_self x⟩, rfl⟩
    have hX_fin : (univ : Set X).Finite := huniv_fibres ▸ finite_iUnion hfibre_fin
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (hX_fin.subset (subset_univ S)).isBounded
    exact hS_sparse.not_boundedSpace ⟨Metric.isBounded_iff.mpr ⟨C, fun a _ b _ ↦ hC a.2 b.2⟩⟩
  let _ : Encodable T := Encodable.ofCountable T
  let _ : Denumerable T := Denumerable.ofEncodableOfInfinite T
  let e : ℕ ≃ T := (Denumerable.eqv T).symm; let X_part : ℕ → Set X := fun n ↦ fibre (e n)
  rw [isFinitelySparse_def]; refine ⟨X_part, fun n ↦ hfibre_fin (e n), ?_, ?_, ?_, ?_⟩
  · intro n; rcases (e n).2 with ⟨x, hx⟩; exact ⟨x, hx⟩
  · intro m n hmn; rw [disjoint_iff_inf_le]; intro x ⟨hxm, hxn⟩
    exact hmn (e.injective (Subtype.ext (hxm.symm.trans hxn)))
  · ext x; simp only [mem_iUnion, mem_univ, iff_true, X_part, fibre]
    refine ⟨e.symm ⟨π x, mem_range_self x⟩, ?_⟩
    change π x = (e (e.symm ⟨π x, mem_range_self x⟩)).1; rw [e.apply_symm_apply]
  · intro R; obtain ⟨R₀, hR₀⟩ := (hs₀_tend.eventually_ge_atTop (R + 2 * A)).exists
    let R₁ : ℝ := max R₀ 0 + max (R + 2 * A) 0 + 1; let g : ℕ → X := fun n ↦ (e n).1.1
    have hg_inj : Function.Injective g := fun m n h ↦ e.injective (Subtype.ext (Subtype.ext h))
    have hB_fin : (g ⁻¹' Metric.closedBall s₀.1 R₁).Finite := (hlf s₀.1 R₁).preimage hg_inj.injOn
    let N₀ : ℕ := hB_fin.toFinset.sup id + 1
    have h_gt_R₁ : ∀ k ≥ N₀, R₁ < dist (e k).1 s₀ := fun k hk ↦ by
      by_contra! hle
      have hk_mem : k ∈ hB_fin.toFinset := by
        rwa [Set.Finite.mem_toFinset, mem_preimage, Metric.mem_closedBall, ← Subtype.dist_eq]
      have hk_le : k ≤ hB_fin.toFinset.sup id := Finset.le_sup (f := id) hk_mem; omega
    refine ⟨2 * N₀, fun n m hnm hN x hx y hy ↦ ?_⟩
    have h_en_em_ne : (e n).1 ≠ (e m).1 := fun h ↦ hnm (e.injective (Subtype.ext h))
    have h_far : ∀ u v : S, u ≠ v → R₁ < dist u s₀ → R + 2 * A ≤ dist u v := fun u v huv hu ↦ by
      by_cases hv : v ∈ Metric.ball s₀ R₀
      · rw [Metric.mem_ball] at hv; have htri := dist_triangle u v s₀; dsimp [R₁] at hu
        linarith [le_max_left R₀ 0, le_max_left (R + 2 * A) 0]
      · have hu_ball : u ∉ Metric.ball s₀ R₀ := by
          rw [Metric.mem_ball, not_lt]; dsimp [R₁] at hu
          linarith [le_max_left R₀ 0, le_max_right (R + 2 * A) 0]
        exact hR₀.trans (le_dist_of_not_mem_ball hu_ball hv huv)
    have h_dist_s : R + 2 * A ≤ dist (e n).1 (e m).1 := by
      rcases (by omega : N₀ ≤ n ∨ N₀ ≤ m) with hn | hm
      · exact h_far (e n).1 (e m).1 h_en_em_ne (h_gt_R₁ n hn)
      · rw [dist_comm]; exact h_far (e m).1 (e n).1 h_en_em_ne.symm (h_gt_R₁ m hm)
    have hdx : dist x (e n).1.1 ≤ A := (hx : π x = (e n).1) ▸ hπ_dist x
    have hdy : dist y (e m).1.1 ≤ A := (hy : π y = (e m).1) ▸ hπ_dist y
    have htri := dist_triangle4 (e n).1.1 x y (e m).1.1
    rw [dist_comm (e n).1.1 x] at htri; rw [Subtype.dist_eq] at h_dist_s; linarith
private theorem isFinitelySparse_of_part_le_dist
    {X : Type*} [PseudoMetricSpace X] {X_part : ℕ → Set X}
    (hfin : ∀ n, (X_part n).Finite) (hne : ∀ n, (X_part n).Nonempty)
    (hcov : ∀ x : X, ∃ n, x ∈ X_part n)
    (hsep : ∀ ⦃a b : ℕ⦄ ⦃x y : X⦄, a < b → x ∈ X_part a → y ∈ X_part b → (b : ℝ) ≤ dist x y) :
    IsFinitelySparse X := by
  rw [isFinitelySparse_def]; refine ⟨X_part, hfin, hne, ?_, ?_, ?_⟩
  · intro m n hmn; rw [disjoint_iff_inf_le]; intro x ⟨hxm, hxn⟩
    rcases hmn.lt_or_gt with hlt | hgt
    · have h1 := hsep hlt hxm hxn
      have h2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      rw [dist_self] at h1; linarith
    · have h1 := hsep hgt hxn hxm
      have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      rw [dist_self] at h1; linarith
  · ext x; simp only [mem_iUnion, mem_univ, iff_true]; exact hcov x
  · intro R; let N : ℕ := 2 * Nat.ceil (max R 0) + 2
    refine ⟨N, fun n m hnm hN_le x hx y hy ↦ ?_⟩
    have hR_le_max : R ≤ ((max n m : ℕ) : ℝ) := by
      have h1 : max R 0 ≤ (Nat.ceil (max R 0) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (max R 0) ≤ max n m := by
        dsimp [N] at hN_le
        have : n ≤ max n m ∧ m ≤ max n m := ⟨le_max_left n m, le_max_right n m⟩; omega
      linarith [le_max_left R 0, show (Nat.ceil (max R 0) : ℝ) ≤ ((max n m : ℕ) : ℝ) by
        exact_mod_cast h2]
    rcases hnm.lt_or_gt with hlt | hgt
    · rw [max_eq_right hlt.le] at hR_le_max; exact hR_le_max.trans (hsep hlt hx hy)
    · rw [max_eq_left hgt.le] at hR_le_max; rw [dist_comm]; exact hR_le_max.trans (hsep hgt hy hx)
private theorem IsFinitelySparse.of_bijective_isometry
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hbij : Function.Bijective f)
    (hisom : ∀ x y : X, dist (f x) (f y) = dist x y) (hX : IsFinitelySparse X) :
    IsFinitelySparse Y := by
  rcases isFinitelySparse_def X ▸ hX with ⟨X_part, hfin, hne, hdisj, hcov, hsep⟩
  rw [isFinitelySparse_def]
  refine ⟨fun n ↦ f '' X_part n, fun n ↦ (hfin n).image f, fun n ↦ (hne n).image f,
    fun m n hmn ↦ disjoint_image_of_injective hbij.1 (hdisj hmn), ?_, ?_⟩
  · ext y; simp only [mem_iUnion, mem_image, mem_univ, iff_true]
    obtain ⟨x, rfl⟩ := hbij.2 y; rcases mem_iUnion.mp (hcov.symm ▸ mem_univ x) with ⟨n, hxn⟩
    exact ⟨n, x, hxn, rfl⟩
  · intro R; obtain ⟨N, hN⟩ := hsep R; refine ⟨N, ?_⟩
    rintro n m hnm hN_le _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hisom x y]; exact hN hnm hN_le x hx y hy
private theorem prime_gt_factorial_add_one_ge {k q : ℕ}
    (_hk : 2 ≤ k) (hq : q.Prime) (hgt : k.factorial + 1 < q) : k.factorial + k + 1 ≤ q := by
  by_contra! hlt; let j : ℕ := q - k.factorial
  have hdvd : j ∣ q :=
    (by omega : k.factorial + j = q) ▸ Nat.dvd_add_self_right.mpr
      (Nat.dvd_factorial (by omega) (by omega))
  rcases hq.eq_one_or_self_of_dvd j hdvd with hj1 | hjq
  · omega
  · have := Nat.factorial_pos k; omega
private noncomputable def nextPrimeAfter (m : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (m + 1))
private noncomputable def primeCutoff : ℕ → ℕ
  | 0 => 0
  | n + 1 => (max (nextPrimeAfter (primeCutoff n)) (n + 2)).factorial + 1
private theorem nextPrimeAfter_le_primeCutoff_succ (n : ℕ) :
    nextPrimeAfter (primeCutoff n) ≤ primeCutoff (n + 1) := by
  dsimp [primeCutoff]; have := le_max_left (nextPrimeAfter (primeCutoff n)) (n + 2)
  have := Nat.self_le_factorial (max (nextPrimeAfter (primeCutoff n)) (n + 2)); omega
private theorem primeCutoff_strictMono : StrictMono primeCutoff :=
  strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (primeCutoff n))
      (Nat.le_trans (Nat.find_spec (Nat.exists_infinite_primes (primeCutoff n + 1))).1
        (nextPrimeAfter_le_primeCutoff_succ n))

/-- **Example 2.14** (`\label{primes}`, `sparse.tex:428–429`): The subspace `primeNatSpace : Set
ℕ` of prime numbers is finitely sparse. -/
theorem isFinitelySparse_primeNatSpace : IsFinitelySparse primeNatSpace := by
  classical
  let X_part : ℕ → Set primeNatSpace :=
    fun n ↦ {p : primeNatSpace | primeCutoff n < p.1 ∧ p.1 ≤ primeCutoff (n + 1)}
  refine isFinitelySparse_of_part_le_dist (X_part := X_part) (fun n ↦ ?_) (fun n ↦ ?_)
    (fun p ↦ ?_) (fun a b u v hab hu hv ↦ ?_)
  · exact ((Finset.finite_toSet (Finset.Icc 0 (primeCutoff (n + 1)))).preimage
      Subtype.val_injective.injOn).subset fun p hp ↦
        Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hp.2⟩)
  · have hsp := Nat.find_spec (Nat.exists_infinite_primes (primeCutoff n + 1))
    exact ⟨⟨nextPrimeAfter (primeCutoff n), mem_primeNatSpace_iff.mpr hsp.2⟩,
      hsp.1, nextPrimeAfter_le_primeCutoff_succ n⟩
  · have hp_pos : 0 < p.1 := (mem_primeNatSpace_iff.mp p.2).pos
    have hex : ∃ m : ℕ, p.1 ≤ primeCutoff (m + 1) :=
      ⟨p.1, (Nat.lt_succ_self p.1).le.trans (primeCutoff_strictMono.id_le (p.1 + 1))⟩
    let k : ℕ := Nat.find hex; refine ⟨k, ?_, Nat.find_spec hex⟩
    rcases eq_or_ne k 0 with hk0 | hkne
    · exact hk0 ▸ hp_pos
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkne
      exact hj ▸ not_le.mp (Nat.find_min hex (by omega))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    have hu_le : u.1 ≤ primeCutoff (j + 1) :=
      hu.2.trans (primeCutoff_strictMono.monotone (Nat.succ_le_of_lt hab))
    let k : ℕ := max (nextPrimeAfter (primeCutoff j)) (j + 2)
    have hjk : j + 2 ≤ k := le_max_right _ _
    have hv_ge : k.factorial + k + 1 ≤ v.1 :=
      prime_gt_factorial_add_one_ge (by omega) (mem_primeNatSpace_iff.mp v.2) hv.1
    have hu_fact : u.1 ≤ k.factorial + 1 := hu_le
    rw [Subtype.dist_eq, Nat.dist_eq]
    change ((j + 1 : ℕ) : ℝ) ≤ |(u.1 : ℝ) - (v.1 : ℝ)|
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast (by omega : u.1 ≤ v.1))), neg_sub]
    linarith [show (u.1 : ℝ) + ((j + 1 : ℕ) : ℝ) ≤ (v.1 : ℝ) by
      exact_mod_cast (by omega : u.1 + (j + 1) ≤ v.1)]

/-- **Example 2.14** (`\label{primes}`, `sparse.tex:428–429`): The real subspace `primeSpace : Set
ℝ` of prime numbers is finitely sparse. -/
theorem isFinitelySparse_primeSpace : IsFinitelySparse primeSpace := by
  let f : primeNatSpace → primeSpace :=
    fun p ↦ ⟨(p.1 : ℝ), mem_primeSpace_iff.mpr ⟨p.1, mem_primeNatSpace_iff.mp p.2, rfl⟩⟩
  refine isFinitelySparse_primeNatSpace.of_bijective_isometry (f := f)
    ⟨fun p q hpq ↦ Subtype.ext (Nat.cast_injective (congrArg Subtype.val hpq)),
      fun ⟨_, hx⟩ ↦ let ⟨p, hp, h⟩ := mem_primeSpace_iff.mp hx
        ⟨⟨p, mem_primeNatSpace_iff.mpr hp⟩, Subtype.ext h.symm⟩⟩
    fun p q ↦ by rw [Subtype.dist_eq, Subtype.dist_eq, Nat.dist_cast_real]

/-! ### Example 2.10 (`\label{2shift}`, `sparse.tex:384–398`):
Left-Shift Invariance on $\Sigma_2$ -/
private theorem not_isSparseAtInfinity_of_finite
    {X : Type*} [PseudoMetricSpace X] [Finite X] : ¬IsSparseAtInfinity X := fun hX ↦ by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (Set.toFinite (univ : Set X)).isBounded
  exact hX.not_boundedSpace ⟨Metric.isBounded_iff.mpr ⟨C, fun a ha b hb ↦ hC ha hb⟩⟩
private theorem not_isQuasiSparse_of_finite
    {X : Type*} [PseudoMetricSpace X] [Finite X] : ¬IsQuasiSparse X := fun h ↦
  let ⟨_, hS⟩ := isQuasiSparse_iff.mp h
  not_isSparseAtInfinity_of_finite (isSparseSkeleton_iff.mp hS).1
private def shiftSuccMap (x : ℕ → Bool) : shiftSupport (leftShift x) → shiftSupport x :=
  fun u ↦ ⟨u.1 + 1, mem_shiftSupport_leftShift_iff.mp u.2⟩
private theorem shiftSuccMap_isom (x : ℕ → Bool) (u v : shiftSupport (leftShift x)) :
    dist (shiftSuccMap x u) (shiftSuccMap x v) = dist u v := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Nat.dist_eq, Nat.dist_eq]
  change |((u.1 + 1 : ℕ) : ℝ) - ((v.1 + 1 : ℕ) : ℝ)| = |(u.1 : ℝ) - (v.1 : ℝ)|; push_cast; ring_nf
private theorem shiftSuccMap_injective (x : ℕ → Bool) : Function.Injective (shiftSuccMap x) :=
  fun _ _ h ↦ Subtype.ext (Nat.succ.inj (congrArg Subtype.val h))
private theorem exists_shiftSuccMap_eq_of_ne_zero {x : ℕ → Bool}
    (b : shiftSupport x) (hb0 : b.1 ≠ 0) :
    ∃ u : shiftSupport (leftShift x), shiftSuccMap x u = b := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hb0; change b.1 = n + 1 at hn
  exact ⟨⟨n, by rw [mem_shiftSupport_leftShift_iff, ← hn]; exact b.2⟩, Subtype.ext hn.symm⟩
private theorem subsingleton_shiftSupport_of_isEmpty_leftShift {x : ℕ → Bool}
    (hA : IsEmpty (shiftSupport (leftShift x))) : Subsingleton (shiftSupport x) :=
  ⟨fun u v ↦ Subtype.ext (by
    by_contra hne; rcases ne_or_eq u.1 0 with hu0 | hu0
    · obtain ⟨a, -⟩ := exists_shiftSuccMap_eq_of_ne_zero u hu0; exact hA.false a
    · obtain ⟨a, -⟩ := exists_shiftSuccMap_eq_of_ne_zero v (fun h ↦ hne (hu0.trans h.symm))
      exact hA.false a)⟩

/-- **Example 2.10** (`\label{2shift}`, `sparse.tex:384–398`): For any $x \in \Sigma_2 = \{0,
1\}^{\mathbb{N}}$, `shiftSupport (leftShift x)` is sparse at infinity if and only if
`shiftSupport x` is sparse at infinity. -/
theorem isSparseAtInfinity_shiftSupport_leftShift_iff (x : ℕ → Bool) :
    IsSparseAtInfinity (shiftSupport (leftShift x)) ↔ IsSparseAtInfinity (shiftSupport x) := by
  let A := shiftSupport (leftShift x); let B := shiftSupport x; let φ : A → B := shiftSuccMap x
  by_cases hA : Nonempty A
  · rcases hA with ⟨a₀⟩; let b₁ : B := φ a₀
    have h_distSet_eq : ∀ R > (b₁.1 : ℝ), sparsityDistSet a₀ R = sparsityDistSet b₁ R := by
      intro R hR; ext d; simp only [mem_sparsityDistSet_iff, Metric.mem_ball, not_lt]; constructor
      · rintro ⟨u, v, hu, hv, huv, rfl⟩
        exact ⟨φ u, φ v, by rwa [shiftSuccMap_isom x u a₀], by rwa [shiftSuccMap_isom x v a₀],
          fun h ↦ huv (shiftSuccMap_injective x h), (shiftSuccMap_isom x u v).symm⟩
      · rintro ⟨u, v, hu, hv, huv, rfl⟩
        have h_ne0 : ∀ w : B, R ≤ dist w b₁ → w.1 ≠ 0 := fun w hw h0 ↦ by
          rw [Subtype.dist_eq, Nat.dist_eq] at hw; change R ≤ |(w.1 : ℝ) - (b₁.1 : ℝ)| at hw
          rw [h0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at hw
          linarith
        obtain ⟨u', rfl⟩ := exists_shiftSuccMap_eq_of_ne_zero u (h_ne0 u hu)
        obtain ⟨v', rfl⟩ := exists_shiftSuccMap_eq_of_ne_zero v (h_ne0 v hv)
        rw [shiftSuccMap_isom x u' a₀] at hu; rw [shiftSuccMap_isom x v' a₀] at hv
        exact ⟨u', v', hu, hv, fun h ↦ huv (congrArg φ h), shiftSuccMap_isom x u' v'⟩
    have h_ev_eq : sparsityFunc a₀ =ᶠ[atTop] sparsityFunc b₁ := by
      filter_upwards [eventually_gt_atTop (b₁.1 : ℝ)] with R hR
      rw [sparsityFunc_def, sparsityFunc_def, h_distSet_eq R hR]
    have h_at_iff : IsSparseAtInfinityAt a₀ ↔ IsSparseAtInfinityAt b₁ := by
      rw [isSparseAtInfinityAt_iff, isSparseAtInfinityAt_iff, tendsto_congr' h_ev_eq]
      have hR' : ∀ R : ℝ, (b₁.1 : ℝ) < max R ((b₁.1 : ℝ) + 1) :=
        fun R ↦ lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      exact and_congr_left'
        ⟨fun hne R ↦
            ((h_distSet_eq _ (hR' R)) ▸ hne _).mono (sparsityDistSet_anti (le_max_left _ _)),
         fun hne R ↦ ((h_distSet_eq _ (hR' R)).symm ▸ hne _).mono
           (sparsityDistSet_anti (le_max_left _ _))⟩
    exact ⟨fun h ↦ isSparseAtInfinity_iff.mpr ⟨b₁, h_at_iff.mp (h.isSparseAtInfinityAt a₀)⟩,
      fun h ↦ isSparseAtInfinity_iff.mpr ⟨a₀, h_at_iff.mpr (h.isSparseAtInfinityAt b₁)⟩⟩
  · have : Subsingleton B := subsingleton_shiftSupport_of_isEmpty_leftShift (not_nonempty_iff.mp hA)
    have : IsEmpty A := not_nonempty_iff.mp hA
    have : Finite A := Finite.of_subsingleton; have : Finite B := Finite.of_subsingleton
    exact iff_of_false not_isSparseAtInfinity_of_finite not_isSparseAtInfinity_of_finite

/-- **Example 2.10** (`\label{2shift}`, `sparse.tex:384–398`): For any $x \in \Sigma_2 = \{0,
1\}^{\mathbb{N}}$, `shiftSupport (leftShift x)` is quasi-sparse if and only if `shiftSupport x`
is quasi-sparse. -/
theorem isQuasiSparse_shiftSupport_leftShift_iff (x : ℕ → Bool) :
    IsQuasiSparse (shiftSupport (leftShift x)) ↔ IsQuasiSparse (shiftSupport x) := by
  let A := shiftSupport (leftShift x); let B := shiftSupport x; let φ : A → B := shiftSuccMap x
  by_cases hA : Nonempty A
  · rcases hA with ⟨a₀⟩; let b₁ : B := φ a₀
    have hqi : Metric.IsQuasiIsometry 1 (b₁.1 : ℝ) φ := by
      rw [Metric.isQuasiIsometry_iff, Metric.isQuasiIsometricEmbedding_iff]
      refine ⟨⟨le_rfl, Nat.cast_nonneg _, fun u v ↦ ?_⟩, fun b ↦ ?_⟩
      · rw [shiftSuccMap_isom x u v, inv_one, one_mul]
        exact ⟨sub_le_self _ (Nat.cast_nonneg _), le_add_of_nonneg_right (Nat.cast_nonneg _)⟩
      · rcases eq_or_ne b.1 0 with hb0 | hb0
        · refine ⟨a₀, ?_⟩; rw [Subtype.dist_eq, Nat.dist_eq]
          change |((b₁.1 : ℝ) - (b.1 : ℝ))| ≤ (b₁.1 : ℝ)
          rw [hb0, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
        · obtain ⟨u, hu⟩ := exists_shiftSuccMap_eq_of_ne_zero b hb0
          exact ⟨u, by rw [← hu, dist_self]; exact Nat.cast_nonneg _⟩
    have hAB : Metric.IsQuasiIsometric A B := hqi.isQuasiIsometric
    rw [isQuasiSparse_iff_exists_isQuasiIsometric, isQuasiSparse_iff_exists_isQuasiIsometric]
    exact ⟨fun ⟨Y, _, hY, hAY⟩ ↦ ⟨Y, inferInstance, hY, hAB.symm.trans hAY⟩,
      fun ⟨Y, _, hY, hBY⟩ ↦ ⟨Y, inferInstance, hY, hAB.trans hBY⟩⟩
  · have : Subsingleton B := subsingleton_shiftSupport_of_isEmpty_leftShift (not_nonempty_iff.mp hA)
    have : IsEmpty A := not_nonempty_iff.mp hA
    have : Finite A := Finite.of_subsingleton; have : Finite B := Finite.of_subsingleton
    exact iff_of_false not_isQuasiSparse_of_finite not_isQuasiSparse_of_finite

/-- **Example 2.10** (`\label{2shift}`, `sparse.tex:384–398`): For any $x \in \Sigma_2 = \{0,
1\}^{\mathbb{N}}$, `shiftSupport (leftShift x)` is finitely sparse if and only if `shiftSupport
x` is finitely sparse. -/
theorem isFinitelySparse_shiftSupport_leftShift_iff (x : ℕ → Bool) :
    IsFinitelySparse (shiftSupport (leftShift x)) ↔ IsFinitelySparse (shiftSupport x) := by
  classical
  let A := shiftSupport (leftShift x); let B := shiftSupport x; let φ : A → B := shiftSuccMap x
  by_cases hx0 : (0 : ℕ) ∈ B
  · let b₀ : B := ⟨0, hx0⟩
    have hb₀_ne : ∀ u : A, φ u ≠ b₀ := fun u h ↦ Nat.succ_ne_zero u.1 (congrArg Subtype.val h)
    refine ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩
    · rcases isFinitelySparse_def A ▸ hA with ⟨A_part, hfin, hne, hdisj, hcov, hsep⟩
      let B_part : ℕ → Set B := Nat.rec {b₀} fun n _ ↦ φ '' A_part n
      obtain ⟨a₀, ha₀⟩ := hne 0; rw [isFinitelySparse_def]; refine ⟨B_part, ?_, ?_, ?_, ?_, ?_⟩
      · rintro (_ | n); exacts [finite_singleton b₀, (hfin n).image φ]
      · rintro (_ | n); exacts [singleton_nonempty b₀, (hne n).image φ]
      · rintro (_ | m) (_ | n) hmn
        · exact (hmn rfl).elim
        · rw [disjoint_iff_inf_le]; rintro y ⟨hym, u, -, rfl⟩
          exact hb₀_ne u (mem_singleton_iff.mp hym)
        · rw [disjoint_iff_inf_le]; rintro y ⟨⟨u, -, rfl⟩, hyn⟩
          exact hb₀_ne u (mem_singleton_iff.mp hyn)
        · exact disjoint_image_of_injective (shiftSuccMap_injective x)
            (hdisj (Nat.succ_ne_succ_iff.mp hmn))
      · ext b; simp only [mem_iUnion, mem_univ, iff_true]; rcases eq_or_ne b.1 0 with hb0 | hb0
        · exact ⟨0, mem_singleton_iff.mpr (Subtype.ext hb0)⟩
        · obtain ⟨u, rfl⟩ := exists_shiftSuccMap_eq_of_ne_zero b hb0
          rcases mem_iUnion.mp (hcov.symm ▸ mem_univ u) with ⟨n, hun⟩; exact ⟨n + 1, u, hun, rfl⟩
      · intro R; obtain ⟨N, hN⟩ := hsep (R + dist (φ a₀) b₀)
        refine ⟨N + 2, fun n m hnm hN_le u hu v hv ↦ ?_⟩
        have h_to_b₀ : ∀ {k : ℕ} {w : A}, N + 1 ≤ k → w ∈ A_part k → R ≤ dist (φ w) b₀ := by
          intro k w hk hw
          have h1 : R + dist (φ a₀) b₀ ≤ dist (φ w) (φ a₀) := by
            rw [shiftSuccMap_isom x w a₀]; exact hN (by omega) (by omega) w hw a₀ ha₀
          linarith [dist_triangle_right (φ w) (φ a₀) b₀]
        cases n with
        | zero =>
          cases m with
          | zero => exact (hnm rfl).elim
          | succ m =>
            rw [mem_singleton_iff.mp hu]; rcases hv with ⟨w, hw, rfl⟩
            rw [dist_comm]; exact h_to_b₀ (by omega) hw
        | succ n =>
          cases m with
          | zero =>
            rw [mem_singleton_iff.mp hv]; rcases hu with ⟨w, hw, rfl⟩
            exact h_to_b₀ (by omega) hw
          | succ m =>
            rcases hu with ⟨u', hu', rfl⟩; rcases hv with ⟨v', hv', rfl⟩
            rw [shiftSuccMap_isom x u' v']
            have h1 := hN (Nat.succ_ne_succ_iff.mp hnm) (by omega) u' hu' v' hv'
            linarith [@dist_nonneg _ _ (φ a₀) b₀]
    · rcases isFinitelySparse_def B ▸ hB with ⟨B_part, hfin, hne, hdisj, hcov, hsep⟩
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ b₀)
      let C_part : ℕ → Set B := fun n ↦
        if n < n₀ then B_part n
        else if n = n₀ then B_part n₀ ∪ B_part (n₀ + 1) else B_part (n + 1)
      let A_part : ℕ → Set A := fun n ↦ φ ⁻¹' C_part n
      have hC_fin : ∀ n, (C_part n).Finite := fun n ↦ by
        dsimp [C_part]; split_ifs
        exacts [hfin n, (hfin n₀).union (hfin (n₀ + 1)), hfin (n + 1)]
      have h_not_b₀ : ∀ {k : ℕ}, k ≠ n₀ → ∀ b ∈ B_part k, b.1 ≠ 0 := fun hk b hb hb0 ↦
        (hdisj hk).le_bot ⟨(Subtype.ext hb0 : b = b₀) ▸ hb, hn₀⟩
      have hC_idx : ∀ k (y : B), y ∈ C_part k → ∃ i, y ∈ B_part i ∧
          (if k < n₀ then i = k else if k = n₀ then i = n₀ ∨ i = n₀ + 1 else i = k + 1) := by
        intro k y hy; dsimp [C_part] at hy; split_ifs at hy ⊢ with h1 h2
        · exact ⟨k, hy, rfl⟩
        · exact hy.elim (fun h ↦ ⟨n₀, h, Or.inl rfl⟩) (fun h ↦ ⟨n₀ + 1, h, Or.inr rfl⟩)
        · exact ⟨k + 1, hy, rfl⟩
      rw [isFinitelySparse_def]
      refine ⟨A_part, fun n ↦ (hC_fin n).preimage (shiftSuccMap_injective x).injOn,
        ?_, ?_, ?_, ?_⟩
      · intro n; dsimp [A_part, C_part]; split_ifs with hlt heq
        · obtain ⟨b, hb⟩ := hne n
          obtain ⟨u, rfl⟩ := exists_shiftSuccMap_eq_of_ne_zero b (h_not_b₀ (ne_of_lt hlt) b hb)
          exact ⟨u, hb⟩
        · obtain ⟨b, hb⟩ := hne (n₀ + 1)
          obtain ⟨u, rfl⟩ := exists_shiftSuccMap_eq_of_ne_zero b
            (h_not_b₀ (Nat.succ_ne_self n₀) b hb); exact ⟨u, Or.inr hb⟩
        · obtain ⟨b, hb⟩ := hne (n + 1)
          obtain ⟨u, rfl⟩ := exists_shiftSuccMap_eq_of_ne_zero b (h_not_b₀ (by omega) b hb)
          exact ⟨u, hb⟩
      · intro m n hmn; rw [disjoint_iff_inf_le]; intro u ⟨hum, hun⟩
        obtain ⟨i, hi, hci⟩ := hC_idx m (φ u) hum; obtain ⟨j, hj, hcj⟩ := hC_idx n (φ u) hun
        have hij : i = j := by by_contra hne_ij; exact (hdisj hne_ij).le_bot ⟨hi, hj⟩
        split_ifs at hci hcj <;> omega
      · ext u; simp only [mem_iUnion, mem_univ, iff_true, A_part, mem_preimage]
        rcases mem_iUnion.mp (hcov.symm ▸ mem_univ (φ u)) with ⟨k, hk⟩
        rcases lt_trichotomy k n₀ with hlt | heq | hgt
        · exact ⟨k, by dsimp [C_part]; rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]; exact hk⟩
        · exact ⟨n₀, by dsimp [C_part]; split_ifs <;> first | exact Or.inl (heq ▸ hk) | omega⟩
        · rcases eq_or_ne k (n₀ + 1) with rfl | hne1
          · exact ⟨n₀, by dsimp [C_part]; split_ifs <;> first | exact Or.inr hk | omega⟩
          · refine ⟨k - 1, ?_⟩; dsimp [C_part]
            split_ifs
            · omega
            · omega
            · rwa [Nat.sub_add_cancel (by omega)]
      · intro R; obtain ⟨N, hN⟩ := hsep R; refine ⟨N, fun n m hnm hN_le u hu v hv ↦ ?_⟩
        obtain ⟨i, hi, hci⟩ := hC_idx n (φ u) hu; obtain ⟨j, hj, hcj⟩ := hC_idx m (φ v) hv
        split_ifs at hci hcj
        all_goals
          rw [← shiftSuccMap_isom x u v]; exact hN (by omega) (by omega) (φ u) hi (φ v) hj
  · have hφ_bij : Function.Bijective φ := ⟨shiftSuccMap_injective x,
      fun b ↦ exists_shiftSuccMap_eq_of_ne_zero b fun h ↦ hx0 (h ▸ b.2)⟩
    obtain ⟨ψ, hψl, hψr⟩ := Function.bijective_iff_has_inverse.mp hφ_bij
    have hψ_bij : Function.Bijective ψ := Function.bijective_iff_has_inverse.mpr ⟨φ, hψr, hψl⟩
    have hψ_isom : ∀ b₁ b₂ : B, dist (ψ b₁) (ψ b₂) = dist b₁ b₂ := fun b₁ b₂ ↦ by
      rw [← shiftSuccMap_isom x (ψ b₁) (ψ b₂)]; change dist (φ (ψ b₁)) (φ (ψ b₂)) = dist b₁ b₂
      rw [hψr, hψr]
    exact ⟨fun hA ↦ hA.of_bijective_isometry hφ_bij (shiftSuccMap_isom x),
      fun hB ↦ hB.of_bijective_isometry hψ_bij hψ_isom⟩

/-- **Example 2.10** (`\label{2shift}`, `sparse.tex:384–398`): Orbit invariance of
`IsSparseAtInfinity` under `leftShift^[k]`. -/
theorem isSparseAtInfinity_shiftSupport_iterate_leftShift_iff (x : ℕ → Bool) (k : ℕ) :
    IsSparseAtInfinity (shiftSupport (leftShift^[k] x)) ↔
      IsSparseAtInfinity (shiftSupport x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', isSparseAtInfinity_shiftSupport_leftShift_iff, ih]

/-- **Example 2.10** (`\label{2shift}`, `sparse.tex:384–398`): Orbit invariance of `IsQuasiSparse`
under `leftShift^[k]`. -/
theorem isQuasiSparse_shiftSupport_iterate_leftShift_iff (x : ℕ → Bool) (k : ℕ) :
    IsQuasiSparse (shiftSupport (leftShift^[k] x)) ↔ IsQuasiSparse (shiftSupport x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', isQuasiSparse_shiftSupport_leftShift_iff, ih]

/-- **Example 2.10** (`\label{2shift}`, `sparse.tex:384–398`): Orbit invariance of
`IsFinitelySparse` under `leftShift^[k]`. -/
theorem isFinitelySparse_shiftSupport_iterate_leftShift_iff (x : ℕ → Bool) (k : ℕ) :
    IsFinitelySparse (shiftSupport (leftShift^[k] x)) ↔ IsFinitelySparse (shiftSupport x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', isFinitelySparse_shiftSupport_leftShift_iff, ih]

/-! ### Examples 2.12 and 2.13 (`\label{cantor}`, `sparse.tex:407–423`):
Cantor and Sierpiński Substitutions -/
private theorem not_isQuasiSparse_of_bounded_distant_pairs
    {X : Type*} [PseudoMetricSpace X] (x₀ : X) (h : ∀ A ≥ (0 : ℝ), ∃ B : ℝ, ∀ R : ℝ, ∃ x y : X,
      R ≤ dist x x₀ ∧ R ≤ dist y x₀ ∧ 2 * A < dist x y ∧ dist x y ≤ B) : ¬IsQuasiSparse X := by
  rw [isQuasiSparse_iff]; rintro ⟨S, hS⟩
  rcases isSparseSkeleton_iff.mp hS with ⟨hS_sparse, A, hA0, hAdense⟩
  rcases isSparseAtInfinity_iff.mp hS_sparse with ⟨s₀, hs₀⟩
  rcases isSparseAtInfinityAt_iff.mp hs₀ with ⟨-, hStend⟩; obtain ⟨B, hB⟩ := h A hA0
  have hall : ∀ R : ℝ, sparsityFunc s₀ R ≤ B + 2 * A := fun R ↦ by
    obtain ⟨x, y, hxR', hyR', hxy_gt, hxy_le⟩ := hB (max R 0 + A + dist s₀.1 x₀)
    obtain ⟨s₁, hs₁S, hxs₁⟩ := hAdense x; obtain ⟨s₂, hs₂S, hys₂⟩ := hAdense y
    let u₁ : S := ⟨s₁, hs₁S⟩; let u₂ : S := ⟨s₂, hs₂S⟩
    have hu₁_ball : u₁ ∉ Metric.ball s₀ R := by
      rw [Metric.mem_ball, not_lt, Subtype.dist_eq]
      linarith [dist_triangle x s₁ x₀, dist_triangle s₁ s₀.1 x₀, le_max_left R 0]
    have hu₂_ball : u₂ ∉ Metric.ball s₀ R := by
      rw [Metric.mem_ball, not_lt, Subtype.dist_eq]
      linarith [dist_triangle y s₂ x₀, dist_triangle s₂ s₀.1 x₀, le_max_left R 0]
    have hu_ne : u₁ ≠ u₂ := fun hEq ↦ by
      have hs_eq : s₁ = s₂ := congrArg Subtype.val hEq
      have htri : dist x y ≤ dist x s₁ + dist y s₂ := hs_eq ▸ dist_triangle_right x y s₁; linarith
    have htri4 := dist_triangle4 s₁ x y s₂; rw [dist_comm s₁ x] at htri4
    exact (le_dist_of_not_mem_ball hu₁_ball hu₂_ball hu_ne).trans
      (by rw [Subtype.dist_eq]; linarith)
  obtain ⟨R, hR⟩ := (hStend.eventually_ge_atTop (B + 2 * A + 1)).exists; linarith [hall R]
private theorem isFinitelySparse_of_three_pow_shells
    {X : Type*} [PseudoMetricSpace X] (ν : X → ℕ)
    (hfin : ∀ M : ℕ, {x : X | ν x ≤ M}.Finite)
    (h0 : ∃ x : X, ν x = 0) (hk : ∀ k : ℕ, ∃ x : X, ν x = 2 * 3 ^ k)
    (hcases : ∀ x : X, ν x = 0 ∨ ∃ k : ℕ, 2 * 3 ^ k ≤ ν x ∧ ν x < 3 ^ (k + 1))
    (hdist : ∀ x y : X, (ν y : ℝ) - (ν x : ℝ) ≤ dist x y) : IsFinitelySparse X := by
  let X_part : ℕ → Set X :=
    Nat.rec {x | ν x = 0} fun k _ ↦ {x | 2 * 3 ^ k ≤ ν x ∧ ν x < 3 ^ (k + 1)}
  refine isFinitelySparse_of_part_le_dist (X_part := X_part)
    (fun n ↦ (hfin (3 ^ n)).subset fun x hx ↦ ?_)
    (fun n ↦ ?_) (fun x ↦ ?_) (fun a b x y hab hx hy ↦ ?_)
  · cases n with
    | zero => exact (hx : ν x = 0).le.trans (Nat.zero_le _)
    | succ k => exact hx.2.le
  · cases n with
    | zero => exact h0
    | succ k =>
      obtain ⟨x, hx⟩ := hk k; refine ⟨x, hx.ge, hx.trans_lt ?_⟩
      have : 0 < 3 ^ k := Nat.pos_of_ne_zero (by positivity); rw [pow_succ']; omega
  · rcases hcases x with h | ⟨k, hk1, hk2⟩; exacts [⟨0, h⟩, ⟨k + 1, hk1, hk2⟩]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    have hx_lt : ν x < 3 ^ k := by
      cases a with
      | zero => rw [(hx : ν x = 0)]; exact Nat.pos_of_ne_zero (by positivity)
      | succ j => exact hx.2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hy_ge : 2 * 3 ^ k ≤ ν y := hy.1
    have hpow_ge : k + 1 ≤ 3 ^ k := by have : k < 3 ^ k := Nat.lt_pow_self (by norm_num); omega
    have hdiff : (ν x : ℝ) + ((k + 1 : ℕ) : ℝ) ≤ (ν y : ℝ) := by
      exact_mod_cast (by omega : ν x + (k + 1) ≤ ν y)
    linarith [hdist x y]

/-- Stage $k$ finite set $C_k \subset \mathbb{N}$ of the Cantor substitution $0 \to 000, 1 \to
101$ starting with $1$ (`sparse.tex`, Example 2.12, lines 407–415). -/
def cantorSubStage : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => cantorSubStage k ∪ (cantorSubStage k).image (fun n ↦ n + 2 * 3 ^ k)
theorem cantorSubStage_zero : cantorSubStage 0 = {0} := by rfl
theorem cantorSubStage_succ (k : ℕ) : cantorSubStage (k + 1) =
      cantorSubStage k ∪ (cantorSubStage k).image (fun n ↦ n + 2 * 3 ^ k) := by rfl

/-- The subset of $\mathbb{N}$ generated by the Cantor substitution $0 \to 000, 1 \to 101$
(`sparse.tex`, Example 2.12, lines 407–415). -/
def cantorSubSet : Set ℕ := ⋃ k : ℕ, (cantorSubStage k : Set ℕ)
theorem cantorSubSet_def : cantorSubSet = ⋃ k : ℕ, (cantorSubStage k : Set ℕ) := by rfl
@[simp]
theorem mem_cantorSubSet_iff {n : ℕ} :
    n ∈ cantorSubSet ↔ ∃ k : ℕ, n ∈ cantorSubStage k := by simp [cantorSubSet]
private theorem zero_mem_cantorSubStage (k : ℕ) : 0 ∈ cantorSubStage k := by
  induction k with | zero => simp [cantorSubStage] | succ k ih => exact Finset.mem_union_left _ ih
private theorem cantorSubStage_mono {j k : ℕ} (hjk : j ≤ k) :
    cantorSubStage j ⊆ cantorSubStage k := by
  induction hjk with
  | refl => exact Subset.rfl
  | @step m _ ih => exact ih.trans Finset.subset_union_left
private theorem lt_three_pow_of_mem_cantorSubStage {k n : ℕ} (hn : n ∈ cantorSubStage k) :
    n < 3 ^ k := by
  induction k generalizing n with
  | zero => rw [cantorSubStage_zero, Finset.mem_singleton] at hn; omega
  | succ k ih =>
    rw [cantorSubStage_succ, Finset.mem_union, Finset.mem_image] at hn
    rcases hn with h1 | ⟨m, hm, rfl⟩
    · have := ih h1
      have : 3 ^ k < 3 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k); omega
    · have := ih hm; rw [pow_succ']; omega
private theorem two_mul_three_pow_mem_cantorSubStage (k : ℕ) :
    2 * 3 ^ k ∈ cantorSubStage (k + 1) := by
  rw [cantorSubStage_succ, Finset.mem_union, Finset.mem_image]
  exact Or.inr ⟨0, zero_mem_cantorSubStage k, by omega⟩
private theorem two_mul_three_pow_add_mem_cantorSubStage {m k : ℕ} (hmk : m < k) :
    2 * 3 ^ k + 2 * 3 ^ m ∈ cantorSubStage (k + 1) := by
  rw [cantorSubStage_succ, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨2 * 3 ^ m,
    cantorSubStage_mono (Nat.succ_le_of_lt hmk) (two_mul_three_pow_mem_cantorSubStage m),
    by omega⟩
private theorem mem_cantorSubStage_cases {m n : ℕ} (hm : n ∈ cantorSubStage m) :
    n = 0 ∨ ∃ k : ℕ, 2 * 3 ^ k ≤ n ∧ n < 3 ^ (k + 1) := by
  induction m generalizing n with
  | zero => rw [cantorSubStage_zero, Finset.mem_singleton] at hm; exact Or.inl hm
  | succ k ih =>
    rw [cantorSubStage_succ, Finset.mem_union, Finset.mem_image] at hm
    rcases hm with h1 | ⟨a, ha, rfl⟩
    · exact ih h1
    · have ha_lt : a < 3 ^ k := lt_three_pow_of_mem_cantorSubStage ha
      exact Or.inr ⟨k, by omega, by rw [pow_succ']; omega⟩

/-- **Example 2.12** (`\label{cantor}`, `sparse.tex:407–415`): The Cantor substitution set
`cantorSubSet : Set ℕ` is finitely sparse. -/
theorem isFinitelySparse_cantorSubSet : IsFinitelySparse cantorSubSet := by
  refine isFinitelySparse_of_three_pow_shells Subtype.val (fun M ↦ ?_)
    ⟨⟨0, mem_cantorSubSet_iff.mpr ⟨0, zero_mem_cantorSubStage 0⟩⟩, rfl⟩
    (fun k ↦ ⟨⟨2 * 3 ^ k,
      mem_cantorSubSet_iff.mpr ⟨k + 1, two_mul_three_pow_mem_cantorSubStage k⟩⟩, rfl⟩)
    (fun x ↦ let ⟨m, hm⟩ := mem_cantorSubSet_iff.mp x.2; mem_cantorSubStage_cases hm)
    (fun x y ↦ ?_)
  · exact ((Finset.finite_toSet (Finset.Icc 0 M)).preimage Subtype.val_injective.injOn).subset
      fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hx⟩)
  · rw [Subtype.dist_eq, Nat.dist_eq, abs_sub_comm]; exact le_abs_self _
private theorem cantorSubSet_bounded_distant_pairs :
    ∀ A ≥ (0 : ℝ), ∃ B : ℝ, ∀ R : ℝ, ∃ x y : cantorSubSet,
      R ≤ dist x ⟨0, mem_cantorSubSet_iff.mpr ⟨0, zero_mem_cantorSubStage 0⟩⟩ ∧
      R ≤ dist y ⟨0, mem_cantorSubSet_iff.mpr ⟨0, zero_mem_cantorSubStage 0⟩⟩ ∧
      2 * A < dist x y ∧ dist x y ≤ B := by
  let x₀ : cantorSubSet := ⟨0, mem_cantorSubSet_iff.mpr ⟨0, zero_mem_cantorSubStage 0⟩⟩
  intro A hA0; let m : ℕ := Nat.ceil A + 1; refine ⟨((2 * 3 ^ m : ℕ) : ℝ), fun R ↦ ?_⟩
  let k : ℕ := m + Nat.ceil (max R 0) + 1; have hmk : m < k := by omega
  let x : cantorSubSet :=
    ⟨2 * 3 ^ k, mem_cantorSubSet_iff.mpr ⟨k + 1, two_mul_three_pow_mem_cantorSubStage k⟩⟩
  let y : cantorSubSet :=
    ⟨2 * 3 ^ k + 2 * 3 ^ m,
      mem_cantorSubSet_iff.mpr ⟨k + 1, two_mul_three_pow_add_mem_cantorSubStage hmk⟩⟩
  have hdist_xy : dist x y = ((2 * 3 ^ m : ℕ) : ℝ) := by
    rw [Subtype.dist_eq, Nat.dist_eq]; dsimp [x, y]; push_cast
    have hsub : (2 : ℝ) * 3 ^ k - (2 * 3 ^ k + 2 * 3 ^ m) = -((2 : ℝ) * 3 ^ m) := by ring
    rw [hsub, abs_neg, abs_of_pos (by positivity)]
  have hm_gt : A < (3 ^ m : ℝ) := by
    have h1 : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
    have h2 : Nat.ceil A < 3 ^ m :=
      (by omega : Nat.ceil A < m).trans (Nat.lt_pow_self (by norm_num))
    linarith [show (Nat.ceil A : ℝ) < (3 ^ m : ℝ) by exact_mod_cast h2]
  have hk_ge : R ≤ ((2 * 3 ^ k : ℕ) : ℝ) := by
    have h1 : max R 0 ≤ (Nat.ceil (max R 0) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (max R 0) ≤ 2 * 3 ^ k := by
      have : k < 3 ^ k := Nat.lt_pow_self (by norm_num); omega
    linarith [le_max_left R 0, show (Nat.ceil (max R 0) : ℝ) ≤ ((2 * 3 ^ k : ℕ) : ℝ) by
      exact_mod_cast h2]
  refine ⟨x, y, ?_, ?_, by rw [hdist_xy]; push_cast; linarith, hdist_xy.le⟩
  · rw [Subtype.dist_eq, Nat.dist_eq]; dsimp [x, x₀]
    rw [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]; exact hk_ge
  · rw [Subtype.dist_eq, Nat.dist_eq]; dsimp [y, x₀]
    rw [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hk_ge.trans (by exact_mod_cast Nat.le_add_right (2 * 3 ^ k) (2 * 3 ^ m))

/-- **Example 2.12** (`\label{cantor}`, `sparse.tex:407–415`): The Cantor substitution set
`cantorSubSet : Set ℕ` is not quasi-sparse. -/
theorem not_isQuasiSparse_cantorSubSet : ¬IsQuasiSparse cantorSubSet :=
  not_isQuasiSparse_of_bounded_distant_pairs
    ⟨0, mem_cantorSubSet_iff.mpr ⟨0, zero_mem_cantorSubStage 0⟩⟩
    cantorSubSet_bounded_distant_pairs

/-- Stage $k$ finite set $S_k \subset \mathbb{N} \times \mathbb{N}$ of the two-dimensional
Sierpiński substitution (`sparse.tex`, Example 2.13, lines 417–423). -/
def sierpinskiSubStage : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0, 0)}
  | k + 1 =>
      sierpinskiSubStage k ∪
      (sierpinskiSubStage k).image (fun p ↦ (p.1 + 2 * 3 ^ k, p.2)) ∪
      (sierpinskiSubStage k).image (fun p ↦ (p.1, p.2 + 2 * 3 ^ k)) ∪
      (sierpinskiSubStage k).image (fun p ↦ (p.1 + 2 * 3 ^ k, p.2 + 2 * 3 ^ k))
theorem sierpinskiSubStage_zero : sierpinskiSubStage 0 = {(0, 0)} := by rfl
theorem sierpinskiSubStage_succ (k : ℕ) : sierpinskiSubStage (k + 1) =
      sierpinskiSubStage k ∪
      (sierpinskiSubStage k).image (fun p ↦ (p.1 + 2 * 3 ^ k, p.2)) ∪
      (sierpinskiSubStage k).image (fun p ↦ (p.1, p.2 + 2 * 3 ^ k)) ∪
      (sierpinskiSubStage k).image (fun p ↦ (p.1 + 2 * 3 ^ k, p.2 + 2 * 3 ^ k)) := by rfl

/-- The subset of $\mathbb{N} \times \mathbb{N}$ generated by the two-dimensional Sierpiński
substitution (`sparse.tex`, Example 2.13, lines 417–423). -/
def sierpinskiSubSet : Set (ℕ × ℕ) := ⋃ k : ℕ, (sierpinskiSubStage k : Set (ℕ × ℕ))
theorem sierpinskiSubSet_def :
    sierpinskiSubSet = ⋃ k : ℕ, (sierpinskiSubStage k : Set (ℕ × ℕ)) := by rfl
@[simp]
theorem mem_sierpinskiSubSet_iff {p : ℕ × ℕ} :
    p ∈ sierpinskiSubSet ↔ ∃ k : ℕ, p ∈ sierpinskiSubStage k := by simp [sierpinskiSubSet]
private theorem cantor_mem_sierpinskiSubStage {k n : ℕ} (hn : n ∈ cantorSubStage k) :
    (n, 0) ∈ sierpinskiSubStage k := by
  induction k generalizing n with
  | zero =>
    rw [cantorSubStage_zero, Finset.mem_singleton] at hn; subst hn; simp [sierpinskiSubStage]
  | succ k ih =>
    rw [cantorSubStage_succ, Finset.mem_union, Finset.mem_image] at hn
    rw [sierpinskiSubStage_succ]
    rcases hn with h1 | ⟨m, hm, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (ih h1)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(m, 0), ih hm, rfl⟩)))
private theorem cantor_mem_sierpinskiSubSet {n : ℕ} (hn : n ∈ cantorSubSet) :
    (n, 0) ∈ sierpinskiSubSet :=
  let ⟨k, hk⟩ := mem_cantorSubSet_iff.mp hn
  mem_sierpinskiSubSet_iff.mpr ⟨k, cantor_mem_sierpinskiSubStage hk⟩
private theorem lt_three_pow_of_mem_sierpinskiSubStage {k : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ sierpinskiSubStage k) : p.1 < 3 ^ k ∧ p.2 < 3 ^ k := by
  induction k generalizing p with
  | zero => rw [sierpinskiSubStage_zero, Finset.mem_singleton] at hp; subst hp; simp
  | succ k ih =>
    rw [sierpinskiSubStage_succ] at hp; simp only [Finset.mem_union, Finset.mem_image] at hp
    have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
    rcases hp with ((h1 | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    all_goals first | (obtain ⟨_, _⟩ := ih h1; omega) | (obtain ⟨_, _⟩ := ih hq; omega)
private theorem mem_sierpinskiSubStage_cases {m : ℕ} {p : ℕ × ℕ}
    (hm : p ∈ sierpinskiSubStage m) :
    max p.1 p.2 = 0 ∨ ∃ k : ℕ, 2 * 3 ^ k ≤ max p.1 p.2 ∧ max p.1 p.2 < 3 ^ (k + 1) := by
  induction m generalizing p with
  | zero => rw [sierpinskiSubStage_zero, Finset.mem_singleton] at hm; subst hm; exact Or.inl rfl
  | succ k ih =>
    rw [sierpinskiSubStage_succ] at hm; simp only [Finset.mem_union, Finset.mem_image] at hm
    have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
    rcases hm with ((h1 | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · exact ih h1
    · obtain ⟨_, _⟩ := lt_three_pow_of_mem_sierpinskiSubStage hq
      exact Or.inr ⟨k, le_trans (by omega) (le_max_left _ _), max_lt (by omega) (by omega)⟩
    · obtain ⟨_, _⟩ := lt_three_pow_of_mem_sierpinskiSubStage hq
      exact Or.inr ⟨k, le_trans (by omega) (le_max_right _ _), max_lt (by omega) (by omega)⟩
    · obtain ⟨_, _⟩ := lt_three_pow_of_mem_sierpinskiSubStage hq
      exact Or.inr ⟨k, le_trans (by omega) (le_max_left _ _), max_lt (by omega) (by omega)⟩

/-- **Example 2.13** (`\label{sierpinski}`, `sparse.tex:417–423`): The Sierpiński substitution set
`sierpinskiSubSet : Set (ℕ × ℕ)` is finitely sparse. -/
theorem isFinitelySparse_sierpinskiSubSet : IsFinitelySparse sierpinskiSubSet := by
  refine isFinitelySparse_of_three_pow_shells (fun x ↦ max x.1.1 x.1.2) (fun M ↦ ?_)
    ⟨⟨(0, 0), cantor_mem_sierpinskiSubSet
      (mem_cantorSubSet_iff.mpr ⟨0, zero_mem_cantorSubStage 0⟩)⟩, rfl⟩
    (fun k ↦ ⟨⟨(2 * 3 ^ k, 0), cantor_mem_sierpinskiSubSet
      (mem_cantorSubSet_iff.mpr ⟨k + 1, two_mul_three_pow_mem_cantorSubStage k⟩)⟩,
      max_eq_left (Nat.zero_le _)⟩)
    (fun x ↦ let ⟨m, hm⟩ := mem_sierpinskiSubSet_iff.mp x.2; mem_sierpinskiSubStage_cases hm)
    (fun x y ↦ ?_)
  · let B : Finset (ℕ × ℕ) := Finset.Icc 0 M ×ˢ Finset.Icc 0 M
    refine ((Finset.finite_toSet B).preimage Subtype.val_injective.injOn).subset fun x hx ↦ ?_
    simp only [B, mem_preimage, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Nat.zero_le,
      true_and]
    exact ⟨(le_max_left _ _).trans hx, (le_max_right _ _).trans hx⟩
  · rw [Subtype.dist_eq, Prod.dist_eq, Nat.dist_eq, Nat.dist_eq]
    rcases le_total y.1.1 y.1.2 with hle | hge
    · rw [max_eq_right hle, abs_sub_comm (x.1.2 : ℝ)]
      have h1 : (x.1.2 : ℝ) ≤ ((max x.1.1 x.1.2 : ℕ) : ℝ) := by
        exact_mod_cast le_max_right x.1.1 x.1.2
      exact (sub_le_sub_left h1 _).trans ((le_abs_self _).trans (le_max_right _ _))
    · rw [max_eq_left hge, abs_sub_comm (x.1.1 : ℝ)]
      have h1 : (x.1.1 : ℝ) ≤ ((max x.1.1 x.1.2 : ℕ) : ℝ) := by
        exact_mod_cast le_max_left x.1.1 x.1.2
      exact (sub_le_sub_left h1 _).trans ((le_abs_self _).trans (le_max_left _ _))

/-- **Example 2.13** (`\label{sierpinski}`, `sparse.tex:417–423`): The Sierpiński substitution set
`sierpinskiSubSet : Set (ℕ × ℕ)` is not quasi-sparse. -/
theorem not_isQuasiSparse_sierpinskiSubSet : ¬IsQuasiSparse sierpinskiSubSet := by
  let ι : cantorSubSet → sierpinskiSubSet := fun u ↦ ⟨(u.1, 0), cantor_mem_sierpinskiSubSet u.2⟩
  have hι_dist : ∀ u v : cantorSubSet, dist (ι u) (ι v) = dist u v := fun u v ↦ by
    rw [Subtype.dist_eq, Subtype.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  let u₀ : cantorSubSet := ⟨0, mem_cantorSubSet_iff.mpr ⟨0, zero_mem_cantorSubStage 0⟩⟩
  refine not_isQuasiSparse_of_bounded_distant_pairs (ι u₀) fun A hA0 ↦ ?_
  obtain ⟨B, hB⟩ := cantorSubSet_bounded_distant_pairs A hA0; refine ⟨B, fun R ↦ ?_⟩
  obtain ⟨x, y, hx, hy, hgt, hle⟩ := hB R
  exact ⟨ι x, ι y, by rwa [hι_dist x u₀], by rwa [hι_dist y u₀], by rwa [hι_dist x y],
    by rwa [hι_dist x y]⟩

end Papers.arxiv_2606_12202
