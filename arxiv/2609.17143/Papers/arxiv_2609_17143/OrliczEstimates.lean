module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanuš Kameník, "On certain fine
   properties of sequence spaces" (metadata: "On Certian Fine Properties of Sequence Spaces"),
   arXiv:2609.17143 (2026-09-15; no version suffix supplied), https://arxiv.org/abs/2609.17143.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17143.LorentzZygmund
public import Papers.arxiv_2609_17143.OrliczSpaces

import PaperLib.Data.EReal.ENNReal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Count

/-!
# Relations Between Orlicz and Lorentz–Zygmund Sequence Spaces: Section 6 Estimates

Formalizes Section 6 Lemmas 6.1–6.4 (`body.tex:903-1072`), the diagonal `ℓ^{p,p;α}`–`ℓ^A`
membership bridge for Theorem 6.5, and Discrepancies #2–#3 for Hanuš Kameník,
*On certain fine properties of sequence spaces* (`arXiv:2609.17143`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_17143.IsTopLZParam`,
  `Papers.arxiv_2609_17143.lorentzZygmund_eq_top_of_isTopLZParam`,
  `Papers.arxiv_2609_17143.lorentzZygmund_coincides_iff`:
  coincidence and separation criterion for Lorentz–Zygmund spaces (`ℓ^{p,q;α} = ℓ^{r,s;β}`).
* `Papers.arxiv_2609_17143.young_exp_log_ineq_of_le_one`,
  `Papers.arxiv_2609_17143.lemma6_2_counterexample_concrete`,
  `Papers.arxiv_2609_17143.lemma6_2_fails_of_one_lt`,
  `Papers.arxiv_2609_17143.young_exp_log_ineq_repaired`:
  exponential–logarithmic Young-type inequality, Discrepancy #2 refutations, and repaired bound.
* `Papers.arxiv_2609_17143.zygmundSummand`,
  `Papers.arxiv_2609_17143.lemma6_3_counterexample`,
  `Papers.arxiv_2609_17143.tsum_pow_mul_log_iff_tsum_zygmundSummand`,
  `Papers.arxiv_2609_17143.tsum_pow_mul_log_iff_tsum_zygmundSummand_of_le_one`:
  Zygmund modular sum comparison, Discrepancy #3 counterexample, and repaired equivalence.
* `Papers.arxiv_2609_17143.lorentzZygmund_top_top_lt_top_iff_orlicz`,
  `Papers.arxiv_2609_17143.lorentzZygmund_diag_lt_top_iff_orlicz`:
  membership equivalences for exponential and Zygmund Orlicz sequence spaces.

## Source correspondence

* Section 6 (`body.tex:903-937`): Lemma 6.1.
* Section 6 (`body.tex:943-948`): Lemma 6.2.
* Section 6 (`body.tex:950-1041`): Lemma 6.3.
* Section 6 (`body.tex:1043-1072`): Lemma 6.4 and diagonal bridge
  (`body.tex:1088-1093, 1111`).

## Formalization Notes

* **Discrepancy #2** (`body.tex:943-948`): The unscaled inequality
  `a * b ≤ exp(a^(1/λ)) + b * (1 + log b)^λ` holds for `0 < λ ≤ 1` but fails for every `λ > 1`
  (`lemma6_2_counterexample_concrete`, `lemma6_2_fails_of_one_lt`), repaired by
  `young_exp_log_ineq_repaired`.
* **Discrepancy #3** (`body.tex:950-959`): The equivalence between
  `∑ (a*_n)^p (1 + log(n + 1))^λ < ∞` and `∑ zygmundSummand p λ (a*_n) < ∞` fails at constant
  `a_n = e` (`lemma6_3_counterexample`), repaired under `a*_0 < e`
  (`tsum_pow_mul_log_iff_tsum_zygmundSummand`).
-/

public noncomputable section

namespace Papers.arxiv_2609_17143

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Shared series-tail, rearrangement, and Orlicz-ball utilities -/

private lemma tsum_succ_eq {f : ℕ → ℝ≥0∞} (hf : f 0 = 0) : (∑' n, f (n + 1)) = ∑' n, f n := by
  conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable, hf, zero_add]
private lemma powLogTerm_zero_succ (b : ℝ) (n : ℕ) :
    powLogTerm 0 b (n + 1) = ENNReal.ofReal ((1 + Real.log ((n : ℝ) + 1)) ^ b) := by
  rw [powLogTerm_of_pos _ _ (Nat.succ_pos n), Real.rpow_zero, one_mul]; push_cast; rfl

private lemma tsum_lt_top_of_eventually_le {f g : ℕ → ℝ≥0∞} (N : ℕ) (hfg : ∀ n, N ≤ n → f n ≤ g n)
    (hf : ∀ n < N, f n < ∞) (hg : (∑' n : ℕ, g n) < ∞) : (∑' n : ℕ, f n) < ∞ := by
  refine ((tsum_le_tsum (g := fun n ↦ (if n < N then f n else 0) + g n) fun n ↦ if hn : n < N
    then by simp [hn] else by simp [hn, hfg n (not_lt.1 hn)]).trans_eq tsum_add).trans_lt
    (ENNReal.add_lt_top.2 ⟨?_, hg⟩)
  rw [tsum_eq_sum (s := Finset.range N) fun _ hn ↦
    ite_eq_right_iff.mpr fun h' ↦ absurd (Finset.mem_range.2 h') hn]
  exact ENNReal.sum_lt_top.2 fun n hn ↦ by have h := Finset.mem_range.1 hn; simpa [h] using hf n h
private lemma tsum_eq_top_of_eventually_eq {f g : ℕ → ℝ≥0∞} (N : ℕ) (hfg : ∀ n, N ≤ n → f n = g n)
    (hg_fin : ∀ n < N, g n < ∞) (hg : (∑' n : ℕ, g n) = ∞) : (∑' n : ℕ, f n) = ∞ := by_contra
  fun hne ↦ (tsum_lt_top_of_eventually_le N (fun n hn ↦ (hfg n hn).ge) hg_fin
    (lt_top_iff_ne_top.2 hne)).ne hg
private lemma lt_top_of_mul_lt_top_left {a x : ℝ≥0∞} (ha : a ≠ 0) (h : a * x < ∞) : x < ∞ :=
  (ENNReal.mul_lt_top_iff.1 h).elim (·.2) (·.elim (absurd · ha) (· ▸ ENNReal.zero_lt_top))
private lemma inv_toReal_pos {x : ℝ≥0∞} (hx0 : 0 < x) (hxtop : x < ∞) : 0 < (x⁻¹).toReal :=
  ENNReal.toReal_inv x ▸ inv_pos.2 (ENNReal.toReal_pos hx0.ne' hxtop.ne)
private lemma rearrSeq_coe_of_antitone {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hanti : Antitone f)
    (n : ℕ) : rearrSeq (fun k ↦ ((f k : ℝ) : EReal)) n = ENNReal.ofReal (f n) := by
  simpa using congrArg EReal.toENNReal (rearrSeq_of_antitone (fun k ↦ EReal.coe_nonneg.2 (hf k))
    (fun _ _ hij ↦ EReal.coe_le_coe_iff.2 (hanti hij)) n)
private lemma seqLuxemburgNorm_rearrMeasSeq {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    (a : MeasurableSeq) : seqLuxemburgNorm A (rearrMeasSeq a) = seqLuxemburgNorm A a :=
  (isRearrangementInvariant_iff.1 (seqLuxemburgNorm_isRearrangementInvariant hA))
    (distFn_rearrMeasSeq a)

/-! ### Equality and separation of Lorentz–Zygmund spaces -/

/-- Parameter predicate characterizing the `ℓ^{∞,q;α}` regimes that coincide with `ℓ^∞`:
either `p = ∞, q < ∞, α < -1/q` or `p = ∞, q = ∞, α ≤ 0`. -/
def IsTopLZParam (p q : ℝ≥0∞) (α : ℝ) : Prop :=
  (p = ∞ ∧ q < ∞ ∧ α < -((q⁻¹).toReal)) ∨ (p = ∞ ∧ q = ∞ ∧ α ≤ 0)

/-- Definitional unfolding of `IsTopLZParam`. -/
theorem isTopLZParam_def (p q : ℝ≥0∞) (α : ℝ) : IsTopLZParam p q α =
    ((p = ∞ ∧ q < ∞ ∧ α < -((q⁻¹).toReal)) ∨ (p = ∞ ∧ q = ∞ ∧ α ≤ 0)) := (rfl)

/-- Equivalence characterization of `IsTopLZParam`. -/
@[simp, grind =]
theorem isTopLZParam_iff {p q : ℝ≥0∞} {α : ℝ} : IsTopLZParam p q α ↔
    (p = ∞ ∧ q < ∞ ∧ α < -((q⁻¹).toReal)) ∨ (p = ∞ ∧ q = ∞ ∧ α ≤ 0) := Iff.rfl

/-- Whenever `IsTopLZParam p q α` holds (with `0 < q`), `ℓ^{p,q;α}` coincides with `ℓ^∞`. -/
theorem lorentzZygmund_eq_top_of_isTopLZParam {p q : ℝ≥0∞} (hq : 0 < q) {α : ℝ}
    (h : IsTopLZParam p q α) : SeqCoincides (lorentzZygmundNorm p q α) (seqELpNorm ∞) := by
  have hp : 0 < p := by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ENNReal.zero_lt_top
  refine (ri_qbss_coincides_top_iff (lorentzZygmundNorm_isQuasiBanachSeqNorm hp hq α)
    (lorentzZygmundNorm_isRearrangementInvariant p q α)).2 ?_
  rcases h with ⟨rfl, hqtop, hα⟩ | ⟨rfl, rfl, hα⟩
  exacts [fundamentalSeq_lorentzZygmundNorm_top_lt hq hqtop hα,
    fundamentalSeq_lorentzZygmundNorm_top_top_nonpos hα]

private lemma tendsto_one_add_log_nat_est : Tendsto (fun n : ℕ ↦ 1 + Real.log n) atTop atTop :=
  (tendsto_const_nhds.add_atTop Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
private lemma tendsto_iterLog_atTop {v : ℝ} (hv : 0 < v) :
    Tendsto (fun n : ℕ ↦ (1 + Real.log (1 + Real.log n)) ^ v) atTop atTop :=
  (tendsto_rpow_atTop hv).comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop
    (Real.tendsto_log_atTop.comp tendsto_one_add_log_nat_est))

private lemma tendsto_pow_mul_one_add_log_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ a * (1 + Real.log x) ^ b) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop (half_pos ha)).const_mul_atTop
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-|b|)))
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    (isLittleO_log_rpow_rpow_atTop |b| (half_pos ha)).bound zero_lt_one] with x hx hb
  have hx1 := (Real.one_le_exp zero_le_one).trans hx; have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hb
  have hpow : (2 : ℝ) ^ (-|b|) * x ^ (-(a / 2)) ≤ (1 + Real.log x) ^ b := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (one_add_log_ge_one hx1) (neg_abs_le _))
    rw [Real.rpow_neg zero_le_two, Real.rpow_neg hx0.le, ← mul_inv, Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (one_add_log_pos hx1) _) ((Real.rpow_le_rpow
      (one_add_log_pos hx1).le (by linarith) (abs_nonneg _)).trans ((Real.mul_rpow (by norm_num)
      (by linarith)).trans_le (mul_le_mul_of_nonneg_left hb (by positivity))))
  exact (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx0.le a)).trans_eq'
    (by rw [mul_left_comm, ← Real.rpow_add hx0]; ring_nf)

private lemma not_seqLe_of_ratio_tendsto {u v : ℕ → ℝ≥0∞} {f g : ℕ → ℝ}
    (hu : ∀ n, 1 ≤ n → u n = ENNReal.ofReal (f n)) (hv : ∀ n, 1 ≤ n → v n = ENNReal.ofReal (g n))
    (hg : ∀ n, 1 ≤ n → 0 < g n) (hlim : Tendsto (fun n ↦ f n / g n) atTop atTop) :
    ¬ SeqLe u v := fun hle ↦ by
  obtain ⟨C, _, hC⟩ := seqLe_iff.1 hle
  obtain ⟨N, hN⟩ := (hlim.eventually (eventually_gt_atTop (C : ℝ))).exists_forall_of_atTop
  have h1 := le_max_left 1 N; have hC_enn := hC _ h1
  rw [hu _ h1, hv _ h1, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at hC_enn
  exact ((lt_div_iff₀ (hg _ h1)).1 (hN _ (le_max_right 1 N))).not_ge
    ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (hg _ h1).le)).1 hC_enn)

private def iterLogTerm (c : ℝ) (n : ℕ) : ℝ≥0∞ :=
  if n = 0 then 0 else ENNReal.ofReal ((1 + Real.log (1 + Real.log n)) ^ c)
private lemma iterLogTerm_of_pos (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    iterLogTerm c n = ENNReal.ofReal ((1 + Real.log (1 + Real.log n)) ^ c) := by
  simp [iterLogTerm, Nat.ne_of_gt hn]

private lemma powLogTerm_not_seqLe {a b c d : ℝ} (h : c < a ∨ (c = a ∧ d < b)) :
    ¬ SeqLe (powLogTerm a b) (powLogTerm c d) := by
  refine not_seqLe_of_ratio_tendsto (fun _ hn ↦ powLogTerm_of_pos a b hn)
    (fun _ hn ↦ powLogTerm_of_pos c d hn) (fun _ hn ↦ mul_pos (Real.rpow_pos_of_pos
    (Nat.cast_pos.2 hn) _) (Real.rpow_pos_of_pos (one_add_log_pos (Nat.one_le_cast.2 hn)) _)) ?_
  rcases h with hca | ⟨rfl, hdb⟩
  · exact ((tendsto_pow_mul_one_add_log_atTop (sub_pos.2 hca) (b - d)).comp
      tendsto_natCast_atTop_atTop).congr' (eventually_atTop.2 ⟨1, fun _ hn ↦ by
        simp [mul_div_mul_comm, ← Real.rpow_sub (Nat.cast_pos.2 hn),
          ← Real.rpow_sub (one_add_log_pos (Nat.one_le_cast.2 hn))]⟩)
  · exact ((tendsto_rpow_atTop (sub_pos.2 hdb)).comp tendsto_one_add_log_nat_est).congr'
      (eventually_atTop.2 ⟨1, fun _ hn ↦ by
        simp [mul_div_mul_left _ _ (Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _).ne',
          ← Real.rpow_sub (one_add_log_pos (Nat.one_le_cast.2 hn))]⟩)

private lemma powLogTerm_eq_of_seqApprox {a b c d : ℝ}
    (h : SeqApprox (powLogTerm a b) (powLogTerm c d)) : a = c ∧ b = d :=
  have h' := seqApprox_iff.1 h
  have hac : a = c := by_contra fun hn ↦ (lt_or_gt_of_ne hn).elim (fun t ↦ powLogTerm_not_seqLe
    (Or.inl t) h'.2) (fun t ↦ powLogTerm_not_seqLe (Or.inl t) h'.1)
  ⟨hac, by_contra fun hn ↦ (lt_or_gt_of_ne hn).elim (fun t ↦ powLogTerm_not_seqLe
    (Or.inr ⟨hac, t⟩) h'.2) (fun t ↦ powLogTerm_not_seqLe (Or.inr ⟨hac.symm, t⟩) h'.1)⟩
private lemma iterLogTerm_eq_of_seqApprox {c d : ℝ}
    (h : SeqApprox (iterLogTerm c) (iterLogTerm d)) : c = d :=
  have hnot {u v : ℝ} (huv : u < v) : ¬ SeqLe (iterLogTerm v) (iterLogTerm u) :=
    not_seqLe_of_ratio_tendsto (fun _ hn ↦ iterLogTerm_of_pos v hn) (fun _ hn ↦
      iterLogTerm_of_pos u hn) (fun _ hn ↦ Real.rpow_pos_of_pos (one_add_log_one_add_log_pos
      (Nat.one_le_cast.2 hn)) _) ((tendsto_iterLog_atTop (sub_pos.2 huv)).congr'
      (eventually_atTop.2 ⟨1, fun _ hn ↦ by
        simp [← Real.rpow_sub (one_add_log_one_add_log_pos (Nat.one_le_cast.2 hn))]⟩))
  by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
    (fun hlt ↦ hnot hlt (seqApprox_iff.1 h).2) (fun hgt ↦ hnot hgt (seqApprox_iff.1 h).1)
private lemma not_seqApprox_one_of_tendsto {u : ℕ → ℝ≥0∞} {f : ℕ → ℝ}
    (hu : ∀ n, 1 ≤ n → u n = ENNReal.ofReal (f n)) (hlim : Tendsto f atTop atTop) :
    ¬ SeqApprox u (fun _ ↦ 1) := fun h ↦ not_seqLe_of_ratio_tendsto hu (fun _ _ ↦ by simp)
  (fun _ _ ↦ zero_lt_one) (hlim.congr fun _ ↦ by rw [div_one]) (seqApprox_iff.1 h).1
private lemma not_coincides_of_witness {N₁ N₂ : MeasurableSeq → ℝ≥0∞} (hco : SeqCoincides N₁ N₂)
    (a : MeasurableSeq) (h1 : N₁ a < ∞) (h2 : N₂ a = ∞) : False :=
  let ⟨_, _, hC⟩ := normLe_iff.1 (seqEmbedsInto_iff.1 (seqCoincides_iff.1 hco).1)
  (lt_of_le_of_lt (hC a) (ENNReal.mul_lt_top ENNReal.coe_lt_top h1)).ne h2

private lemma not_coincides_same_p_alpha {p : ℝ≥0∞} (hp0 : 0 < p) (hptop : p < ∞)
    {q s : ℝ≥0∞} (hq0 : 0 < q) (hs0 : 0 < s) (hsq : s < q) (α : ℝ) :
    ¬ SeqCoincides (lorentzZygmundNorm p q α) (lorentzZygmundNorm p s α) := by
  intro hco; have hstop : s < ∞ := hsq.trans_le le_top
  obtain ⟨u, hu_lo, hu_hi⟩ := exists_between (sub_lt_sub_right (neg_lt_neg
    (ENNReal.toReal_strict_mono (ENNReal.inv_ne_top.2 hs0.ne') (ENNReal.inv_lt_inv.2 hsq))) α)
  obtain ⟨N, hN1, hanti⟩ := powLogTerm_eventually_anti (neg_neg_of_pos (inv_toReal_pos hp0 hptop)) u
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-((p⁻¹).toReal)) * (1 + Real.log k) ^ u
  let a : MeasurableSeq := fun n ↦ ((f (max (n + 1) N) : ℝ) : EReal)
  have hf_pos {k} (hk : 1 ≤ k) : 0 < f k := mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 hk) _)
    (Real.rpow_pos_of_pos (one_add_log_pos (Nat.one_le_cast.2 hk)) _)
  have hrearr (n) : rearrSeq a n = ENNReal.ofReal (f (max (n + 1) N)) := rearrSeq_coe_of_antitone
    (fun k ↦ (hf_pos (hN1.trans (le_max_right _ _))).le) (fun i j hij ↦ by
      have hi := le_max_right (i + 1) N; have hj := le_max_right (j + 1) N
      have hle := hanti hi (max_le (by omega) hj); rwa [powLogTerm_of_pos _ _ (hN1.trans hi),
        powLogTerm_of_pos _ _ (hN1.trans hj),
        ENNReal.ofReal_le_ofReal_iff (hf_pos (hN1.trans hi)).le] at hle) n
  have htail (n) (hn : N ≤ n) : rearrSeq a n = powLogTerm (-((p⁻¹).toReal)) u (n + 1) :=
    (hrearr n).trans (by rw [show max (n + 1) N = n + 1 by omega, powLogTerm_of_pos _ _ (by omega)])
  have hterm (r) (hr0 : 0 < r) (hrtop : r < ∞) {n} (hn : N ≤ n) : (rearrSeq a n *
      lzWeight p r α n) ^ r.toReal = powLogTerm (-1) (r.toReal * (u + α)) (n + 1) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (ENNReal.toReal_pos hr0.ne' hrtop.ne).le, htail n hn,
      powLogTerm_rpow _ _ r.toReal (Nat.succ_pos n), lzWeight_rpow_toReal hr0.ne' hrtop.ne,
      ← powLogTerm_mul]; congr 2 <;> ring
  have hq_fin : lorentzZygmundNorm p q α a < ∞ := by
    rcases eq_or_lt_of_le (le_top : q ≤ ∞) with rfl | hqtop
    · rw [lorentzZygmundNorm_top]; simp only [ENNReal.inv_top, ENNReal.toReal_zero, neg_zero,
        zero_sub] at hu_hi
      refine (iSup_le fun n ↦ (lt_or_ge n N).elim (fun hn ↦ (Finset.le_sup (f := fun k ↦
        rearrSeq a k * lzWeight p ∞ α k) (Finset.mem_range.2 hn)).trans le_add_self) fun hn ↦ by
          rw [htail n hn, lzWeight_eq_powLogTerm, ENNReal.inv_top, ENNReal.toReal_zero, sub_zero,
            ← powLogTerm_mul, neg_add_cancel, powLogTerm_zero_succ]
          exact (ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos
            (one_add_log_nat_ge_one n) (by linarith))).trans le_self_add).trans_lt
        (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, (Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun
          k _ ↦ ENNReal.mul_lt_top (hrearr k ▸ ENNReal.ofReal_lt_top) (lzWeight_lt_top p ∞ α k)⟩)
    · have hqpos := ENNReal.toReal_pos hq0.ne' hqtop.ne; rw [ENNReal.toReal_inv] at hu_hi
      rw [lorentzZygmundNorm_of_lt_top hq0.ne' hqtop.ne]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (tsum_lt_top_of_eventually_le N
        (fun _ hn ↦ (hterm q hq0 hqtop hn).le) (fun n _ ↦ ENNReal.rpow_lt_top_of_nonneg hqpos.le
        (ENNReal.mul_ne_top (hrearr n ▸ ENNReal.ofReal_ne_top) (lzWeight_ne_top p q α n)))
        (tsum_succ_eq (powLogTerm_zero _ _) ▸ powLogTerm_tsum_lt_top (Or.inr ⟨rfl, by
          simpa [hqpos.ne'] using mul_lt_mul_of_pos_left (by linarith : u + α < -(q.toReal)⁻¹)
            hqpos⟩))).ne
  refine not_coincides_of_witness hco a hq_fin ?_
  have hspos := ENNReal.toReal_pos hs0.ne' hstop.ne; rw [ENNReal.toReal_inv] at hu_lo
  rw [lorentzZygmundNorm_of_lt_top hs0.ne' hstop.ne, tsum_eq_top_of_eventually_eq N
    (fun _ hn ↦ hterm s hs0 hstop hn) (fun n _ ↦ (powLogTerm_ne_top _ _ (n + 1)).lt_top)
    (tsum_succ_eq (powLogTerm_zero _ _) ▸ powLogTerm_tsum_eq_top (Or.inr ⟨rfl, by
      simpa [hspos.ne'] using (mul_lt_mul_of_pos_left (by linarith : -(s.toReal)⁻¹ < u + α)
        hspos).le⟩)), ENNReal.top_rpow_of_pos (by positivity)]

private lemma not_coincides_top_pos_add {q s : ℝ≥0∞} (hq0 : 0 < q) (hs0 : 0 < s) (hsq : s < q)
    {α β : ℝ} (heq : α + (q⁻¹).toReal = β + (s⁻¹).toReal) (hτ_pos : 0 < α + (q⁻¹).toReal) :
    ¬ SeqCoincides (lorentzZygmundNorm ∞ q α) (lorentzZygmundNorm ∞ s β) := by
  intro hco; have hstop : s < ∞ := hsq.trans_le le_top
  obtain ⟨v, hv_lo, hv_hi⟩ := exists_between (neg_lt_neg (ENNReal.toReal_strict_mono
    (ENNReal.inv_ne_top.2 hs0.ne') (ENNReal.inv_lt_inv.2 hsq)))
  have hv_neg : v ≤ 0 := by linarith [ENNReal.toReal_nonneg (a := q⁻¹)]
  let τ : ℝ := α + (q⁻¹).toReal; let f : ℕ → ℝ := fun n ↦
    (1 + Real.log ((n : ℝ) + 1)) ^ (-τ) * (1 + Real.log (1 + Real.log ((n : ℝ) + 1))) ^ v
  let a : MeasurableSeq := fun n ↦ ((f n : ℝ) : EReal)
  have hf_pos (n) : 0 < f n := mul_pos (Real.rpow_pos_of_pos (one_add_log_nat_pos n) _)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_add_log_one_add_log_nat_ge_one n)) _)
  have hrearr (n) : rearrSeq a n = ENNReal.ofReal (f n) := rearrSeq_coe_of_antitone
    (fun k ↦ (hf_pos k).le) (fun i j hij ↦ by
      have hl := add_le_add_right (Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hij : (i : ℝ) + 1 ≤ j + 1)) 1
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (one_add_log_nat_pos i) hl (by linarith))
        (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (one_add_log_one_add_log_nat_ge_one i))
          (add_le_add_right (Real.log_le_log (one_add_log_nat_pos i) hl) 1) hv_neg)
        (Real.rpow_nonneg (zero_le_one.trans (one_add_log_one_add_log_nat_ge_one j)) _)
        (Real.rpow_nonneg (one_add_log_nat_pos i).le _)) n
  have hiter_eq (r) (hr0 : 0 < r) (hrtop : r < ∞) (γ : ℝ) (hτ : γ - τ = -((r⁻¹).toReal)) (n) :
      (rearrSeq a n * lzWeight ∞ r γ n) ^ r.toReal = iteratedLogTerm (r.toReal * v) (n + 1) := by
    have hrpos := ENNReal.toReal_pos hr0.ne' hrtop.ne; have hL1 := one_add_log_nat_pos n
    have h2 := zero_lt_one.trans_le (one_add_log_one_add_log_nat_ge_one n)
    let L := 1 + Real.log ((n : ℝ) + 1)
    have hmul_eq : f n * (((n : ℝ) + 1) ^ (-((r⁻¹).toReal)) * L ^ γ) =
        (((n : ℝ) + 1) * L) ^ (-((r⁻¹).toReal)) * (1 + Real.log L) ^ v := by
      dsimp [f, L]; rw [Real.mul_rpow (by positivity) hL1.le,
        show -((r⁻¹).toReal) = -τ + γ by linarith, Real.rpow_add hL1]; ring
    rw [hrearr n, lzWeight_apply, ENNReal.inv_top, ENNReal.toReal_zero, zero_sub,
      ← ENNReal.ofReal_mul (hf_pos n).le, ENNReal.ofReal_rpow_of_pos (mul_pos (hf_pos n)
        (mul_pos (by positivity) (Real.rpow_pos_of_pos hL1 _))),
      iteratedLogTerm_of_pos _ (Nat.succ_pos n)]; congr 1; push_cast
    rw [hmul_eq, Real.mul_rpow (by positivity) (Real.rpow_nonneg h2.le _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul h2.le, ENNReal.toReal_inv, neg_mul,
      inv_mul_cancel₀ hrpos.ne', Real.rpow_neg_one, mul_inv, mul_comm v]
  have hq_fin : lorentzZygmundNorm ∞ q α a < ∞ := by
    rcases eq_or_lt_of_le (le_top : q ≤ ∞) with rfl | hqtop
    · rw [lorentzZygmundNorm_top]; refine (iSup_le fun n ↦ ?_).trans_lt ENNReal.one_lt_top
      rw [hrearr n, lzWeight_eq_powLogTerm, ENNReal.inv_top, ENNReal.toReal_zero, sub_zero,
        powLogTerm_zero_succ, ← ENNReal.ofReal_mul (hf_pos n).le, show f n * (1 + Real.log
        ((n : ℝ) + 1)) ^ α = (1 + Real.log (1 + Real.log ((n : ℝ) + 1))) ^ v by
          dsimp [f, τ]; rw [ENNReal.inv_top, ENNReal.toReal_zero, add_zero, mul_right_comm,
            ← Real.rpow_add (one_add_log_nat_pos n), neg_add_cancel, Real.rpow_zero, one_mul]]
      exact ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos
        (one_add_log_one_add_log_nat_ge_one n) hv_neg)
    · have hqpos := ENNReal.toReal_pos hq0.ne' hqtop.ne
      rw [lorentzZygmundNorm_of_lt_top hq0.ne' hqtop.ne, tsum_congr fun n ↦
        hiter_eq q hq0 hqtop α (by dsimp [τ]; ring) n, tsum_succ_eq (iteratedLogTerm_zero _)]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (iteratedLog_tsum_lt_top_of_lt_neg_one
        (v := q.toReal * v) (by
          simpa [ENNReal.toReal_inv, hqpos.ne'] using mul_lt_mul_of_pos_left hv_hi hqpos)).ne
  refine not_coincides_of_witness hco a hq_fin ?_
  have hspos := ENNReal.toReal_pos hs0.ne' hstop.ne
  rw [lorentzZygmundNorm_of_lt_top hs0.ne' hstop.ne, tsum_congr fun n ↦
    hiter_eq s hs0 hstop β (by linarith [heq]) n, tsum_succ_eq (iteratedLogTerm_zero _),
    iteratedLog_tsum_eq_top_of_ge_neg_one (v := s.toReal * v) (by
      simpa [ENNReal.toReal_inv, hspos.ne'] using (mul_lt_mul_of_pos_left
        (by simpa [ENNReal.toReal_inv] using hv_lo : -(s.toReal)⁻¹ < v) hspos).le),
    ENNReal.top_rpow_of_pos (by positivity)]

private lemma not_seqApprox_one_log_rpow {r : ℝ} (hr : 0 < r) :
    ¬ SeqApprox (fun n ↦ powLogTerm 0 r n) (fun _ ↦ 1) :=
  not_seqApprox_one_of_tendsto (f := fun n : ℕ ↦ (1 + Real.log n) ^ r)
    (fun _ hn ↦ by rw [powLogTerm_of_pos _ _ hn, Real.rpow_zero, one_mul])
    ((tendsto_rpow_atTop hr).comp tendsto_one_add_log_nat_est)

private lemma isTopLZParam_of_fundamentalSeq_approx_one {x y : ℝ≥0∞} {γ : ℝ} (hx : 0 < x)
    (hy : 0 < y) (h1 : SeqApprox (fundamentalSeq (lorentzZygmundNorm x y γ)) (fun _ ↦ 1)) :
    IsTopLZParam x y γ := by
  rcases eq_or_lt_of_le (le_top : x ≤ ∞) with rfl | hxtop
  · rcases eq_or_lt_of_le (le_top : y ≤ ∞) with rfl | hytop
    · rcases le_or_gt γ 0 with hle | hgt
      exacts [Or.inr ⟨rfl, rfl, hle⟩, (not_seqApprox_one_log_rpow hgt
        ((fundamentalSeq_lorentzZygmundNorm_top_top_pos hgt).symm.trans h1)).elim]
    · rcases lt_trichotomy γ (-((y⁻¹).toReal)) with hlt | heq | hgt
      exacts [Or.inl ⟨rfl, hytop, hlt⟩, (not_seqApprox_one_of_tendsto (fun _ hn ↦
        iterLogTerm_of_pos (-γ) hn) (tendsto_iterLog_atTop (by
          rw [heq, neg_neg]; exact inv_toReal_pos hy hytop))
        ((fundamentalSeq_lorentzZygmundNorm_top_eq hy hytop heq).symm.trans h1)).elim,
        (not_seqApprox_one_log_rpow (by linarith)
        ((fundamentalSeq_lorentzZygmundNorm_top_gt hy hytop hgt).symm.trans h1)).elim]
  · exact (not_seqApprox_one_of_tendsto (fun _ hn ↦ powLogTerm_of_pos _ _ hn)
      ((tendsto_pow_mul_one_add_log_atTop (inv_toReal_pos hx hxtop) γ).comp
      tendsto_natCast_atTop_atTop) ((fundamentalSeq_lorentzZygmundNorm_lt_top hx hxtop hy γ
      ).symm.trans h1)).elim

private lemma not_top_coincides_iff_step {p r q s : ℝ≥0∞} (hp : 0 < p) (hr : 0 < r) (hq : 0 < q)
    (hs : 0 < s) (α β : ℝ)
    (hco : SeqCoincides (lorentzZygmundNorm p q α) (lorentzZygmundNorm r s β))
    (hnottop : ¬ (IsTopLZParam p q α ∧ IsTopLZParam r s β)) :
    (p = r ∧ 0 < p ∧ p < ∞ ∧ α = β) ∨
      (p = ∞ ∧ r = ∞ ∧ α + (q⁻¹).toReal = β + (s⁻¹).toReal ∧ 0 < α + (q⁻¹).toReal) ∨
      (p = ∞ ∧ r = ∞ ∧ q = s ∧ α = β) := by
  let F x y γ := fundamentalSeq (lorentzZygmundNorm x y γ)
  have happrox : SeqApprox (F p q α) (F r s β) := hco.fundamentalSeq_approx
  have htop_approx {x y : ℝ≥0∞} (hy : 0 < y) {γ : ℝ} (hD : IsTopLZParam x y γ) :
      SeqApprox (F x y γ) (fun _ ↦ 1) := by
    rcases hD with ⟨rfl, hytop, hγ⟩ | ⟨rfl, rfl, hγ⟩
    exacts [fundamentalSeq_lorentzZygmundNorm_top_lt hy hytop hγ,
      fundamentalSeq_lorentzZygmundNorm_top_top_nonpos hγ]
  have htop_eq {y : ℝ≥0∞} {γ : ℝ} (hy : 0 < y) (h : y < ∞ ∧ γ = -((y⁻¹).toReal)) :=
    fundamentalSeq_lorentzZygmundNorm_top_eq hy h.1 h.2
  have hp_notD : ¬ IsTopLZParam p q α := fun hP ↦ hnottop ⟨hP,
    isTopLZParam_of_fundamentalSeq_approx_one hr hs (happrox.symm.trans (htop_approx hq hP))⟩
  have hr_notD : ¬ IsTopLZParam r s β := fun hR ↦ hnottop
    ⟨isTopLZParam_of_fundamentalSeq_approx_one hp hq (happrox.trans (htop_approx hs hR)), hR⟩
  have hB {y : ℝ≥0∞} {γ : ℝ} (hy : 0 < y) (hnD : ¬ IsTopLZParam ∞ y γ) (hnC : ¬ (y < ∞ ∧
      γ = -((y⁻¹).toReal))) : SeqApprox (F ∞ y γ) (fun n ↦ powLogTerm 0 (γ + (y⁻¹).toReal) n) ∧
      0 < γ + (y⁻¹).toReal := by
    rcases eq_or_lt_of_le (le_top : y ≤ ∞) with rfl | hytop
    · rcases le_or_gt γ 0 with hle | hgt; · exact (hnD (Or.inr ⟨rfl, rfl, hle⟩)).elim
      simp only [ENNReal.inv_top, ENNReal.toReal_zero, add_zero]
      exact ⟨fundamentalSeq_lorentzZygmundNorm_top_top_pos hgt, hgt⟩
    · rcases lt_trichotomy γ (-((y⁻¹).toReal)) with hlt | heq | hgt
      exacts [(hnD (Or.inl ⟨rfl, hytop, hlt⟩)).elim, (hnC ⟨hytop, heq⟩).elim,
        ⟨fundamentalSeq_lorentzZygmundNorm_top_gt hy hytop hgt, by linarith⟩]
  have hcross {x y z : ℝ≥0∞} {γ δ : ℝ} (hx : 0 < x) (hxtop : x < ∞) (hy : 0 < y) (hz : 0 < z)
      (hzD : ¬ IsTopLZParam ∞ z δ) (hap : SeqApprox (F x y γ) (F ∞ z δ)) : False := by
    have hx_inv := inv_toReal_pos hx hxtop
    have h1 := (fundamentalSeq_lorentzZygmundNorm_lt_top hx hxtop hy γ).symm.trans hap
    by_cases hzC : z < ∞ ∧ δ = -((z⁻¹).toReal)
    · have hle : SeqLe (iterLogTerm (-δ)) (powLogTerm 0 (-δ)) := seqLe_iff.2 ⟨1, zero_lt_one,
        fun n hn ↦ by
          rw [ENNReal.coe_one, one_mul, iterLogTerm_of_pos _ hn, powLogTerm_of_pos _ _ hn,
            Real.rpow_zero, one_mul]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (one_add_log_one_add_log_pos
            (Nat.one_le_cast.2 hn)).le (by linarith [Real.log_le_sub_one_of_pos (one_add_log_pos
            (Nat.one_le_cast.2 hn))]) (by rw [hzC.2, neg_neg]; exact ENNReal.toReal_nonneg))⟩
      exact powLogTerm_not_seqLe (Or.inl hx_inv)
        ((seqApprox_iff.1 (h1.trans (htop_eq hz hzC))).1.trans hle)
    · exact powLogTerm_not_seqLe (Or.inl hx_inv) (seqApprox_iff.1 (h1.trans (hB hz hzD hzC).1)).1
  have hlog_iter {τ γ : ℝ} (hτ : 0 < τ) (h : SeqApprox (powLogTerm 0 τ) (iterLogTerm γ)) :
      False := not_seqLe_of_ratio_tendsto (fun _ hn ↦ powLogTerm_of_pos 0 τ hn)
    (fun _ hn ↦ iterLogTerm_of_pos γ hn) (fun _ hn ↦ Real.rpow_pos_of_pos
    (one_add_log_one_add_log_pos (Nat.one_le_cast.2 hn)) γ) (((tendsto_pow_mul_one_add_log_atTop
    hτ (-γ)).comp tendsto_one_add_log_nat_est).congr' (eventually_atTop.2 ⟨1, fun _ hn ↦ by
      simp [div_eq_mul_inv, ← Real.rpow_neg (one_add_log_one_add_log_pos
        (Nat.one_le_cast.2 hn)).le]⟩)) (seqApprox_iff.1 h).1
  rcases eq_or_lt_of_le (le_top : p ≤ ∞) with rfl | hptop <;>
    rcases eq_or_lt_of_le (le_top : r ≤ ∞) with rfl | hrtop
  · by_cases hpC : q < ∞ ∧ α = -((q⁻¹).toReal) <;> by_cases hrC : s < ∞ ∧ β = -((s⁻¹).toReal)
    · have hαβ : -α = -β :=
        iterLogTerm_eq_of_seqApprox ((htop_eq hq hpC).symm.trans (happrox.trans (htop_eq hs hrC)))
      have h1 : q = s := (ENNReal.toReal_eq_toReal_iff' hpC.1.ne hrC.1.ne).1 (by
        rw [← inv_inj, ← ENNReal.toReal_inv, ← ENNReal.toReal_inv]; linarith [hpC.2, hrC.2])
      exact Or.inr (Or.inr ⟨rfl, rfl, h1, by linarith⟩)
    · obtain ⟨hB', hτ⟩ := hB hs hr_notD hrC
      exact (hlog_iter hτ (hB'.symm.trans (happrox.symm.trans (htop_eq hq hpC)))).elim
    · obtain ⟨hB', hτ⟩ := hB hq hp_notD hpC
      exact (hlog_iter hτ (hB'.symm.trans (happrox.trans (htop_eq hs hrC)))).elim
    · obtain ⟨hBq, hτq⟩ := hB hq hp_notD hpC; exact Or.inr (Or.inl ⟨rfl, rfl,
        (powLogTerm_eq_of_seqApprox (hBq.symm.trans (happrox.trans (hB hs hr_notD hrC).1))).2,
        hτq⟩)
  · exact (hcross hr hrtop hs hq hp_notD happrox.symm).elim
  · exact (hcross hp hptop hq hs hr_notD happrox).elim
  · obtain ⟨hinv, hαβ⟩ := powLogTerm_eq_of_seqApprox ((fundamentalSeq_lorentzZygmundNorm_lt_top hp
      hptop hq α).symm.trans (happrox.trans
        (fundamentalSeq_lorentzZygmundNorm_lt_top hr hrtop hs β)))
    exact Or.inl ⟨(ENNReal.toReal_eq_toReal_iff' hptop.ne hrtop.ne).1 (by
      rwa [← inv_inj, ← ENNReal.toReal_inv, ← ENNReal.toReal_inv]), hp, hptop, hαβ⟩

/-- For `p, r, q, s ∈ (0, ∞]` and `α, β ∈ ℝ`, `ℓ^{p,q;α} = ℓ^{r,s;β}` iff `(p, q, α) = (r, s, β)`
or both triples satisfy `IsTopLZParam` (in which case both equal `ℓ^∞`). -/
theorem lorentzZygmund_coincides_iff {p r q s : ℝ≥0∞} (hp : 0 < p) (hr : 0 < r) (hq : 0 < q)
    (hs : 0 < s) (α β : ℝ) :
    SeqCoincides (lorentzZygmundNorm p q α) (lorentzZygmundNorm r s β) ↔
      (p = r ∧ q = s ∧ α = β) ∨ (IsTopLZParam p q α ∧ IsTopLZParam r s β) := by
  refine ⟨fun hco ↦ by_contra fun hnot ↦ ?_, ?_⟩
  · obtain ⟨hnot1, hnot2⟩ := not_or.1 hnot
    rcases not_top_coincides_iff_step hp hr hq hs α β hco hnot2 with
      ⟨rfl, hp0, hptop, rfl⟩ | ⟨rfl, rfl, heq, hτ⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rcases lt_or_gt_of_ne (fun h ↦ hnot1 ⟨rfl, h, rfl⟩ : q ≠ s) with hlt | hgt
      exacts [not_coincides_same_p_alpha hp0 hptop hs hq hlt α hco.symm,
        not_coincides_same_p_alpha hp0 hptop hq hs hgt α hco]
    · rcases lt_or_gt_of_ne (fun h ↦ by subst h; exact hnot1 ⟨rfl, rfl, by linarith⟩ : q ≠ s)
        with hlt | hgt
      exacts [not_coincides_top_pos_add hs hq hlt heq.symm (by linarith) hco.symm,
        not_coincides_top_pos_add hq hs hgt heq hτ hco]
    · exact hnot1 ⟨rfl, rfl, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨hP, hR⟩)
    exacts [SeqCoincides.refl _, (lorentzZygmund_eq_top_of_isTopLZParam hq hP).trans
      (lorentzZygmund_eq_top_of_isTopLZParam hs hR).symm]

/-! ### Lemma 6.2 (`body.tex:943-948`) and Discrepancy #2 -/

/-- Exponential–logarithmic Young-type inequality for `0 < λ ≤ 1`: for `a, b > 1` and
`0 < λ ≤ 1`, `a b ≤ exp(a^{1/λ}) + b (1 + log b)^λ`. -/
theorem young_exp_log_ineq_of_le_one {a b lam : ℝ} (ha : 1 < a) (hb : 1 < b) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) :
    a * b ≤ Real.exp (a ^ (1 / lam)) + b * (1 + Real.log b) ^ lam := by
  let x : ℝ := a ^ (1 / lam); let y : ℝ := 1 + Real.log b
  have hx1 : 1 < x := Real.one_lt_rpow ha (one_div_pos.2 hlam0)
  have hy1 : 1 < y := by linarith [Real.log_pos hb]
  have hx_eq : x ^ lam = a := by dsimp [x]; rw [one_div, Real.rpow_inv_rpow (by linarith) hlam0.ne']
  rcases le_or_gt x y with hxy | hyx
  · exact ((mul_le_mul_of_nonneg_right (hx_eq ▸ Real.rpow_le_rpow (by linarith) hxy hlam0.le)
      (by linarith)).trans_eq (mul_comm _ _)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  · have hd (t : ℝ) (ht : 1 ≤ t) :=
      (Real.hasDerivAt_rpow_const (p := lam) (Or.inl (by linarith))).sub (hasDerivAt_id t)
    have hdiff : x ^ lam - x ≤ y ^ lam - y := (antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) (fun t ht ↦ (hd t
        (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hd t ht.le).deriv]
        nlinarith [Real.rpow_le_one_of_one_le_of_nonpos ht.le (by linarith : lam - 1 ≤ 0)])
      (mem_Ici.2 hy1.le) (mem_Ici.2 hx1.le) hyx.le
    have hmul : (x ^ lam - y ^ lam) * b ≤ Real.exp x := (mul_le_mul_of_nonneg_right (by
      linarith [Real.add_one_le_exp (x - y + 1)] : x ^ lam - y ^ lam ≤ Real.exp (x - y + 1))
      (by linarith)).trans_eq (by
      rw [← Real.exp_log (by linarith : 0 < b), ← Real.exp_add]; congr 1; dsimp [y]; ring)
    linarith [show a * b = (x ^ lam - y ^ lam) * b + b * y ^ lam by rw [← hx_eq]; ring]

/-- Concrete counterexample showing the unscaled exponential–logarithmic Young inequality fails
when `λ > 1`: at `λ = 10`, `a = 3^{10}`, `b = 2`, `exp(3) + 2 (1 + log 2)^{10} < a b`. -/
theorem lemma6_2_counterexample_concrete :
    let lam : ℝ := 10
    let a : ℝ := (3 : ℝ) ^ 10
    let b : ℝ := 2
    1 < a ∧ 1 < b ∧ Real.exp (a ^ (1 / lam)) + b * (1 + Real.log b) ^ lam < a * b := by
  intro lam a b; refine ⟨by norm_num [a], by norm_num [b], ?_⟩
  have hexp3 : Real.exp 3 ≤ 64 := by
    have h := Real.add_one_le_exp (-1 / 2 : ℝ)
    rw [neg_div, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h; norm_num at h
    rw [show (3 : ℝ) = (6 : ℕ) * (1 / 2 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h 6).trans_eq (by norm_num)
  have hpow2 : b * (1 + Real.log b) ^ lam ≤ 2048 := (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (one_add_log_pos one_le_two).le (by
      dsimp [b]; linarith [Real.log_le_sub_one_of_pos zero_lt_two] : 1 + Real.log b ≤ 2)
    (by norm_num)) zero_le_two).trans_eq (by norm_num)
  rw [show a ^ (1 / lam) = 3 by
    dsimp [a, lam]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
  dsimp only [a, b]; linarith [show (2112 : ℝ) < (3 : ℝ) ^ 10 * 2 by norm_num]

/-- Universal refutation of the unscaled exponential–logarithmic Young inequality for `λ > 1`:
for every `λ > 1`, there exist `a, b > 1` with `exp(a^{1/λ}) + b (1 + log b)^λ < a b`. -/
theorem lemma6_2_fails_of_one_lt {lam : ℝ} (hlam : 1 < lam) :
    ∃ a b : ℝ, 1 < a ∧ 1 < b ∧ Real.exp (a ^ (1 / lam)) + b * (1 + Real.log b) ^ lam < a * b := by
  have hlam0 := zero_lt_one.trans hlam; obtain ⟨y₀, hy₀⟩ := ((tendsto_rpow_atTop (sub_pos.2 hlam)
    ).eventually (eventually_gt_atTop (Real.exp 2 / lam))).exists_forall_of_atTop
  let y : ℝ := max 2 y₀; have hy2 : 2 ≤ y := le_max_left 2 y₀
  let a : ℝ := (y + 1) ^ lam; let b : ℝ := Real.exp (y - 1)
  refine ⟨a, b, Real.one_lt_rpow (by linarith) hlam0, Real.one_lt_exp_iff.2 (by linarith), ?_⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ lam) (fun t : ℝ ↦ lam * t ^
    (lam - 1)) (by linarith : y < y + 1) (fun t ht ↦ (Real.continuousAt_rpow_const t lam (Or.inl
      (by linarith [ht.1]))).continuousWithinAt) fun t ht ↦
    Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))
  have hdiff_gt : Real.exp 2 < a - y ^ lam := by
    have h1 := ((div_lt_iff₀ hlam0).1 (hy₀ y (le_max_right 2 y₀))).trans_eq (mul_comm _ _)
    have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hξ.1.le
      (sub_pos.2 hlam).le) hlam0.le
    rw [add_sub_cancel_left, div_one] at hslope; dsimp only [a]; linarith
  rw [show a ^ (1 / lam) = y + 1 from one_div lam ▸ Real.rpow_rpow_inv (by linarith) hlam0.ne',
    show Real.exp (y + 1) = Real.exp 2 * b by dsimp [b]; rw [← Real.exp_add]; congr 1; ring,
    show 1 + Real.log b = y by dsimp [b]; rw [Real.log_exp]; ring]
  nlinarith [Real.exp_pos (y - 1)]

/-- Repaired exponential–logarithmic Young inequality valid for all `λ > 0`, `a ≥ 0`, `b ≥ 1`:
`a * b ≤ (2 * λ)^λ * exp(a^{1/λ}) + 2^λ * b * (1 + log b)^λ`. -/
theorem young_exp_log_ineq_repaired {a b lam : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hlam : 0 < lam) :
    a * b ≤
      (2 * lam) ^ lam * Real.exp (a ^ (1 / lam)) + 2 ^ lam * b * (1 + Real.log b) ^ lam := by
  have hb0 := zero_le_one.trans hb; have hlpos := one_add_log_pos hb
  by_cases hle : a ≤ 2 ^ lam * (1 + Real.log b) ^ lam
  · exact ((mul_le_mul_of_nonneg_right hle hb0).trans_eq (by ring)).trans
      (le_add_of_nonneg_left (by positivity))
  · push Not at hle; let x : ℝ := a ^ (1 / lam)
    have hx_pos := Real.rpow_pos_of_pos (lt_of_le_of_lt (by positivity) hle) (1 / lam)
    have h2l : 2 * (1 + Real.log b) < x := (Real.rpow_lt_rpow (by positivity) hle (one_div_pos.2
      hlam)).trans_eq' (by rw [Real.mul_rpow (by positivity) (by positivity), one_div,
        Real.rpow_rpow_inv zero_le_two hlam.ne', Real.rpow_rpow_inv hlpos.le hlam.ne'])
    have hxlam : x ^ lam ≤ (2 * lam) ^ lam * Real.exp (x / 2) := by
      have hpow := Real.rpow_le_rpow (by positivity)
        ((lt_add_one _).le.trans (Real.add_one_le_exp (x / (2 * lam)))) hlam.le
      rw [Real.div_rpow hx_pos.le (by positivity), ← Real.exp_mul,
        show x / (2 * lam) * lam = x / 2 by field_simp [hlam.ne']] at hpow
      exact ((div_le_iff₀ (by positivity)).1 hpow).trans_eq (mul_comm _ _)
    conv_lhs => rw [show a = x ^ lam by dsimp [x]; rw [one_div, Real.rpow_inv_rpow ha hlam.ne']]
    exact ((mul_le_mul hxlam ((Real.exp_log (by linarith : 0 < b)).symm.trans_le
      (Real.exp_le_exp.2 (by linarith : Real.log b ≤ x / 2))) hb0 (by positivity)).trans_eq
      (by rw [mul_assoc, ← Real.exp_add, add_halves])).trans
      (le_add_of_nonneg_right (by positivity))

/-! ### Lemma 6.3 (`body.tex:950-959`) and Discrepancy #3 -/

/-- Zygmund Orlicz summand `x^p (1 - log x)^λ` on `[0, ∞]` (`0` at `0`, `∞` at `∞`). -/
def zygmundSummand (p lam : ℝ) (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = 0 then 0 else if x = ∞ then ∞
  else ENNReal.ofReal (x.toReal ^ p * (1 - Real.log x.toReal) ^ lam)
/-- Definitional unfolding of `zygmundSummand`. -/
theorem zygmundSummand_def (p lam : ℝ) : zygmundSummand p lam = fun x : ℝ≥0∞ ↦
    if x = 0 then 0 else if x = ∞ then ∞
    else ENNReal.ofReal (x.toReal ^ p * (1 - Real.log x.toReal) ^ lam) := (rfl)
/-- Pointwise evaluation of `zygmundSummand`. -/
@[simp, grind =]
theorem zygmundSummand_apply (p lam : ℝ) (x : ℝ≥0∞) : zygmundSummand p lam x =
    if x = 0 then 0 else if x = ∞ then ∞
    else ENNReal.ofReal (x.toReal ^ p * (1 - Real.log x.toReal) ^ lam) := (rfl)
/-- Value of `zygmundSummand` at `0`. -/
theorem zygmundSummand_zero (p lam : ℝ) : zygmundSummand p lam 0 = 0 := by simp
/-- Value of `zygmundSummand` at `∞`. -/
theorem zygmundSummand_top (p lam : ℝ) : zygmundSummand p lam ∞ = ∞ := by simp
/-- Evaluation of `zygmundSummand p lam x` for positive finite `x : ℝ≥0∞`. -/
theorem zygmundSummand_of_pos_lt_top (p lam : ℝ) {x : ℝ≥0∞} (hx0 : x ≠ 0) (hxtop : x ≠ ∞) :
    zygmundSummand p lam x = ENNReal.ofReal (x.toReal ^ p * (1 - Real.log x.toReal) ^ lam) := by
  simp [hx0, hxtop]

/-- Counterexample showing the unguarded Zygmund modular sum equivalence fails at constant
`a_n = e`: for any `p ≥ 1` and `λ > 0`, `∑ zygmundSummand p λ (a*_n) = 0 < ∞` while
`∑ (a*_n)^p (1 + log(n + 1))^λ = ∞`. -/
theorem lemma6_3_counterexample {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam) :
    let a : MeasurableSeq := fun _ ↦ ((Real.exp 1 : ℝ) : EReal)
    (∑' n : ℕ, zygmundSummand p lam (rearrSeq a n)) < ∞ ∧
      (∑' n : ℕ, (rearrSeq a n) ^ p * powLogTerm 0 lam (n + 1)) = ∞ := by
  intro a; have hrearr (n) : rearrSeq a n = ENNReal.ofReal (Real.exp 1) :=
    rearrSeq_coe_of_antitone (fun _ ↦ (Real.exp_pos 1).le) (fun _ _ _ ↦ le_rfl) n
  have hzero : (∑' n, zygmundSummand p lam (rearrSeq a n)) = 0 := tsum_eq_zero_iff.2 fun n ↦ by
    rw [hrearr n, zygmundSummand_of_pos_lt_top p lam (ENNReal.ofReal_pos.2 (Real.exp_pos 1)).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (Real.exp_pos 1).le, Real.log_exp, sub_self,
      Real.zero_rpow hlam.ne', mul_zero, ENNReal.ofReal_zero]
  refine ⟨hzero.symm ▸ ENNReal.zero_lt_top, top_unique <| (ENNReal.tsum_const_eq_top_of_ne_zero
    (α := ℕ) (c := (1 : ℝ≥0∞)) one_ne_zero).symm.trans_le (tsum_le_tsum fun n ↦
    (one_mul (1 : ℝ≥0∞)).symm.trans_le (mul_le_mul' ((ENNReal.one_rpow p).symm.trans_le
      (ENNReal.rpow_le_rpow (hrearr n ▸ ENNReal.one_le_ofReal.2 (Real.one_le_exp zero_le_one))
        (zero_le_one.trans hp))) (powLogTerm_zero_succ lam n ▸
      ENNReal.one_le_ofReal.2 (Real.one_le_rpow (one_add_log_nat_ge_one n) hlam.le))))⟩

private lemma dyadic_interval_one_add_log_bound (lam : ℝ) (hlam : 0 ≤ lam) {m M : ℕ}
    (hM : m ≤ M) :
    ((M - m : ℕ) : ℝ) * (1 + Real.log ((M - m : ℕ) : ℝ)) ^ lam ≤
      (2 * (3 : ℝ) ^ lam) * ∑ n ∈ Finset.Ico m M, (1 + Real.log ((n : ℝ) + 1)) ^ lam := by
  rcases eq_or_lt_of_le hM with rfl | hmM; · simp
  have hm1 : (1 : ℝ) ≤ (M - m : ℕ) := by exact_mod_cast (by omega : 1 ≤ M - m)
  let lo := if M + 1 ≤ 2 * (m + 1) then m else M / 2
  have hlo : m ≤ lo := by dsimp [lo]; split_ifs <;> omega
  have hle {n} (hn : n ∈ Finset.Ico lo M) : M - m ≤ 3 * (n + 1) := by
    have := (Finset.mem_Ico.1 hn).1; dsimp [lo] at this; split_ifs at this <;> omega
  have hcard : M - m ≤ 2 * (M - lo) := by dsimp [lo]; split_ifs <;> omega
  have hsum := Finset.sum_le_sum fun n (hn : n ∈ Finset.Ico lo M) ↦ (Real.rpow_le_rpow
    (one_add_log_pos hm1).le (by
      have h1 := (Real.log_le_log (by linarith) (by exact_mod_cast hle hn :
        ((M - m : ℕ) : ℝ) ≤ 3 * ((n : ℝ) + 1))).trans_eq (Real.log_mul (by norm_num)
        (by positivity))
      nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3),
        Real.log_nonneg (by linarith : 1 ≤ (n : ℝ) + 1)] :
      1 + Real.log ((M - m : ℕ) : ℝ) ≤ 3 * (1 + Real.log ((n : ℝ) + 1))) hlam).trans_eq
    (Real.mul_rpow (by norm_num) (one_add_log_nat_pos n).le)
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  exact ((mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : ((M - m : ℕ) : ℝ) ≤
    2 * ((M - lo : ℕ) : ℝ)) (Real.rpow_nonneg (one_add_log_pos hm1).le _)).trans_eq
    (mul_assoc _ _ _)).trans ((mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hlo) fun _ _ _ ↦
        Real.rpow_nonneg (one_add_log_nat_pos _).le _) (by positivity))) zero_le_two).trans_eq
    (mul_assoc _ _ _).symm)

private lemma toReal_rearrSeq_lt_exp_one {a : MeasurableSeq}
    (ha : rearrSeq a 0 < ENNReal.ofReal (Real.exp 1)) (n : ℕ) :
    (rearrSeq a n).toReal < Real.exp 1 :=
  (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top ((antitone_rearrSeq a
    (Nat.zero_le n)).trans_lt ha)).trans_eq (ENNReal.toReal_ofReal (Real.exp_pos 1).le)

private lemma tsum_pow_mul_log_lt_of_zygmund {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    {a : MeasurableSeq} (ha : rearrSeq a 0 < ENNReal.ofReal (Real.exp 1))
    (hsum : (∑' n : ℕ, zygmundSummand p lam (rearrSeq a n)) < ∞) :
    (∑' n : ℕ, (rearrSeq a n) ^ p * powLogTerm 0 lam (n + 1)) < ∞ := by
  have hp0 := zero_lt_one.trans_le hp; have ha0_top := ha.trans ENNReal.ofReal_lt_top
  have han_top (n : ℕ) := (antitone_rearrSeq a (Nat.zero_le n)).trans_lt ha0_top
  let δ : ℝ := 1 - Real.log (max 1 (rearrSeq a 0).toReal)
  have hδ : 0 < δ := sub_pos.2 ((Real.log_lt_log (zero_lt_one.trans_le (le_max_left _ _))
    (max_lt (Real.one_lt_exp_iff.2 zero_lt_one) (toReal_rearrSeq_lt_exp_one ha 0))).trans_eq
    (Real.log_exp 1))
  let K : ℝ := (∑' n : ℕ, zygmundSummand p lam (rearrSeq a n)).toReal / δ ^ lam + 1
  have hbound (n : ℕ) : ((n : ℝ) + 1) * (rearrSeq a n).toReal ^ p ≤ K := by
    rcases eq_or_ne (rearrSeq a n) 0 with hn0 | hn_pos
    · rw [hn0, ENNReal.toReal_zero, Real.zero_rpow hp0.ne', mul_zero]; positivity
    have hsr := (Finset.sum_le_sum fun k (hk : k ∈ Finset.range (n + 1)) ↦ show
        ENNReal.ofReal ((rearrSeq a n).toReal ^ p * δ ^ lam) ≤
          zygmundSummand p lam (rearrSeq a k) from by
      have hk_le := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hk_pos := ((pos_iff_ne_zero.2 hn_pos).trans_le (antitone_rearrSeq a hk_le)).ne'
      rw [zygmundSummand_of_pos_lt_top p lam hk_pos (han_top k).ne]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul (Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_mono (han_top k).ne (antitone_rearrSeq a hk_le)) hp0.le) (Real.rpow_le_rpow
        hδ.le (sub_le_sub_left (Real.log_le_log (ENNReal.toReal_pos hk_pos (han_top k).ne)
        ((ENNReal.toReal_mono ha0_top.ne (antitone_rearrSeq a (Nat.zero_le k))).trans
        (le_max_right 1 _))) 1) hlam.le) (by positivity) (by positivity))).trans (sum_le_tsum _)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_assoc] at hsr
    have hr := (ENNReal.toReal_mono hsum.ne hsr).trans_eq' (ENNReal.toReal_ofReal (by positivity))
    push_cast at hr; linarith [(le_div_iff₀ (Real.rpow_pos_of_pos hδ lam)).2 hr]
  obtain ⟨N₁, hN₁⟩ := ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    (tendsto_add_atTop_nat 1))).eventually (eventually_ge_atTop (2 * Real.log K))
    ).exists_forall_of_atTop; let c : ℝ := (2 * p)⁻¹ ^ lam
  refine lt_top_of_mul_lt_top_left (ENNReal.ofReal_pos.2 (by positivity : 0 < c)).ne'
    (ENNReal.tsum_mul_left ▸ tsum_lt_top_of_eventually_le N₁ (fun n hn ↦ ?_) (fun n _ ↦
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg
      hp0.le (han_top n).ne) (powLogTerm_ne_top _ _ (n + 1)).lt_top)) hsum)
  rcases eq_or_ne (rearrSeq a n) 0 with hn0 | hn_pos
  · rw [hn0, ENNReal.zero_rpow_of_pos hp0, zero_mul, mul_zero, zygmundSummand_zero]
  have han_pos := ENNReal.toReal_pos hn_pos (han_top n).ne
  have h1 := Real.log_le_log (by positivity) (hbound n)
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos han_pos _).ne',
    Real.log_rpow han_pos] at h1
  have hdiff : (1 + Real.log ((n : ℝ) + 1)) / (2 * p) ≤ 1 - Real.log (rearrSeq a n).toReal :=
    (div_le_iff₀ (by positivity : 0 < 2 * p)).2 (by
      have hT : 2 * Real.log K ≤ Real.log ((n : ℝ) + 1) := by simpa using hN₁ n hn
      linarith [show (1 - Real.log (rearrSeq a n).toReal) * (2 * p) =
        2 * p - 2 * (p * Real.log (rearrSeq a n).toReal) by ring])
  have hrpow_le : c * (1 + Real.log ((n : ℝ) + 1)) ^ lam ≤
      (1 - Real.log (rearrSeq a n).toReal) ^ lam := (Real.rpow_le_rpow (div_nonneg
    (one_add_log_nat_pos n).le (by positivity)) hdiff hlam.le).trans_eq' (by dsimp [c]; rw [
      div_eq_inv_mul, Real.mul_rpow (by positivity) (one_add_log_nat_pos n).le])
  rw [zygmundSummand_of_pos_lt_top p lam hn_pos (han_top n).ne, powLogTerm_zero_succ]
  conv_lhs => rw [← ENNReal.ofReal_toReal (han_top n).ne, ENNReal.ofReal_rpow_of_pos han_pos]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hrpow_le (by positivity)).trans_eq'
    (by ring))

private lemma tsum_zygmund_lt_of_pow_mul_log {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    {a : MeasurableSeq} (ha : rearrSeq a 0 < ENNReal.ofReal (Real.exp 1))
    (hsum : (∑' n : ℕ, (rearrSeq a n) ^ p * powLogTerm 0 lam (n + 1)) < ∞) :
    (∑' n : ℕ, zygmundSummand p lam (rearrSeq a n)) < ∞ := by
  have hp0 := zero_lt_one.trans_le hp; have ha0_top := ha.trans ENNReal.ofReal_lt_top
  have han_top (n : ℕ) := (antitone_rearrSeq a (Nat.zero_le n)).trans_lt ha0_top
  let Z n := zygmundSummand p lam (rearrSeq a n)
  let P n := (rearrSeq a n) ^ p * powLogTerm 0 lam (n + 1)
  have hZ_fin (n : ℕ) : Z n < ∞ := show zygmundSummand p lam (rearrSeq a n) < ∞ from
    (eq_or_ne (rearrSeq a n) 0).elim
      (fun h0 ↦ by rw [h0, zygmundSummand_zero]; exact ENNReal.zero_lt_top)
      fun h0 ↦ (zygmundSummand_of_pos_lt_top p lam h0 (han_top n).ne).symm ▸ ENNReal.ofReal_lt_top
  by_cases hzero : ∃ m : ℕ, rearrSeq a m = 0
  · obtain ⟨m, hm⟩ := hzero; exact tsum_lt_top_of_eventually_le m (g := fun _ ↦ 0) (fun n hn ↦ by
      rw [nonpos_iff_eq_zero.1 ((antitone_rearrSeq a hn).trans_eq hm), zygmundSummand_zero])
      (fun n _ ↦ hZ_fin n) (by simp)
  · push Not at hzero; have han_pos (n : ℕ) := ENNReal.toReal_pos (hzero n) (han_top n).ne
    have hsumm : Summable (fun n : ℕ ↦ (rearrSeq a n).toReal ^ p) := (ENNReal.summable_toReal
      ((tsum_le_tsum fun n ↦ le_mul_of_one_le_right zero_le (powLogTerm_zero_succ lam n ▸
        ENNReal.one_le_ofReal.2 (Real.one_le_rpow (one_add_log_nat_ge_one n)
          hlam.le))).trans_lt hsum).ne).congr fun n ↦ (ENNReal.toReal_rpow _ _).symm
    have hex (k : ℕ) : ∃ n : ℕ, (rearrSeq a n).toReal ≤ Real.exp (-(k : ℝ) / p) :=
      let ⟨n, hn⟩ := (hsumm.tendsto_atTop_zero.eventually
        (eventually_le_nhds (Real.exp_pos (-(k : ℝ))))).exists
      ⟨n, (Real.rpow_le_rpow_iff (han_pos n).le (Real.exp_pos _).le hp0).1 (hn.trans_eq (by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, div_mul_cancel₀ _ hp0.ne']))⟩
    let idx : ℕ → ℕ := fun k ↦ Nat.find (hex k); have hidx_spec (k) := Nat.find_spec (hex k)
    have hidx_mono : Monotone idx := fun i j hij ↦ Nat.find_min' (hex i) ((hidx_spec j).trans
      (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.2 hij)) hp0.le)))
    have hidx_tendsto : Tendsto idx atTop atTop := tendsto_atTop_atTop.2 fun M ↦
      let ⟨k, hk⟩ := ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        tendsto_natCast_atTop_atTop)).eventually (eventually_lt_nhds (Real.rpow_pos_of_pos
        (han_pos M) p))).exists
      ⟨k, fun j hjk ↦ by_contra fun hlt ↦ hk.not_ge (((Real.rpow_le_rpow (han_pos M).le
        ((ENNReal.toReal_mono (han_top _).ne (antitone_rearrSeq a (not_le.1 hlt).le)).trans
        (hidx_spec j)) hp0.le).trans_eq (by rw [← Real.exp_mul, div_mul_cancel₀ _ hp0.ne'])).trans
        (Real.exp_le_exp.2 (neg_le_neg (Nat.cast_le.2 hjk))))⟩
    let C₁ : ℝ := (3 : ℝ) ^ lam * (2 : ℝ) ^ lam * (2 * lam) ^ lam
    let C₂ : ℝ := (3 : ℝ) ^ lam * (2 : ℝ) ^ lam * 2 ^ lam * (2 * (3 : ℝ) ^ lam * Real.exp 1)
    let E k := ENNReal.ofReal (C₁ * Real.exp (-((k : ℝ) / 2)))
    have hblock (k : ℕ) (hk : 1 ≤ k) : let I := Finset.Ico (idx k) (idx (k + 1))
        ∑ n ∈ I, Z n ≤ E k + ENNReal.ofReal C₂ * ∑ n ∈ I, P n := by
      intro I; rcases eq_or_lt_of_le (hidx_mono (Nat.le_add_right k 1)) with heq | hlt
      · simp [I, heq]
      have han_gt {n} (hn : n ∈ I) : Real.exp (-((k + 1 : ℕ) : ℝ) / p) < (rearrSeq a n).toReal :=
        not_le.1 (Nat.find_min (hex (k + 1)) (Finset.mem_Ico.1 hn).2)
      let B : ℝ := ((idx (k + 1) - idx k : ℕ) : ℝ)
      let S : ℝ := ∑ n ∈ I, (rearrSeq a n).toReal ^ p * (1 + Real.log ((n : ℝ) + 1)) ^ lam
      have hsum_blk : ∑ n ∈ I, Z n ≤
          ENNReal.ofReal ((3 : ℝ) ^ lam * Real.exp (-(k : ℝ)) * (k : ℝ) ^ lam * B) := by
        refine (Finset.sum_le_sum fun n hn ↦ ?_).trans (by rw [Finset.sum_const, Nat.card_Ico,
          nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          mul_comm B])
        have han_p : (rearrSeq a n).toReal ^ p ≤ Real.exp (-(k : ℝ)) := (Real.rpow_le_rpow
          (han_pos n).le ((ENNReal.toReal_mono (han_top (idx k)).ne (antitone_rearrSeq a
          (Finset.mem_Ico.1 hn).1)).trans (hidx_spec k)) hp0.le).trans_eq (by
          rw [← Real.exp_mul, div_mul_cancel₀ _ hp0.ne'])
        have h1lp := sub_pos.2 ((Real.log_lt_log (han_pos n)
          (toReal_rearrSeq_lt_exp_one ha n)).trans_eq (Real.log_exp 1))
        have h1l : 1 - Real.log (rearrSeq a n).toReal ≤ 3 * (k : ℝ) := by
          have hlog := Real.log_lt_log (Real.exp_pos _) (han_gt hn)
          rw [Real.log_exp, neg_div, Nat.cast_add, Nat.cast_one] at hlog
          linarith [div_le_self (by positivity : (0 : ℝ) ≤ k + 1) hp,
            (Nat.one_le_cast.2 hk : (1 : ℝ) ≤ k)]
        dsimp [Z]; rw [zygmundSummand_of_pos_lt_top p lam (hzero n) (han_top n).ne]
        exact ENNReal.ofReal_le_ofReal ((mul_le_mul han_p ((Real.rpow_le_rpow h1lp.le h1l
          hlam.le).trans_eq (Real.mul_rpow (by norm_num) (Nat.cast_nonneg k)))
          (Real.rpow_nonneg h1lp.le _) (Real.exp_pos _).le).trans_eq (by ring))
      have hyoung := young_exp_log_ineq_repaired (a := ((k : ℝ) / 2) ^ lam) (by positivity)
        (b := B) (by dsimp [B]; exact_mod_cast (by omega : 1 ≤ idx (k + 1) - idx k)) hlam
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hlam.ne', Real.rpow_one] at hyoung
      have hexp_sum : Real.exp (-(k : ℝ)) * ∑ n ∈ I, (1 + Real.log ((n : ℝ) + 1)) ^ lam ≤
          Real.exp 1 * S := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun n hn ↦ ?_
        have h1 := (Real.rpow_le_rpow (Real.exp_pos _).le (han_gt hn).le hp0.le).trans_eq' (by
          rw [← Real.exp_mul, div_mul_cancel₀ _ hp0.ne', Nat.cast_add, Nat.cast_one])
        exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
          ).trans_eq' (by rw [← Real.exp_add]; congr 1; ring))
          (Real.rpow_nonneg (one_add_log_nat_pos n).le lam)).trans_eq (mul_assoc _ _ _)
      have hreal_bound : (3 : ℝ) ^ lam * Real.exp (-(k : ℝ)) * (k : ℝ) ^ lam * B ≤
          C₁ * Real.exp (-((k : ℝ) / 2)) + C₂ * S := by
        have h2 : Real.exp (-(k : ℝ)) * (B * (1 + Real.log B) ^ lam) ≤ 2 * (3 : ℝ) ^ lam *
            Real.exp 1 * S := ((mul_le_mul_of_nonneg_left (dyadic_interval_one_add_log_bound lam
          hlam.le hlt.le) (Real.exp_pos _).le).trans_eq (mul_left_comm _ _ _)).trans
          ((mul_le_mul_of_nonneg_left hexp_sum (by positivity : 0 ≤ 2 * (3 : ℝ) ^ lam)).trans_eq
          (by ring))
        rw [show (k : ℝ) ^ lam = (2 : ℝ) ^ lam * ((k : ℝ) / 2) ^ lam by
          rw [← Real.mul_rpow zero_le_two (by positivity), mul_div_cancel₀ _ two_ne_zero]]
        have hexpk : Real.exp (-((k : ℝ) / 2)) =
            Real.exp (-(k : ℝ)) * Real.exp ((k : ℝ) / 2) := by rw [← Real.exp_add]; congr 1; ring
        exact ((mul_le_mul_of_nonneg_left hyoung (by positivity :
          0 ≤ (3 : ℝ) ^ lam * (2 : ℝ) ^ lam * Real.exp (-(k : ℝ)))).trans_eq' (by ring)).trans
          ((mul_add _ _ _).trans_le (add_le_add (le_of_eq (by dsimp [C₁]; rw [hexpk]; ring))
            (((mul_le_mul_of_nonneg_left h2 (by positivity :
              0 ≤ (3 : ℝ) ^ lam * 2 ^ lam * 2 ^ lam)).trans_eq' (by ring)).trans_eq
              (by dsimp [C₂]; ring))))
      have hterm_nn (n : ℕ) := mul_nonneg (Real.rpow_nonneg (han_pos n).le p)
        (Real.rpow_nonneg (one_add_log_nat_pos n).le lam)
      refine hsum_blk.trans ((ENNReal.ofReal_le_ofReal hreal_bound).trans ?_)
      rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun n _ ↦ hterm_nn n)), ENNReal.ofReal_mul (p := C₂) (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hterm_nn n]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ by
        dsimp [P]; rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos
          (han_pos n), ENNReal.ofReal_toReal (han_top n).ne, powLogTerm_zero_succ]) zero_le)
    have hs : Summable (fun k : ℕ ↦ C₁ * Real.exp (-((k : ℝ) / 2))) :=
      ((summable_geometric_of_lt_one (Real.exp_pos (-1 / 2)).le (Real.exp_lt_one_iff.2
        (by norm_num))).mul_left C₁).congr fun k ↦ by rw [← Real.exp_nat_mul]; congr 2; ring
    have hK_le {K : ℕ} (hK : 1 ≤ K) : ∑ n ∈ Finset.range (idx K), Z n ≤
        (∑ n ∈ Finset.range (idx 1), Z n) + ((∑ k ∈ Finset.Ico 1 K, E k) +
          ENNReal.ofReal C₂ * ∑ n ∈ Finset.Ico (idx 1) (idx K), P n) := by
      induction K, hK using Nat.le_induction with
      | base => simp
      | succ K hK ih =>
        rw [← Finset.sum_range_add_sum_Ico _ (hidx_mono (Nat.le_succ K)),
          Finset.sum_Ico_succ_top hK, ← Finset.sum_Ico_consecutive _ (hidx_mono hK)
            (hidx_mono (Nat.le_succ K)), mul_add]
        exact (add_le_add ih (hblock K hK)).trans_eq (by ring)
    have hH_lt : (∑ n ∈ Finset.range (idx 1), Z n) < ∞ := ENNReal.sum_lt_top.2 fun n _ ↦ hZ_fin n
    have hgeom : (∑' k : ℕ, E k) < ∞ :=
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs ▸ ENNReal.ofReal_lt_top
    rw [ENNReal.tsum_eq_iSup_nat]; refine (iSup_le fun M ↦ ?_).trans_lt (ENNReal.add_lt_top.2
      ⟨hH_lt, ENNReal.add_lt_top.2 ⟨hgeom, ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C₂))
      hsum⟩⟩)
    obtain ⟨K, hK1, hKM⟩ := exists_lt_of_tendsto_atTop hidx_tendsto 1 M
    exact (Finset.sum_le_sum_of_subset (Finset.range_mono hKM.le)).trans ((hK_le hK1).trans
      (add_le_add le_rfl (add_le_add (sum_le_tsum _)
        (mul_le_mul_of_nonneg_left (sum_le_tsum _) zero_le))))

/-- Zygmund modular sum equivalence under the sharp bound `a*_0 < e`: for `1 ≤ p`, `λ ≥ 0`,
and `a ∈ 𝓜` with `a*_0 < e`,
`∑ (a*_n)^p (1 + log(n + 1))^λ < ∞ ↔ ∑ zygmundSummand p λ (a*_n) < ∞`. -/
theorem tsum_pow_mul_log_iff_tsum_zygmundSummand {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 ≤ lam)
    {a : MeasurableSeq} (ha : rearrSeq a 0 < ENNReal.ofReal (Real.exp 1)) :
    (∑' n : ℕ, (rearrSeq a n) ^ p * powLogTerm 0 lam (n + 1)) < ∞ ↔
      (∑' n : ℕ, zygmundSummand p lam (rearrSeq a n)) < ∞ := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · have ha0_top : rearrSeq a 0 < ∞ := ha.trans ENNReal.ofReal_lt_top
    refine iff_of_eq (congr_arg (· < ∞) (tsum_congr fun n ↦ ?_))
    rw [powLogTerm_zero_succ, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
    rcases eq_or_ne (rearrSeq a n) 0 with hn0 | hn_pos
    · rw [hn0, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hp), zygmundSummand_zero]
    · have han_top := (antitone_rearrSeq a (Nat.zero_le n)).trans_lt ha0_top
      rw [zygmundSummand_of_pos_lt_top p 0 hn_pos han_top.ne, Real.rpow_zero, mul_one,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (zero_le_one.trans hp),
        ENNReal.ofReal_toReal han_top.ne]
  · exact ⟨tsum_zygmund_lt_of_pow_mul_log hp hlam_pos ha,
      tsum_pow_mul_log_lt_of_zygmund hp hlam_pos ha⟩

/-- Zygmund modular sum equivalence under `a*_0 ≤ 1` for `1 ≤ p` and `λ ≥ 0`. -/
theorem tsum_pow_mul_log_iff_tsum_zygmundSummand_of_le_one {p lam : ℝ} (hp : 1 ≤ p)
    (hlam : 0 ≤ lam) {a : MeasurableSeq} (ha : rearrSeq a 0 ≤ 1) :
    (∑' n : ℕ, (rearrSeq a n) ^ p * powLogTerm 0 lam (n + 1)) < ∞ ↔
      (∑' n : ℕ, zygmundSummand p lam (rearrSeq a n)) < ∞ :=
  tsum_pow_mul_log_iff_tsum_zygmundSummand hp hlam (ha.trans_lt (ENNReal.ofReal_one ▸
    (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos 1)).2 (Real.one_lt_exp_iff.2 zero_lt_one)))

/-! ### Lemma 6.4 (`body.tex:1043-1045`) and Diagonal `ℓ^{p,p;α}`–`ℓ^A` Bridge -/

private lemma tsum_evalYoung_rearr_div_le_one {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    {a : MeasurableSeq} (ha : seqLuxemburgNorm A a < ∞) {s : ℝ≥0}
    (hs : (seqLuxemburgNorm A a).toNNReal + 1 ≤ s) :
    (∑' n, evalYoung A (rearrSeq a n / (s : ℝ≥0∞))) ≤ 1 := by
  simpa only [enormSeq_rearrMeasSeq] using (seqLuxemburgNorm_le_coe_iff hA (rearrMeasSeq a)
    ((zero_lt_one.trans_le le_add_self).trans_le hs)).1 (seqLuxemburgNorm_rearrMeasSeq hA a ▸
      ((ENNReal.coe_toNNReal ha.ne).symm.trans_le (ENNReal.coe_le_coe.2 le_self_add)).trans
      (ENNReal.coe_le_coe.2 hs))
private lemma rearr_div_lt_of_le {a : MeasurableSeq} (ha0 : rearrSeq a 0 < ∞) {δ lam : ℝ≥0}
    (hδ : 0 < δ) (hlam : ((rearrSeq a 0).toNNReal + 1) / δ ≤ lam) (n : ℕ) :
    (rearrSeq a n).toNNReal / lam < δ :=
  have h0 := (div_pos (zero_lt_one.trans_le le_add_self) hδ).trans_le hlam
  ((div_le_div_of_nonneg_right (ENNReal.toNNReal_mono ha0.ne (antitone_rearrSeq a
    (Nat.zero_le n))) zero_le).trans_lt (div_lt_div_of_pos_right (lt_add_one _) h0)).trans_le
    ((div_le_iff₀ h0).2 (mul_comm δ lam ▸ (div_le_iff₀ hδ).1 hlam))
private lemma toReal_toNNReal_div {x : ℝ≥0∞} (hx : x < ∞) (c : ℝ≥0) :
    ((x.toNNReal / c : ℝ≥0) : ℝ) = x.toReal / c := by
  rw [NNReal.coe_div, ← ENNReal.coe_toReal, ENNReal.coe_toNNReal hx.ne]
private lemma rearrSeq_inv_seqSMul {s : ℝ≥0} (hs : 0 < s) (a : MeasurableSeq) (n : ℕ) :
    rearrSeq (seqSMul ((s : ℝ)⁻¹) a) n = rearrSeq a n / (s : ℝ≥0∞) := by
  rw [rearrSeq_seqSMul, abs_of_nonneg (inv_nonneg.2 s.coe_nonneg), ← NNReal.coe_inv,
    ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv hs.ne', mul_comm, div_eq_mul_inv]

/-- Membership equivalence for exponential Orlicz spaces: for `α > 0` and any Young function
`A ~ exp(-t^{-1/α})` near `0`, `‖a‖_{∞,∞;α} < ∞ ↔ ‖a‖_A < ∞`. -/
theorem lorentzZygmund_top_top_lt_top_iff_orlicz {α : ℝ} (hα : 0 < α) {A : ℝ≥0 → ℝ≥0∞}
    (hA : IsYoungFunction A) (hsim : NearZeroSim A (expZygmundProfile α)) (a : MeasurableSeq) :
    lorentzZygmundNorm ∞ ∞ α a < ∞ ↔ seqLuxemburgNorm A a < ∞ := by
  obtain ⟨c, C, δ, hc, hC, hδ, hsim'⟩ := nearZeroSim_iff.1 hsim.symm; constructor
  · intro hlz; let K : ℝ≥0 := (lorentzZygmundNorm ∞ ∞ α a).toNNReal + 1
    have hpt (n : ℕ) : rearrSeq a n * powLogTerm 0 α (n + 1) ≤ (K : ℝ≥0∞) := by
      simpa [K, lzWeight_eq_powLogTerm] using ((le_iSup _ n).trans_eq
        (lorentzZygmundNorm_top ∞ α a).symm).trans ((ENNReal.coe_toNNReal hlz.ne).symm.trans_le
        (ENNReal.coe_le_coe.2 (le_self_add (b := 1))))
    have ha0_lt : rearrSeq a 0 < ∞ :=
      (by simpa [powLogTerm_one] using hpt 0 : rearrSeq a 0 ≤ K).trans_lt ENNReal.coe_lt_top
    have ha_fin (n) := (antitone_rearrSeq a (Nat.zero_le n)).trans_lt ha0_lt
    let lam : ℝ≥0 := max (2 * K * C) (((rearrSeq a 0).toNNReal + 1) / δ)
    have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    let r : ℝ := (2 : ℝ) ^ (1 / α); rw [← seqLuxemburgNorm_rearrMeasSeq hA a]
    refine seqLuxemburgNorm_lt_top_of_tsum_div_lt_top hA hlam_pos ((tsum_le_tsum fun n ↦ ?_
      ).trans_lt (tsum_succ_eq (powLogTerm_zero (-r) 0) ▸ powLogTerm_tsum_lt_top (tau := 0) (Or.inl
        (by linarith [Real.one_lt_rpow one_lt_two (one_div_pos.2 hα)] : -r < -1))))
    rw [enormSeq_rearrMeasSeq, evalYoung_div_eq_coe (ha_fin n) hlam_pos]
    set t : ℝ≥0 := (rearrSeq a n).toNNReal / lam
    rcases eq_or_ne t 0 with ht0 | ht0; · rw [ht0, hA.map_zero]; exact zero_le
    have ht_pos : 0 < t := pos_iff_ne_zero.2 ht0
    refine (hsim' t (rearr_div_lt_of_le ha0_lt hδ (le_max_right _ _) n)).2.trans ?_
    rw [expZygmundProfile_of_pos α (mul_pos hC ht_pos),
      powLogTerm_of_pos _ _ (Nat.succ_pos n), Real.rpow_zero, mul_one]
    let L := 1 + Real.log ((n : ℝ) + 1); have hL := Real.rpow_pos_of_pos (one_add_log_nat_pos n) α
    have hpt_r : (rearrSeq a n).toReal * L ^ α ≤ K := by
      simpa [L, powLogTerm_zero_succ, ENNReal.toReal_ofReal hL.le] using
        ENNReal.toReal_mono ENNReal.coe_ne_top (hpt n)
    have hCt : (C * t : ℝ) ≤ (2 * L ^ α)⁻¹ := by
      have h2K := mul_le_mul_of_nonneg_left hpt_r (by positivity : 0 ≤ 2 * (C : ℝ))
      rw [toReal_toNNReal_div (ha_fin n) lam, inv_eq_one_div, mul_div_assoc',
        div_le_div_iff₀ (NNReal.coe_pos.2 hlam_pos) (mul_pos two_pos hL), one_mul]
      linarith [show (2 : ℝ) * K * C ≤ lam by exact_mod_cast (le_max_left _ _ : 2 * K * C ≤ lam)]
    have hpow : r * Real.log ((n : ℝ) + 1) ≤ ((C * t : ℝ)) ^ (-1 / α) :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)).trans
        ((Real.rpow_le_rpow_of_nonpos (by positivity) hCt
          (div_nonpos_of_nonpos_of_nonneg neg_one_lt_zero.le hα.le)).trans_eq' (by
          rw [neg_div, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv,
            Real.mul_rpow zero_le_two hL.le, ← Real.rpow_mul (one_add_log_nat_pos n).le,
            mul_one_div_cancel hα.ne', Real.rpow_one]))
    refine ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.2 (neg_le_neg hpow)).trans_eq ?_)
    rw [← neg_mul, mul_comm (-r), Real.exp_mul, Real.exp_log (by positivity), ← Nat.cast_add_one]
  · intro haA
    have ha0_lt : rearrSeq a 0 < ∞ := let ⟨_, _, hK⟩ := normLe_iff.1 (seqEmbedsInto_iff.1
      (orlicz_embeds_top hA)); seqELpNorm_top_eq_rearrSeq_zero a ▸ (hK a).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top haA)
    have ha_fin (n) := (antitone_rearrSeq a (Nat.zero_le n)).trans_lt ha0_lt
    let lam : ℝ≥0 := max ((seqLuxemburgNorm A a).toNNReal + 1) (((rearrSeq a 0).toNNReal + 1) / δ)
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_trans le_add_self (le_max_left _ _))
    have hsum1 := tsum_evalYoung_rearr_div_le_one hA haA (s := lam) (le_max_left _ _)
    by_contra hnot; have htop := top_unique (not_lt.1 hnot); rw [lorentzZygmundNorm_top] at htop
    let R : ℝ := (lam : ℝ) * (2 : ℝ) ^ α / c; have hR_pos : 0 < R := by positivity
    obtain ⟨N₁, hN₁⟩ := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).eventually
      (eventually_gt_atTop (Real.exp (1 / 2))) |>.exists_forall_of_atTop
    let M : ℝ := max R ((rearrSeq a 0).toReal * (1 + Real.log ((N₁ : ℝ) + 1)) ^ α)
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 (htop ▸ ENNReal.ofReal_lt_top (r := M))
    have h1ln := one_add_log_nat_pos n; have hM0 : 0 ≤ M := le_max_of_le_left hR_pos.le
    have hM_lt : M < (rearrSeq a n).toReal * (1 + Real.log ((n : ℝ) + 1)) ^ α := by
      simpa [lzWeight_eq_powLogTerm, powLogTerm_zero_succ, ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (Real.rpow_nonneg h1ln.le _), ENNReal.toReal_ofReal hM0] using
        ENNReal.toReal_strict_mono (ENNReal.mul_lt_top (ha_fin n) (lzWeight_lt_top ∞ ∞ α n)).ne hn
    have hN1_lt : N₁ < n := by_contra fun hle ↦ ((le_max_right R _).trans_lt hM_lt).not_ge
      (mul_le_mul (ENNReal.toReal_mono ha0_lt.ne (antitone_rearrSeq a (Nat.zero_le n)))
      (Real.rpow_le_rpow h1ln.le (add_le_add_right (Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (not_lt.1 hle))) 1) hα.le)
      (Real.rpow_nonneg h1ln.le _) ENNReal.toReal_nonneg)
    have hR_lt := (le_max_left R _).trans_lt hM_lt; let tn : ℝ≥0 := (rearrSeq a n).toNNReal / lam
    have hre := toReal_toNNReal_div (ha_fin n) lam; have htn_pos : 0 < tn := NNReal.coe_pos.1
      (hre ▸ div_pos (lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ by
        rw [← h0, zero_mul] at hR_lt; linarith) (NNReal.coe_pos.2 hlam_pos))
    have hpow_lt : ((c * tn : ℝ)) ^ (-1 / α) < (1 / 2 : ℝ) * (1 + Real.log ((n : ℝ) + 1)) := by
      have hctn_gt : (2 / (1 + Real.log ((n : ℝ) + 1))) ^ α < (c : ℝ) * tn := by
        rw [Real.div_rpow zero_le_two h1ln.le, hre, mul_div_assoc', div_lt_div_iff₀
          (Real.rpow_pos_of_pos h1ln α) (NNReal.coe_pos.2 hlam_pos)]
        linarith [mul_lt_mul_of_pos_left hR_lt (NNReal.coe_pos.2 hc),
          (by dsimp [R]; field_simp [hc.ne'] : (c : ℝ) * R = (lam : ℝ) * (2 : ℝ) ^ α)]
      exact (Real.rpow_lt_rpow_of_neg (by positivity) hctn_gt (div_neg_of_neg_of_pos neg_one_lt_zero
        hα)).trans_eq (by rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ (-1) hα.ne',
          Real.rpow_neg_one, inv_div, div_eq_mul_inv, mul_comm, one_div])
    have hterm_ge (k) (hk : k ∈ Finset.range (n + 1)) : ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ)) *
        ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤ evalYoung A (rearrSeq a k / (lam : ℝ≥0∞)) := by
      rw [evalYoung_div_eq_coe (ha_fin k) hlam_pos]
      refine le_trans (ENNReal.ofReal_le_ofReal ((le_of_eq (by push_cast; rw
        [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]; congr 1; ring)).trans
        (Real.exp_le_exp.2 (neg_le_neg hpow_lt.le)))) ((expZygmundProfile_of_pos α (mul_pos hc
        htn_pos) ▸ (hsim' tn (rearr_div_lt_of_le ha0_lt hδ (le_max_right _ _) n)).1).trans
        (hA.monotone (div_le_div_of_nonneg_right (ENNReal.toNNReal_mono (ha_fin k).ne
          (antitone_rearrSeq a (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))) zero_le)))
    have hgt1 : (1 : ℝ) < ((Finset.range (n + 1)).card : ℝ) *
        (Real.exp (-(1 / 2 : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
      rw [Finset.card_range, mul_left_comm, ← Real.rpow_one_add' (by positivity) (by norm_num),
        show (1 : ℝ) + -(1 / 2 : ℝ) = 1 / 2 by norm_num, Real.exp_neg, mul_comm, ← div_eq_mul_inv,
        one_lt_div (by positivity)]
      exact hN₁ n hN1_lt.le
    exact (((ENNReal.ofReal_one.symm.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      hgt1)).trans_le ((Finset.sum_le_sum hterm_ge).trans_eq' (by rw [Finset.sum_const,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]))).trans_le
      ((sum_le_tsum _).trans hsum1)).false

private lemma zygmundProfile_mul_bounds {p α : ℝ} (hlam : 0 ≤ p * α) {r t : ℝ≥0} (hr : 0 < r)
    (ht0 : 0 < t) (ht_half : (t : ℝ) ≤ 1 / 2) (ht_exp : (t : ℝ) ≤ Real.exp (-(2 * |Real.log r|))) :
    (r ^ p * (1 / 2 : ℝ) ^ (p * α)) * ((t : ℝ) ^ p * (1 - Real.log t) ^ (p * α)) ≤
      (r * t : ℝ) ^ p * (1 - Real.log (r * t : ℝ)) ^ (α * p) ∧
    (r * t : ℝ) ^ p * (1 - Real.log (r * t : ℝ)) ^ (α * p) ≤
      (r ^ p * (3 / 2 : ℝ) ^ (p * α)) * ((t : ℝ) ^ p * (1 - Real.log t) ^ (p * α)) := by
  let l : ℝ := 1 - Real.log t; have h1lt : 1 ≤ l := by
    linarith [Real.log_nonpos t.coe_nonneg (ht_half.trans (by norm_num))]
  have hlog_t := (Real.log_le_log (NNReal.coe_pos.2 ht0) ht_exp).trans_eq (Real.log_exp _)
  have hlog_rt : 1 - Real.log (r * t : ℝ) = l - Real.log r := by
    dsimp [l]; rw [Real.log_mul (NNReal.coe_pos.2 hr).ne' (NNReal.coe_pos.2 ht0).ne']; ring
  have habs := abs_le.1 (by linarith : |Real.log r| ≤ l / 2)
  rw [Real.mul_rpow r.coe_nonneg t.coe_nonneg, mul_comm α p]
  exact ⟨(mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (by positivity) (by linarith :
    (1 / 2 : ℝ) * l ≤ 1 - Real.log (r * t : ℝ)) hlam).trans_eq' (Real.mul_rpow (by norm_num)
    (by linarith))) (by positivity)).trans_eq' (by ring), (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow (by linarith) (by linarith : 1 - Real.log (r * t : ℝ) ≤ (3 / 2 : ℝ) * l)
    hlam).trans_eq (Real.mul_rpow (by norm_num) (by linarith))) (by positivity)).trans_eq (by ring)⟩

/-- Diagonal membership bridge: for `1 ≤ p < ∞`, `α ≥ 0`, and any Young function `A` with
`A(t) ~ t^p (1 - log t)^{α p}` near `0`, `‖a‖_{p,p;α} < ∞ ↔ ‖a‖_A < ∞`. -/
theorem lorentzZygmund_diag_lt_top_iff_orlicz {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p < ∞)
    {α : ℝ} (hα : 0 ≤ α) {A : ℝ≥0 → ℝ≥0∞} (hA : IsYoungFunction A)
    (hsim : NearZeroSim A (zygmundProfile p.toReal α)) (a : MeasurableSeq) :
    lorentzZygmundNorm p p α a < ∞ ↔ seqLuxemburgNorm A a < ∞ := by
  have hp0 := zero_lt_one.trans_le hp1; have hpR1 : 1 ≤ p.toReal := ENNReal.toReal_one ▸
    ENNReal.toReal_mono hptop.ne hp1; have hpR0 := zero_lt_one.trans_le hpR1
  have hlam := mul_nonneg hpR0.le hα
  rcases eq_or_lt_of_le (le_top : rearrSeq a 0 ≤ ∞) with htop | ha0_lt
  · have hinf {N : MeasurableSeq → ℝ≥0∞} (h : SeqEmbedsInto N (seqELpNorm ∞)) : N a = ∞ :=
      let ⟨_, _, hC⟩ := normLe_iff.1 (seqEmbedsInto_iff.1 h); top_unique <| not_lt.1 fun hlt ↦
        ((hC a).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hlt)).ne
          (seqELpNorm_top_eq_rearrSeq_zero a ▸ htop)
    rw [hinf (ri_qbss_embeds_into_top (lorentzZygmundNorm_isQuasiBanachSeqNorm hp0 hp0 α)
      (lorentzZygmundNorm_isRearrangementInvariant p p α)), hinf (orlicz_embeds_top hA)]
  · have hlz_iff (x : MeasurableSeq) : lorentzZygmundNorm p p α x < ∞ ↔
        (∑' n : ℕ, (rearrSeq x n) ^ p.toReal * powLogTerm 0 (p.toReal * α) (n + 1)) < ∞ := by
      rw [lorentzZygmundNorm_of_lt_top hp0.ne' hptop.ne, tsum_congr fun n ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hpR0.le, lzWeight_eq_powLogTerm, sub_self,
          powLogTerm_rpow _ _ p.toReal (Nat.succ_pos n), zero_mul, mul_comm α p.toReal]]
      exact ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hpR0)
    obtain ⟨c, C, δ, hc, hC, hδ, hsim'⟩ := nearZeroSim_iff.1 hsim.symm
    let u₁ : ℝ≥0 := min (min δ (1 / 2)) (min ⟨Real.exp (-(2 * |Real.log c|)),
      (Real.exp_pos _).le⟩ ⟨Real.exp (-(2 * |Real.log C|)), (Real.exp_pos _).le⟩)
    have hu₁_pos : 0 < u₁ := lt_min (lt_min hδ (by norm_num))
      (lt_min (NNReal.coe_pos.1 (Real.exp_pos _)) (NNReal.coe_pos.1 (Real.exp_pos _)))
    let κ₁ : ℝ≥0 := ⟨c ^ p.toReal * (1 / 2 : ℝ) ^ (p.toReal * α), by positivity⟩
    let κ₂ : ℝ≥0 := ⟨C ^ p.toReal * (3 / 2 : ℝ) ^ (p.toReal * α), by positivity⟩
    have hκ₁_pos : 0 < κ₁ := mul_pos (Real.rpow_pos_of_pos (NNReal.coe_pos.2 hc) _) (by positivity)
    let s₀ : ℝ≥0 := ((rearrSeq a 0).toNNReal + 1) / u₁
    let Z := zygmundSummand p.toReal (p.toReal * α)
    have hscale (s : ℝ≥0) (hs_ge : s₀ ≤ s) : let b := seqSMul ((s : ℝ)⁻¹) a
        rearrSeq b 0 < (u₁ : ℝ≥0∞) ∧ rearrSeq b 0 < ENNReal.ofReal (Real.exp 1) ∧
          a = seqSMul (s : ℝ) b := by
      have hs := (div_pos (zero_lt_one.trans_le le_add_self) hu₁_pos).trans_le hs_ge
      have hb0_lt : rearrSeq (seqSMul ((s : ℝ)⁻¹) a) 0 < (u₁ : ℝ≥0∞) := by
        rw [rearrSeq_inv_seqSMul hs, ← ENNReal.coe_toNNReal ha0_lt.ne, ENNReal.div_lt_iff
          (Or.inl (ENNReal.coe_ne_zero.2 hs.ne')) (Or.inl ENNReal.coe_ne_top), ← ENNReal.coe_mul,
          ENNReal.coe_lt_coe, mul_comm]
        exact (lt_add_one _).trans_le ((div_le_iff₀ hu₁_pos).1 hs_ge)
      exact ⟨hb0_lt, hb0_lt.trans_le ((ENNReal.coe_le_coe.2 (((min_le_left _ _).trans
        (min_le_right _ _)).trans (by norm_num : (1 / 2 : ℝ≥0) ≤ 1))).trans (ENNReal.coe_one ▸
        ENNReal.one_le_ofReal.2 (Real.one_le_exp zero_le_one))), by ext n; simp [seqSMul_apply,
          ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ (NNReal.coe_pos.2 hs).ne']⟩
    have hcmp (b : MeasurableSeq) (hb0 : rearrSeq b 0 < (u₁ : ℝ≥0∞)) (n : ℕ) :
        (κ₁ : ℝ≥0∞) * Z (rearrSeq b n) ≤ evalYoung A (rearrSeq b n) ∧
        evalYoung A (rearrSeq b n) ≤ (κ₂ : ℝ≥0∞) * Z (rearrSeq b n) := by
      have hbn_lt := (antitone_rearrSeq b (Nat.zero_le n)).trans_lt hb0
      have hbn_fin := hbn_lt.trans ENNReal.coe_lt_top
      rw [← ENNReal.coe_toNNReal hbn_fin.ne, evalYoung_coe]; set t : ℝ≥0 := (rearrSeq b n).toNNReal
      have ht : t < u₁ := ENNReal.coe_lt_coe.1 (by rwa [ENNReal.coe_toNNReal hbn_fin.ne])
      rcases eq_or_ne t 0 with ht0 | ht0; · simp [Z, ht0, hA.map_zero]
      have ht_pos : 0 < t := pos_iff_ne_zero.2 ht0; have ht_half : (t : ℝ) ≤ 1 / 2 :=
        NNReal.coe_le_coe.2 (ht.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
      have hs := hsim' t (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      rw [zygmundProfile_of_pos p.toReal α (mul_pos hc ht_pos), zygmundProfile_of_pos p.toReal α
        (mul_pos hC ht_pos)] at hs
      dsimp [Z]; rw [zygmundSummand_of_pos_lt_top _ _ (ENNReal.coe_ne_zero.2 ht0)
        ENNReal.coe_ne_top, ENNReal.coe_toReal, ← ENNReal.ofReal_coe_nnreal (p := κ₁), ←
        ENNReal.ofReal_coe_nnreal (p := κ₂), ← ENNReal.ofReal_mul κ₁.coe_nonneg, ←
        ENNReal.ofReal_mul κ₂.coe_nonneg]
      exact ⟨(ENNReal.ofReal_le_ofReal (zygmundProfile_mul_bounds hlam hc ht_pos ht_half
        (NNReal.coe_le_coe.2 (ht.le.trans ((min_le_right _ _).trans (min_le_left _ _))))).1).trans
        hs.1, hs.2.trans (ENNReal.ofReal_le_ofReal (zygmundProfile_mul_bounds hlam hC ht_pos ht_half
        (NNReal.coe_le_coe.2 (ht.le.trans ((min_le_right _ _).trans (min_le_right _ _))))).2)⟩
    refine ⟨fun hlz ↦ ?_, fun haA ↦ ?_⟩
    · obtain ⟨hb0_lt, hb0_exp, ha_eq⟩ := hscale s₀ le_rfl; let b := seqSMul ((s₀ : ℝ)⁻¹) a
      have hzyg_lt := (tsum_pow_mul_log_iff_tsum_zygmundSummand hpR1 hlam hb0_exp).1 ((hlz_iff b).1
        (lorentzZygmundNorm_seqSMul _ _ _ _ _ ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlz))
      rw [ha_eq, (seqLuxemburgNorm_isBanachSeqNorm hA).map_seqSMul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (seqLuxemburgNorm_rearrMeasSeq hA b ▸
        seqLuxemburgNorm_lt_top_of_tsum_div_lt_top hA zero_lt_one (lt_of_le_of_lt
        (ENNReal.tsum_mul_left ▸ tsum_le_tsum fun n ↦ by
          rw [enormSeq_rearrMeasSeq, ENNReal.coe_one, div_one]; exact (hcmp b hb0_lt n).2)
        (ENNReal.mul_lt_top (ENNReal.coe_lt_top (r := κ₂)) hzyg_lt)))
    · let s : ℝ≥0 := max ((seqLuxemburgNorm A a).toNNReal + 1) s₀
      have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_trans le_add_self (le_max_left _ _))
      obtain ⟨hb0_lt, hb0_exp, ha_eq⟩ := hscale s (le_max_right _ _)
      let b := seqSMul ((s : ℝ)⁻¹) a; have hzyg_lt : (∑' n : ℕ, Z (rearrSeq b n)) < ∞ :=
        lt_top_of_mul_lt_top_left (ENNReal.coe_ne_zero.2 hκ₁_pos.ne') (((ENNReal.tsum_mul_left ▸
          tsum_le_tsum fun n ↦ (hcmp b hb0_lt n).1).trans ((tsum_congr fun n ↦ congrArg
          (evalYoung A) (rearrSeq_inv_seqSMul hs_pos a n)).trans_le (tsum_evalYoung_rearr_div_le_one
          hA haA (s := s) (le_max_left _ _)))).trans_lt ENNReal.one_lt_top)
      rw [ha_eq, lorentzZygmundNorm_seqSMul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((hlz_iff b).2 ((tsum_pow_mul_log_iff_tsum_zygmundSummand hpR1 hlam hb0_exp).2 hzyg_lt))

end Papers.arxiv_2609_17143
