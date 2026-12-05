module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiril Bangachev, Guy Bresler, Jonathan
   Kogan, Yury Polyanskiy, "Is Dimensionality a Barrier for Retrieval Models?", arXiv:2605.23556
   (v1), https://arxiv.org/abs/2605.23556v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Papers.arxiv_2605_23556.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Impossibility Bounds for Low-Dimensional Margin Embeddings

Formalization of the dimension lower bounds from Bangachev, Bresler, Kogan, and Polyanskiy
("Is Dimensionality a Barrier for Retrieval Models?", `arXiv:2605.23556v1`), proved under
standard Lean axioms:

* `dim_ge_log_choose_div_weller` and `restrictedMargin_kSubset_le_weller`: Weller et al.
  sphere-packing lower bound (`thm:spherepackinglbweller`).
* `exists_almostDisjoint_family`: greedy construction of large almost-disjoint `s`-subset
  families (`lem:largedisjointfamilies`).
* `norm_sum_smul_ge_l1_of_kSubset_embedding`: `ℓ₁`-to-`ℓ₂` norm lower bound for `k`-sparse
  vectors (`lem:reductiontosparselowerbound`).
* `exists_universal_const_dim_ge_kSubset`: main impossibility bound `d = Ω(k log(n/k) /
  log(1 + 2 / (m √k)))` (`thm:mainlowerbound`).
* `rowSupportFamily`, `norm_sum_smul_ge_l1_of_shattered`, and
  `dim_ge_of_shattered_almostDisjoint_family`: VC-shattering generalization to arbitrary
  `k`-sparse binary matrices (`lem:reductiontoVCdimension`, `rem:ksparsegeneralization`).
-/

public section

namespace Papers.arxiv_2605_23556

open scoped ENNReal InnerProductSpace NNReal

/-! ## 1. Volumetric Packing Helper & Weller Sphere-Packing Bound -/

section VolumetricPacking

/-- Non-strict pairwise separation inside `Metric.closedBall 0 r` yields the same volumetric
cardinality bound `(s.card : ℝ) ≤ (1 + 2 * r / ε) ^ d` as strict `Metric.IsSeparated`. -/
private lemma card_le_of_pairwise_dist_ge_closedBall {d : ℕ} {r ε : ℝ} (hr : 0 ≤ r)
    (hε : 0 < ε) {s : Finset (EuclideanSpace ℝ (Fin d))}
    (hs_ball : ∀ x ∈ s, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)
    (hs_sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ dist x y) :
    (s.card : ℝ) ≤ (1 + 2 * r / ε) ^ d := by
  let f : ℕ → ℝ := fun k ↦ ε * ((k + 1 : ℝ) / (k + 2 : ℝ))
  have hf_pos : ∀ k : ℕ, 0 < f k := fun k ↦ by positivity
  have hle_k : ∀ k : ℕ, (s.card : ℝ) ≤ (1 + 2 * r / f k) ^ d := by
    intro k
    let εk : ℝ≥0 := ⟨f k, (hf_pos k).le⟩
    let rk : ℝ≥0 := ⟨r, hr⟩
    have hεk_ne : εk ≠ 0 := fun h0 ↦
      by linarith [hf_pos k, show f k = 0 from congrArg NNReal.toReal h0]
    have hlt : f k < ε := by
      have : (k + 1 : ℝ) / (k + 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
      simpa [f] using mul_lt_mul_of_pos_left this hε
    have hsep_k : Metric.IsSeparated (εk : ℝ≥0∞) (s : Set (EuclideanSpace ℝ (Fin d))) := by
      intro x hx y hy hxy
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hxy)).mpr
        (hlt.trans_le (hs_sep x hx y hy hxy))
    have hsub_k : (s : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall 0 rk :=
      fun x hx ↦ hs_ball x hx
    have hcard := TauCeti.card_le_of_isSeparated_of_subset_closedBall hεk_ne hsep_k hsub_k
    rw [finrank_euclideanSpace_fin] at hcard
    exact hcard
  have htend_f : Filter.Tendsto f Filter.atTop (nhds ε) := by
    have hdiv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2))
        Filter.atTop (nhds (1 : ℝ)) := by
      have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2))
          Filter.atTop (nhds 0) := by
        simpa [Function.comp_def, Nat.cast_add] using
          (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 2)
      have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2))
          Filter.atTop (nhds (1 : ℝ)) := by
        simpa using tendsto_const_nhds.sub h0
      refine h1.congr fun k ↦ ?_
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hk2]; ring
    simpa [f] using hdiv.const_mul ε
  have hcont : ContinuousAt (fun t : ℝ ↦ (1 + 2 * r / t) ^ d) ε :=
    (continuousAt_const.add (continuousAt_const.div continuousAt_id hε.ne')).pow d
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hcont.tendsto.comp htend_f) hle_k

/-- Extract an attaining margin embedding of `S_{n,k}` from `0 < restrictedMargin d S_{n,k}`. -/
private lemma exists_attaining_kSubset {d n k : ℕ} (hkn : k ≤ n) (hn : 1 ≤ n)
    (hm_pos : 0 < restrictedMargin d (kSubsetIncidenceMatrix n k)) :
    HasMarginEmbedding d (kSubsetIncidenceMatrix n k)
      (restrictedMargin d (kSubsetIncidenceMatrix n k)) 0 := by
  have hne : ∃ m₀, HasMarginEmbedding d (kSubsetIncidenceMatrix n k) m₀ 0 := by
    by_contra hnone
    have hemp : {m₀ : ℝ | HasMarginEmbedding d (kSubsetIncidenceMatrix n k) m₀ 0} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hm₀ ↦ hnone ⟨_, hm₀⟩
    have hm0 : restrictedMargin d (kSubsetIncidenceMatrix n k) = 0 := by
      rw [restrictedMargin_def, hemp, Real.sSup_empty]
    linarith
  exact exists_isMarginEmbedding_restrictedMargin
    (Nat.choose_pos hkn) hn (isBinaryMatrix_kSubsetIncidenceMatrix n k) hne

/-- **Theorem `thm:spherepackinglbweller` (`Introduction.tex:134-138`)**:
any dimension-`d` margin-`m` relative-bias-`0` embedding of `S_{n,k}` satisfies
`log (choose n k) / log (1 + 1 / m) ≤ d`. -/
theorem dim_ge_log_choose_div_weller {d n k : ℕ} {m : ℝ} (hm : 0 < m)
    (h : HasMarginEmbedding d (kSubsetIncidenceMatrix n k) m 0) :
    Real.log (Nat.choose n k : ℝ) / Real.log (1 + 1 / m) ≤ (d : ℝ) := by
  rcases Nat.eq_zero_or_pos (Nat.choose n k) with h0 | hpos
  · simp [h0]
  rcases (hasMarginEmbedding_iff d (kSubsetIncidenceMatrix n k) m 0).mp h with ⟨U, V, hUV⟩
  have hUV' := (isMarginEmbedding_iff (kSubsetIncidenceMatrix n k) m 0 U V).mp hUV
  have hbin := isBinaryMatrix_kSubsetIncidenceMatrix n k
  have hcard_eq := ((isExactKSparseMatrix_iff k (kSubsetIncidenceMatrix n k)).mp
    (isExactKSparseMatrix_kSubsetIncidenceMatrix n k)).2
  have hpair : ∀ j j' : Fin (Nat.choose n k), j ≠ j' → 2 * m ≤ dist (U j) (U j') := by
    intro j j' hjj'
    have hnot_sub : ¬ (rowSupport (kSubsetIncidenceMatrix n k) j ⊆
        rowSupport (kSubsetIncidenceMatrix n k) j') := fun hsub ↦ hjj' <|
      rowSupport_kSubsetIncidenceMatrix_injective n k <|
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq j, hcard_eq j'])
    obtain ⟨i, hi_mem, hi_not⟩ := Finset.not_subset.mp hnot_sub
    have hA1 : kSubsetIncidenceMatrix n k j i = 1 :=
      (mem_rowSupport_iff (kSubsetIncidenceMatrix n k) j i).mp hi_mem
    have hA0 : kSubsetIncidenceMatrix n k j' i = 0 := by
      rcases (isBinaryMatrix_iff _).mp hbin j' i with h0 | h1
      · exact h0
      · exact absurd ((mem_rowSupport_iff (kSubsetIncidenceMatrix n k) j' i).mpr h1) hi_not
    have hge : m ≤ ⟪U j, V i⟫_ℝ := by simpa using (hUV'.2.2.2 j i).1 hA1
    have hle : ⟪U j', V i⟫_ℝ ≤ -m := by simpa using (hUV'.2.2.2 j' i).2 hA0
    calc 2 * m ≤ ⟪U j - U j', V i⟫_ℝ := by rw [inner_sub_left]; linarith
      _ ≤ ‖U j - U j'‖ * ‖V i‖ := real_inner_le_norm (U j - U j') (V i)
      _ = dist (U j) (U j') := by rw [hUV'.2.2.1 i, mul_one, dist_eq_norm]
  have hU_inj : Function.Injective U := fun j j' heq ↦ by
    by_contra hne
    have h2m := hpair j j' hne
    rw [heq, dist_self] at h2m
    linarith
  let s : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image U
  have hs_ball : ∀ x ∈ s, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, hUV'.2.1 j]
  have hs_sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 * m ≤ dist x y := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j', _, rfl⟩
    exact hpair j j' fun heq ↦ hxy (congrArg U heq)
  have hpack := card_le_of_pairwise_dist_ge_closedBall zero_le_one (by positivity) hs_ball hs_sep
  rw [Finset.card_image_of_injective Finset.univ hU_inj, Finset.card_univ, Fintype.card_fin,
    show (1 + 2 * 1 / (2 * m)) = 1 + 1 / m by field_simp [hm.ne']] at hpack
  have hlog_pos : 0 < Real.log (1 + 1 / m) := Real.log_pos (by linarith [one_div_pos.mpr hm])
  refine (div_le_iff₀ hlog_pos).mpr ?_
  calc Real.log (Nat.choose n k : ℝ)
      ≤ Real.log ((1 + 1 / m) ^ d) := Real.log_le_log (Nat.cast_pos.mpr hpos) hpack
    _ = (d : ℝ) * Real.log (1 + 1 / m) := Real.log_pow (1 + 1 / m) d

/-- **Theorem `thm:spherepackinglbweller` (rewritten margin bound, `Introduction.tex:137`)**:
`restrictedMargin d S_{n,k} ≤ (choose n k ^ (1 / d) - 1)⁻¹` for `1 ≤ d` and `1 ≤ k < n`. -/
theorem restrictedMargin_kSubset_le_weller {d n k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hkn : k < n) :
    restrictedMargin d (kSubsetIncidenceMatrix n k) ≤
      ((Nat.choose n k : ℝ) ^ (1 / (d : ℝ)) - 1)⁻¹ := by
  have h2_choose : 2 ≤ Nat.choose n k := by
    have hn1 : n = (n - 1) + 1 := by omega
    have hk1 : k = (k - 1) + 1 := by omega
    have hsplit : Nat.choose n k = Nat.choose (n - 1) (k - 1) + Nat.choose (n - 1) k := by
      conv_lhs => rw [hn1, hk1, Nat.choose_succ_succ]
      simp [Nat.succ_eq_add_one, show k - 1 + 1 = k by omega]
    have h1 := Nat.choose_pos (show k - 1 ≤ n - 1 by omega)
    have h2 := Nat.choose_pos (show k ≤ n - 1 by omega)
    omega
  have hchoose_gt : (1 : ℝ) < (Nat.choose n k : ℝ) := by
    exact_mod_cast (by omega : 1 < Nat.choose n k)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hden_pos : 0 < (Nat.choose n k : ℝ) ^ (1 / (d : ℝ)) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow hchoose_gt (by positivity))
  let m := restrictedMargin d (kSubsetIncidenceMatrix n k)
  change m ≤ ((Nat.choose n k : ℝ) ^ (1 / (d : ℝ)) - 1)⁻¹
  rcases eq_or_lt_of_le (restrictedMargin_nonneg (d := d) (kSubsetIncidenceMatrix n k)) with
      hm0 | hm_pos
  · rw [show m = 0 from hm0.symm]; positivity
  · have hm_pos' : 0 < m := hm_pos
    have hmem := exists_attaining_kSubset hkn.le (by omega) hm_pos
    have hdim := dim_ge_log_choose_div_weller hm_pos hmem
    have hlog1m_pos : 0 < Real.log (1 + 1 / m) :=
      Real.log_pos (by linarith [one_div_pos.mpr hm_pos'])
    have hlog_div : (1 / (d : ℝ)) * Real.log (Nat.choose n k : ℝ) ≤ Real.log (1 + 1 / m) := by
      rw [one_div, inv_mul_le_iff₀ hd_pos]
      exact (div_le_iff₀ hlog1m_pos).mp hdim
    have hrpow_le : (Nat.choose n k : ℝ) ^ (1 / (d : ℝ)) ≤ 1 + 1 / m := by
      rw [Real.rpow_def_of_pos (by linarith), mul_comm]
      calc Real.exp ((1 / (d : ℝ)) * Real.log (Nat.choose n k : ℝ))
          ≤ Real.exp (Real.log (1 + 1 / m)) := Real.exp_le_exp.mpr hlog_div
        _ = 1 + 1 / m := Real.exp_log (by positivity)
    have hsub_le : (Nat.choose n k : ℝ) ^ (1 / (d : ℝ)) - 1 ≤ m⁻¹ := by linarith [one_div m]
    calc m = (m⁻¹)⁻¹ := (inv_inv m).symm
      _ ≤ ((Nat.choose n k : ℝ) ^ (1 / (d : ℝ)) - 1)⁻¹ := inv_anti₀ hden_pos hsub_le

end VolumetricPacking

/-! ## 2. Almost-Disjoint Set Families (`lem:largedisjointfamilies`) -/

section AlmostDisjointFamilies

/-- Stirling upper bound `(Nat.factorial r : ℝ) ≤ exp 1 * √r * (r / exp 1) ^ r` for `1 ≤ r`. -/
private lemma stirling_factorial_le {r : ℕ} (hr : 1 ≤ r) :
    (Nat.factorial r : ℝ) ≤ Real.exp 1 * Real.sqrt r * ((r : ℝ) / Real.exp 1) ^ r := by
  have hanti : Stirling.stirlingSeq r ≤ Stirling.stirlingSeq 1 := by
    simpa [show r - 1 + 1 = r by omega] using
      Stirling.stirlingSeq'_antitone (show 0 ≤ r - 1 by omega)
  rw [Stirling.stirlingSeq_one] at hanti
  have hden_pos : 0 < Real.sqrt (2 * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r := by positivity
  have hdef : Stirling.stirlingSeq r =
      (Nat.factorial r : ℝ) / (Real.sqrt (2 * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r) := rfl
  rw [hdef, div_le_iff₀ hden_pos] at hanti
  rw [Real.sqrt_mul zero_le_two r] at hanti
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  calc (Nat.factorial r : ℝ)
      ≤ (Real.exp 1 / Real.sqrt 2) *
          (Real.sqrt 2 * Real.sqrt r * ((r : ℝ) / Real.exp 1) ^ r) := hanti
    _ = Real.exp 1 * Real.sqrt r * ((r : ℝ) / Real.exp 1) ^ r := by field_simp [hs2]

/-- Central binomial upper bound `((2 * r).choose r : ℝ) ≤ 4 ^ r / √(π * r)` for `1 ≤ r`. -/
private lemma centralBinom_le_four_pow_div_sqrt_pi_mul {r : ℕ} (hr : 1 ≤ r) :
    ((2 * r).choose r : ℝ) ≤ (4 : ℝ) ^ r / Real.sqrt (Real.pi * r) := by
  have hcomb : ((2 * r).choose r : ℝ) * (Nat.factorial r : ℝ) ^ 2 =
      (Nat.factorial (2 * r) : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
    rw [show 2 * r - r = r by omega] at hnat
    exact_mod_cast (by linarith [hnat] :
      (2 * r).choose r * Nat.factorial r ^ 2 = Nat.factorial (2 * r))
  have hanti : Stirling.stirlingSeq (2 * r) ≤ Stirling.stirlingSeq r := by
    simpa [show r - 1 + 1 = r by omega, show 2 * r - 1 + 1 = 2 * r by omega] using
      Stirling.stirlingSeq'_antitone (show r - 1 ≤ 2 * r - 1 by omega)
  have hpi : Real.sqrt Real.pi ≤ Stirling.stirlingSeq r :=
    Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hsr_pos : 0 < Stirling.stirlingSeq r := by
    simpa [show r - 1 + 1 = r by omega] using Stirling.stirlingSeq'_pos (r - 1)
  have hseq : ∀ k : ℕ, k ≠ 0 → (Nat.factorial k : ℝ) =
      Stirling.stirlingSeq k * (Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) := by
    intro k hk0
    have hden : Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
    have hdef : Stirling.stirlingSeq k =
        (Nat.factorial k : ℝ) / (Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) := rfl
    rw [hdef, div_mul_cancel₀ _ hden]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hratio_geom :
      (Real.sqrt (2 * ((2 * r : ℕ) : ℝ)) * (((2 * r : ℕ) : ℝ) / Real.exp 1) ^ (2 * r)) /
        (Real.sqrt (2 * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r) ^ 2 =
      (4 : ℝ) ^ r / Real.sqrt r := by
    have hsqrt22 : Real.sqrt (2 * ((2 * r : ℕ) : ℝ)) = 2 * Real.sqrt r := by
      push_cast
      rw [show (2 : ℝ) * (2 * r) = 2 ^ 2 * r by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq zero_le_two]
    have hpow2r : (((2 * r : ℕ) : ℝ) / Real.exp 1) ^ (2 * r) =
        (4 : ℝ) ^ r * (((r : ℝ) / Real.exp 1) ^ r) ^ 2 := by
      push_cast
      rw [show (2 * (r : ℝ)) / Real.exp 1 = 2 * ((r : ℝ) / Real.exp 1) by ring, mul_pow,
        pow_mul (2 : ℝ) 2 r, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm 2 r,
        pow_mul ((r : ℝ) / Real.exp 1) r 2]
    rw [mul_pow, Real.sq_sqrt (by positivity), hsqrt22, hpow2r]
    have hne1 : ((r : ℝ) / Real.exp 1) ^ r ≠ 0 := by positivity
    have hne2 : Real.sqrt r ≠ 0 := by positivity
    rw [show 2 * (r : ℝ) = 2 * (Real.sqrt r * Real.sqrt r) by rw [Real.mul_self_sqrt hr_pos.le]]
    field_simp [hne1, hne2]
  calc ((2 * r).choose r : ℝ)
      = (Nat.factorial (2 * r) : ℝ) / (Nat.factorial r : ℝ) ^ 2 :=
        (eq_div_iff (by positivity)).mpr hcomb
    _ = (Stirling.stirlingSeq (2 * r) / (Stirling.stirlingSeq r) ^ 2) *
          ((4 : ℝ) ^ r / Real.sqrt r) := by
        rw [hseq (2 * r) (by omega), hseq r (by omega), ← hratio_geom]; ring
    _ ≤ (Stirling.stirlingSeq r / (Stirling.stirlingSeq r) ^ 2) *
          ((4 : ℝ) ^ r / Real.sqrt r) := by gcongr
    _ = (1 / Stirling.stirlingSeq r) * ((4 : ℝ) ^ r / Real.sqrt r) := by
        rw [sq, div_mul_eq_div_div, div_self hsr_pos.ne']
    _ ≤ (1 / Real.sqrt Real.pi) * ((4 : ℝ) ^ r / Real.sqrt r) := by gcongr
    _ = (4 : ℝ) ^ r / Real.sqrt (Real.pi * r) := by rw [Real.sqrt_mul Real.pi_pos.le r]; ring

/-- Upper bound on `s.choose ((s + 1) / 2)` for even and odd `s ≥ 1`. -/
private lemma choose_half_succ_le {s : ℕ} (hs : 1 ≤ s) :
    (s.choose ((s + 1) / 2) : ℝ) ≤
      if Even s then (4 : ℝ) ^ ((s + 1) / 2) / Real.sqrt (Real.pi * ((s + 1) / 2 : ℕ))
      else (4 : ℝ) ^ ((s + 1) / 2) / (2 * Real.sqrt (Real.pi * ((s + 1) / 2 : ℕ))) := by
  let r := (s + 1) / 2
  have hr : 1 ≤ r := by dsimp [r]; omega
  rcases Nat.even_or_odd s with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hev : Even s := ⟨m, hm⟩
    simp only [hev, ↓reduceIte]
    simpa [show 2 * r = s by dsimp [r]; omega] using centralBinom_le_four_pow_div_sqrt_pi_mul hr
  · have hodd : ¬ Even s := by rw [Nat.not_even_iff_odd]; exact ⟨m, hm⟩
    have hdouble : (2 * r).choose r = 2 * s.choose r := by
      have hrs : 2 * r = s + 1 := by dsimp [r]; omega
      have hr_eq : r = m + 1 := by dsimp [r]; omega
      rw [hrs, hr_eq, Nat.choose_succ_succ,
        show s.choose m = s.choose (m + 1) by
          rw [← Nat.choose_symm (show m ≤ s by omega), show s - m = m + 1 by omega]]
      ring
    simp only [hodd, ↓reduceIte]
    have hcb := centralBinom_le_four_pow_div_sqrt_pi_mul hr
    have hcast : ((2 * r).choose r : ℝ) = 2 * (s.choose r : ℝ) := by exact_mod_cast hdouble
    linarith [show (4 : ℝ) ^ r / (2 * Real.sqrt (Real.pi * r)) =
      ((4 : ℝ) ^ r / Real.sqrt (Real.pi * r)) / 2 by ring]

/-- Lower bound on `(n.choose r : ℝ)` using `Nat.pow_le_choose` and Stirling upper bound. -/
private lemma choose_half_succ_ge {n s : ℕ} (hs : 1 ≤ s) (hsn : 4 * s < n) :
    (Real.exp 1 * Real.sqrt ((s + 1) / 2 : ℕ))⁻¹ *
        ((7 * Real.exp 1 / 8) * ((n : ℝ) / ((s + 1) / 2 : ℕ))) ^ ((s + 1) / 2) ≤
      (Nat.choose n ((s + 1) / 2) : ℝ) := by
  let r := (s + 1) / 2
  have hr1 : 1 ≤ r := by dsimp [r]; omega
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have h2r : 2 * (r - 1) < s := by dsimp [r]; omega
  have h8 : 8 * (r - 1) < n := by omega
  have h78 : (7 / 8 : ℝ) * n ≤ ((n + 1 - r : ℕ) : ℝ) := by
    have hreal : (7 : ℝ) * n ≤ 8 * ((n + 1 - r : ℕ) : ℝ) :=
      by exact_mod_cast (by omega : 7 * n ≤ 8 * (n + 1 - r))
    linarith
  have hpow_le : ((7 / 8 : ℝ) * n) ^ r / (Nat.factorial r : ℝ) ≤ (n.choose r : ℝ) :=
    (div_le_div_of_nonneg_right (by gcongr) (by positivity)).trans
      (Nat.pow_le_choose (α := ℝ) r n)
  have hfrac : ((7 / 8 : ℝ) * n) ^ r /
      (Real.exp 1 * Real.sqrt r * ((r : ℝ) / Real.exp 1) ^ r) ≤ (n.choose r : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (stirling_factorial_le hr1)).trans hpow_le
  have hne_e : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hne_r : (r : ℝ) ≠ 0 := hr_pos.ne'
  have halg : ((7 / 8 : ℝ) * n) ^ r /
      (Real.exp 1 * Real.sqrt r * ((r : ℝ) / Real.exp 1) ^ r) =
      (Real.exp 1 * Real.sqrt r)⁻¹ * ((7 * Real.exp 1 / 8) * ((n : ℝ) / r)) ^ r := by
    simp only [mul_pow, div_pow]
    field_simp [hne_e, hne_r, (by positivity : Real.sqrt r ≠ 0)]
  rwa [halg] at hfrac

/-- Exact comparison `(n / (4 * s)) ^ (s / 2) ≤ n.choose r / (s.choose r) ^ 2` for `4 * s < n`. -/
private lemma choose_div_choose_sq_ge {n s : ℕ} (hs : 1 ≤ s) (hsn : 4 * s < n) :
    ((n : ℝ) / (4 * (s : ℝ))) ^ ((s : ℝ) / 2) ≤
      (Nat.choose n ((s + 1) / 2) : ℝ) / (Nat.choose s ((s + 1) / 2) : ℝ) ^ 2 := by
  let r := (s + 1) / 2
  have hr1 : 1 ≤ r := by dsimp [r]; omega
  have hrs : r ≤ s := by dsimp [r]; omega
  have hsc_pos : (0 : ℝ) < s.choose r := Nat.cast_pos.mpr (Nat.choose_pos hrs)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hpi_gt_e : Real.exp 1 < Real.pi := Real.exp_one_lt_three.trans Real.pi_gt_three
  have he_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hsr_ne : Real.sqrt r ≠ 0 := by positivity
  have hlow := choose_half_succ_ge hs hsn
  rcases Nat.even_or_odd s with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hr_m : r = m := by dsimp [r]; omega
    have hev : Even s := ⟨m, hm⟩
    have hup0 := choose_half_succ_le hs; simp only [hev, ↓reduceIte] at hup0
    have hup : (s.choose r : ℝ) ^ 2 ≤ ((4 : ℝ) ^ r) ^ 2 / (Real.pi * r) := by
      have hsq := pow_le_pow_left₀ hsc_pos.le hup0 2
      rwa [div_pow, Real.sq_sqrt (by positivity)] at hsq
    have hcomb : (Real.pi * r / (Real.exp 1 * Real.sqrt r)) *
        ((7 * Real.exp 1 / 128) * ((n : ℝ) / r)) ^ r ≤
        (n.choose r : ℝ) / (s.choose r : ℝ) ^ 2 := by
      calc (Real.pi * r / (Real.exp 1 * Real.sqrt r)) *
            ((7 * Real.exp 1 / 128) * ((n : ℝ) / r)) ^ r
          = ((Real.exp 1 * Real.sqrt r)⁻¹ * ((7 * Real.exp 1 / 8) * ((n : ℝ) / r)) ^ r) /
              (((4 : ℝ) ^ r) ^ 2 / (Real.pi * r)) := by
            have h16 : ((4 : ℝ) ^ r) ^ 2 = (16 : ℝ) ^ r := by
              rw [← pow_mul, mul_comm r 2, pow_mul]; norm_num
            rw [h16, show (7 * Real.exp 1 / 128 : ℝ) * (n / r) =
              ((7 * Real.exp 1 / 8) * (n / r)) / 16 by ring, div_pow]
            field_simp [he_ne, hsr_ne]
        _ ≤ (n.choose r : ℝ) / (((4 : ℝ) ^ r) ^ 2 / (Real.pi * r)) :=
            div_le_div_of_nonneg_right hlow (by positivity)
        _ ≤ (n.choose r : ℝ) / (s.choose r : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hup
    have hcoeff : 1 ≤ Real.pi * r / (Real.exp 1 * Real.sqrt r) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      have hrr : (r : ℝ) ≤ (r : ℝ) * r := le_mul_of_one_le_right hr_pos.le (by exact_mod_cast hr1)
      have hsr : Real.sqrt r ≤ r :=
        (Real.sqrt_le_sqrt hrr).trans_eq (Real.sqrt_mul_self hr_pos.le)
      calc Real.exp 1 * Real.sqrt r ≤ Real.pi * Real.sqrt r := by gcongr
        _ ≤ Real.pi * r := by gcongr
    have hbase : (n : ℝ) / (8 * r) ≤ (7 * Real.exp 1 / 128) * ((n : ℝ) / r) := by
      have h16 : (16 : ℝ) ≤ 7 * Real.exp 1 := by linarith
      calc (n : ℝ) / (8 * r) = (16 / 128 : ℝ) * ((n : ℝ) / r) := by ring
        _ ≤ (7 * Real.exp 1 / 128) * ((n : ℝ) / r) := by gcongr
    have hs_eq : (s : ℝ) = 2 * (r : ℝ) := by exact_mod_cast (by omega : s = 2 * r)
    calc ((n : ℝ) / (4 * (s : ℝ))) ^ ((s : ℝ) / 2)
        = 1 * ((n : ℝ) / (8 * r)) ^ r := by
          rw [hs_eq, show (2 * (r : ℝ)) / 2 = (r : ℝ) by ring, Real.rpow_natCast, one_mul]
          ring_nf
      _ ≤ (Real.pi * r / (Real.exp 1 * Real.sqrt r)) *
            ((7 * Real.exp 1 / 128) * ((n : ℝ) / r)) ^ r := by gcongr
      _ ≤ (n.choose r : ℝ) / (s.choose r : ℝ) ^ 2 := hcomb
  · by_cases hm0 : m = 0
    · have hs1 : s = 1 := by omega
      subst hs1
      have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast (by omega : 5 ≤ n)
      simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.choose_one_right, Nat.choose_self,
        Nat.cast_one, one_pow, div_one, mul_one]
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩
    · have hm1 : 1 ≤ m := by omega
      have hodd : ¬ Even s := by rw [Nat.not_even_iff_odd]; exact ⟨m, hm⟩
      have hup0 := choose_half_succ_le hs; simp only [hodd, ↓reduceIte] at hup0
      have hup : (s.choose r : ℝ) ^ 2 ≤ ((4 : ℝ) ^ r) ^ 2 / (4 * Real.pi * r) := by
        have hsq := pow_le_pow_left₀ hsc_pos.le hup0 2
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
        dsimp [r]
        simpa [show (2 : ℝ) ^ 2 * (Real.pi * ((s + 1) / 2 : ℕ)) =
          4 * Real.pi * ((s + 1) / 2 : ℕ) by ring] using hsq
      have hcomb : (4 * Real.pi * Real.sqrt r / Real.exp 1) *
          ((7 * Real.exp 1 / 128) * ((n : ℝ) / r)) ^ r ≤
          (n.choose r : ℝ) / (s.choose r : ℝ) ^ 2 := by
        calc (4 * Real.pi * Real.sqrt r / Real.exp 1) *
              ((7 * Real.exp 1 / 128) * ((n : ℝ) / r)) ^ r
            = ((Real.exp 1 * Real.sqrt r)⁻¹ * ((7 * Real.exp 1 / 8) * ((n : ℝ) / r)) ^ r) /
                (((4 : ℝ) ^ r) ^ 2 / (4 * Real.pi * r)) := by
              have h16 : ((4 : ℝ) ^ r) ^ 2 = (16 : ℝ) ^ r := by
                rw [← pow_mul, mul_comm r 2, pow_mul]; norm_num
              have hsq : Real.sqrt r * Real.sqrt r = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
              have hfac_eq : 4 * Real.pi * Real.sqrt r / Real.exp 1 =
                  (Real.exp 1 * Real.sqrt r)⁻¹ * (4 * Real.pi * r) := by
                calc 4 * Real.pi * Real.sqrt r / Real.exp 1
                    = (Real.exp 1 * Real.sqrt r)⁻¹ *
                        (4 * Real.pi * (Real.sqrt r * Real.sqrt r)) := by
                      field_simp [he_ne, hsr_ne]
                  _ = (Real.exp 1 * Real.sqrt r)⁻¹ * (4 * Real.pi * r) := by rw [hsq]
              rw [h16, show (7 * Real.exp 1 / 128 : ℝ) * (n / r) =
                ((7 * Real.exp 1 / 8) * (n / r)) / 16 by ring, div_pow, hfac_eq]
              field_simp [he_ne, hsr_ne, Real.pi_pos.ne', hr_pos.ne',
                (by positivity : (16 : ℝ) ^ r ≠ 0)]
          _ ≤ (n.choose r : ℝ) / (((4 : ℝ) ^ r) ^ 2 / (4 * Real.pi * r)) :=
              div_le_div_of_nonneg_right hlow (by positivity)
          _ ≤ (n.choose r : ℝ) / (s.choose r : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hup
      have hfac : 1 ≤ (4 * Real.pi * Real.sqrt r / Real.exp 1) *
          ((7 * Real.exp 1 / 32) * ((s : ℝ) / r)) ^ r := by
        have hsr1 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr (by exact_mod_cast hr1)
        have hpre : 4 ≤ 4 * Real.pi * Real.sqrt r / Real.exp 1 := by
          rw [le_div_iff₀ (Real.exp_pos 1)]
          nlinarith
        by_cases hm3 : 3 ≤ m
        · have hsr_ge : (7 / 4 : ℝ) ≤ (s : ℝ) / r := by
            have h74 : (7 * r : ℝ) ≤ 4 * s := by exact_mod_cast (by omega : 7 * r ≤ 4 * s)
            rw [le_div_iff₀ hr_pos]; linarith
          have hbase1 : 1 ≤ (7 * Real.exp 1 / 32) * ((s : ℝ) / r) := by
            have : 1 ≤ (7 * Real.exp 1 / 32) * (7 / 4 : ℝ) := by linarith
            exact this.trans (mul_le_mul_of_nonneg_left hsr_ge (by positivity))
          have hpow1 : 1 ≤ ((7 * Real.exp 1 / 32) * ((s : ℝ) / r)) ^ r := one_le_pow₀ hbase1
          nlinarith
        · have hr3 : r ≤ 3 := by dsimp [r]; omega
          have hsr_ge : (3 / 2 : ℝ) ≤ (s : ℝ) / r := by
            have h32 : (3 * r : ℝ) ≤ 2 * s := by exact_mod_cast (by omega : 3 * r ≤ 2 * s)
            rw [le_div_iff₀ hr_pos]; linarith
          have hbase_ge : (0.85 : ℝ) ≤ (7 * Real.exp 1 / 32) * ((s : ℝ) / r) := by
            have : (0.85 : ℝ) ≤ (7 * Real.exp 1 / 32) * (3 / 2 : ℝ) := by linarith
            exact this.trans (mul_le_mul_of_nonneg_left hsr_ge (by positivity))
          have hpow_ge : (0.85 : ℝ) ^ 3 ≤ ((7 * Real.exp 1 / 32) * ((s : ℝ) / r)) ^ r := by
            calc (0.85 : ℝ) ^ 3 ≤ (0.85 : ℝ) ^ r :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hr3
              _ ≤ ((7 * Real.exp 1 / 32) * ((s : ℝ) / r)) ^ r :=
                  pow_le_pow_left₀ (by norm_num) hbase_ge r
          nlinarith [show (1 : ℝ) ≤ 4 * (0.85 : ℝ) ^ 3 by norm_num]
      have hs_half : (r : ℝ) = (s : ℝ) / 2 + 1 / 2 := by
        have : (2 * r : ℝ) = s + 1 := by exact_mod_cast (by omega : 2 * r = s + 1)
        linarith
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h4s_split : (4 * (s : ℝ)) ^ r = (4 * (s : ℝ)) ^ ((s : ℝ) / 2) * (2 * Real.sqrt s) := by
        rw [← Real.rpow_natCast (4 * (s : ℝ)) r, hs_half, Real.rpow_add (by positivity),
          ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), hsqrt4]
      have hsqrt_ns : 2 * Real.sqrt s ≤ Real.sqrt n := by
        calc 2 * Real.sqrt s = Real.sqrt (4 * s) := by
              rw [Real.sqrt_mul (by norm_num), hsqrt4]
          _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hsn.le)
      have hn_split : (n : ℝ) ^ r = (n : ℝ) ^ ((s : ℝ) / 2) * Real.sqrt n := by
        rw [← Real.rpow_natCast (n : ℝ) r, hs_half, Real.rpow_add hn_pos, Real.sqrt_eq_rpow]
      calc ((n : ℝ) / (4 * (s : ℝ))) ^ ((s : ℝ) / 2)
          ≤ ((4 * Real.pi * Real.sqrt r / Real.exp 1) *
              ((7 * Real.exp 1 / 32) * ((s : ℝ) / r)) ^ r) *
              ((n : ℝ) / (4 * (s : ℝ))) ^ ((s : ℝ) / 2) :=
            le_mul_of_one_le_left (by positivity) hfac
        _ = (4 * Real.pi * Real.sqrt r / Real.exp 1) *
              ((7 * Real.exp 1 / 128 / r) ^ r *
                ((n : ℝ) ^ ((s : ℝ) / 2) * (2 * Real.sqrt s))) := by
            rw [Real.div_rpow hn_pos.le (by positivity),
              show (7 * Real.exp 1 / 32 : ℝ) * ((s : ℝ) / r) =
                (7 * Real.exp 1 / 128 / r) * (4 * (s : ℝ)) by ring, mul_pow]
            have h4sp : (4 * (s : ℝ)) ^ ((s : ℝ) / 2) ≠ 0 :=
              (Real.rpow_pos_of_pos (by positivity) _).ne'
            rw [h4s_split]
            field_simp [h4sp]
        _ ≤ (4 * Real.pi * Real.sqrt r / Real.exp 1) *
              ((7 * Real.exp 1 / 128 / r) ^ r * ((n : ℝ) ^ ((s : ℝ) / 2) * Real.sqrt n)) := by
            gcongr
        _ = (4 * Real.pi * Real.sqrt r / Real.exp 1) *
              ((7 * Real.exp 1 / 128) * ((n : ℝ) / r)) ^ r := by
            rw [← hn_split, div_pow, mul_pow]; ring
        _ ≤ (n.choose r : ℝ) / (s.choose r : ℝ) ^ 2 := hcomb

/-- Greedy maximal independent set inside `S ⊆ U` for pairwise `< r` intersection. -/
private lemma exists_greedy_almostDisjoint {n s r M : ℕ} (hr : r ≤ s)
    (U : Finset (Finset (Fin n))) (hU_card : ∀ T ∈ U, T.card = s)
    (hbad : ∀ T ∈ U, (U.filter fun T' ↦ r ≤ (T ∩ T').card).card ≤ M) :
    ∀ S ⊆ U, ∃ F ⊆ S,
      (∀ T ∈ F, ∀ T' ∈ F, T ≠ T' → (T ∩ T').card < r) ∧ S.card ≤ F.card * M := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    intro hSU
    by_cases hS : S = ∅
    · subst hS
      refine ⟨∅, Finset.Subset.refl _, by simp, ?_⟩
      rw [← hcard]; simp
    · obtain ⟨T, hTS⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      let S' := S.filter fun T' ↦ (T ∩ T').card < r
      have hS'_sub : S' ⊆ S := Finset.filter_subset _ S
      have hT_not_mem : T ∉ S' := fun h ↦ by
        have hlt := (Finset.mem_filter.mp h).2
        rw [Finset.inter_self, hU_card T (hSU hTS)] at hlt
        omega
      have hS'_lt : S'.card < k := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hS'_sub, fun h ↦ hT_not_mem (h ▸ hTS)⟩)
      obtain ⟨F', hF'S', hF'pair, hF'card⟩ := ih S'.card hS'_lt S' rfl (hS'_sub.trans hSU)
      have hdiff_sub : S \ S' ⊆ U.filter fun T' ↦ r ≤ (T ∩ T').card := fun T' hT' ↦ by
        rw [Finset.mem_sdiff] at hT'
        refine Finset.mem_filter.mpr ⟨hSU hT'.1, ?_⟩
        by_contra hlt
        exact hT'.2 (Finset.mem_filter.mpr ⟨hT'.1, Nat.lt_of_not_le hlt⟩)
      have hdiff_le : (S \ S').card ≤ M :=
        (Finset.card_le_card hdiff_sub).trans (hbad T (hSU hTS))
      refine ⟨insert T F', Finset.insert_subset hTS (hF'S'.trans hS'_sub), ?_, ?_⟩
      · intro A hA B hB hAB
        rw [Finset.mem_insert] at hA hB
        rcases hA with rfl | hA' <;> rcases hB with rfl | hB'
        · exact absurd rfl hAB
        · exact (Finset.mem_filter.mp (hF'S' hB')).2
        · rw [Finset.inter_comm]; exact (Finset.mem_filter.mp (hF'S' hA')).2
        · exact hF'pair A hA' B hB' hAB
      · rw [Finset.card_insert_of_notMem fun h ↦ hT_not_mem (hF'S' h), Nat.add_mul, Nat.one_mul]
        have hsplit := Finset.card_sdiff_add_card_inter S S'
        rw [Finset.inter_eq_right.mpr hS'_sub] at hsplit
        omega

/-- **Lemma `lem:largedisjointfamilies` (`LowerBoundsv1.tex:5-8`)**:
for `1 ≤ s < n`, there exists a family `F` of `s`-element subsets of `Fin n` with pairwise
intersection `< s / 2` and `|F| ≥ (n / (4 * s)) ^ (s / 2)`. -/
theorem exists_almostDisjoint_family {n s : ℕ} (hs : 1 ≤ s) (hsn : s < n) :
    ∃ F : Finset (Finset (Fin n)),
      (∀ T ∈ F, T.card = s) ∧
      (∀ T ∈ F, ∀ T' ∈ F, T ≠ T' → ((T ∩ T').card : ℝ) < (s : ℝ) / 2) ∧
      ((n : ℝ) / (4 * (s : ℝ))) ^ ((s : ℝ) / 2) ≤ (F.card : ℝ) := by
  by_cases hn4s : n ≤ 4 * s
  · obtain ⟨T₀, hT₀⟩ := Finset.exists_subset_card_eq
      (show s ≤ (Finset.univ : Finset (Fin n)).card by simpa using hsn.le)
    refine ⟨{T₀}, fun T hT ↦ (Finset.mem_singleton.mp hT ▸ hT₀.2), fun T hT T' hT' hne ↦
      absurd (by rw [Finset.mem_singleton.mp hT, Finset.mem_singleton.mp hT']) hne, ?_⟩
    have hbase_le : (n : ℝ) / (4 * (s : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hn4s
    simpa using Real.rpow_le_one (by positivity) hbase_le (by positivity)
  · have h4sn : 4 * s < n := Nat.lt_of_not_le hn4s
    let r := (s + 1) / 2
    have hrs : r ≤ s := by dsimp [r]; omega
    let U : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard s
    have hU_card : ∀ T ∈ U, T.card = s := fun T hT ↦ (Finset.mem_powersetCard.mp hT).2
    let M := s.choose r * (n - r).choose (s - r)
    have hbad : ∀ T ∈ U, (U.filter fun T' ↦ r ≤ (T ∩ T').card).card ≤ M := by
      intro T hT
      let G : Finset (Finset (Fin n)) := (T.powersetCard r).biUnion fun I ↦
        ((Finset.univ \ I).powersetCard (s - r)).image fun J ↦ I ∪ J
      have hsub : (U.filter fun T' ↦ r ≤ (T ∩ T').card) ⊆ G := by
        intro T' hT'
        rw [Finset.mem_filter] at hT'
        obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hT'.2
        refine Finset.mem_biUnion.mpr ⟨I, Finset.mem_powersetCard.mpr
          ⟨hI_sub.trans Finset.inter_subset_left, hI_card⟩, Finset.mem_image.mpr ?_⟩
        have hIT' := hI_sub.trans Finset.inter_subset_right
        refine ⟨T' \ I, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩,
          Finset.union_sdiff_of_subset hIT'⟩
        · rw [Finset.mem_sdiff] at hx ⊢; exact ⟨Finset.mem_univ x, hx.2⟩
        · rw [Finset.card_sdiff_of_subset hIT', hU_card T' hT'.1, hI_card]
      have hG_le : G.card ≤ M := by
        calc G.card
            ≤ ∑ I ∈ T.powersetCard r,
                (((Finset.univ \ I).powersetCard (s - r)).image fun J ↦ I ∪ J).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ I ∈ T.powersetCard r, ((Finset.univ \ I).powersetCard (s - r)).card :=
              Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
          _ = ∑ _I ∈ T.powersetCard r, (n - r).choose (s - r) :=
              Finset.sum_congr rfl fun I hI ↦ by
                rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ I),
                  Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hI).2]
          _ = M := by rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hU_card T hT]
      exact (Finset.card_le_card hsub).trans hG_le
    obtain ⟨F, hFU, hFpair, hFcard⟩ :=
      exists_greedy_almostDisjoint hrs U hU_card hbad U (Finset.Subset.refl _)
    refine ⟨F, fun T hT ↦ hU_card T (hFU hT), fun T hT T' hT' hne ↦ ?_, ?_⟩
    · have h2 : 2 * (T ∩ T').card < s := by
        have := hFpair T hT T' hT' hne; dsimp [r] at this; omega
      have hreal : (2 : ℝ) * ((T ∩ T').card : ℝ) < (s : ℝ) := by exact_mod_cast h2
      linarith
    · rw [show U.card = n.choose s by
        dsimp [U]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]] at hFcard
      have hmul := Nat.choose_mul (n := n) (k := s) (s := r) hrs
      have hnr_pos : 0 < (n - r).choose (s - r) := Nat.choose_pos (by omega)
      have hF_nat : n.choose r ≤ F.card * (s.choose r) ^ 2 := by
        have hstep : n.choose r * (n - r).choose (s - r) ≤
            (F.card * (s.choose r) ^ 2) * (n - r).choose (s - r) := by
          calc n.choose r * (n - r).choose (s - r)
              = n.choose s * s.choose r := hmul.symm
            _ ≤ (F.card * M) * s.choose r := Nat.mul_le_mul_right _ hFcard
            _ = (F.card * (s.choose r) ^ 2) * (n - r).choose (s - r) := by dsimp [M]; ring
        exact Nat.le_of_mul_le_mul_right hstep hnr_pos
      have hF_real : (n.choose r : ℝ) / (s.choose r : ℝ) ^ 2 ≤ (F.card : ℝ) := by
        have hden : (0 : ℝ) < (s.choose r : ℝ) ^ 2 :=
          by exact_mod_cast Nat.pow_pos (Nat.choose_pos hrs)
        rw [div_le_iff₀ hden]; exact_mod_cast hF_nat
      exact (choose_div_choose_sq_ge hs h4sn).trans hF_real

end AlmostDisjointFamilies

/-! ## 3. Sparse `ℓ₁`-to-`ℓ₂` Reduction & VC-Shattering Generalization -/

section SparseReduction

/-- Row-support family `𝒞_A = { {i ∈ [n] | A j i = 1} | j ∈ [N] }`. -/
noncomputable def rowSupportFamily {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) :
    Finset (Finset (Fin n)) :=
  Finset.univ.image (rowSupport A)

/-- Definitional unfolding of `rowSupportFamily`. -/
theorem rowSupportFamily_def {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) :
    rowSupportFamily A = Finset.univ.image (rowSupport A) := by rfl

/-- Characterization of membership in `rowSupportFamily A`. -/
@[simp, grind =] theorem mem_rowSupportFamily_iff {N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (S : Finset (Fin n)) : S ∈ rowSupportFamily A ↔ ∃ j, rowSupport A j = S := by
  simp [rowSupportFamily_def]

/-- Common inner-product core: if row `j` separates the positive and negative coordinates of `x`,
then `m * ∑ i, |x i| ≤ ‖∑ i, x i • V i‖`. -/
private lemma norm_sum_smul_ge_l1_of_row {d N n : ℕ} {A : Matrix (Fin N) (Fin n) ℝ}
    {m : ℝ} {U : Fin N → EuclideanSpace ℝ (Fin d)} {V : Fin n → EuclideanSpace ℝ (Fin d)}
    (hUV : IsMarginEmbedding A m 0 U V) (x : Fin n → ℝ) (j : Fin N)
    (hpos : ∀ i, 0 < x i → A j i = 1) (hneg : ∀ i, x i < 0 → A j i = 0) :
    m * ∑ i : Fin n, |x i| ≤ ‖∑ i : Fin n, x i • V i‖ := by
  have hUV' := (isMarginEmbedding_iff A m 0 U V).mp hUV
  have hsum : m * ∑ i : Fin n, |x i| ≤ ⟪U j, ∑ i : Fin n, x i • V i⟫_ℝ := by
    rw [Finset.mul_sum, inner_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [real_inner_smul_right]
    rcases lt_trichotomy (x i) 0 with hlt | heq | hgt
    · have hle : ⟪U j, V i⟫_ℝ ≤ -m := by simpa using (hUV'.2.2.2 j i).2 (hneg i hlt)
      rw [abs_of_neg hlt]; nlinarith
    · simp [heq]
    · have hge : m ≤ ⟪U j, V i⟫_ℝ := by simpa using (hUV'.2.2.2 j i).1 (hpos i hgt)
      rw [abs_of_pos hgt]; nlinarith
  calc m * ∑ i : Fin n, |x i|
      ≤ ⟪U j, ∑ i : Fin n, x i • V i⟫_ℝ := hsum
    _ ≤ ‖U j‖ * ‖∑ i : Fin n, x i • V i‖ := real_inner_le_norm _ _
    _ = ‖∑ i : Fin n, x i • V i‖ := by rw [hUV'.2.1 j, one_mul]

/-- **Lemma `lem:reductiontosparselowerbound` (`LowerBoundsv1.tex:11-16`)**:
for `3 * k ≤ n` and any margin-`m` embedding of `S_{n,k}`, every `k`-sparse vector `x` satisfies
`m * ‖x‖₁ ≤ ‖V x‖₂`. -/
theorem norm_sum_smul_ge_l1_of_kSubset_embedding {d n k : ℕ} (hnk : 3 * k ≤ n) {m : ℝ}
    {U : Fin (Nat.choose n k) → EuclideanSpace ℝ (Fin d)}
    {V : Fin n → EuclideanSpace ℝ (Fin d)}
    (hUV : IsMarginEmbedding (kSubsetIncidenceMatrix n k) m 0 U V)
    {x : Fin n → ℝ} (hsupp : (Finset.univ.filter fun i ↦ x i ≠ 0).card ≤ k) :
    m * ∑ i : Fin n, |x i| ≤ ‖∑ i : Fin n, x i • V i‖ := by
  let P : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < x i
  let N : Finset (Fin n) := Finset.univ.filter fun i ↦ x i < 0
  have hP_le : P.card ≤ k := (Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.ne'⟩).trans
      hsupp
  have hN_le : N.card ≤ k := (Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.ne⟩).trans
      hsupp
  have hdisj : Disjoint P N := Finset.disjoint_left.mpr fun i hiP hiN ↦ by
    linarith [(Finset.mem_filter.mp hiP).2, (Finset.mem_filter.mp hiN).2]
  have hP_sdiff : P ⊆ Finset.univ \ N := Finset.subset_sdiff.mpr ⟨Finset.subset_univ P, hdisj⟩
  have hk_sdiff : k ≤ (Finset.univ \ N).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ N), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq
    (show k - P.card ≤ ((Finset.univ \ N) \ P).card by
      rw [Finset.card_sdiff_of_subset hP_sdiff]; omega)
  let S := P ∪ R
  have hS_sdiff : S ⊆ Finset.univ \ N :=
    Finset.union_subset hP_sdiff (hR_sub.trans Finset.sdiff_subset)
  have hS_card : S.card = k := by
    have hPR : Disjoint P R := Finset.disjoint_left.mpr fun i hiP hiR ↦
      (Finset.mem_sdiff.mp (hR_sub hiR)).2 hiP
    rw [Finset.card_union_of_disjoint hPR, hR_card]; omega
  obtain ⟨j, hj⟩ := exists_row_kSubsetIncidenceMatrix S hS_card
  refine norm_sum_smul_ge_l1_of_row hUV x j ?_ ?_
  · intro i hi
    have hiS : i ∈ S :=
      Finset.subset_union_left (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    exact (mem_rowSupport_iff (kSubsetIncidenceMatrix n k) j i).mp (hj ▸ hiS)
  · intro i hi
    have hi_not_S : i ∉ S := fun hiS ↦
      (Finset.mem_sdiff.mp (hS_sdiff hiS)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    rcases (isBinaryMatrix_iff _).mp (isBinaryMatrix_kSubsetIncidenceMatrix n k) j i with h0 | h1
    · exact h0
    · exact absurd ((mem_rowSupport_iff (kSubsetIncidenceMatrix n k) j i).mpr h1) (hj ▸ hi_not_S)

/-- **Lemma `lem:reductiontoVCdimension` (`LowerBoundBeyondnchoosek.tex:8-36`)**:
if `S` is shattered by `rowSupportFamily A`, then every vector `x` supported on `S` satisfies
`m * ‖x‖₁ ≤ ‖V x‖₂`. -/
theorem norm_sum_smul_ge_l1_of_shattered {d N n : ℕ} {A : Matrix (Fin N) (Fin n) ℝ}
    (hA : IsBinaryMatrix A) {m : ℝ} {U : Fin N → EuclideanSpace ℝ (Fin d)}
    {V : Fin n → EuclideanSpace ℝ (Fin d)} (hUV : IsMarginEmbedding A m 0 U V)
    {S : Finset (Fin n)} (hshat : (rowSupportFamily A).Shatters S)
    {x : Fin n → ℝ} (hx : ∀ i ∉ S, x i = 0) :
    m * ∑ i : Fin n, |x i| ≤ ‖∑ i : Fin n, x i • V i‖ := by
  let P : Finset (Fin n) := S.filter fun i ↦ 0 < x i
  obtain ⟨R, hR_mem, hSR⟩ := hshat.subset_iff.mp (Finset.filter_subset (fun i ↦ 0 < x i) S)
  obtain ⟨j, rfl⟩ := (mem_rowSupportFamily_iff A R).mp hR_mem
  refine norm_sum_smul_ge_l1_of_row hUV x j ?_ ?_
  · intro i hi
    have hiS : i ∈ S := by by_contra hni; have := hx i hni; linarith
    have hiP : i ∈ S ∩ rowSupport A j := hSR ▸ Finset.mem_filter.mpr ⟨hiS, hi⟩
    exact (mem_rowSupport_iff A j i).mp (Finset.mem_inter.mp hiP).2
  · intro i hi
    have hiS : i ∈ S := by by_contra hni; have := hx i hni; linarith
    have hi_not_R : i ∉ rowSupport A j := fun hiR ↦ by
      have hiP : i ∈ P := by
        dsimp [P]; rw [← hSR]; exact Finset.mem_inter.mpr ⟨hiS, hiR⟩
      linarith [(Finset.mem_filter.mp hiP).2]
    rcases (isBinaryMatrix_iff A).mp hA j i with h0 | h1
    · exact h0
    · exact absurd ((mem_rowSupport_iff A j i).mpr h1) hi_not_R

end SparseReduction

/-! ## 4. Sign-Averaging & Main Bounds (`thm:mainlowerbound`, `rem:ksparsegeneralization`) -/

section MainLowerBounds

private def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- Sign-averaging over `Fin n → Bool`: for unit vectors `{V i}`, any subset `T` admits a sign
assignment with `‖∑ i ∈ T, ± V i‖ ≤ √(|T|)`. -/
private lemma exists_sign_norm_sum_le_sqrt {d n : ℕ} {V : Fin n → EuclideanSpace ℝ (Fin d)}
    (hV : ∀ i, ‖V i‖ = 1) (T : Finset (Fin n)) :
    ∃ σ : Fin n → Bool, ‖∑ i ∈ T, boolSign (σ i) • V i‖ ≤ Real.sqrt (T.card : ℝ) := by
  have hsum_sq : (∑ σ : Fin n → Bool, ‖∑ i ∈ T, boolSign (σ i) • V i‖ ^ 2) =
      ((Fintype.card (Fin n → Bool) : ℕ) : ℝ) * (T.card : ℝ) := by
    have hexpand : ∀ σ : Fin n → Bool,
        ‖∑ i ∈ T, boolSign (σ i) • V i‖ ^ 2 =
          ∑ i ∈ T, ∑ l ∈ T, boolSign (σ i) * boolSign (σ l) * ⟪V i, V l⟫_ℝ := by
      intro σ
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hdiag : ∀ i l : Fin n, (∑ σ : Fin n → Bool, boolSign (σ i) * boolSign (σ l)) =
        if i = l then (Fintype.card (Fin n → Bool) : ℝ) else 0 := by
      intro i l
      split_ifs with hil
      · subst hil
        have h1 : ∀ σ : Fin n → Bool, boolSign (σ i) * boolSign (σ i) = 1 :=
          fun σ ↦ by cases σ i <;> simp [boolSign]
        simp [h1]
      · let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
          { toFun := fun σ j ↦ if j = i then !(σ j) else σ j
            invFun := fun σ j ↦ if j = i then !(σ j) else σ j
            left_inv := fun σ ↦ by ext j; dsimp; split_ifs <;> simp
            right_inv := fun σ ↦ by ext j; dsimp; split_ifs <;> simp }
        have hneg : ∑ σ : Fin n → Bool, boolSign (σ i) * boolSign (σ l) =
            - ∑ σ : Fin n → Bool, boolSign (σ i) * boolSign (σ l) := by
          conv_lhs => rw [← Equiv.sum_comp flip]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          have hfi : boolSign (flip σ i) = - boolSign (σ i) := by
            dsimp [flip, boolSign]; cases σ i <;> simp
          have hfl : boolSign (flip σ l) = boolSign (σ l) := by
            dsimp [flip]; simp [Ne.symm hil]
          rw [hfi, hfl]; ring
        linarith
    calc ∑ i ∈ T, ∑ σ : Fin n → Bool, ∑ l ∈ T, boolSign (σ i) * boolSign (σ l) * ⟪V i, V l⟫_ℝ
        = ∑ i ∈ T, ∑ l ∈ T,
            (∑ σ : Fin n → Bool, boolSign (σ i) * boolSign (σ l)) * ⟪V i, V l⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ i ∈ T, ∑ l ∈ T,
            (if i = l then (Fintype.card (Fin n → Bool) : ℝ) else 0) * ⟪V i, V l⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hdiag i l]
      _ = ∑ i ∈ T, (Fintype.card (Fin n → Bool) : ℝ) * ⟪V i, V i⟫_ℝ := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro l _ hli; simp [Ne.symm hli]
          · intro hiT; exact absurd hi hiT
      _ = (Fintype.card (Fin n → Bool) : ℝ) * (T.card : ℝ) := by
          simp_rw [real_inner_self_eq_norm_sq, hV, one_pow, mul_one, Finset.sum_const,
            nsmul_eq_mul]
          ring
  have hex : ∃ σ : Fin n → Bool, ‖∑ i ∈ T, boolSign (σ i) • V i‖ ^ 2 ≤ (T.card : ℝ) := by
    by_contra hnone; push Not at hnone
    have hgt : ((Fintype.card (Fin n → Bool) : ℕ) : ℝ) * (T.card : ℝ) <
        ∑ σ : Fin n → Bool, ‖∑ i ∈ T, boolSign (σ i) • V i‖ ^ 2 := by
      calc ((Fintype.card (Fin n → Bool) : ℕ) : ℝ) * (T.card : ℝ)
          = ∑ _σ : Fin n → Bool, (T.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
        _ < ∑ σ : Fin n → Bool, ‖∑ i ∈ T, boolSign (σ i) • V i‖ ^ 2 :=
            Finset.sum_lt_sum (fun σ _ ↦ (hnone σ).le) ⟨fun _ ↦ true, Finset.mem_univ _, hnone _⟩
    linarith
  obtain ⟨σ, hσ⟩ := hex
  exact ⟨σ, Real.le_sqrt_of_sq_le hσ⟩

/-- Shared packing core for Theorem 4 (`8 ≤ k`) and Theorem 6 (`rem:ksparsegeneralization`). -/
private lemma log_card_div_log_le_of_almostDisjoint {d n s : ℕ} (hs : 1 ≤ s) {m : ℝ} (hm : 0 < m)
    {V : Fin n → EuclideanSpace ℝ (Fin d)} (hV : ∀ i, ‖V i‖ = 1)
    (F : Finset (Finset (Fin n))) (hF_card : ∀ T ∈ F, T.card = s)
    (hF_inter : ∀ T ∈ F, ∀ T' ∈ F, T ≠ T' → ((T ∩ T').card : ℝ) < (s : ℝ) / 2)
    (hsep : ∀ T ∈ F, ∀ T' ∈ F, T ≠ T' → ∀ x : Fin n → ℝ,
      (∀ i ∉ T ∪ T', x i = 0) → m * ∑ i : Fin n, |x i| ≤ ‖∑ i : Fin n, x i • V i‖) :
    Real.log (F.card : ℝ) / Real.log (1 + 2 / (m * Real.sqrt (s : ℝ))) ≤ (d : ℝ) := by
  rcases Nat.eq_zero_or_pos F.card with hF0 | hFpos
  · simp [hF0]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsqrt_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_pos
  have hchoose_σ := exists_sign_norm_sum_le_sqrt hV
  let σ : Finset (Fin n) → (Fin n → Bool) := fun T ↦ Classical.choose (hchoose_σ T)
  let y : Finset (Fin n) → EuclideanSpace ℝ (Fin d) :=
    fun T ↦ (Real.sqrt (s : ℝ))⁻¹ • ∑ i ∈ T, boolSign (σ T i) • V i
  have hy_ball : ∀ T ∈ F, y T ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro T hT
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos)]
    have hnorm : ‖∑ i ∈ T, boolSign (σ T i) • V i‖ ≤ Real.sqrt (s : ℝ) := by
      simpa [hF_card T hT] using Classical.choose_spec (hchoose_σ T)
    calc (Real.sqrt (s : ℝ))⁻¹ * ‖∑ i ∈ T, boolSign (σ T i) • V i‖
        ≤ (Real.sqrt (s : ℝ))⁻¹ * Real.sqrt (s : ℝ) := by gcongr
      _ = 1 := inv_mul_cancel₀ hsqrt_pos.ne'
  have hy_sep : ∀ T ∈ F, ∀ T' ∈ F, T ≠ T' → m * Real.sqrt (s : ℝ) ≤ dist (y T) (y T') := by
    intro T hT T' hT' hTT'
    let x : Fin n → ℝ := fun i ↦
      (if i ∈ T then boolSign (σ T i) else 0) - (if i ∈ T' then boolSign (σ T' i) else 0)
    have hx_supp : ∀ i ∉ T ∪ T', x i = 0 := fun i hi ↦ by
      rw [Finset.mem_union, not_or] at hi; simp [x, hi.1, hi.2]
    have hx_vec : ∑ i : Fin n, x i • V i =
        (∑ i ∈ T, boolSign (σ T i) • V i) - (∑ i ∈ T', boolSign (σ T' i) • V i) := by
      simp_rw [x, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hsum_l1 : (s : ℝ) ≤ ∑ i : Fin n, |x i| := by
      have hdisj : Disjoint (T \ T') (T' \ T) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
      have hsub1 : ∑ i ∈ T \ T', |x i| = ((T \ T').card : ℝ) := by
        calc ∑ i ∈ T \ T', |x i| = ∑ _i ∈ T \ T', (1 : ℝ) := Finset.sum_congr rfl fun i hi ↦ by
              rcases Finset.mem_sdiff.mp hi with ⟨hiT, hiT'⟩
              simp only [x, hiT, ↓reduceIte, hiT', sub_zero]; cases σ T i <;> simp [boolSign]
          _ = ((T \ T').card : ℝ) := by simp
      have hsub2 : ∑ i ∈ T' \ T, |x i| = ((T' \ T).card : ℝ) := by
        calc ∑ i ∈ T' \ T, |x i| = ∑ _i ∈ T' \ T, (1 : ℝ) := Finset.sum_congr rfl fun i hi ↦ by
              rcases Finset.mem_sdiff.mp hi with ⟨hiT', hiT⟩
              simp only [x, hiT, ↓reduceIte, hiT', zero_sub, abs_neg]
              cases σ T' i <;> simp [boolSign]
          _ = ((T' \ T).card : ℝ) := by simp
      have hle_sum : ∑ i ∈ (T \ T') ∪ (T' \ T), |x i| ≤ ∑ i : Fin n, |x i| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
      rw [Finset.sum_union hdisj, hsub1, hsub2] at hle_sum
      have hc1 : (T \ T').card + (T ∩ T').card = s := by
        rw [Finset.card_sdiff_add_card_inter, hF_card T hT]
      have hc2 : (T' \ T).card + (T ∩ T').card = s := by
        rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter, hF_card T' hT']
      have hreal : ((T \ T').card : ℝ) + ((T' \ T).card : ℝ) + 2 * ((T ∩ T').card : ℝ) =
          2 * (s : ℝ) := by
        exact_mod_cast (by omega : (T \ T').card + (T' \ T).card + 2 * (T ∩ T').card = 2 * s)
      linarith [hF_inter T hT T' hT' hTT']
    have hnorm_ge : m * (s : ℝ) ≤ ‖(∑ i ∈ T, boolSign (σ T i) • V i) -
        (∑ i ∈ T', boolSign (σ T' i) • V i)‖ := by
      rw [← hx_vec]
      exact (mul_le_mul_of_nonneg_left hsum_l1 hm.le).trans (hsep T hT T' hT' hTT' x hx_supp)
    rw [dist_eq_norm]
    dsimp [y]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos)]
    have hsq : Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) = s := Real.mul_self_sqrt hs_pos.le
    calc m * Real.sqrt (s : ℝ) = (Real.sqrt (s : ℝ))⁻¹ * (m * (s : ℝ)) := by
          field_simp [hsqrt_pos.ne']
          linarith [show m * (Real.sqrt s * Real.sqrt s) = m * s by rw [hsq]]
      _ ≤ (Real.sqrt (s : ℝ))⁻¹ * ‖(∑ i ∈ T, boolSign (σ T i) • V i) -
            (∑ i ∈ T', boolSign (σ T' i) • V i)‖ := by gcongr
  have hy_inj : Set.InjOn y F := fun T hT T' hT' heq ↦ by
    by_contra hne
    have := hy_sep T hT T' hT' hne
    rw [heq, dist_self] at this
    linarith [mul_pos hm hsqrt_pos]
  let P := F.image y
  have hpack := card_le_of_pairwise_dist_ge_closedBall zero_le_one (mul_pos hm hsqrt_pos)
    (fun z hz ↦ by rcases Finset.mem_image.mp hz with ⟨T, hT, rfl⟩; exact hy_ball T hT)
    (fun z hz z' hz' hzz' ↦ by
      rcases Finset.mem_image.mp hz with ⟨T, hT, rfl⟩
      rcases Finset.mem_image.mp hz' with ⟨T', hT', rfl⟩
      exact hy_sep T hT T' hT' fun h ↦ hzz' (congrArg y h))
  rw [Finset.card_image_of_injOn hy_inj, mul_one] at hpack
  have hlog_pos : 0 < Real.log (1 + 2 / (m * Real.sqrt (s : ℝ))) :=
    Real.log_pos (by linarith [show 0 < 2 / (m * Real.sqrt (s : ℝ)) by positivity])
  refine (div_le_iff₀ hlog_pos).mpr ?_
  calc Real.log (F.card : ℝ)
      ≤ Real.log ((1 + 2 / (m * Real.sqrt (s : ℝ))) ^ d) :=
        Real.log_le_log (Nat.cast_pos.mpr hFpos) hpack
    _ = (d : ℝ) * Real.log (1 + 2 / (m * Real.sqrt (s : ℝ))) := Real.log_pow _ d

/-- Elementary binomial lower bound `(n / k : ℝ) ^ k ≤ (n.choose k : ℝ)` for `1 ≤ k ≤ n`. -/
private lemma div_pow_le_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) / (k : ℝ)) ^ k ≤ (Nat.choose n k : ℝ) := by
  have hprod : (n.choose k : ℝ) * (Nat.factorial k : ℝ) =
      ∏ j ∈ Finset.range k, ((n : ℝ) - j) := by
    have hnat : n.choose k * Nat.factorial k = ∏ j ∈ Finset.range k, (n - j) := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_prod_range]
    have hreal : (n.choose k : ℝ) * (Nat.factorial k : ℝ) =
        ((∏ j ∈ Finset.range k, (n - j) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hreal, Nat.cast_prod]
    exact Finset.prod_congr rfl fun j hj ↦ Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hkn)
  have hkfact : (Nat.factorial k : ℝ) = ∏ j ∈ Finset.range k, ((k : ℝ) - j) := by
    have hperm : ∏ j ∈ Finset.range k, (k - j) = ∏ j ∈ Finset.range k, (j + 1) := by
      rw [← Finset.prod_range_reflect (fun j ↦ j + 1) k]
      exact Finset.prod_congr rfl fun j hj ↦ by have := Finset.mem_range.mp hj; omega
    have hnat : Nat.factorial k = ∏ j ∈ Finset.range k, (k - j) := by
      rw [hperm, Finset.prod_range_add_one_eq_factorial]
    have hreal : (Nat.factorial k : ℝ) = ((∏ j ∈ Finset.range k, (k - j) : ℕ) : ℝ) :=
      by exact_mod_cast hnat
    rw [hreal, Nat.cast_prod]
    exact Finset.prod_congr rfl fun j hj ↦ Nat.cast_sub (Finset.mem_range.mp hj).le
  calc ((n : ℝ) / (k : ℝ)) ^ k
      = ∏ _j ∈ Finset.range k, ((n : ℝ) / (k : ℝ)) := by
        rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ j ∈ Finset.range k, (((n : ℝ) - j) / ((k : ℝ) - j)) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
        have hk_j : (0 : ℝ) < (k : ℝ) - j := by
          have : (j : ℝ) < k := by exact_mod_cast Finset.mem_range.mp hj
          linarith
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        rw [div_le_div_iff₀ hk_pos hk_j]
        have hn_ge_k : (k : ℝ) ≤ n := by exact_mod_cast hkn
        nlinarith
    _ = (Nat.choose n k : ℝ) := by
        rw [Finset.prod_div_distrib, ← hkfact, ← hprod, mul_div_cancel_right₀ _ (by positivity)]

/-- **Theorem `thm:mainlowerbound` (`Introduction.tex:250-257`, `LowerBoundsv1.tex:19-55`)**:
there exists a universal constant `C > 0` (`C = 1 / 64`) such that whenever `1 ≤ k`, `3 * k ≤ n`,
and `0 < restrictedMargin d S_{n,k}`, we have
`C * (k * log(n / k) / log(1 + 2 / (m * √k))) ≤ d`. -/
theorem exists_universal_const_dim_ge_kSubset :
    ∃ C > 0, ∀ {d n k : ℕ}, 1 ≤ k → 3 * k ≤ n →
      0 < restrictedMargin d (kSubsetIncidenceMatrix n k) →
      C * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) /
        Real.log (1 + 2 * (restrictedMargin d (kSubsetIncidenceMatrix n k) *
          Real.sqrt (k : ℝ))⁻¹)) ≤ (d : ℝ) := by
  refine ⟨(1 / 64 : ℝ), by norm_num, ?_⟩
  intro d n k hk hnk hm_pos
  let m := restrictedMargin d (kSubsetIncidenceMatrix n k)
  change (1 / 64 : ℝ) * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) /
    Real.log (1 + 2 * (m * Real.sqrt (k : ℝ))⁻¹)) ≤ (d : ℝ)
  have hm_pos' : 0 < m := hm_pos
  have hmem := exists_attaining_kSubset (by omega : k ≤ n) (by omega) hm_pos
  rcases (hasMarginEmbedding_iff d (kSubsetIncidenceMatrix n k) m 0).mp hmem with ⟨U, V, hUV⟩
  have hUV' := (isMarginEmbedding_iff (kSubsetIncidenceMatrix n k) m 0 U V).mp hUV
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hm_sqrt_le : m * Real.sqrt (k : ℝ) ≤ 1 := by
    obtain ⟨T, -, hT_card⟩ := Finset.exists_subset_card_eq
      (show k ≤ (Finset.univ : Finset (Fin n)).card by simpa using (by omega : k ≤ n))
    obtain ⟨σ, hσ⟩ := exists_sign_norm_sum_le_sqrt hUV'.2.2.1 T
    let x : Fin n → ℝ := fun i ↦ if i ∈ T then boolSign (σ i) else 0
    have hsupp : (Finset.univ.filter fun i ↦ x i ≠ 0).card ≤ k := by
      rw [← hT_card]
      exact Finset.card_le_card fun i hi ↦ by
        by_contra hiT; exact (Finset.mem_filter.mp hi).2 (by simp [x, hiT])
    have hx_vec : ∑ i : Fin n, x i • V i = ∑ i ∈ T, boolSign (σ i) • V i := by
      simp_rw [x, ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    have hx_l1 : ∑ i : Fin n, |x i| = (k : ℝ) := by
      calc ∑ i : Fin n, |x i| = ∑ i ∈ T, |boolSign (σ i)| := by
            simp_rw [x, apply_ite abs, abs_zero, ← Finset.sum_filter,
              Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ _i ∈ T, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by cases σ i <;> simp [boolSign]
        _ = (k : ℝ) := by simp [hT_card]
    have hl1 := norm_sum_smul_ge_l1_of_kSubset_embedding hnk hUV hsupp
    rw [hx_vec, hx_l1] at hl1; rw [hT_card] at hσ
    have hmk : m * (k : ℝ) ≤ Real.sqrt (k : ℝ) := hl1.trans hσ
    conv_lhs at hmk => rw [(Real.mul_self_sqrt hk_pos.le).symm, ← mul_assoc]
    conv_rhs at hmk => rw [← one_mul (Real.sqrt (k : ℝ))]
    exact le_of_mul_le_mul_right hmk hsk_pos
  have hlog_nk_pos : 0 < Real.log ((n : ℝ) / (k : ℝ)) := by
    refine Real.log_pos ?_
    have : (3 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; exact_mod_cast hnk
    linarith
  have hden_pos : 0 < Real.log (1 + 2 * (m * Real.sqrt (k : ℝ))⁻¹) :=
    Real.log_pos (by linarith [show 0 < 2 * (m * Real.sqrt (k : ℝ))⁻¹ by positivity])
  by_cases hk8 : k < 8
  · have hwell := dim_ge_log_choose_div_weller hm_pos hmem
    have hlog_choose : (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) ≤
        Real.log (Nat.choose n k : ℝ) := by
      calc (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))
          = Real.log (((n : ℝ) / (k : ℝ)) ^ k) := (Real.log_pow _ k).symm
        _ ≤ Real.log (Nat.choose n k : ℝ) :=
            Real.log_le_log (by positivity) (div_pow_le_choose hk (by omega))
    have hsk_le3 : Real.sqrt (k : ℝ) ≤ 3 := by
      calc Real.sqrt (k : ℝ) ≤ Real.sqrt (3 ^ 2) :=
            Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k ≤ 9))
        _ = 3 := Real.sqrt_sq (by norm_num)
    let t := (m * Real.sqrt (k : ℝ))⁻¹
    have ht_pos : 0 < t := by positivity
    have h1m_le : 1 + 1 / m ≤ (1 + 2 * t) ^ 2 := by
      have h1m_eq : 1 / m = Real.sqrt (k : ℝ) * t := by
        dsimp [t]; field_simp [hm_pos'.ne', hsk_pos.ne']
      have h3t : Real.sqrt (k : ℝ) * t ≤ 3 * t := mul_le_mul_of_nonneg_right hsk_le3 ht_pos.le
      nlinarith [sq_nonneg t]
    have hlog1m_pos : 0 < Real.log (1 + 1 / m) :=
      Real.log_pos (by linarith [one_div_pos.mpr hm_pos'])
    have hlog1m_le : Real.log (1 + 1 / m) ≤ 2 * Real.log (1 + 2 * t) := by
      calc Real.log (1 + 1 / m) ≤ Real.log ((1 + 2 * t) ^ 2) :=
            Real.log_le_log (by positivity) h1m_le
        _ = 2 * Real.log (1 + 2 * t) := by rw [Real.log_pow]; norm_num
    have hhalf : (1 / 2 : ℝ) * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) /
        Real.log (1 + 2 * (m * Real.sqrt (k : ℝ))⁻¹)) ≤ (d : ℝ) := by
      calc (1 / 2 : ℝ) * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) / Real.log (1 + 2 * t))
          = ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) / (2 * Real.log (1 + 2 * t)) := by ring
        _ ≤ Real.log (Nat.choose n k : ℝ) / Real.log (1 + 1 / m) :=
            div_le_div₀ (by positivity) hlog_choose hlog1m_pos hlog1m_le
        _ ≤ (d : ℝ) := hwell
    have hquot_nn : 0 ≤ (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) /
        Real.log (1 + 2 * (m * Real.sqrt (k : ℝ))⁻¹) := by positivity
    linarith
  · have hk_ge8 : 8 ≤ k := by omega
    let s := k / 8
    have hs1 : 1 ≤ s := by dsimp [s]; omega
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
    have hsn : s < n := Nat.lt_of_le_of_lt (Nat.div_le_self k 8) (by omega)
    obtain ⟨F, hF_card, hF_inter, hF_size⟩ := exists_almostDisjoint_family hs1 hsn
    have hsep : ∀ T ∈ F, ∀ T' ∈ F, T ≠ T' → ∀ x : Fin n → ℝ,
        (∀ i ∉ T ∪ T', x i = 0) → m * ∑ i : Fin n, |x i| ≤ ‖∑ i : Fin n, x i • V i‖ := by
      intro T hT T' hT' _ x hx
      have hsupp : (Finset.univ.filter fun i ↦ x i ≠ 0).card ≤ k := by
        calc (Finset.univ.filter fun i ↦ x i ≠ 0).card
            ≤ (T ∪ T').card := Finset.card_le_card fun i hi ↦ by
              by_contra hiU; exact (Finset.mem_filter.mp hi).2 (hx i hiU)
          _ ≤ T.card + T'.card := Finset.card_union_le T T'
          _ = 2 * s := by rw [hF_card T hT, hF_card T' hT']; ring
          _ ≤ k := by dsimp [s]; omega
      exact norm_sum_smul_ge_l1_of_kSubset_embedding hnk hUV hsupp
    have hpack := log_card_div_log_le_of_almostDisjoint hs1 hm_pos' hUV'.2.2.1 F
      hF_card hF_inter hsep
    have h4sk : 4 * s ≤ k := by dsimp [s]; omega
    have hk16s : k ≤ 16 * s := by dsimp [s]; omega
    have hlog_4s : Real.log ((n : ℝ) / (k : ℝ)) ≤ Real.log ((n : ℝ) / (4 * (s : ℝ))) :=
      Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_left hn_pos.le (by positivity) (by exact_mod_cast h4sk))
    have hlogF_ge : ((k : ℝ) / 32) * Real.log ((n : ℝ) / (k : ℝ)) ≤ Real.log (F.card : ℝ) := by
      have hF_pos : 0 < ((n : ℝ) / (4 * (s : ℝ))) ^ ((s : ℝ) / 2) :=
        Real.rpow_pos_of_pos (by positivity) _
      have hk32 : (k : ℝ) / 32 ≤ (s : ℝ) / 2 := by
        have : (k : ℝ) ≤ 16 * (s : ℝ) := by exact_mod_cast hk16s
        linarith
      calc ((k : ℝ) / 32) * Real.log ((n : ℝ) / (k : ℝ))
          ≤ ((s : ℝ) / 2) * Real.log ((n : ℝ) / (4 * (s : ℝ))) :=
            mul_le_mul hk32 hlog_4s hlog_nk_pos.le (by positivity)
        _ = Real.log (((n : ℝ) / (4 * (s : ℝ))) ^ ((s : ℝ) / 2)) :=
            (Real.log_rpow (by positivity) _).symm
        _ ≤ Real.log (F.card : ℝ) := Real.log_le_log hF_pos hF_size
    have hlog_s_le : Real.log (1 + 2 / (m * Real.sqrt (s : ℝ))) ≤
        2 * Real.log (1 + 2 * (m * Real.sqrt (k : ℝ))⁻¹) := by
      have hsk_4 : Real.sqrt (k : ℝ) ≤ 4 * Real.sqrt (s : ℝ) := by
        calc Real.sqrt (k : ℝ) ≤ Real.sqrt (4 ^ 2 * (s : ℝ)) :=
              Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k ≤ 16 * s))
          _ = 4 * Real.sqrt (s : ℝ) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      let t := 2 * (m * Real.sqrt (k : ℝ))⁻¹
      have ht2 : 2 ≤ t := by
        dsimp [t]; rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
      have h1s_le : 1 + 2 / (m * Real.sqrt (s : ℝ)) ≤ (1 + t) ^ 2 := by
        have hms_le : 2 / (m * Real.sqrt (s : ℝ)) ≤ 4 * t := by
          dsimp [t]
          rw [← div_eq_mul_inv, show 4 * (2 / (m * Real.sqrt (k : ℝ))) =
              8 / (m * Real.sqrt (k : ℝ)) by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
          calc 2 * (m * Real.sqrt (k : ℝ)) ≤ 2 * (m * (4 * Real.sqrt (s : ℝ))) := by gcongr
            _ = 8 * (m * Real.sqrt (s : ℝ)) := by ring
        nlinarith
      calc Real.log (1 + 2 / (m * Real.sqrt (s : ℝ)))
          ≤ Real.log ((1 + t) ^ 2) := Real.log_le_log (by positivity) h1s_le
        _ = 2 * Real.log (1 + t) := by rw [Real.log_pow]; norm_num
    have hlogs_pos : 0 < Real.log (1 + 2 / (m * Real.sqrt (s : ℝ))) :=
      Real.log_pos (by linarith [show 0 < 2 / (m * Real.sqrt (s : ℝ)) by positivity])
    calc (1 / 64 : ℝ) * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) /
          Real.log (1 + 2 * (m * Real.sqrt (k : ℝ))⁻¹))
        = (((k : ℝ) / 32) * Real.log ((n : ℝ) / (k : ℝ))) /
            (2 * Real.log (1 + 2 * (m * Real.sqrt (k : ℝ))⁻¹)) := by ring
      _ ≤ Real.log (F.card : ℝ) / Real.log (1 + 2 / (m * Real.sqrt (s : ℝ))) :=
          div_le_div₀ (by positivity) hlogF_ge hlogs_pos hlog_s_le
      _ ≤ (d : ℝ) := hpack

/-- **Theorem `rem:ksparsegeneralization` (`LowerBoundBeyondnchoosek.tex:42-113`)**:
VC-shattering generalization to an arbitrary exact `k`-sparse binary matrix `A`, stated for
any `α` with `1 ≤ Nat.floor (α * k)` (specializing to `0 < α ≤ 1 / 2` in the paper). -/
theorem dim_ge_of_shattered_almostDisjoint_family {d N n k : ℕ} {A : Matrix (Fin N) (Fin n) ℝ}
    (hA : IsExactKSparseMatrix k A) {m : ℝ} (hm : 0 < m)
    {U : Fin N → EuclideanSpace ℝ (Fin d)} {V : Fin n → EuclideanSpace ℝ (Fin d)}
    (hUV : IsMarginEmbedding A m 0 U V) {α : ℝ}
    (hs : 1 ≤ Nat.floor (α * (k : ℝ))) (F : Finset (Finset (Fin n)))
    (hF_card : ∀ T ∈ F, T.card = Nat.floor (α * (k : ℝ)))
    (hF_inter : ∀ T ∈ F, ∀ T' ∈ F, T ≠ T' →
      ((T ∩ T').card : ℝ) < (Nat.floor (α * (k : ℝ)) : ℝ) / 2)
    (hF_shat : ∀ T ∈ F, ∀ T' ∈ F, T ≠ T' → (rowSupportFamily A).Shatters (T ∪ T')) :
    Real.log (F.card : ℝ) /
      Real.log (1 + 2 / (m * Real.sqrt (Nat.floor (α * (k : ℝ)) : ℝ))) ≤ (d : ℝ) := by
  have hbin := ((isExactKSparseMatrix_iff k A).mp hA).1
  have hV := ((isMarginEmbedding_iff A m 0 U V).mp hUV).2.2.1
  exact log_card_div_log_le_of_almostDisjoint hs hm hV F hF_card hF_inter
    fun T hT T' hT' hTT' _x hx ↦
      norm_sum_smul_ge_l1_of_shattered hbin hUV (hF_shat T hT T' hT' hTT') hx

end MainLowerBounds

end Papers.arxiv_2605_23556
