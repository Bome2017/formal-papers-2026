module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijun Feng, Yongzhen Xu, Lvzhou Li, Gongde
   Guo, Song Lin, "Exponential quantum space advantage for Shannon entropy estimation in data
   streams", arXiv:2604.18014, https://arxiv.org/abs/2604.18014. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.MultiPass
public import Papers.arxiv_2604_18014.Defs
public import Papers.arxiv_2604_18014.QuantumStreaming
import CslibFrontier.Computability.Communication.Randomized
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_18014.GapHammingLowerBound

/-!
# Classical Multi-Pass Lower Bound and Exponential Space Separation (`arXiv:2604.18014`)

This module formalizes **Section 4.2**, **Theorem 2** (`main.tex:366-372`), **Supplemental Note 4**
(`main.tex:848-946`), the **Exponential Space Separation** summarized in **Table 1**
(`main.tex:175-208`), and concrete non-degenerate non-vacuity witnesses for `arXiv:2604.18014`:

## Main definitions

- `ghdAliceStream`, `ghdBobStream`: Alice's and Bob's `m`-element substreams over `Fin (2 * m)`
  encoding `x, y : Cslib.BitString m` (`main.tex:874-877`).
- `IsClassicalEntropyApprox`: predicate that a `Cslib.Streaming.MultiPass.Randomized` `T`-pass
  streaming algorithm achieves an `(ε, δ)`-approximation of `streamEntropy` on streams of length
  `L`.
- `ghdStreamHalfLen`: the parameter `m(ε) = ⌊1 / (16 * ε² * (log₂ (1 / ε))²)⌋₊`.

## Main results

- `streamEntropy_ghd_concat`: exact identity
  `streamEntropy (ghdAliceStream x ++ ghdBobStream y) = log₂ m + hammingDist x y / m`
  (`main.tex:882`).
- `ghd_entropy_threshold_sep`: the midpoint threshold `τ = log₂ m + 1/2 - ε / √m` separates the
  `ghdNear` and `ghdFar` cases whenever `m ≥ 2`, `0 ≤ ε`, and `ε * (log₂ m + 1 / 2) < 1 / √m`.
- `theorem_classical_lower_bound` (**Theorem 2**, `main.tex:366-372`): any randomized `T`-pass
  classical streaming algorithm achieving an `(ε, δ)`-approximation (`0 ≤ δ < 1 / 2`) of Shannon
  entropy must use `Ω(1 / (T * ε² * log₂²(1 / ε)))` bits of space.
- `exponential_quantum_space_advantage` (**Table 1**, `main.tex:175-208`): simultaneous upper and
  lower bounds showing logarithmic quantum space `O(log(1/ε))` vs polynomial classical space
  `Ω(1 / (ε * log₂²(1/ε) * √(log₂(1/ε))))` at the same `Õ(1/ε)` pass budget.
-/

public section

namespace Papers.arxiv_2604_18014

open Finset Real Cslib.Communication Cslib.Streaming

/-! ### GHD-to-Entropy Stream Reduction (Supplemental Note 4, `main.tex:872-910`) -/

/-- Alice's substream `A_x = ⟨j + m * x_j⟩_{j < m}` over `Fin (2 * m)` (`main.tex:874`). -/
@[expose] def ghdAliceStream {m : ℕ} (x : Cslib.BitString m) : List (Fin (2 * m)) :=
  List.ofFn fun j : Fin m => ⟨j.val + if x j then m else 0, by split_ifs <;> omega⟩

/-- Bob's substream `A_y = ⟨j + m * y_j⟩_{j < m}` over `Fin (2 * m)` (`main.tex:875`). -/
@[expose] def ghdBobStream {m : ℕ} (y : Cslib.BitString m) : List (Fin (2 * m)) :=
  List.ofFn fun j : Fin m => ⟨j.val + if y j then m else 0, by split_ifs <;> omega⟩

theorem ghdAliceStream_length {m : ℕ} (x : Cslib.BitString m) :
    (ghdAliceStream x).length = m := by
  simp [ghdAliceStream]

theorem ghdBobStream_length {m : ℕ} (y : Cslib.BitString m) :
    (ghdBobStream y).length = m := by
  simp [ghdBobStream]

theorem ghdConcat_length {m : ℕ} (x y : Cslib.BitString m) :
    (ghdAliceStream x ++ ghdBobStream y).length = 2 * m := by
  simp [ghdAliceStream_length, ghdBobStream_length]; omega

private def ghdAlphabetEquiv (m : ℕ) : Fin m × Bool ≃ Fin (2 * m) where
  toFun p := ⟨p.1.val + if p.2 then m else 0, by split_ifs <;> omega⟩
  invFun a :=
    if h : a.val < m then (⟨a.val, h⟩, false)
    else (⟨a.val - m, by omega⟩, true)
  left_inv := fun ⟨j, b⟩ => by
    cases b
    · simp
    · have hge : ¬ (j.val + m < m) := by omega
      simp [hge]
  right_inv a := by
    ext
    dsimp only
    by_cases h : a.val < m
    · simp [h]
    · simp only [h, ↓reduceDIte, ↓reduceIte]; omega

private theorem count_ghdStream_equiv {m : ℕ} (x : Cslib.BitString m) (j : Fin m) (b : Bool) :
    (ghdAliceStream x).count (ghdAlphabetEquiv m (j, b)) = if x j = b then 1 else 0 := by
  rw [ghdAliceStream]
  have hinj : Function.Injective
      (fun i : Fin m =>
        (⟨i.val + if x i then m else 0, by split_ifs <;> omega⟩ : Fin (2 * m))) := by
    intro i₁ i₂ h
    have hv := congrArg Fin.val h
    dsimp only at hv
    cases hx1 : x i₁ <;> cases hx2 : x i₂ <;> simp [hx1, hx2] at hv <;> exact Fin.ext (by omega)
  have hnodup : (List.ofFn fun i : Fin m =>
      (⟨i.val + if x i then m else 0, by split_ifs <;> omega⟩ : Fin (2 * m))).Nodup :=
    List.nodup_ofFn.mpr hinj
  have hmem : ghdAlphabetEquiv m (j, b) ∈
      List.ofFn (fun i : Fin m =>
        (⟨i.val + if x i then m else 0, by split_ifs <;> omega⟩ : Fin (2 * m))) ↔ x j = b := by
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨i, hi⟩
      have hv := congrArg Fin.val hi
      simp only [ghdAlphabetEquiv, Equiv.coe_fn_mk] at hv
      have hij : i = j := by
        cases hxi : x i <;> cases b <;> simp [hxi] at hv <;> exact Fin.ext (by omega)
      subst hij
      cases hxj : x i <;> cases b <;> simp [hxj] at hv ⊢ <;> omega
    · intro hxb
      refine ⟨j, Fin.ext ?_⟩
      simp [ghdAlphabetEquiv, hxb]
  by_cases hxb : x j = b
  · simp only [hxb, ↓reduceIte]
    exact List.count_eq_one_of_mem hnodup (hmem.mpr hxb)
  · simp only [hxb, ↓reduceIte]
    exact List.count_eq_zero.mpr (mt hmem.mp hxb)

/-- **Exact entropy identity for the GHD stream reduction** (`main.tex:882`):
for any `m ≥ 1` and `x, y : Cslib.BitString m`,
`streamEntropy (ghdAliceStream x ++ ghdBobStream y) = log₂ m + hammingDist x y / m`. -/
theorem streamEntropy_ghd_concat {m : ℕ} (hm : 0 < m) (x y : Cslib.BitString m) :
    streamEntropy (ghdAliceStream x ++ ghdBobStream y) =
      Real.logb 2 m + (hammingDist x y : ℝ) / (m : ℝ) := by
  let A := ghdAliceStream x ++ ghdBobStream y
  have hlen : A.length = 2 * m := ghdConcat_length x y
  have hA : A ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [streamEntropy_eq_div_sum hA, hlen]
  rw [← (ghdAlphabetEquiv m).sum_comp, Fintype.sum_prod_type]
  have hpair : ∀ j : Fin m,
      ∑ b : Bool,
        (A.count (ghdAlphabetEquiv m (j, b)) : ℝ) *
          Real.logb 2 (((2 * m : ℕ) : ℝ) / (A.count (ghdAlphabetEquiv m (j, b)) : ℝ)) =
      2 * Real.logb 2 m + if x j ≠ y j then 2 else 0 := by
    intro j
    have hcnt : ∀ b : Bool,
        A.count (ghdAlphabetEquiv m (j, b)) =
          (if x j = b then 1 else 0) + (if y j = b then 1 else 0) := fun b => by
      simp only [A, List.count_append]
      rw [count_ghdStream_equiv x j b]
      exact congrArg ((if x j = b then 1 else 0) + ·) (count_ghdStream_equiv y j b)
    rw [Fintype.sum_bool, hcnt true, hcnt false]
    have hlog2m : Real.logb 2 (2 * (m : ℝ)) = 1 + Real.logb 2 m := by
      rw [Real.logb_mul (by norm_num) hm_pos.ne', Real.logb_self_eq_one (by norm_num)]
    cases hx : x j <;> cases hy : y j
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_zero, zero_mul, Nat.cast_add,
        Nat.cast_one, zero_add, Nat.cast_mul, Nat.cast_ofNat, ne_eq, not_true_eq_false]
      have hdiv : (2 * (m : ℝ)) / (1 + 1) = (m : ℝ) := by ring
      rw [hdiv]; ring
    · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_add, add_zero,
        Nat.cast_one, div_one, one_mul, Nat.cast_mul, Nat.cast_ofNat, ne_eq, not_false_eq_true,
        hlog2m]
      ring
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add, Nat.cast_one, div_one,
        one_mul, Nat.cast_mul, Nat.cast_ofNat, ne_eq, Bool.true_eq_false, not_false_eq_true,
        hlog2m]
      ring
    · simp only [Bool.true_eq_false, ↓reduceIte, add_zero, Nat.cast_zero, zero_mul, Nat.cast_add,
        Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, ne_eq, not_true_eq_false]
      have hdiv : (2 * (m : ℝ)) / (1 + 1) = (m : ℝ) := by ring
      rw [hdiv]; ring
  simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hhd : (Finset.univ.filter fun j : Fin m => x j ≠ y j).card = hammingDist x y := rfl
  rw [hhd, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hm_pos.ne']

/-- Exact separating midpoint threshold `τ(m, ε) = log₂ m + 1 / 2 - ε / √m` between the `ghdNear`
upper bound `(1 + ε)(log₂ m + 1/2 - 1/√m)` and the `ghdFar` lower bound
`(1 - ε)(log₂ m + 1/2 + 1/√m)`. -/
noncomputable def ghdEntropyThreshold (m : ℕ) (ε : ℝ) : ℝ :=
  Real.logb 2 m + 1 / 2 - ε / Real.sqrt m

/-- **Threshold separation lemma** (`main.tex:886-909`):
whenever `m ≥ 2`, `0 ≤ ε`, and `ε * (log₂ m + 1 / 2) < 1 / √m`, comparing any `ε`-approximation
`vHat` of `streamEntropy (ghdAliceStream x ++ ghdBobStream y)` against `ghdEntropyThreshold m ε`
solves `ghdRel m x y` exactly. -/
theorem ghd_entropy_threshold_sep {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε * (Real.logb 2 m + 1 / 2) < 1 / Real.sqrt m)
    {x y : Cslib.BitString m} {vHat : ℝ}
    (happrox : IsApproxValue ε (streamEntropy (ghdAliceStream x ++ ghdBobStream y)) vHat) :
    ghdRel m x y (decide (ghdEntropyThreshold m ε ≤ vHat)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt m := by
    rw [Real.le_sqrt (by norm_num) hm_pos.le]; linarith
  have hlogm_ge1 : 1 ≤ Real.logb 2 m := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 m := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hm2R
  have hε_lt1 : ε < 1 := by
    have hinv_le1 : 1 / Real.sqrt m ≤ 1 := by rw [div_le_one hsqrt_pos]; exact hsqrt_ge1
    nlinarith
  have hsqrt_div : Real.sqrt m / (m : ℝ) = 1 / Real.sqrt m := by
    have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    field_simp [hm_pos.ne', hsqrt_pos.ne']
    linarith
  have hH := streamEntropy_ghd_concat (by omega : 0 < m) x y
  obtain ⟨hlo, hhi⟩ := abs_le.mp (isApproxValue_iff_abs_le.mp happrox)
  set H₀ : ℝ := Real.logb 2 m + 1 / 2
  rw [ghdRel_iff]
  constructor
  · intro hnear
    rw [ghdNear_iff] at hnear
    have hH_le : streamEntropy (ghdAliceStream x ++ ghdBobStream y) ≤ H₀ - 1 / Real.sqrt m := by
      rw [hH, ← hsqrt_div]
      have hdiv : (hammingDist x y : ℝ) / (m : ℝ) ≤ ((m : ℝ) / 2 - Real.sqrt m) / (m : ℝ) :=
        div_le_div_of_nonneg_right hnear hm_pos.le
      have hsimp : ((m : ℝ) / 2 - Real.sqrt m) / (m : ℝ) = 1 / 2 - Real.sqrt m / (m : ℝ) := by
        field_simp [hm_pos.ne']
      dsimp only [H₀]
      linarith
    have hlt : vHat < ghdEntropyThreshold m ε := by
      have h1 : vHat ≤ (1 + ε) * streamEntropy (ghdAliceStream x ++ ghdBobStream y) := by linarith
      have h2 : (1 + ε) * streamEntropy (ghdAliceStream x ++ ghdBobStream y) ≤
          (1 + ε) * (H₀ - 1 / Real.sqrt m) :=
        mul_le_mul_of_nonneg_left hH_le (by linarith)
      have hexp : (1 + ε) * (H₀ - 1 / Real.sqrt m) =
          ghdEntropyThreshold m ε - (1 / Real.sqrt m - ε * H₀) := by
        simp only [ghdEntropyThreshold, H₀]; ring
      linarith
    simp [not_le.mpr hlt]
  · intro hfar
    rw [ghdFar_iff] at hfar
    have hH_ge : H₀ + 1 / Real.sqrt m ≤ streamEntropy (ghdAliceStream x ++ ghdBobStream y) := by
      rw [hH, ← hsqrt_div]
      have hdiv : ((m : ℝ) / 2 + Real.sqrt m) / (m : ℝ) ≤ (hammingDist x y : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right hfar hm_pos.le
      have hsimp : ((m : ℝ) / 2 + Real.sqrt m) / (m : ℝ) = 1 / 2 + Real.sqrt m / (m : ℝ) := by
        field_simp [hm_pos.ne']
      dsimp only [H₀]
      linarith
    have hgt : ghdEntropyThreshold m ε < vHat := by
      have h1 : (1 - ε) * streamEntropy (ghdAliceStream x ++ ghdBobStream y) ≤ vHat := by linarith
      have h2 : (1 - ε) * (H₀ + 1 / Real.sqrt m) ≤
          (1 - ε) * streamEntropy (ghdAliceStream x ++ ghdBobStream y) :=
        mul_le_mul_of_nonneg_left hH_ge (by linarith)
      have hexp : (1 - ε) * (H₀ + 1 / Real.sqrt m) =
          ghdEntropyThreshold m ε + (1 / Real.sqrt m - ε * H₀) := by
        simp only [ghdEntropyThreshold, H₀]; ring
      linarith
    simp [hgt.le]

/-! ### Theorem 2: Classical Multi-Pass Lower Bound (`main.tex:366-372, 911-946`) -/

/-- A randomized `T`-pass classical streaming algorithm `μ` over alphabet `Fin n` achieves an
`(ε, δ)`-approximation of `streamEntropy` on streams of length `L` if for every stream `s` of
length `L`, the failure probability is at most `δ`. -/
def IsClassicalEntropyApprox {σ : Type*} {n : ℕ}
    (μ : MultiPass.Randomized σ (Fin n) ℝ) (T L : ℕ) (ε δ : ℝ) : Prop :=
  ∀ s : List (Fin n), s.length = L →
    (μ.toOuterMeasure {A | ¬ IsApproxValue ε (streamEntropy s) (A.run T s)}).toReal ≤ δ

/-- Hard-instance GHD block length `m(ε) = ⌊1 / (16 * ε² * (log₂ (1 / ε))²)⌋₊` (streams have length
`2 * m(ε)` over alphabet `Fin (2 * m(ε))`). -/
noncomputable def ghdStreamHalfLen (ε : ℝ) : ℕ :=
  Nat.floor (1 / (16 * ε ^ 2 * (Real.logb 2 (1 / ε)) ^ 2))

private theorem ghd_publicCoin_from_streaming {σ : Type*} {m T S : ℕ} (hm : 2 ≤ m) (hT : 1 ≤ T)
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε : ε * (Real.logb 2 m + 1 / 2) < 1 / Real.sqrt m)
    (μ : MultiPass.Randomized σ (Fin (2 * m)) ℝ)
    (hsp : μ.SpaceLE T (2 * m) S) (happrox : IsClassicalEntropyApprox μ T (2 * m) ε δ) :
    ∃ prot : PublicCoin (Cslib.BitString m) (Cslib.BitString m) Bool,
      prot.Solves δ (ghdRel m) Set.univ Set.univ ∧
        prot.depth ≤ (((2 * T - 1) * S + 1 : ℕ) : ℕ∞) := by
  classical
  let dec : ℝ → Bool := fun vHat => decide (ghdEntropyThreshold m ε ≤ vHat)
  let P : MultiPass σ (Fin (2 * m)) ℝ → Protocol (Cslib.BitString m) (Cslib.BitString m) Bool :=
    fun A =>
      if h : A.SpaceLE T (2 * m) S then
        A.toProtocol T (2 * m) S h.choose ghdAliceStream ghdBobStream dec
      else Protocol.output false
  refine ⟨μ.map P, ?_, ?_⟩
  · intro x _ y _
    unfold PublicCoin.errorProb Cslib.Probability.PMF.errorProb
    rw [PMF.toOuterMeasure_map_apply]
    refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (PMF.toOuterMeasure_mono _ ?_)).trans (happrox _ (ghdConcat_length x y))
    rintro A ⟨hA, hsupp⟩
    have hs := hsp A hsupp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, P, hs, ↓reduceDIte] at hA ⊢
    rw [A.run_toProtocol hT hs.choose_spec ghdAliceStream ghdBobStream dec
      (ghdConcat_length x y).le] at hA
    intro hgood
    exact hA (ghd_entropy_threshold_sep hm hε0 hε hgood)
  · rw [PublicCoin.depth_le_iff]
    intro q hq
    rw [PMF.mem_support_map_iff] at hq
    rcases hq with ⟨A, hA_supp, rfl⟩
    have hs := hsp A hA_supp
    simp only [P, hs, ↓reduceDIte]
    exact_mod_cast A.depth_toProtocol_le hT (2 * m) S hs.choose ghdAliceStream ghdBobStream dec

private theorem ghdStreamHalfLen_bounds {ε : ℝ} {Mmin : ℕ} (hMmin : 4 ≤ Mmin)
    (hε0 : 0 < ε) (hε_le16 : ε ≤ 1 / 16)
    (hε_small : ε ≤ 1 / (256 * ((Mmin : ℝ) + 1))) :
    let m := ghdStreamHalfLen ε
    Mmin ≤ m ∧
    (1 / (32 * ε ^ 2 * (Real.logb 2 (1 / ε)) ^ 2)) ≤ (m : ℝ) ∧
    (m : ℝ) ≤ (1 / ε) ^ 2 ∧
    ε * (Real.logb 2 m + 1 / 2) < 1 / Real.sqrt m := by
  intro m
  set L : ℝ := Real.logb 2 (1 / ε)
  have h1ε_ge16 : 16 ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hL_ge4 : 4 ≤ L := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
      _ ≤ Real.logb 2 (1 / ε) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num)
            (by rw [show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num]; exact h1ε_ge16)
  have hL_pos : 0 < L := by linarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have he : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_lt_log (Real.exp_pos (1 / 2)) he
    rwa [Real.log_exp] at this
  have hL_le : L ≤ 4 / Real.sqrt ε := by
    have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
    have h1ε_sq : 1 / ε = (1 / Real.sqrt ε) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hε0.le]
    have hln_le : Real.log (1 / ε) ≤ 2 / Real.sqrt ε := by
      rw [h1ε_sq, Real.log_pow, Nat.cast_ofNat]
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / Real.sqrt ε by positivity)
      have h2 : 2 * (1 / Real.sqrt ε) = 2 / Real.sqrt ε := by ring
      linarith
    have hln_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by linarith)
    calc L = Real.log (1 / ε) / Real.log 2 := rfl
      _ ≤ Real.log (1 / ε) / (1 / 2) := div_le_div_of_nonneg_left hln_nn (by norm_num) hlog2_gt.le
      _ = 2 * Real.log (1 / ε) := by ring
      _ ≤ 2 * (2 / Real.sqrt ε) := by linarith
      _ = 4 / Real.sqrt ε := by ring
  set Mreal : ℝ := 1 / (16 * ε ^ 2 * L ^ 2)
  have hden_pos : 0 < 16 * ε ^ 2 * L ^ 2 := by positivity
  have hden_le : 16 * ε ^ 2 * L ^ 2 ≤ 256 * ε := by
    have hL2 : L ^ 2 ≤ (4 / Real.sqrt ε) ^ 2 := pow_le_pow_left₀ hL_pos.le hL_le 2
    rw [div_pow, Real.sq_sqrt hε0.le] at hL2
    have hL2' : L ^ 2 ≤ 16 / ε := by
      have : (4 : ℝ) ^ 2 = 16 := by norm_num
      rwa [this] at hL2
    have hmul : 16 * ε ^ 2 * L ^ 2 ≤ 16 * ε ^ 2 * (16 / ε) :=
      mul_le_mul_of_nonneg_left hL2' (by positivity)
    have heq : 16 * ε ^ 2 * (16 / ε) = 256 * ε := by field_simp [hε0.ne']; ring
    linarith
  have hMreal_ge : (Mmin : ℝ) + 1 ≤ Mreal := by
    have h1 : (Mmin : ℝ) + 1 ≤ 1 / (256 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 256 * ((Mmin : ℝ) + 1))).mp hε_small
      linarith
    have h2 : 1 / (256 * ε) ≤ Mreal := by
      exact one_div_le_one_div_of_le hden_pos hden_le
    linarith
  have hm_ge_Mmin : Mmin ≤ m := by
    have hle : (Mmin : ℝ) ≤ Mreal := by linarith
    exact (Nat.le_floor_iff (by positivity)).mpr hle
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_le_Mreal : (m : ℝ) ≤ Mreal := Nat.floor_le (by positivity)
  have hm_ge_half : 1 / (32 * ε ^ 2 * L ^ 2) ≤ (m : ℝ) := by
    have hfl : Mreal - 1 < (m : ℝ) := Nat.sub_one_lt_floor Mreal
    have hM2 : 2 ≤ Mreal := by
      have : (4 : ℝ) ≤ Mmin := by exact_mod_cast hMmin
      linarith
    have hhalf : 1 / (32 * ε ^ 2 * L ^ 2) = Mreal / 2 := by
      simp only [Mreal]; field_simp [hden_pos.ne']; ring
    linarith
  have hMreal_le_sq : Mreal ≤ (1 / ε) ^ 2 := by
    have h1 : (1 : ℝ) ≤ 16 * L ^ 2 := by nlinarith
    have h2 : ε ^ 2 ≤ 16 * ε ^ 2 * L ^ 2 := by nlinarith [sq_nonneg ε]
    calc Mreal = 1 / (16 * ε ^ 2 * L ^ 2) := rfl
      _ ≤ 1 / ε ^ 2 := one_div_le_one_div_of_le (by positivity) h2
      _ = (1 / ε) ^ 2 := by rw [div_pow, one_pow]
  have hm_le_sq : (m : ℝ) ≤ (1 / ε) ^ 2 := hm_le_Mreal.trans hMreal_le_sq
  have hsep : ε * (Real.logb 2 m + 1 / 2) < 1 / Real.sqrt m := by
    have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    have hsqrt_le : Real.sqrt m ≤ 1 / (4 * ε * L) := by
      have hsq : Mreal = (1 / (4 * ε * L)) ^ 2 := by
        simp only [Mreal]; field_simp [hε0.ne', hL_pos.ne']; ring
      calc Real.sqrt m ≤ Real.sqrt Mreal := Real.sqrt_le_sqrt hm_le_Mreal
        _ = Real.sqrt ((1 / (4 * ε * L)) ^ 2) := by rw [hsq]
        _ = 1 / (4 * ε * L) := Real.sqrt_sq (by positivity)
    have hlogm_le : Real.logb 2 m ≤ 2 * L := by
      calc Real.logb 2 m ≤ Real.logb 2 ((1 / ε) ^ (2 : ℕ)) :=
            Real.logb_le_logb_of_le (by norm_num) hm_pos hm_le_sq
        _ = 2 * L := by rw [Real.logb_pow, Nat.cast_ofNat]
    have hlt1 : ε * Real.sqrt m * (Real.logb 2 m + 1 / 2) < 1 := by
      have h1 : ε * Real.sqrt m ≤ 1 / (4 * L) := by
        calc ε * Real.sqrt m ≤ ε * (1 / (4 * ε * L)) := mul_le_mul_of_nonneg_left hsqrt_le hε0.le
          _ = 1 / (4 * L) := by field_simp [hε0.ne', hL_pos.ne']
      have h2 : Real.logb 2 m + 1 / 2 < 3 * L := by linarith
      calc ε * Real.sqrt m * (Real.logb 2 m + 1 / 2)
          < (1 / (4 * L)) * (3 * L) := by
            have hlog_nn : 0 ≤ Real.logb 2 m + 1 / 2 := by
              have : 0 ≤ Real.logb 2 m :=
                Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m))
              linarith
            calc ε * Real.sqrt m * (Real.logb 2 m + 1 / 2)
                ≤ (1 / (4 * L)) * (Real.logb 2 m + 1 / 2) :=
                  mul_le_mul_of_nonneg_right h1 hlog_nn
              _ < (1 / (4 * L)) * (3 * L) :=
                  mul_lt_mul_of_pos_left h2 (by positivity)
        _ = 3 / 4 := by field_simp [hL_pos.ne']
        _ < 1 := by norm_num
    rw [lt_div_iff₀ hsqrt_pos]
    linarith
  exact ⟨hm_ge_Mmin, hm_ge_half, hm_le_sq, hsep⟩

/-- **Theorem 2 (Lower bound on classical multi-pass streaming entropy estimation,
`main.tex:366-372`, Supplemental Note 4 `main.tex:848-946`)**:
for any failure probability `0 ≤ δ < 1 / 2`, there exist constants `c > 0` and `ε₀ > 0` such that
for every `0 < ε ≤ ε₀` and every `T ≥ 1`, any randomized `T`-pass classical streaming algorithm
achieving an `(ε, δ)`-approximation of Shannon entropy on streams of length `2 * ghdStreamHalfLen ε`
over `Fin (2 * ghdStreamHalfLen ε)` with space `S` bits must satisfy
`c / (T * ε² * log₂²(1 / ε)) ≤ S`. -/
theorem theorem_classical_lower_bound {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    ∃ (c ε₀ : ℝ), 0 < c ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → ∀ {T : ℕ}, 1 ≤ T →
        let m := ghdStreamHalfLen ε
        2 ≤ m ∧
        ∀ {σ : Type*} {S : ℕ} (μ : MultiPass.Randomized σ (Fin (2 * m)) ℝ),
          μ.SpaceLE T (2 * m) S →
          IsClassicalEntropyApprox μ T (2 * m) ε δ →
          c / ((T : ℝ) * ε ^ 2 * (Real.logb 2 (1 / ε)) ^ 2) ≤ (S : ℝ) := by
  obtain ⟨c₁, m₀, hc₁, hlb⟩ := ghd_publicCoin_depth_lower_bound hδ0 hδ1
  let Mmin : ℕ := max (max m₀ 4) (Nat.ceil (2 / c₁) + 4)
  let ε₀ : ℝ := min (1 / 16) (1 / (256 * ((Mmin : ℝ) + 1)))
  refine ⟨c₁ / 128, ε₀, by positivity, by positivity, min_le_left _ _, ?_⟩
  intro ε hε0 hε_le T hT m
  have hMmin4 : 4 ≤ Mmin := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMmin_m₀ : m₀ ≤ Mmin := le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨hm_ge, hm_half, _, hsep⟩ :=
    ghdStreamHalfLen_bounds hMmin4 hε0 (hε_le.trans (min_le_left _ _))
      (hε_le.trans (min_le_right _ _))
  have hm2 : 2 ≤ m := by omega
  refine ⟨hm2, ?_⟩
  intro σ S μ hsp happrox
  obtain ⟨prot, hsol, hdepth⟩ := ghd_publicCoin_from_streaming hm2 hT hε0.le hsep μ hsp happrox
  have hd_ge : c₁ * (m : ℝ) ≤ (((2 * T - 1) * S + 1 : ℕ) : ℝ) :=
    hlb m (hMmin_m₀.trans hm_ge) prot hsol ((2 * T - 1) * S + 1) hdepth
  have hc₁m_ge2 : 2 ≤ c₁ * (m : ℝ) := by
    have hceil : 2 / c₁ ≤ (Mmin : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 4) (le_max_right _ _))
    have hm_ge_R : (Mmin : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have h1 : 2 / c₁ ≤ (m : ℝ) := hceil.trans hm_ge_R
    have := (div_le_iff₀ hc₁).mp h1
    linarith
  have h2TS : (c₁ / 2) * (m : ℝ) ≤ 2 * (T : ℝ) * (S : ℝ) := by
    have hnat : (2 * T - 1) * S ≤ 2 * T * S := Nat.mul_le_mul_right S (Nat.sub_le _ _)
    have hnatR : (((2 * T - 1) * S : ℕ) : ℝ) ≤ 2 * (T : ℝ) * (S : ℝ) := by exact_mod_cast hnat
    push_cast at hd_ge hnatR
    linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hL_pos : 0 < Real.logb 2 (1 / ε) := by
    have h1ε : 1 < 1 / ε := by rw [one_lt_div hε0]; linarith [hε_le.trans (min_le_left _ _)]
    exact Real.logb_pos (by norm_num) h1ε
  calc c₁ / 128 / ((T : ℝ) * ε ^ 2 * (Real.logb 2 (1 / ε)) ^ 2)
      = (c₁ / 4) * (1 / (32 * ε ^ 2 * (Real.logb 2 (1 / ε)) ^ 2)) / (T : ℝ) := by
          field_simp [hT_pos.ne', hε0.ne', hL_pos.ne']; ring
    _ ≤ (c₁ / 4) * (m : ℝ) / (T : ℝ) := by gcongr
    _ ≤ (S : ℝ) := by rw [div_le_iff₀ hT_pos]; linarith

/-! ### Exponential Quantum–Classical Space Separation (Table 1, `main.tex:175-208`) -/

/-- **Exponential Quantum–Classical Space Separation (`main.tex`, Table 1 & Section 2.2)**:
for any fixed failure probability `0 < δ < 1 / 2`, there exist constants `C_Q, c_C, ε₀ > 0` such
that for every accuracy `0 < ε ≤ ε₀`, setting `L = 2 * ghdStreamHalfLen ε` and taking the pass
budget `T = twoStageEntropyPasses L ε δ = O(log(1/δ) √(log(1/ε)) / ε)`:
1. **Quantum upper bound**: Algorithm 2 (`twoStageEntropyPMF`) achieves an `(ε, δ)`-approximation of
   `streamEntropy` on all streams of length `L` over `Fin L` in `T` passes using at most
   `C_Q * log₂(1 / ε)` qubits (logarithmic in `1 / ε`) and `O_δ(log(1 / ε))` classical bits.
2. **Classical lower bound**: EVERY randomized `T`-pass classical streaming algorithm achieving an
   `(ε, δ)`-approximation of `streamEntropy` on streams of length `L` over `Fin L` requires at least
   `c_C / (ε * (log₂(1 / ε))² * √(log₂(1 / ε)))` classical bits (polynomial in `1 / ε`). -/
theorem exponential_quantum_space_advantage {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ (C_Q C_cl c_C ε₀ : ℝ), 0 < C_Q ∧ 0 < C_cl ∧ 0 < c_C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        let L := 2 * ghdStreamHalfLen ε
        let T := twoStageEntropyPasses L ε δ
        ∃ (hL : 2 ≤ L), 1 ≤ T ∧
        -- (1) Quantum upper bound: `O(log(1/ε))` qubits and `O_δ(log(1/ε))` classical bits
        (∀ A : Fin L → Fin L,
          IsApproxPMF ε δ (streamEntropy (List.ofFn A))
            (twoStageEntropyPMF (by omega : 0 < L) (by omega : 0 < L) A ε δ)) ∧
        (twoStageEntropyQubits L L ε : ℝ) ≤ C_Q * Real.logb 2 (1 / ε) ∧
        ((stage1Bits L L + twoStageAggBits L ε δ : ℕ) : ℝ) ≤ C_cl * Real.logb 2 (1 / ε) ∧
        -- (2) Classical lower bound at the SAME pass budget `T`: `Ω(1 / (ε * log₂^(5/2)(1/ε)))`
        (∀ {σ : Type*} {S : ℕ} (μ : MultiPass.Randomized σ (Fin L) ℝ),
          μ.SpaceLE T L S →
          IsClassicalEntropyApprox μ T L ε δ →
          c_C / (ε * (Real.logb 2 (1 / ε)) ^ 2 * Real.sqrt (Real.logb 2 (1 / ε))) ≤ (S : ℝ)) := by
  obtain ⟨c_lb, ε₀_lb, hc_lb, hε₀_pos, hε₀_le16, hcl_lb⟩ :=
    theorem_classical_lower_bound hδ0.le hδ1
  let logδ : ℝ := Real.logb 2 (1 / δ)
  have hlogδ_ge1 : 1 ≤ logδ := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [show logδ = Real.log (1 / δ) / Real.log 2 from rfl, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  refine ⟨20, 130 * logδ, c_lb / (22000 * logδ), ε₀_lb,
    by positivity, by positivity, by positivity, hε₀_pos, hε₀_le16, ?_⟩
  intro ε hε0 hε_le L T
  have hε_le16 : ε ≤ 1 / 16 := hε_le.trans hε₀_le16
  have hε_le1 : ε ≤ 1 := by linarith
  have hT_ge1 : 1 ≤ T := twoStageEntropyPasses_pos L ε δ
  obtain ⟨hm2, hcl⟩ := hcl_lb hε0 hε_le hT_ge1
  have hL2 : 2 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  obtain ⟨hq_approx, _, hT_le, hst1_le, hqub_le, hagg_le⟩ :=
    theorem_quantum_upper_bound hL2 hL1 hε0 hε_le1 hδ0 hδ1.le
  set logE : ℝ := Real.logb 2 (1 / ε)
  have h1ε_ge16 : 16 ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hlogE_ge4 : 4 ≤ logE := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
      _ ≤ Real.logb 2 (1 / ε) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num)
            (by rw [show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num]; exact h1ε_ge16)
  have hlogE_pos : 0 < logE := by linarith
  have hL_le_sq : (L : ℝ) ≤ 2 * (1 / ε) ^ 2 := by
    have hm_le : (ghdStreamHalfLen ε : ℝ) ≤ 1 / (16 * ε ^ 2 * logE ^ 2) :=
      Nat.floor_le (by positivity)
    have h1 : 1 / (16 * ε ^ 2 * logE ^ 2) ≤ (1 / ε) ^ 2 := by
      have h16 : (1 : ℝ) ≤ 16 * logE ^ 2 := by nlinarith
      have hden : ε ^ 2 ≤ 16 * ε ^ 2 * logE ^ 2 := by nlinarith [sq_nonneg ε]
      calc 1 / (16 * ε ^ 2 * logE ^ 2) ≤ 1 / ε ^ 2 := one_div_le_one_div_of_le (by positivity) hden
        _ = (1 / ε) ^ 2 := by rw [div_pow, one_pow]
    have hL_cast : (L : ℝ) = 2 * (ghdStreamHalfLen ε : ℝ) := by simp [L]
    linarith
  have hlogL_le : Real.logb 2 L ≤ 3 * logE := by
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
    have h1 : Real.logb 2 L ≤ Real.logb 2 (2 * (1 / ε) ^ (2 : ℕ)) :=
      Real.logb_le_logb_of_le (by norm_num) hL_pos hL_le_sq
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
      Real.logb_pow] at h1
    push_cast at h1
    linarith
  have hqub_final : (twoStageEntropyQubits L L ε : ℝ) ≤ 20 * logE := by linarith
  have hcl_bits_final : ((stage1Bits L L + twoStageAggBits L ε δ : ℕ) : ℝ) ≤
      130 * logδ * logE := by
    push_cast
    have h1 : (stage1Bits L L : ℝ) ≤ 7 * logE := by linarith
    have h2 : (twoStageAggBits L ε δ : ℝ) ≤ 20 * logδ * (6 * logE) := by
      have : Real.logb 2 L + logE + 7 ≤ 6 * logE := by linarith
      nlinarith
    nlinarith
  have hT_ub : (T : ℝ) ≤ 22000 * logδ * Real.sqrt logE / ε := by
    have hsqrt_L : Real.sqrt (Real.logb 2 L) ≤ 2 * Real.sqrt logE := by
      calc Real.sqrt (Real.logb 2 L) ≤ Real.sqrt (4 * logE) :=
            Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt logE := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
    calc (T : ℝ) ≤ 11000 * (logδ * Real.sqrt (Real.logb 2 L) / ε) := hT_le
      _ ≤ 11000 * (logδ * (2 * Real.sqrt logE) / ε) := by gcongr
      _ = 22000 * logδ * Real.sqrt logE / ε := by ring
  refine ⟨hL2, hT_ge1, hq_approx, hqub_final, hcl_bits_final, ?_⟩
  intro σ S μ hsp happrox
  have hS := hcl μ hsp happrox
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_ge1
  have hsqrt_pos : 0 < Real.sqrt logE := Real.sqrt_pos.mpr hlogE_pos
  have hden_le :
      (T : ℝ) * ε ^ 2 * logE ^ 2 ≤ (22000 * logδ) * (ε * logE ^ 2 * Real.sqrt logE) := by
    calc (T : ℝ) * ε ^ 2 * logE ^ 2
        ≤ (22000 * logδ * Real.sqrt logE / ε) * ε ^ 2 * logE ^ 2 := by gcongr
      _ = (22000 * logδ) * (ε * logE ^ 2 * Real.sqrt logE) := by field_simp [hε0.ne']
  calc c_lb / (22000 * logδ) / (ε * logE ^ 2 * Real.sqrt logE)
      = c_lb / ((22000 * logδ) * (ε * logE ^ 2 * Real.sqrt logE)) := by
          rw [div_div]
    _ ≤ c_lb / ((T : ℝ) * ε ^ 2 * logE ^ 2) :=
          div_le_div_of_nonneg_left hc_lb.le (by positivity) hden_le
    _ ≤ (S : ℝ) := hS

/-! ### Non-Degenerate Non-Vacuity Witnesses -/

/-- Concrete Case 1 stream `[0, 1, 2, 3]` over `Fin 4`: balanced with no majority element and
exact Shannon entropy `2` bits. -/
def witnessCase1Stream : Fin 4 → Fin 4 := id

/-- Concrete Case 2 stream `[0, 0, 0, 1]` over `Fin 4`: strict majority element `0` (`m_0 = 3 > 2`)
and exact Shannon entropy `2 - (3 / 4) * log₂ 3 > 0`. -/
def witnessCase2Stream : Fin 4 → Fin 4 := fun i => if i.val < 3 then 0 else 1

/-- Non-vacuity witness for **Theorem 1**: both Case 1 (`witnessCase1Stream`) and Case 2
(`witnessCase2Stream`) satisfy the `(1/4, 1/4)`-approximation guarantee and explicit pass/qubit
bounds on concrete length-4 streams over `Fin 4`. -/
theorem witness_theorem1_nonvacuous :
    IsApproxPMF (1 / 4) (1 / 4) (streamEntropy (List.ofFn witnessCase1Stream))
      (twoStageEntropyPMF (by decide : 0 < 4) (by decide : 0 < 4)
        witnessCase1Stream (1 / 4) (1 / 4)) ∧
    IsApproxPMF (1 / 4) (1 / 4) (streamEntropy (List.ofFn witnessCase2Stream))
      (twoStageEntropyPMF (by decide : 0 < 4) (by decide : 0 < 4)
        witnessCase2Stream (1 / 4) (1 / 4)) ∧
    streamEntropy (List.ofFn witnessCase1Stream) = 2 := by
  have h1 := (theorem_quantum_upper_bound (m := 4) (n := 4) (by decide) (by decide)
    (ε := 1 / 4) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  refine ⟨h1 witnessCase1Stream, h1 witnessCase2Stream, ?_⟩
  have hne : List.ofFn witnessCase1Stream ≠ [] := by decide
  rw [streamEntropy_eq_div_sum hne, List.length_ofFn]
  have hcnt : ∀ i : Fin 4, (List.ofFn witnessCase1Stream).count i = 1 := by
    intro i; fin_cases i <;> decide
  simp only [hcnt, Nat.cast_one, one_mul, div_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- Non-vacuity witness for the GHD-to-entropy reduction on `m = 4`: for `x = 0000`, `y = 0011`
(`hammingDist x y = 2`), the concatenated stream of length `8` over `Fin 8` has exact entropy
`log₂ 4 + 2 / 4 = 5 / 2`. -/
theorem witness_ghd_concat_nonvacuous :
    let x : Cslib.BitString 4 := fun _ => false
    let y : Cslib.BitString 4 := fun i => decide (2 ≤ i.val)
    streamEntropy (ghdAliceStream x ++ ghdBobStream y) = 5 / 2 := by
  intro x y
  rw [streamEntropy_ghd_concat (by decide : 0 < 4) x y]
  have hhd : hammingDist x y = 2 := by decide
  rw [hhd, show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- Non-vacuity witness for **Theorem 2** (`IsClassicalEntropyApprox` + `SpaceLE`): a concrete
1-pass classical streaming algorithm buffering any length-4 stream over `Fin 4` in `10` bits
(`5^4 = 625 ≤ 2^10`) and outputting its exact Shannon entropy `streamEntropy`, witnessing joint
satisfiability of `SpaceLE` and `IsClassicalEntropyApprox`. -/
theorem witness_classical_streaming_nonvacuous :
    let alg : MultiPass (List (Fin 4)) (Fin 4) ℝ :=
      { init := []
        update := fun s a => s ++ [a]
        endPass := id
        output := streamEntropy }
    let μ : MultiPass.Randomized (List (Fin 4)) (Fin 4) ℝ := PMF.pure alg
    μ.SpaceLE 1 4 10 ∧ IsClassicalEntropyApprox μ 1 4 (1 / 4) (1 / 4) := by
  intro alg μ
  have hsf : ∀ (s t : List (Fin 4)), alg.stateFrom s t = s ++ t := by
    intro s t
    induction t generalizing s with
    | nil => simp [Cslib.Streaming.Algorithm.stateFrom_nil]
    | cons a l ih =>
      rw [Cslib.Streaming.Algorithm.stateFrom_cons]
      change alg.stateFrom (s ++ [a]) l = s ++ a :: l
      rw [ih]; simp
  constructor
  · intro A hA
    rw [PMF.mem_support_pure_iff] at hA
    subst hA
    let dec : (Fin 4 → Fin 5) → List (Fin 4) := fun f =>
      (List.ofFn fun i : Fin 4 =>
        if h : (f i).val < 4 then some (⟨(f i).val, h⟩ : Fin 4) else none).filterMap id
    let T : Finset (List (Fin 4)) := Finset.univ.image dec
    have hreach : alg.reachable 1 4 ⊆ (T : Set (List (Fin 4))) := by
      rintro q ⟨s, hs, k, hk, t, ht, rfl⟩
      have hk0 : k = 0 := by omega
      subst hk0
      rw [Cslib.Streaming.MultiPass.passes_zero]
      change alg.stateFrom [] t ∈ (T : Set _)
      rw [hsf, List.nil_append]
      have htl : t.length ≤ 4 := ht.length_le.trans hs
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ?_)
      match t, htl with
      | [], _ =>
          exact ⟨fun _ => 4, Finset.mem_univ _, by simp [dec, List.ofFn_succ]⟩
      | [a], _ =>
          refine ⟨fun i => if i = 0 then ⟨a.val, by omega⟩ else 4, Finset.mem_univ _, ?_⟩
          simp [dec, List.ofFn_succ, a.isLt]
      | [a, b], _ =>
          refine ⟨fun i => if i = 0 then ⟨a.val, by omega⟩
            else if i = 1 then ⟨b.val, by omega⟩ else 4, Finset.mem_univ _, ?_⟩
          simp [dec, List.ofFn_succ, a.isLt, b.isLt]
      | [a, b, c], _ =>
          refine ⟨fun i => if i = 0 then ⟨a.val, by omega⟩
            else if i = 1 then ⟨b.val, by omega⟩
            else if i = 2 then ⟨c.val, by omega⟩ else 4, Finset.mem_univ _, ?_⟩
          simp [dec, List.ofFn_succ, a.isLt, b.isLt, c.isLt]
      | [a, b, c, d], _ =>
          refine ⟨fun i => if i = 0 then ⟨a.val, by omega⟩
            else if i = 1 then ⟨b.val, by omega⟩
            else if i = 2 then ⟨c.val, by omega⟩ else ⟨d.val, by omega⟩, Finset.mem_univ _, ?_⟩
          simp [dec, List.ofFn_succ, a.isLt, b.isLt, c.isLt, d.isLt]
      | _ :: _ :: _ :: _ :: _ :: _, htl => simp at htl; omega
    have hcard : T.card ≤ 2 ^ 10 := by
      calc T.card ≤ (Finset.univ : Finset (Fin 4 → Fin 5)).card := Finset.card_image_le
        _ = 5 ^ 4 := by simp
        _ ≤ 2 ^ 10 := by decide
    exact Cslib.Streaming.Algorithm.exists_injOn_of_subset_finset hreach hcard
  · intro s _
    have hrun : alg.run 1 s = streamEntropy s := by
      rw [Cslib.Streaming.MultiPass.run, Cslib.Streaming.MultiPass.passes_succ,
        Cslib.Streaming.MultiPass.passes_zero, Cslib.Streaming.MultiPass.pass]
      change alg.output (alg.endPass (alg.stateFrom [] s)) = streamEntropy s
      rw [hsf, List.nil_append]; rfl
    have hgood : IsApproxValue (1 / 4) (streamEntropy s) (alg.run 1 s) := by
      rw [hrun, isApproxValue_iff_abs_le, sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (streamEntropy_nonneg s)
    have hnot : alg ∉ {A : MultiPass (List (Fin 4)) (Fin 4) ℝ |
        ¬ IsApproxValue (1 / 4) (streamEntropy s) (A.run 1 s)} := fun h => h hgood
    rw [PMF.toOuterMeasure_pure_apply]
    simp only [hnot, ↓reduceIte, ENNReal.toReal_zero]
    norm_num

end Papers.arxiv_2604_18014
