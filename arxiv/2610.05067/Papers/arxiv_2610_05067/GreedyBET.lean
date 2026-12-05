module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Tino Brethouwer, Anne Buijsrogge,
   Robbert Fokkink, "Finite Stick Breaking Sequences", arXiv:2610.05067,
   https://arxiv.org/abs/2610.05067. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2610_05067.Basic
public import Papers.arxiv_2610_05067.KShattering

/-!
# The de Bruijn-Erdős-Toulmin (BET) Sequence and `2`-Shattering Bridge

This module formalizes under standard Lean axioms the de Bruijn-Erdős-Toulmin (BET) sequence
`betSeq`, its odd-part dyadic scaling bijection `betWindowEquiv`, circle stick decomposition
`circleSticks_betSeq` and `stickLengths_betSeq`, greediness (`isGreedyStickBreaking_betSeq`),
strict monotonicity of `n * M_n(b)` and `n * m_n(b)`, satisfaction of all three strict bounds
(`satisfiesAllThreeBounds_betSeq`), and the `k = 2` embedding `circleKShatteringProcess` into
`KShatteringProcess`.

## Main declarations

* `Papers.arxiv_2610_05067.betSeq`,
  `Papers.arxiv_2610_05067.existsUnique_pow_two_mul_odd_mem_Ico`,
  `Papers.arxiv_2610_05067.betWindowEquiv`, `Papers.arxiv_2610_05067.betArc`,
  `Papers.arxiv_2610_05067.circleSticks_betSeq`, `Papers.arxiv_2610_05067.stickLengths_betSeq`,
  `Papers.arxiv_2610_05067.brokenStick_betSeq`, `Papers.arxiv_2610_05067.childSticks_betSeq`,
  `Papers.arxiv_2610_05067.isGreedyStickBreaking_betSeq`,
  `Papers.arxiv_2610_05067.stickMax_betSeq`, `Papers.arxiv_2610_05067.stickMin_betSeq`,
  `Papers.arxiv_2610_05067.strictMonoOn_mul_stickMax_betSeq`,
  `Papers.arxiv_2610_05067.strictAntiOn_mul_stickMin_betSeq`,
  `Papers.arxiv_2610_05067.satisfiesAllThreeBounds_betSeq`: full structural, greedy,
  monotonicity, and optimality theory of the de Bruijn-Erdős-Toulmin sequence.
* `Papers.arxiv_2610_05067.circleKShatteringProcess`: canonical `k = 2` realization of circle
  stick-breaking as a `KShatteringProcess`.

## Source correspondence

* Section 2 (`finiteBETs.tex:122-129`, `eq:BERT`, `ineq:all3`): introduction of the BET sequence.
* Section 3 (`finiteBETs.tex:226-258`, `282-293`): odd-part dyadic scaling bijection, BET circle
  arcs and greediness, and strict monotonicity and three-bound optimality of the BET sequence.
* Section 6 (`finiteBETs.tex:728`): identification of circle stick-breaking with `2`-shattering.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_05067

/-! ### Helper lemmas for stick-length extrema -/

private theorem injective_seqPrefix {a : ℕ → UnitAddCircle} (ha : Function.Injective a) (n : ℕ) :
    Function.Injective (seqPrefix a n) :=
  fun i j h ↦ Fin.ext (ha (by simpa using h))

private theorem stickMax_mem {a : ℕ → UnitAddCircle} {n : ℕ} (hn : 1 ≤ n) :
    stickMax a n ∈ stickLengths a n := by
  rw [stickMax_def, stickLengths_def]; exact tupleStickMax_mem hn (seqPrefix a n)

private theorem stickMax_le_iff {a : ℕ → UnitAddCircle} {n : ℕ} (hn : 1 ≤ n) {c : ℝ} :
    stickMax a n ≤ c ↔ ∀ x ∈ stickLengths a n, x ≤ c := by
  rw [stickMax_def, stickLengths_def]; exact tupleStickMax_le_iff hn

private theorem le_stickMin_iff {a : ℕ → UnitAddCircle} {n : ℕ} (hn : 1 ≤ n) {c : ℝ} :
    c ≤ stickMin a n ↔ ∀ x ∈ stickLengths a n, c ≤ x := by
  rw [stickMin_def, stickLengths_def]; exact le_tupleStickMin_iff hn

private theorem stickMax_eq_of_mem_of_le {a : ℕ → UnitAddCircle} {n : ℕ} (hn : 1 ≤ n) {M : ℝ}
    (hmem : M ∈ stickLengths a n) (hle : ∀ x ∈ stickLengths a n, x ≤ M) : stickMax a n = M :=
  le_antisymm ((stickMax_le_iff hn).mpr hle) (le_stickMax_of_mem hmem)

private theorem stickMin_eq_of_mem_of_ge {a : ℕ → UnitAddCircle} {n : ℕ} (hn : 1 ≤ n) {m : ℝ}
    (hmem : m ∈ stickLengths a n) (hge : ∀ x ∈ stickLengths a n, m ≤ x) : stickMin a n = m :=
  le_antisymm (stickMin_le_of_mem hmem) ((le_stickMin_iff hn).mpr hge)

/-! ### 1. The de Bruijn-Erdős-Toulmin (BET) Sequence -/

/-- The de Bruijn-Erdős-Toulmin (BET) sequence `j ↦ log₂(2j + 1) mod 1` on `UnitAddCircle`. -/
noncomputable def betSeq (j : ℕ) : UnitAddCircle :=
  ((Real.logb 2 (2 * (j : ℝ) + 1)) : UnitAddCircle)

/-- Unfolding identity for `betSeq`. -/
theorem betSeq_def (j : ℕ) :
    betSeq j = ((Real.logb 2 (2 * (j : ℝ) + 1)) : UnitAddCircle) := by rfl

/-- The initial point `betSeq 0` of the BET sequence is `0`. -/
@[simp]
theorem betSeq_zero : betSeq 0 = 0 := by simp [betSeq_def]

private theorem coe_natCast_unitAddCircle (k : ℕ) : ((k : ℝ) : UnitAddCircle) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => push_cast; rw [AddCircle.coe_add_period (1 : ℝ) (k : ℝ), ih]

private theorem odd_scale_exp_mem_Ico {n j : ℕ} (hn : 1 ≤ n) (hj : j < n) :
    let u := 2 * j + 1
    let k := Nat.log 2 ((2 * n - 1) / u)
    n ≤ 2 ^ k * u ∧ 2 ^ k * u < 2 * n := by
  dsimp only
  set u := 2 * j + 1
  set q := (2 * n - 1) / u
  set k := Nat.log 2 q
  have hu_pos : 0 < u := by omega
  have hq_pos : 1 ≤ q := Nat.div_pos (by omega) hu_pos
  have hk_le : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega)
  have hq_lt : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two q
  have hupper : 2 ^ k * u ≤ 2 * n - 1 := (Nat.le_div_iff_mul_le hu_pos).mp hk_le
  have hdiv_mod : u * q + (2 * n - 1) % u = 2 * n - 1 := Nat.div_add_mod (2 * n - 1) u
  have hmod_lt : (2 * n - 1) % u < u := Nat.mod_lt (2 * n - 1) hu_pos
  have h2n_le : 2 * n ≤ (q + 1) * u := by
    have : u * q + u = (q + 1) * u := by ring
    omega
  have hq1_le : q + 1 ≤ 2 * 2 ^ k := by rw [pow_succ] at hq_lt; omega
  have hmul_le : (q + 1) * u ≤ 2 * (2 ^ k * u) := by
    simpa [mul_assoc] using Nat.mul_le_mul_right u hq1_le
  have hchain := h2n_le.trans hmul_le
  exact ⟨by omega, by omega⟩

/-- For every `1 ≤ n` and `j < n`, there exists a unique exponent `k : ℕ` placing
`2 ^ k * (2 * j + 1)` inside the dyadic window `[n, 2 * n)`. -/
theorem existsUnique_pow_two_mul_odd_mem_Ico {n j : ℕ} (hn : 1 ≤ n) (hj : j < n) :
    ∃! k : ℕ, n ≤ 2 ^ k * (2 * j + 1) ∧ 2 ^ k * (2 * j + 1) < 2 * n := by
  refine ⟨Nat.log 2 ((2 * n - 1) / (2 * j + 1)), odd_scale_exp_mem_Ico hn hj, ?_⟩
  intro k hk
  set k₀ := Nat.log 2 ((2 * n - 1) / (2 * j + 1))
  have hk₀ := odd_scale_exp_mem_Ico hn hj
  change n ≤ 2 ^ k₀ * (2 * j + 1) ∧ 2 ^ k₀ * (2 * j + 1) < 2 * n at hk₀
  rcases lt_trichotomy k k₀ with hlt | rfl | hgt
  · have hpow : 2 * 2 ^ k ≤ 2 ^ k₀ := by
      calc 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ k₀ := Nat.pow_le_pow_right zero_lt_two hlt
    have hmul : 2 * (2 ^ k * (2 * j + 1)) ≤ 2 ^ k₀ * (2 * j + 1) := by
      simpa [mul_assoc] using Nat.mul_le_mul_right (2 * j + 1) hpow
    omega
  · rfl
  · have hpow : 2 * 2 ^ k₀ ≤ 2 ^ k := by
      calc 2 * 2 ^ k₀ = 2 ^ (k₀ + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ k := Nat.pow_le_pow_right zero_lt_two hgt
    have hmul : 2 * (2 ^ k₀ * (2 * j + 1)) ≤ 2 ^ k * (2 * j + 1) := by
      simpa [mul_assoc] using Nat.mul_le_mul_right (2 * j + 1) hpow
    omega

private theorem pow_two_mul_odd_inj {k₁ j₁ k₂ j₂ : ℕ}
    (h : 2 ^ k₁ * (2 * j₁ + 1) = 2 ^ k₂ * (2 * j₂ + 1)) : k₁ = k₂ ∧ j₁ = j₂ := by
  rcases le_total k₁ k₂ with hle | hge
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hcancel : 2 * j₁ + 1 = 2 ^ d * (2 * j₂ + 1) :=
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k₁)
        (by rw [← mul_assoc, ← pow_add, h])
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp at hcancel; exact ⟨rfl, by omega⟩
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      rw [pow_succ, show 2 ^ e * 2 * (2 * j₂ + 1) = 2 * (2 ^ e * (2 * j₂ + 1)) by ring] at hcancel
      omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hcancel : 2 ^ d * (2 * j₁ + 1) = 2 * j₂ + 1 :=
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k₂)
        (by rw [← mul_assoc, ← pow_add, h])
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp at hcancel; exact ⟨rfl, by omega⟩
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      rw [pow_succ, show 2 ^ e * 2 * (2 * j₁ + 1) = 2 * (2 ^ e * (2 * j₁ + 1)) by ring] at hcancel
      omega

/-- The odd-part dyadic scaling bijection sending `j : Fin n` (`1 ≤ n`) to the unique multiple
`2 ^ k * (2 * j + 1)` in `Finset.Ico n (2 * n)`. -/
noncomputable def betWindowEquiv (n : ℕ) (hn : 1 ≤ n) : Fin n ≃ Finset.Ico n (2 * n) := by
  let toFun : Fin n → Finset.Ico n (2 * n) := fun j ↦
    ⟨2 ^ Nat.log 2 ((2 * n - 1) / (2 * j.1 + 1)) * (2 * j.1 + 1),
      Finset.mem_Ico.mpr (odd_scale_exp_mem_Ico hn j.2)⟩
  have hinj : Function.Injective toFun := fun i j hij ↦
    Fin.ext (pow_two_mul_odd_inj (congrArg Subtype.val hij)).2
  have hcard : Fintype.card (Fin n) = Fintype.card (Finset.Ico n (2 * n)) := by
    rw [Fintype.card_fin, Fintype.card_coe, Nat.card_Ico]; omega
  exact Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, hcard⟩)

/-- Explicit value formula for `betWindowEquiv`. -/
theorem betWindowEquiv_val (n : ℕ) (hn : 1 ≤ n) (j : Fin n) :
    (betWindowEquiv n hn j : ℕ) =
      2 ^ Nat.log 2 ((2 * n - 1) / (2 * j.1 + 1)) * (2 * j.1 + 1) := by rfl

/-- Taking `log₂` modulo `1` on `betWindowEquiv n hn j` recovers `betSeq j`. -/
theorem betWindowEquiv_logb (n : ℕ) (hn : 1 ≤ n) (j : Fin n) :
    ((Real.logb 2 (((betWindowEquiv n hn j : ℕ) : ℝ))) : UnitAddCircle) = betSeq j.1 := by
  rw [betWindowEquiv_val, betSeq_def]
  set k := Nat.log 2 ((2 * n - 1) / (2 * j.1 + 1))
  have hpow_ne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  have hodd_ne : (2 * (j.1 : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  rw [Real.logb_mul hpow_ne hodd_ne, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
    AddCircle.coe_add, coe_natCast_unitAddCircle, zero_add]

/-- The half-open circle arc `[log₂ m, log₂(m + 1))` on `UnitAddCircle`. -/
noncomputable def betArc (m : ℕ) : Set UnitAddCircle :=
  circleArc (Real.logb 2 (m : ℝ) : UnitAddCircle) (Real.logb 2 (((m + 1 : ℕ) : ℝ) / (m : ℝ)))

/-- Unfolding identity for `betArc`. -/
theorem betArc_def (m : ℕ) :
    betArc m =
      circleArc (Real.logb 2 (m : ℝ) : UnitAddCircle)
        (Real.logb 2 (((m + 1 : ℕ) : ℝ) / (m : ℝ))) := by rfl

private theorem betArc_len_bounds {m : ℕ} (hm : 1 ≤ m) :
    0 < Real.logb 2 (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ∧
      Real.logb 2 (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ 1 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hgt1 : 1 < ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by rw [one_lt_div hm_pos]; push_cast; linarith
  have hle2 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hm_pos]; have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast; linarith
  refine ⟨Real.logb_pos one_lt_two hgt1, ?_⟩
  rw [← Real.logb_self_eq_one (b := 2) one_lt_two]
  exact (Real.logb_le_logb one_lt_two (zero_lt_one.trans hgt1) zero_lt_two).mpr hle2

/-- Exact `ENNReal` Haar/Lebesgue volume of `betArc m` for `1 ≤ m`. -/
theorem volume_betArc {m : ℕ} (hm : 1 ≤ m) :
    MeasureTheory.volume (betArc m) =
      ENNReal.ofReal (Real.logb 2 (((m + 1 : ℕ) : ℝ) / (m : ℝ))) :=
  volume_circleArc _ (betArc_len_bounds hm).1.le (betArc_len_bounds hm).2

/-- Exact real length of `betArc m` for `1 ≤ m`. -/
theorem toReal_volume_betArc {m : ℕ} (hm : 1 ≤ m) :
    (MeasureTheory.volume (betArc m)).toReal = Real.logb 2 (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
  rw [volume_betArc hm, ENNReal.toReal_ofReal (betArc_len_bounds hm).1.le]

private noncomputable def betWindowPerm (n : ℕ) (hn : 1 ≤ n) : Equiv.Perm (Fin n) :=
  (betWindowEquiv n hn).trans
    { toFun := fun m ↦ ⟨m.1 - n, by have := Finset.mem_Ico.mp m.2; omega⟩
      invFun := fun i ↦ ⟨n + i.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
      left_inv := fun m ↦ Subtype.ext (by have := Finset.mem_Ico.mp m.2; dsimp; omega)
      right_inv := fun i ↦ Fin.ext (by dsimp; omega) }

private theorem seqPrefix_betSeq_eq_perm {n : ℕ} (hn : 1 ≤ n) :
    seqPrefix betSeq n =
      (fun i : Fin n ↦ ((Real.logb 2 ((n + i.1 : ℕ) : ℝ)) : UnitAddCircle)) ∘
        betWindowPerm n hn := by
  ext j; rw [seqPrefix_apply, Function.comp_apply]
  have hmem := Finset.mem_Ico.mp (betWindowEquiv n hn j).2
  have hadd : n + (betWindowPerm n hn j).1 = (betWindowEquiv n hn j : ℕ) := by
    dsimp [betWindowPerm]; omega
  rw [hadd, betWindowEquiv_logb n hn j]

private theorem betShiftedCoords_props {n : ℕ} (hn : 1 ≤ n) :
    let x : Fin n → ℝ := fun i ↦ Real.logb 2 (((n + i.1 : ℕ) : ℝ) / (n : ℝ))
    StrictMono x ∧ (∀ i : Fin n, x i ∈ Set.Ico (0 : ℝ) 1) ∧
      Function.Injective (fun i : Fin n ↦ (x i : UnitAddCircle)) := by
  let x : Fin n → ℝ := fun i ↦ Real.logb 2 (((n + i.1 : ℕ) : ℝ) / (n : ℝ))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hx_mono : StrictMono x := fun i j hij ↦
    Real.logb_lt_logb one_lt_two (by positivity)
      (div_lt_div_of_pos_right (by exact_mod_cast (by omega : n + i.1 < n + j.1)) hn_pos)
  have hx_Ico : ∀ i : Fin n, x i ∈ Set.Ico (0 : ℝ) 1 := fun i ↦ by
    dsimp [x]
    have hge1 : 1 ≤ ((n + i.1 : ℕ) : ℝ) / (n : ℝ) :=
      (one_le_div hn_pos).mpr (by exact_mod_cast Nat.le_add_right n i.1)
    have hlt2 : ((n + i.1 : ℕ) : ℝ) / (n : ℝ) < 2 := by
      rw [div_lt_iff₀ hn_pos]; push_cast; linarith [show (i.1 : ℝ) < n by exact_mod_cast i.2]
    refine ⟨Real.logb_nonneg one_lt_two hge1, ?_⟩
    rw [← Real.logb_self_eq_one (b := 2) one_lt_two]
    exact Real.logb_lt_logb one_lt_two (zero_lt_one.trans_le hge1) hlt2
  have hx_inj : Function.Injective (fun i : Fin n ↦ (x i : UnitAddCircle)) := fun i j hij ↦ by
    have hrep := congrArg circleRep hij
    rw [circleRep_coe_of_mem_Ico (hx_Ico i), circleRep_coe_of_mem_Ico (hx_Ico j)] at hrep
    exact hx_mono.injective hrep
  exact ⟨hx_mono, hx_Ico, hx_inj⟩

/-- The BET sequence `betSeq` is injective on `ℕ`. -/
theorem injective_betSeq : Function.Injective betSeq := by
  intro i j hij
  let n := max i j + 1
  have hn : 1 ≤ n := by omega
  obtain ⟨_, _, hx_inj⟩ := betShiftedCoords_props hn
  let c : UnitAddCircle := (Real.logb 2 (n : ℝ) : UnitAddCircle)
  have hpts_eq : (fun t : Fin n ↦ ((Real.logb 2 ((n + t.1 : ℕ) : ℝ)) : UnitAddCircle)) =
      fun t : Fin n ↦ ((Real.logb 2 (((n + t.1 : ℕ) : ℝ) / (n : ℝ))) : UnitAddCircle) + c := by
    ext t
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hnt_ne : ((n + t.1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← AddCircle.coe_add, ← Real.logb_mul (div_ne_zero hnt_ne hn_ne) hn_ne,
      div_mul_cancel₀ _ hn_ne]
  have hpts_inj :
      Function.Injective (fun t : Fin n ↦ ((Real.logb 2 ((n + t.1 : ℕ) : ℝ)) : UnitAddCircle)) := by
    rw [hpts_eq]; exact fun a b hab ↦ hx_inj (add_right_cancel hab)
  have hpref_inj : Function.Injective (seqPrefix betSeq n) := by
    rw [seqPrefix_betSeq_eq_perm hn]; exact hpts_inj.comp (betWindowPerm n hn).injective
  have hseq_eq : seqPrefix betSeq n ⟨i, by omega⟩ = seqPrefix betSeq n ⟨j, by omega⟩ := by
    simpa using hij
  exact Fin.mk.inj (hpref_inj hseq_eq)

/-- After `n ≥ 1` breakpoints of `betSeq`, the circle sticks are precisely `betArc m` for
`m ∈ Finset.Ico n (2 * n)`. -/
theorem circleSticks_betSeq {n : ℕ} (hn : 1 ≤ n) :
    circleSticks betSeq n = (Finset.Ico n (2 * n)).image betArc := by
  obtain ⟨hx_mono, hx_Ico, hx_inj⟩ := betShiftedCoords_props hn
  let x : Fin n → ℝ := fun i ↦ Real.logb 2 (((n + i.1 : ℕ) : ℝ) / (n : ℝ))
  let c : UnitAddCircle := (Real.logb 2 (n : ℝ) : UnitAddCircle)
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hpts_eq : (fun t : Fin n ↦ ((Real.logb 2 ((n + t.1 : ℕ) : ℝ)) : UnitAddCircle)) =
      fun t : Fin n ↦ (x t : UnitAddCircle) + c := by
    ext t; dsimp [x, c]
    have hnt_ne : ((n + t.1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← AddCircle.coe_add, ← Real.logb_mul (div_ne_zero hnt_ne hn_ne) hn_ne,
      div_mul_cancel₀ _ hn_ne]
  rw [circleSticks_def, seqPrefix_betSeq_eq_perm hn, tupleCircleSticks_perm, hpts_eq,
    tupleCircleSticks_add_const hn hx_inj c,
    tupleCircleSticks_of_strictMono_Ico hn x hx_mono hx_Ico, Finset.image_image]
  have hterm : ∀ k ∈ Finset.range n,
      ((fun S : Set UnitAddCircle ↦ (· + c) '' S) ∘ fun k ↦
        if hk : k + 1 < n then
          circleArc (x ⟨k, by omega⟩ : UnitAddCircle) (x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩)
        else
          circleArc (x ⟨n - 1, by omega⟩ : UnitAddCircle)
            (x ⟨0, hn⟩ + 1 - x ⟨n - 1, by omega⟩)) k = betArc (n + k) := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    dsimp only [Function.comp_apply]
    split_ifs with hk1
    · rw [image_add_const_circleArc]; dsimp [x, c, betArc]
      have hnk_ne : ((n + k : ℕ) : ℝ) ≠ 0 := by positivity
      have hnk1_ne : ((n + (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      have hleft : ((Real.logb 2 (((n + k : ℕ) : ℝ) / (n : ℝ))) : UnitAddCircle) +
          (Real.logb 2 (n : ℝ) : UnitAddCircle) =
          (Real.logb 2 ((n + k : ℕ) : ℝ) : UnitAddCircle) := by
        rw [← AddCircle.coe_add, ← Real.logb_mul (div_ne_zero hnk_ne hn_ne) hn_ne,
          div_mul_cancel₀ _ hn_ne]
      have hlen : Real.logb 2 (((n + (k + 1) : ℕ) : ℝ) / (n : ℝ)) -
          Real.logb 2 (((n + k : ℕ) : ℝ) / (n : ℝ)) =
          Real.logb 2 (((n + k + 1 : ℕ) : ℝ) / ((n + k : ℕ) : ℝ)) := by
        rw [← Real.logb_div (div_ne_zero hnk1_ne hn_ne) (div_ne_zero hnk_ne hn_ne),
          div_div_div_cancel_right₀ hn_ne, show n + (k + 1) = n + k + 1 by omega]
      rw [hleft, hlen]
    · obtain rfl : k = n - 1 := by omega
      rw [image_add_const_circleArc]; dsimp [x, c, betArc]
      have hlast_ne : ((n + (n - 1) : ℕ) : ℝ) ≠ 0 := by positivity
      have hleft : ((Real.logb 2 (((n + (n - 1) : ℕ) : ℝ) / (n : ℝ))) : UnitAddCircle) +
          (Real.logb 2 (n : ℝ) : UnitAddCircle) =
          (Real.logb 2 ((n + (n - 1) : ℕ) : ℝ) : UnitAddCircle) := by
        rw [← AddCircle.coe_add, ← Real.logb_mul (div_ne_zero hlast_ne hn_ne) hn_ne,
          div_mul_cancel₀ _ hn_ne]
      have hlen : Real.logb 2 ((n : ℝ) / (n : ℝ)) + 1 -
          Real.logb 2 (((n + (n - 1) : ℕ) : ℝ) / (n : ℝ)) =
          Real.logb 2 (((n + (n - 1) + 1 : ℕ) : ℝ) / ((n + (n - 1) : ℕ) : ℝ)) := by
        rw [div_self hn_ne, Real.logb_one, zero_add, ← Real.logb_self_eq_one (b := 2) one_lt_two,
          ← Real.logb_div two_ne_zero (div_ne_zero hlast_ne hn_ne),
          show (2 : ℝ) / (((n + (n - 1) : ℕ) : ℝ) / (n : ℝ)) =
            (2 * (n : ℝ)) / ((n + (n - 1) : ℕ) : ℝ) by field_simp]
        congr 2; exact_mod_cast (by omega : 2 * n = n + (n - 1) + 1)
      rw [hleft, hlen]
  rw [Finset.image_congr hterm]
  ext A; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
  exact ⟨fun ⟨k, hk, hA⟩ ↦ ⟨n + k, ⟨by omega, by omega⟩, hA⟩,
    fun ⟨m, ⟨hmn, hm2n⟩, hA⟩ ↦ ⟨m - n, by omega, by rwa [show n + (m - n) = m by omega]⟩⟩

private theorem injOn_betArc_Ico {n : ℕ} (hn : 1 ≤ n) :
    Set.InjOn betArc (Finset.Ico n (2 * n) : Set ℕ) := by
  refine Finset.card_image_iff.mp ?_
  rw [← circleSticks_betSeq hn, circleSticks_def,
    card_tupleCircleSticks hn (injective_seqPrefix injective_betSeq n), Nat.card_Ico]
  omega

private theorem image_betArc_Ico_erase_left {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.Ico n (2 * n)).image betArc).erase (betArc n) =
      (Finset.Ico (n + 1) (2 * n)).image betArc := by
  have hinj := injOn_betArc_Ico hn
  have hn_mem : (n : ℕ) ∈ (Finset.Ico n (2 * n) : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  ext A
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨hne, m, ⟨hmn, hm2n⟩, rfl⟩
    have hmn_ne : m ≠ n := fun h ↦ hne (h ▸ rfl)
    exact ⟨m, ⟨by omega, hm2n⟩, rfl⟩
  · rintro ⟨m, ⟨hmn1, hm2n⟩, rfl⟩
    refine ⟨fun hEq ↦ ?_, m, ⟨by omega, hm2n⟩, rfl⟩
    have hm_mem : (m : ℕ) ∈ (Finset.Ico n (2 * n) : Set ℕ) :=
      Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, hm2n⟩)
    have hmn_eq : m = n := hinj hm_mem hn_mem hEq
    omega

/-- After `n ≥ 1` breakpoints of `betSeq`, the multiset of stick lengths consists of
`log₂((m + 1) / m)` for `m ∈ Finset.Ico n (2 * n)`. -/
theorem stickLengths_betSeq {n : ℕ} (hn : 1 ≤ n) :
    stickLengths betSeq n =
      (Finset.Ico n (2 * n)).val.map (fun m : ℕ ↦ Real.logb 2 (((m + 1 : ℕ) : ℝ) / (m : ℝ))) := by
  rw [stickLengths_def, ← map_volume_tupleCircleSticks hn (injective_seqPrefix injective_betSeq n),
    ← circleSticks_def, circleSticks_betSeq hn, Finset.image_val_of_injOn (injOn_betArc_Ico hn),
    Multiset.map_map]
  refine Multiset.map_congr rfl (fun m hm ↦ ?_)
  have hm_Ico := Finset.mem_Ico.mp (Finset.mem_val.mp hm)
  exact toReal_volume_betArc (by omega)

/-- At step `n ≥ 1`, the stick broken by `betSeq n` is `betArc n`. -/
theorem brokenStick_betSeq {n : ℕ} (hn : 1 ≤ n) : brokenStick betSeq n = betArc n := by
  have hBS_mem : brokenStick betSeq n ∈ circleSticks betSeq n :=
    brokenStick_mem injective_betSeq hn
  have hbn_BS : betSeq n ∈ brokenStick betSeq n := mem_brokenStick injective_betSeq hn
  have harc_mem : betArc n ∈ circleSticks betSeq n := by
    rw [circleSticks_betSeq hn]
    exact Finset.mem_image_of_mem betArc (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  have hbn_arc : betSeq n ∈ betArc n := by
    rw [betArc_def, mem_circleArc_iff]
    let t := Real.logb 2 ((2 * (n : ℝ) + 1) / (2 * (n : ℝ)))
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have ht_pos : 0 < t :=
      Real.logb_pos one_lt_two ((one_lt_div (by positivity)).mpr (by linarith))
    have ht_lt : t < Real.logb 2 (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      refine Real.logb_lt_logb one_lt_two (by positivity) ?_
      rw [div_lt_div_iff₀ (by positivity) hn_pos]; push_cast; nlinarith
    refine ⟨t, ⟨ht_pos.le, ht_lt⟩, ?_⟩
    rw [betSeq_def]
    have h2n_ne : (2 * (n : ℝ)) ≠ 0 := by positivity
    have h2n1_ne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have hlog_eq : Real.logb 2 (2 * (n : ℝ) + 1) = 1 + (Real.logb 2 (n : ℝ) + t) := by
      dsimp [t]
      conv_lhs => rw [show 2 * (n : ℝ) + 1 =
        2 * ((n : ℝ) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ)))) by field_simp]
      rw [Real.logb_mul two_ne_zero (mul_ne_zero hn_pos.ne' (div_ne_zero h2n1_ne h2n_ne)),
        Real.logb_mul hn_pos.ne' (div_ne_zero h2n1_ne h2n_ne),
        Real.logb_self_eq_one one_lt_two]
    rw [hlog_eq, AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_period, zero_add]
  have hdisj := pairwiseDisjoint_tupleCircleSticks hn (injective_seqPrefix injective_betSeq n)
  rw [← circleSticks_def] at hdisj
  by_contra hne
  exact Set.disjoint_left.mp (hdisj hBS_mem harc_mem hne) hbn_BS hbn_arc

/-- At step `n ≥ 1`, splitting `brokenStick betSeq n` produces the two future broken sticks
`brokenStick betSeq (2 * n)` and `brokenStick betSeq (2 * n + 1)`. -/
theorem childSticks_betSeq {n : ℕ} (hn : 1 ≤ n) :
    childSticks betSeq n = {brokenStick betSeq (2 * n), brokenStick betSeq (2 * n + 1)} := by
  rw [brokenStick_betSeq (by omega), brokenStick_betSeq (by omega)]
  let rem := (circleSticks betSeq n).erase (brokenStick betSeq n)
  let C : Finset (Set UnitAddCircle) := {betArc (2 * n), betArc (2 * n + 1)}
  have hrem_eq : rem = (Finset.Ico (n + 1) (2 * n)).image betArc := by
    dsimp [rem]; rw [brokenStick_betSeq hn, circleSticks_betSeq hn, image_betArc_Ico_erase_left hn]
  have hIco_succ : Finset.Ico (n + 1) (2 * (n + 1)) =
      Finset.Ico (n + 1) (2 * n) ∪ {2 * n, 2 * n + 1} := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcs_succ : circleSticks betSeq (n + 1) = rem ∪ C := by
    rw [circleSticks_betSeq (by omega), hIco_succ, Finset.image_union, hrem_eq]; simp [C]
  obtain ⟨hBS_mem, _, _, hsucc_child, hdisj_child, _, _, _⟩ :=
    brokenStick_and_childSticks_properties injective_betSeq hn
  have hcard_n : (circleSticks betSeq n).card = n := by
    rw [circleSticks_def]
    exact card_tupleCircleSticks hn (injective_seqPrefix injective_betSeq n)
  have hcard_s : (circleSticks betSeq (n + 1)).card = n + 1 := by
    rw [circleSticks_def]
    exact card_tupleCircleSticks (by omega) (injective_seqPrefix injective_betSeq (n + 1))
  have hcard_rem : rem.card = n - 1 := by
    dsimp [rem]; have := Finset.card_erase_add_one hBS_mem; omega
  have hcard_C : C.card ≤ 2 := Finset.card_insert_le _ _
  have hdisj_C : Disjoint rem C := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    have hunion_inter := Finset.card_union_add_card_inter rem C
    rw [← hcs_succ, hcard_s, hcard_rem] at hunion_inter; omega
  calc childSticks betSeq n
      = (rem ∪ childSticks betSeq n) \ rem := (Finset.union_sdiff_cancel_left hdisj_child).symm
    _ = (rem ∪ C) \ rem := by rw [hsucc_child.symm.trans hcs_succ]
    _ = C := Finset.union_sdiff_cancel_left hdisj_C

private theorem betLength_antitone {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.logb 2 (((b + 1 : ℕ) : ℝ) / (b : ℝ)) ≤
      Real.logb 2 (((a + 1 : ℕ) : ℝ) / (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (ha.trans hab)
  refine (Real.logb_le_logb one_lt_two (by positivity) (by positivity)).mpr ?_
  rw [div_le_div_iff₀ hb_pos ha_pos]; push_cast
  linarith [show (a : ℝ) ≤ b by exact_mod_cast hab]

/-- Closed-form maximum stick length `M_n(b) = log₂(1 + 1 / n)` of `betSeq` for `1 ≤ n`. -/
theorem stickMax_betSeq {n : ℕ} (hn : 1 ≤ n) :
    stickMax betSeq n = Real.logb 2 (1 + 1 / (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hhead : Real.logb 2 (((n + 1 : ℕ) : ℝ) / (n : ℝ)) = Real.logb 2 (1 + 1 / (n : ℝ)) := by
    congr 1; push_cast; field_simp
  rw [← hhead]
  refine stickMax_eq_of_mem_of_le hn ?_ (fun x hx ↦ ?_)
  · rw [stickLengths_betSeq hn]
    exact Multiset.mem_map_of_mem _
      (Finset.mem_val.mpr (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
  · rw [stickLengths_betSeq hn, Multiset.mem_map] at hx
    obtain ⟨m, hm, rfl⟩ := hx
    exact betLength_antitone hn (Finset.mem_Ico.mp (Finset.mem_val.mp hm)).1

/-- Closed-form minimum stick length `m_n(b) = -log₂(1 - 1 / (2 * n))` of `betSeq` for `1 ≤ n`. -/
theorem stickMin_betSeq {n : ℕ} (hn : 1 ≤ n) :
    stickMin betSeq n = -Real.logb 2 (1 - 1 / (2 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlast_eq : Real.logb 2 (((2 * n - 1 + 1 : ℕ) : ℝ) / ((2 * n - 1 : ℕ) : ℝ)) =
      -Real.logb 2 (1 - 1 / (2 * (n : ℝ))) := by
    rw [← Real.logb_inv]; congr 1
    have hsub : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hadd : ((2 * n - 1 + 1 : ℕ) : ℝ) = 2 * (n : ℝ) := by
      exact_mod_cast (by omega : 2 * n - 1 + 1 = 2 * n)
    have hpos_sub : 2 * (n : ℝ) - 1 ≠ 0 := by
      have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [hadd, hsub]; field_simp
  rw [← hlast_eq]
  refine stickMin_eq_of_mem_of_ge hn ?_ (fun x hx ↦ ?_)
  · rw [stickLengths_betSeq hn]
    exact Multiset.mem_map_of_mem _
      (Finset.mem_val.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  · rw [stickLengths_betSeq hn, Multiset.mem_map] at hx
    obtain ⟨m, hm, rfl⟩ := hx
    have hm_bounds := Finset.mem_Ico.mp (Finset.mem_val.mp hm)
    exact betLength_antitone (by omega) (by omega : m ≤ 2 * n - 1)

/-- The BET sequence `betSeq` is a greedy stick-breaking sequence. -/
theorem isGreedyStickBreaking_betSeq : IsGreedyStickBreaking betSeq := by
  rw [isGreedyStickBreaking_def]
  refine ⟨injective_betSeq, fun n hn ↦ ⟨?_, fun C hC R hR ↦ ?_⟩⟩
  · rw [brokenStick_betSeq hn, toReal_volume_betArc hn, stickMax_betSeq hn]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    congr 1; push_cast; field_simp
  · rw [childSticks_betSeq hn, brokenStick_betSeq (by omega), brokenStick_betSeq (by omega)] at hC
    rw [brokenStick_betSeq hn, circleSticks_betSeq hn, image_betArc_Ico_erase_left hn] at hR
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨hmn1, hm2n⟩ := Finset.mem_Ico.mp hm
    obtain ⟨c, hc_val, rfl⟩ : ∃ c : ℕ, (c = 2 * n ∨ c = 2 * n + 1) ∧ C = betArc c := by
      rcases Finset.mem_insert.mp hC with rfl | hC2
      · exact ⟨2 * n, Or.inl rfl, rfl⟩
      · exact ⟨2 * n + 1, Or.inr rfl, Finset.mem_singleton.mp hC2⟩
    rw [toReal_volume_betArc (by omega), toReal_volume_betArc (by omega)]
    refine ⟨betLength_antitone (by omega) (by omega : m ≤ c), ?_⟩
    have h_left := betLength_antitone (by omega) hmn1
    have h_right := betLength_antitone (by omega) (show c ≤ 2 * n + 1 by omega)
    suffices hkey : Real.logb 2 (((n + 1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
        2 * Real.logb 2 (((2 * n + 1 + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) by linarith
    rw [show (2 : ℝ) * Real.logb 2 (((2 * n + 1 + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) =
        Real.logb 2 ((((2 * n + 1 + 1 : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) ^ 2) by
      rw [Real.logb_pow]; norm_num]
    refine (Real.logb_le_logb one_lt_two (by positivity) (by positivity)).mpr ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; nlinarith

private theorem one_add_mul_le_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    1 + (m : ℝ) * x ≤ (1 + x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc 1 + ((m + 1 : ℕ) : ℝ) * x
        ≤ 1 + ((m + 1 : ℕ) : ℝ) * x + (m : ℝ) * x ^ 2 := by
          linarith [show 0 ≤ (m : ℝ) * x ^ 2 by positivity]
      _ = (1 + (m : ℝ) * x) * (1 + x) := by push_cast; ring
      _ ≤ (1 + x) ^ m * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 + x) ^ (m + 1) := (pow_succ _ _).symm

private theorem one_add_mul_lt_pow_of_gt_neg_one {x : ℝ} (hx1 : -1 < x) (hx0 : x ≠ 0)
    {m : ℕ} (hm : 2 ≤ m) : 1 + (m : ℝ) * x < (1 + x) ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => push_cast; nlinarith [sq_pos_of_ne_zero hx0]
  | succ d ih =>
    have hd_pos : (0 : ℝ) < ((2 + d : ℕ) : ℝ) * x ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero hx0)
    calc 1 + ((2 + (d + 1) : ℕ) : ℝ) * x
        < (1 + ((2 + d : ℕ) : ℝ) * x) * (1 + x) := by
          have hexp : (1 + ((2 + d : ℕ) : ℝ) * x) * (1 + x) =
              1 + ((2 + (d + 1) : ℕ) : ℝ) * x + ((2 + d : ℕ) : ℝ) * x ^ 2 := by push_cast; ring
          linarith
      _ < (1 + x) ^ (2 + d) * (1 + x) :=
          mul_lt_mul_of_pos_right (ih (by omega)) (by linarith)
      _ = (1 + x) ^ (2 + (d + 1)) := by
          rw [show 2 + (d + 1) = (2 + d) + 1 by omega, pow_succ]

/-- For the BET sequence, `n ↦ n * M_n(b)` is strictly increasing on `{n | 1 ≤ n}`. -/
theorem strictMonoOn_mul_stickMax_betSeq :
    StrictMonoOn (fun n : ℕ ↦ (n : ℝ) * stickMax betSeq n) {n | 1 ≤ n} := by
  have hstep : ∀ (n : ℕ), 1 ≤ n →
      (n : ℝ) * stickMax betSeq n < ((n + 1 : ℕ) : ℝ) * stickMax betSeq (n + 1) := by
    intro n hn
    rw [stickMax_betSeq hn, stickMax_betSeq (by omega), ← Real.logb_pow, ← Real.logb_pow]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show 1 + 1 / (n : ℝ) = ((n : ℝ) + 1) / (n : ℝ) by field_simp,
      show 1 + 1 / ((n + 1 : ℕ) : ℝ) = ((n : ℝ) + 2) / ((n : ℝ) + 1) by
        push_cast; field_simp; ring]
    refine Real.logb_lt_logb one_lt_two (by positivity) ?_
    let x : ℝ := -1 / ((n : ℝ) + 1) ^ 2
    have hx_gt : -1 < x := by
      dsimp [x]
      rw [neg_div, neg_lt_neg_iff, div_lt_one (by positivity)]
      nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
    have hx_ne : x ≠ 0 := div_ne_zero (by norm_num) (by positivity)
    have hbern := one_add_mul_lt_pow_of_gt_neg_one hx_gt hx_ne (m := n + 1) (by omega)
    have h1x : 1 + x = (((n : ℝ) + 2) / ((n : ℝ) + 1)) / (((n : ℝ) + 1) / (n : ℝ)) := by
      dsimp [x]; field_simp; ring
    have hlhs : 1 + ((n + 1 : ℕ) : ℝ) * x = (n : ℝ) / ((n : ℝ) + 1) := by
      dsimp [x]; push_cast; field_simp; ring
    rw [h1x, hlhs, div_pow] at hbern
    have hmul := (lt_div_iff₀ (by positivity)).mp hbern
    rwa [pow_succ, show (n : ℝ) / ((n : ℝ) + 1) *
      ((((n : ℝ) + 1) / (n : ℝ)) ^ n * (((n : ℝ) + 1) / (n : ℝ))) =
      (((n : ℝ) + 1) / (n : ℝ)) ^ n by field_simp] at hmul
  intro a ha b hb hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero => exact hstep a ha
  | succ d ih =>
    have hprev : a + d + 1 ∈ {n | 1 ≤ n} := by dsimp; omega
    exact (ih hprev (by omega)).trans (hstep (a + d + 1) hprev)

/-- For the BET sequence, `n ↦ n * m_n(b)` is strictly decreasing on `{n | 1 ≤ n}`. -/
theorem strictAntiOn_mul_stickMin_betSeq :
    StrictAntiOn (fun n : ℕ ↦ (n : ℝ) * stickMin betSeq n) {n | 1 ≤ n} := by
  have hform : ∀ (m : ℕ), 1 ≤ m →
      (m : ℝ) * stickMin betSeq m =
        Real.logb 2 (((2 * (m : ℝ)) / (2 * (m : ℝ) - 1)) ^ m) := by
    intro m hm
    have hpos : 0 < 2 * (m : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]
    rw [stickMin_betSeq hm, mul_neg, ← neg_mul, neg_eq_neg_one_mul]
    rw [show ((-1 : ℝ) * (m : ℝ)) * Real.logb 2 (1 - 1 / (2 * (m : ℝ))) =
        (m : ℝ) * (-Real.logb 2 (1 - 1 / (2 * (m : ℝ)))) by ring,
      ← Real.logb_inv, ← Real.logb_pow]
    congr 2; field_simp
  have hstep : ∀ (n : ℕ), 1 ≤ n →
      ((n + 1 : ℕ) : ℝ) * stickMin betSeq (n + 1) < (n : ℝ) * stickMin betSeq n := by
    intro n hn
    rw [hform (n + 1) (by omega), hform n hn]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2n1_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
    rw [show 2 * ((n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 2 by push_cast; ring,
      show 2 * (n : ℝ) + 2 - 1 = 2 * (n : ℝ) + 1 by ring]
    refine Real.logb_lt_logb one_lt_two (by positivity) ?_
    let u : ℝ := 1 / ((2 * (n : ℝ) - 1) * ((n : ℝ) + 1))
    have hbern := one_add_mul_le_pow_nonneg (x := u) (by positivity) n
    have h1u : 1 + u =
        ((2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) /
          ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)) := by dsimp [u]; field_simp; ring
    have hfrac_lt : (2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1) < 1 + (n : ℝ) * u := by
      dsimp [u]
      have hlt_sub : 1 / (2 * (n : ℝ) + 1) <
          (n : ℝ) / ((2 * (n : ℝ) - 1) * ((n : ℝ) + 1)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      rw [show (2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1) = 1 + 1 / (2 * (n : ℝ) + 1) by
        field_simp; ring, mul_one_div]
      linarith
    have hlt_pow := hfrac_lt.trans_le (h1u ▸ hbern)
    rw [div_pow] at hlt_pow
    have hmul := (lt_div_iff₀ (by positivity)).mp hlt_pow
    rwa [mul_comm, ← pow_succ] at hmul
  intro a ha b hb hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero => exact hstep a ha
  | succ d ih =>
    have hprev : a + d + 1 ∈ {n | 1 ≤ n} := by dsimp; omega
    exact (hstep (a + d + 1) hprev).trans (ih hprev (by omega))

/-- The BET sequence satisfies all three strict optimality bounds simultaneously at every step
`n ≥ 1`: `ρ_n(b) < 2`, `n * M_n(b) < 1 / log 2`, and `1 / (2 * log 2) < n * m_n(b)`. -/
theorem satisfiesAllThreeBounds_betSeq : SatisfiesAllThreeBounds betSeq := by
  rw [satisfiesAllThreeBounds_def]
  intro n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmax_lt : (n : ℝ) * stickMax betSeq n < 1 / Real.log 2 := by
    rw [stickMax_betSeq hn, Real.logb, ← mul_div_assoc, div_lt_div_iff_of_pos_right hlog2]
    have h1_lt : (1 : ℝ) < 1 + 1 / (n : ℝ) := by linarith [show (0 : ℝ) < 1 / n by positivity]
    have hlog_lt : Real.log (1 + 1 / (n : ℝ)) < 1 / (n : ℝ) := by
      linarith [Real.log_lt_sub_one_of_pos (by positivity) h1_lt.ne']
    have hmul := mul_lt_mul_of_pos_left hlog_lt hn_pos
    rwa [mul_one_div_cancel hn_pos.ne'] at hmul
  have hmin_gt : 1 / (2 * Real.log 2) < (n : ℝ) * stickMin betSeq n := by
    rw [stickMin_betSeq hn, Real.logb]
    have hhalf_pos : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
    have hhalf_le : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    have hlog_lt : Real.log (1 - 1 / (2 * (n : ℝ))) < -(1 / (2 * (n : ℝ))) := by
      linarith [Real.log_lt_sub_one_of_pos (by linarith) (ne_of_lt (by linarith :
        1 - 1 / (2 * (n : ℝ)) < 1))]
    have hneg_gt : 1 / (2 * (n : ℝ)) < -Real.log (1 - 1 / (2 * (n : ℝ))) := by linarith
    have hmul : 1 / 2 < (n : ℝ) * (-Real.log (1 - 1 / (2 * (n : ℝ)))) := by
      have hm := mul_lt_mul_of_pos_left hneg_gt hn_pos
      rwa [show (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 / 2 by field_simp] at hm
    have hdiv := div_lt_div_of_pos_right hmul hlog2
    rw [show (1 / 2 : ℝ) / Real.log 2 = 1 / (2 * Real.log 2) by field_simp,
      show (n : ℝ) * (-Real.log (1 - 1 / (2 * (n : ℝ)))) / Real.log 2 =
        (n : ℝ) * -(Real.log (1 - 1 / (2 * (n : ℝ))) / Real.log 2) by ring] at hdiv
    exact hdiv
  have hratio_lt : stickRatio betSeq n < 2 := by
    have hm_pos : 0 < stickMin betSeq n := stickMin_pos injective_betSeq hn
    have h2min : 1 / Real.log 2 < (n : ℝ) * (2 * stickMin betSeq n) := by
      have h2 := mul_lt_mul_of_pos_left hmin_gt zero_lt_two
      rw [show 2 * (1 / (2 * Real.log 2)) = 1 / Real.log 2 by field_simp] at h2
      linarith
    rw [stickRatio_def, div_lt_iff₀ hm_pos]
    exact lt_of_mul_lt_mul_left (hmax_lt.trans h2min) hn_pos.le
  exact ⟨hratio_lt, hmax_lt, hmin_gt⟩

/-! ### 2. Canonical `k = 2` Embedding into `KShatteringProcess` -/

/-- Canonical realization of circle stick-breaking along any injective sequence
`a : ℕ → UnitAddCircle` as a `2`-shattering process on `(UnitAddCircle, volume)`. -/
noncomputable def circleKShatteringProcess (a : ℕ → UnitAddCircle) (ha : Function.Injective a) :
    KShatteringProcess UnitAddCircle MeasureTheory.volume 2 where
  pieces s := circleSticks a (s + 1)
  pieces_zero := by
    rw [circleSticks_def]
    obtain ⟨A, hA⟩ :=
      Finset.card_eq_one.mp (card_tupleCircleSticks le_rfl (injective_seqPrefix ha 1))
    have hU := sUnion_tupleCircleSticks le_rfl (injective_seqPrefix ha 1)
    rw [hA, Finset.coe_singleton, Set.sUnion_singleton] at hU
    rw [hA, hU]
  measurableSet_mem s {A} hA := by
    rw [circleSticks_def] at hA; exact measurableSet_of_mem_tupleCircleSticks hA
  pairwiseDisjoint s := by
    rw [circleSticks_def]
    exact pairwiseDisjoint_tupleCircleSticks (by omega) (injective_seqPrefix ha (s + 1))
  measure_pos s {A} hA := by
    rw [circleSticks_def] at hA
    have hmem_vol : (MeasureTheory.volume A).toReal ∈ tupleStickLengths (seqPrefix a (s + 1)) := by
      rw [← map_volume_tupleCircleSticks (by omega) (injective_seqPrefix ha (s + 1))]
      exact Multiset.mem_map_of_mem (fun S ↦ (MeasureTheory.volume S).toReal) hA
    have hpos_real := pos_of_mem_tupleStickLengths (injective_seqPrefix ha (s + 1)) hmem_vol
    exact pos_iff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hpos_real)
  step_spec s :=
    ⟨brokenStick a (s + 1), brokenStick_mem ha (by omega), childSticks a (s + 1),
      card_childSticks ha (by omega), sUnion_childSticks ha (by omega),
      circleSticks_succ_eq ha (by omega)⟩

/-- At stage `s`, the pieces of `circleKShatteringProcess a ha` are `circleSticks a (s + 1)`. -/
@[simp]
theorem circleKShatteringProcess_pieces (a : ℕ → UnitAddCircle) (ha : Function.Injective a)
    (s : ℕ) : (circleKShatteringProcess a ha).pieces s = circleSticks a (s + 1) := by rfl

/-- For `1 ≤ n`, the piece-measure multiset of `circleKShatteringProcess a ha` equals
`stickLengths a n`. -/
@[simp]
theorem circleKShatteringProcess_pieceMeasures (a : ℕ → UnitAddCircle) (ha : Function.Injective a)
    {n : ℕ} (hn : 1 ≤ n) :
    (circleKShatteringProcess a ha).pieceMeasures n = stickLengths a n := by
  rw [KShatteringProcess.pieceMeasures_def, circleKShatteringProcess_pieces,
    show (n - 1) / (2 - 1) + 1 = n by omega, circleSticks_def,
    map_volume_tupleCircleSticks hn (injective_seqPrefix ha n), stickLengths_def]

/-- For `1 ≤ n`, `maxMeasure` of `circleKShatteringProcess a ha` agrees with `stickMax a n`. -/
@[simp]
theorem circleKShatteringProcess_maxMeasure (a : ℕ → UnitAddCircle) (ha : Function.Injective a)
    {n : ℕ} (hn : 1 ≤ n) :
    (circleKShatteringProcess a ha).maxMeasure n = stickMax a n := by
  have hpieces : (circleKShatteringProcess a ha).pieces ((n - 1) / (2 - 1)) = circleSticks a n := by
    rw [circleKShatteringProcess_pieces, show (n - 1) / (2 - 1) + 1 = n by omega]
  have hmap : (circleSticks a n).val.map (fun A ↦ (MeasureTheory.volume A).toReal) =
      stickLengths a n := by
    rw [circleSticks_def, map_volume_tupleCircleSticks hn (injective_seqPrefix ha n),
      stickLengths_def]
  rw [KShatteringProcess.maxMeasure_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ (fun A hA ↦ le_stickMax_of_mem ?_)
    rw [hpieces] at hA
    rw [← hmap]; exact Multiset.mem_map_of_mem (fun S ↦ (MeasureTheory.volume S).toReal) hA
  · have hM : stickMax a n ∈
        (circleSticks a n).val.map (fun A ↦ (MeasureTheory.volume A).toReal) := by
      rw [hmap]; exact stickMax_mem hn
    obtain ⟨A, hA, hvol⟩ := Multiset.mem_map.mp hM
    rw [← hvol]
    exact Finset.le_sup' (f := fun S ↦ (MeasureTheory.volume S).toReal)
      (by rwa [hpieces])

/-- For `1 ≤ n`, `minMeasure` of `circleKShatteringProcess a ha` agrees with `stickMin a n`. -/
@[simp]
theorem circleKShatteringProcess_minMeasure (a : ℕ → UnitAddCircle) (ha : Function.Injective a)
    {n : ℕ} (hn : 1 ≤ n) :
    (circleKShatteringProcess a ha).minMeasure n = stickMin a n := by
  have hpieces : (circleKShatteringProcess a ha).pieces ((n - 1) / (2 - 1)) = circleSticks a n := by
    rw [circleKShatteringProcess_pieces, show (n - 1) / (2 - 1) + 1 = n by omega]
  have hmap : (circleSticks a n).val.map (fun A ↦ (MeasureTheory.volume A).toReal) =
      stickLengths a n := by
    rw [circleSticks_def, map_volume_tupleCircleSticks hn (injective_seqPrefix ha n),
      stickLengths_def]
  rw [KShatteringProcess.minMeasure_def]
  refine le_antisymm ?_ ?_
  · have hm : stickMin a n ∈
        (circleSticks a n).val.map (fun A ↦ (MeasureTheory.volume A).toReal) := by
      rw [hmap]; exact stickMin_mem hn
    obtain ⟨A, hA, hvol⟩ := Multiset.mem_map.mp hm
    rw [← hvol]
    exact Finset.inf'_le (f := fun S ↦ (MeasureTheory.volume S).toReal)
      (by rwa [hpieces])
  · refine Finset.le_inf' _ _ (fun A hA ↦ stickMin_le_of_mem ?_)
    rw [hpieces] at hA
    rw [← hmap]; exact Multiset.mem_map_of_mem (fun S ↦ (MeasureTheory.volume S).toReal) hA

/-- For `1 ≤ n`, `measureRatio` of `circleKShatteringProcess a ha` agrees with
`stickRatio a n`. -/
@[simp]
theorem circleKShatteringProcess_measureRatio (a : ℕ → UnitAddCircle) (ha : Function.Injective a)
    {n : ℕ} (hn : 1 ≤ n) :
    (circleKShatteringProcess a ha).measureRatio n = stickRatio a n := by
  rw [KShatteringProcess.measureRatio_def, stickRatio_def,
    circleKShatteringProcess_maxMeasure a ha hn, circleKShatteringProcess_minMeasure a ha hn]

end Papers.arxiv_2610_05067
