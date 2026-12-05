module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Exact
   Noise Limits for Bounded Scalar Stabilization Experiments", arXiv:2609.39895 (v1),
   https://arxiv.org/abs/2609.39895. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_39895.RecordGeometry

/-!
# Individual Long-Horizon Limit Converse

Formalizes the scalar long-horizon converse of Section V (`\label{sec:long-horizon}`) of
Peregudin and Dinh (`arXiv:2609.39895v1`), completing the upper-bound half of Theorem 2
(`\label{thm:individual-limit}`) via two-end closed trajectories.

## Main declarations

* `Papers.«arxiv-2609.39895».exists_normalized_longHorizon_obstruction`,
  `Papers.«arxiv-2609.39895».not_isSuccessfulInput_individual_eventually`,
  `Papers.«arxiv-2609.39895».noiseThreshold_individual_eventually_le`,
  `Papers.«arxiv-2609.39895».limsup_noiseThreshold_individual_le`: two-end closed-trajectory
  converse establishing `limsup_{T → ∞} ε_1(T) ≤ |b| uBar / (1 + √((1 + a²)/2))` for every
  scalar drift `a ∈ ℝ`.

## Source correspondence

* Theorem 2 (`\label{thm:individual-limit}`, `\eqref{eq:individual-limit}` converse):
  `exists_normalized_longHorizon_obstruction`, `not_isSuccessfulInput_individual_eventually`,
  `noiseThreshold_individual_eventually_le`, `limsup_noiseThreshold_individual_le`.
-/

public section

namespace Papers.arxiv_2609_39895

/-! ### Two-End Closed Trajectory Converse for Individual Stabilizability -/

private noncomputable def forwardClosedSeq (a : ℝ) (T : ℕ) (q : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < T then scalarTrajectory a 1 q (fun _ ↦ 0) k else 0

private lemma forwardClosedSeq_zero (a : ℝ) {T : ℕ} (hT : 1 ≤ T) (q : ℕ → ℝ) :
    forwardClosedSeq a T q 0 = 0 := by
  simp [forwardClosedSeq, Nat.pos_of_ne_zero (Nat.ne_of_gt hT)]

private lemma forwardClosedSeq_end (a : ℝ) (T : ℕ) (q : ℕ → ℝ) :
    forwardClosedSeq a T q T = 0 := by
  simp [forwardClosedSeq]

private lemma forwardClosedSeq_abs_le {a : ℝ} (ha : |a| < 1) {T : ℕ} {q : ℕ → ℝ}
    (hq : isBoundedInput 1 T q) {k : ℕ} (hk : k ≤ T) :
    |scalarTrajectory a 1 q (fun _ ↦ 0) k| ≤ 1 / (1 - |a|) := by
  have h1a : 0 < 1 - |a| := sub_pos.mpr ha
  induction k with
  | zero =>
    simp only [scalarTrajectory_zero, abs_zero]
    positivity
  | succ k ih =>
    have hkT : k < T := hk
    have hqk : |q k| ≤ 1 := (isBoundedInput_def 1 T q).mp hq k (Finset.mem_range.mpr hkT)
    have hprev := ih (Nat.le_of_succ_le hk)
    rw [scalarTrajectory_succ, one_mul, add_zero]
    calc
      |a * scalarTrajectory a 1 q (fun _ ↦ 0) k + q k|
          ≤ |a * scalarTrajectory a 1 q (fun _ ↦ 0) k| + |q k| := abs_add_le _ _
      _ = |a| * |scalarTrajectory a 1 q (fun _ ↦ 0) k| + |q k| := by rw [abs_mul]
      _ ≤ |a| * (1 / (1 - |a|)) + 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hprev (abs_nonneg a)) hqk
      _ = 1 / (1 - |a|) := by
          field_simp [h1a.ne']
          ring

private lemma forwardClosedSeq_diff (a : ℝ) (T : ℕ) (q : ℕ → ℝ)
    {k : ℕ} (hk : k < T) :
    forwardClosedSeq a T q (k + 1) - a * forwardClosedSeq a T q k =
      q k + (if k = T - 1 then -scalarTrajectory a 1 q (fun _ ↦ 0) T else 0) := by
  by_cases hlast : k = T - 1
  · subst hlast
    have hk_lt : T - 1 < T := hk
    have hk1 : T - 1 + 1 = T := by omega
    simp only [forwardClosedSeq, hk_lt, ↓reduceIte, hk1, lt_irrefl]
    conv_rhs => rw [← hk1, scalarTrajectory_succ]
    simp only [Nat.add_sub_cancel]
    ring
  · have hk1 : k + 1 < T := by omega
    simp only [forwardClosedSeq, hk, hk1, ↓reduceIte, hlast, scalarTrajectory_succ]
    ring

private noncomputable def backwardAuxSeq (a : ℝ) (T : ℕ) (q : ℕ → ℝ) : ℕ → ℝ :=
  Nat.rec 0 (fun d prev ↦ (prev - q (T - 1 - d)) / a)

private lemma backwardAuxSeq_zero (a : ℝ) (T : ℕ) (q : ℕ → ℝ) :
    backwardAuxSeq a T q 0 = 0 := rfl

private lemma backwardAuxSeq_succ (a : ℝ) (T : ℕ) (q : ℕ → ℝ) (d : ℕ) :
    backwardAuxSeq a T q (d + 1) = (backwardAuxSeq a T q d - q (T - 1 - d)) / a := rfl

private lemma backwardAuxSeq_abs_le {a : ℝ} (ha : 1 < |a|) {T : ℕ} {q : ℕ → ℝ}
    (hq : isBoundedInput 1 T q) {d : ℕ} (hd : d ≤ T) :
    |backwardAuxSeq a T q d| ≤ 1 / (|a| - 1) := by
  have ha1 : 0 < |a| - 1 := sub_pos.mpr ha
  have ha0 : 0 < |a| := lt_trans zero_lt_one ha
  induction d with
  | zero =>
    rw [backwardAuxSeq_zero, abs_zero]
    positivity
  | succ d ih =>
    have hidx : T - 1 - d < T := by omega
    have hq_idx : |q (T - 1 - d)| ≤ 1 :=
      (isBoundedInput_def 1 T q).mp hq _ (Finset.mem_range.mpr hidx)
    have hprev := ih (Nat.le_of_succ_le hd)
    rw [backwardAuxSeq_succ, abs_div]
    calc
      |backwardAuxSeq a T q d - q (T - 1 - d)| / |a|
          ≤ (|backwardAuxSeq a T q d| + |q (T - 1 - d)|) / |a| :=
            div_le_div_of_nonneg_right (abs_sub _ _) ha0.le
      _ ≤ (1 / (|a| - 1) + 1) / |a| :=
            div_le_div_of_nonneg_right (add_le_add hprev hq_idx) ha0.le
      _ = 1 / (|a| - 1) := by
            field_simp [ha1.ne', ha0.ne']
            ring

private noncomputable def backwardClosedSeq (a : ℝ) (T : ℕ) (q : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k ≤ T then backwardAuxSeq a T q (T - k) else 0

private lemma backwardClosedSeq_zero (a : ℝ) (T : ℕ) (q : ℕ → ℝ) :
    backwardClosedSeq a T q 0 = 0 := by
  simp [backwardClosedSeq]

private lemma backwardClosedSeq_end (a : ℝ) {T : ℕ} (hT : 1 ≤ T) (q : ℕ → ℝ) :
    backwardClosedSeq a T q T = 0 := by
  have hT0 : T ≠ 0 := Nat.ne_of_gt hT
  simp [backwardClosedSeq, hT0, backwardAuxSeq_zero]

private lemma backwardClosedSeq_diff {a : ℝ} (ha : a ≠ 0) (T : ℕ) (q : ℕ → ℝ)
    {k : ℕ} (hk : k < T) :
    backwardClosedSeq a T q (k + 1) - a * backwardClosedSeq a T q k =
      q k + (if k = 0 then a * backwardAuxSeq a T q T else 0) := by
  have hk1_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
  have hk1_le : k + 1 ≤ T := hk
  have hk_le : k ≤ T := Nat.le_of_succ_le hk
  have hd_eq : T - k = (T - (k + 1)) + 1 := by omega
  have hidx_eq : T - 1 - (T - (k + 1)) = k := by omega
  have hrec : backwardAuxSeq a T q (T - k) =
      (backwardAuxSeq a T q (T - (k + 1)) - q k) / a := by
    rw [hd_eq, backwardAuxSeq_succ, hidx_eq]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [backwardClosedSeq, hk1_ne, hk1_le, ↓reduceIte, mul_zero, sub_zero]
    have hrec0 : backwardAuxSeq a T q T = (backwardAuxSeq a T q (T - 1) - q 0) / a := by
      simpa using hrec
    rw [hrec0]
    field_simp [ha]
    ring
  · simp only [backwardClosedSeq, hk1_ne, hk1_le, hk0, hk_le, ↓reduceIte]
    rw [hrec]
    field_simp [ha]
    ring

private lemma exists_twoEndClosedTrajectory {a : ℝ} (ha : |a| ≠ 1) {T : ℕ} (hT : 1 ≤ T)
    {q : ℕ → ℝ} (hq : isBoundedInput 1 T q) :
    ∃ (z : ℕ → ℝ) (j : ℕ) (h : ℝ),
      j < T ∧ z 0 = 0 ∧ z T = 0 ∧
      (∀ k < T, z (k + 1) - a * z k = q k + (if k = j then h else 0)) ∧
      |h| ≤ if |a| < 1 then 1 / (1 - |a|) else |a| / (|a| - 1) := by
  by_cases hlt : |a| < 1
  · refine ⟨forwardClosedSeq a T q, T - 1, -scalarTrajectory a 1 q (fun _ ↦ 0) T,
      by omega, forwardClosedSeq_zero a hT q, forwardClosedSeq_end a T q,
      fun k hk ↦ forwardClosedSeq_diff a T q hk, ?_⟩
    simp only [hlt, ↓reduceIte, abs_neg]
    exact forwardClosedSeq_abs_le hlt hq le_rfl
  · have hgt : 1 < |a| := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm ha)
    have ha_ne : a ≠ 0 := by
      intro ha0; rw [ha0, abs_zero] at hgt; linarith
    refine ⟨backwardClosedSeq a T q, 0, a * backwardAuxSeq a T q T,
      Nat.pos_of_ne_zero (Nat.ne_of_gt hT), backwardClosedSeq_zero a T q,
      backwardClosedSeq_end a hT q, fun k hk ↦ backwardClosedSeq_diff ha_ne T q hk, ?_⟩
    simp only [hlt, ↓reduceIte, abs_mul]
    have hbound := backwardAuxSeq_abs_le hgt hq (le_rfl : T ≤ T)
    calc
      |a| * |backwardAuxSeq a T q T| ≤ |a| * (1 / (|a| - 1)) :=
        mul_le_mul_of_nonneg_left hbound (abs_nonneg a)
      _ = |a| / (|a| - 1) := by ring

private lemma l2Norm_single_impulse {T j : ℕ} (hj : j < T) (h : ℝ) :
    l2Norm T (fun k ↦ if k = j then h else 0) = |h| := by
  rw [l2Norm_def, l2NormSq_def]
  have hsum : (∑ k ∈ Finset.range T, (if k = j then h else 0) ^ 2) = h ^ 2 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hjmem; exact False.elim (hjmem (Finset.mem_range.mpr hj))
  rw [hsum, Real.sqrt_sq_eq_abs]

/-- **Two-end closed-trajectory obstruction** (`main.tex:38-40`): for every `a ∈ ℝ` and
`δ > (1 + √((1 + a²)/2))⁻¹`, there exists a threshold horizon `T₀ ≥ 1` such that for every
`T ≥ T₀` and every normalized input `q` (`|q_k| ≤ 1`), some admissible disturbance `v`
(`‖v‖₂ ≤ δ √T`) produces a trajectory consistent with an unstabilizable unit-drift model
`y ≈ σ x` (`|σ| = 1`, `‖y - σ x‖₂ ≤ δ √T`). -/
theorem exists_normalized_longHorizon_obstruction (a delta : ℝ)
    (hdelta : (1 + Real.sqrt ((1 + a ^ 2) / 2))⁻¹ < delta) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T → ∀ q : ℕ → ℝ, isBoundedInput 1 T q →
      ∃ (v : ℕ → ℝ) (σ : ℝ),
        0 ≤ delta ∧ |σ| = 1 ∧ l2Norm T v ≤ delta * Real.sqrt T ∧
        l2Norm T (fun k ↦ scalarTrajectory a 1 q v (k + 1) -
          σ * scalarTrajectory a 1 q v k) ≤ delta * Real.sqrt T := by
  set s : ℝ := Real.sqrt ((1 + a ^ 2) / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = (1 + a ^ 2) / 2 := Real.sq_sqrt (by positivity)
  set delta1 : ℝ := (1 + s)⁻¹
  have h1s_pos : 0 < 1 + s := by linarith
  have hdelta1_pos : 0 < delta1 := inv_pos.mpr h1s_pos
  have hdelta1_lt_one : delta1 < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hdelta_pos : 0 < delta := lt_trans hdelta1_pos hdelta
  by_cases ha1 : |a| = 1
  · refine ⟨1, le_rfl, fun T _ q hqb ↦ ?_⟩
    refine ⟨fun k ↦ -(1 / 2) * q k, a, hdelta_pos.le, ha1, ?_, ?_⟩
    · have hs_eq : s = 1 := by
        have ha2 : a ^ 2 = 1 := by rw [← sq_abs, ha1]; norm_num
        dsimp [s]; rw [ha2]; norm_num
      have hhalf : (1 / 2 : ℝ) ≤ delta := by
        have hd1 : delta1 = 1 / 2 := by dsimp [delta1]; rw [hs_eq]; norm_num
        linarith
      rw [l2Norm_smul]
      have habs : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [habs]
      calc
        (1 / 2) * l2Norm T q ≤ delta * l2Norm T q :=
          mul_le_mul_of_nonneg_right hhalf (l2Norm_nonneg T q)
        _ ≤ delta * (1 * Real.sqrt T) :=
          mul_le_mul_of_nonneg_left (l2Norm_le_of_isBoundedInput zero_le_one hqb) hdelta_pos.le
        _ = delta * Real.sqrt T := by ring
    · have hs_eq : s = 1 := by
        have ha2 : a ^ 2 = 1 := by rw [← sq_abs, ha1]; norm_num
        dsimp [s]; rw [ha2]; norm_num
      have hhalf : (1 / 2 : ℝ) ≤ delta := by
        have hd1 : delta1 = 1 / 2 := by dsimp [delta1]; rw [hs_eq]; norm_num
        linarith
      have hres : (fun k ↦ scalarTrajectory a 1 q (fun n ↦ -(1 / 2) * q n) (k + 1) -
          a * scalarTrajectory a 1 q (fun n ↦ -(1 / 2) * q n) k) =
          fun k ↦ (1 / 2) * q k := by
        ext k; simp only [scalarTrajectory_succ]; ring
      rw [hres, l2Norm_smul]
      have habs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [habs]
      calc
        (1 / 2) * l2Norm T q ≤ delta * l2Norm T q :=
          mul_le_mul_of_nonneg_right hhalf (l2Norm_nonneg T q)
        _ ≤ delta * (1 * Real.sqrt T) :=
          mul_le_mul_of_nonneg_left (l2Norm_le_of_isBoundedInput zero_le_one hqb) hdelta_pos.le
        _ = delta * Real.sqrt T := by ring
  · set H : ℝ := if |a| < 1 then 1 / (1 - |a|) else |a| / (|a| - 1)
    have hH_nonneg : 0 ≤ H := by
      dsimp [H]
      split_ifs with hlt
      · exact div_nonneg zero_le_one (sub_nonneg.mpr hlt.le)
      · have hgt : 1 < |a| := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm ha1)
        exact div_nonneg (abs_nonneg a) (sub_nonneg.mpr hgt.le)
    have hgap : 0 < delta - delta1 := sub_pos.mpr hdelta
    set T₀ : ℕ := Nat.ceil ((H / (delta - delta1)) ^ 2) + 1
    refine ⟨T₀, Nat.le_add_left 1 _, fun T hT q hqb ↦ ?_⟩
    have hT1 : 1 ≤ T := le_trans (Nat.le_add_left 1 _) hT
    obtain ⟨z, j, h, hjT, hz0, hzT, hdiff, hh_le⟩ :=
      exists_twoEndClosedTrajectory ha1 hT1 hqb
    let ej : ℕ → ℝ := fun k ↦ if k = j then h else 0
    let f : ℕ → ℝ := fun k ↦ z (k + 1) - a * z k
    have hf_eq : ∀ k < T, f k = q k + ej k := hdiff
    have hend := endpoint_identity a T z
    rw [hz0, hzT] at hend
    set R1 : ℝ := l2Norm T (fun k ↦ z (k + 1) - z k)
    set R2 : ℝ := l2Norm T (fun k ↦ z (k + 1) + z k)
    set σ : ℝ := if R1 ≤ R2 then 1 else -1
    have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
    set R : ℝ := l2Norm T (fun k ↦ z (k + 1) - σ * z k)
    have hR_le_R1 : R ≤ R1 := by
      dsimp [R, σ]
      split_ifs with h12
      · have hsign : (fun k ↦ z (k + 1) - 1 * z k) = (fun k ↦ z (k + 1) - z k) := by
          ext k; ring
        rw [hsign]
      · have hsign : (fun k ↦ z (k + 1) - -1 * z k) = (fun k ↦ z (k + 1) + z k) := by
          ext k; ring
        rw [hsign]; exact (not_le.mp h12).le
    have hR_le_R2 : R ≤ R2 := by
      dsimp [R, σ]
      split_ifs with h12
      · have hsign : (fun k ↦ z (k + 1) - 1 * z k) = (fun k ↦ z (k + 1) - z k) := by
          ext k; ring
        rw [hsign]; exact h12
      · have hsign : (fun k ↦ z (k + 1) - -1 * z k) = (fun k ↦ z (k + 1) + z k) := by
          ext k; ring
        rw [hsign]
    have hsR_le_f : s * R ≤ l2Norm T f := by
      have hsq : (s * R) ^ 2 ≤ (l2Norm T f) ^ 2 := by
        rw [mul_pow, hs_sq, l2Norm_sq]
        have hweights : (1 + a) ^ 2 / 4 + (1 - a) ^ 2 / 4 = (1 + a ^ 2) / 2 := by ring
        have hRsq : R ^ 2 = l2NormSq T (fun k ↦ z (k + 1) - σ * z k) := l2Norm_sq T _
        rw [← hRsq]
        calc
          (1 + a ^ 2) / 2 * R ^ 2 =
              (1 + a) ^ 2 / 4 * R ^ 2 + (1 - a) ^ 2 / 4 * R ^ 2 := by linarith
          _ ≤ (1 + a) ^ 2 / 4 * R1 ^ 2 + (1 - a) ^ 2 / 4 * R2 ^ 2 := by
              gcongr
              · exact l2Norm_nonneg T _
              · exact l2Norm_nonneg T _
          _ ≤ l2NormSq T f := by
              rw [l2Norm_sq, l2Norm_sq]
              dsimp [f]
              linarith
          _ = l2Norm T f ^ 2 := (l2Norm_sq T f).symm
      nlinarith [mul_nonneg hs_pos.le (l2Norm_nonneg T (fun k ↦ z (k + 1) - σ * z k)),
        l2Norm_nonneg T f]
    have hH_sqrt : H ≤ (delta - delta1) * Real.sqrt T := by
      have hceil_le : (H / (delta - delta1)) ^ 2 ≤ (T : ℝ) := by
        have h1 : (H / (delta - delta1)) ^ 2 ≤ (Nat.ceil ((H / (delta - delta1)) ^ 2) : ℝ) :=
          Nat.le_ceil _
        have h2 : (Nat.ceil ((H / (delta - delta1)) ^ 2) : ℝ) ≤ (T : ℝ) := by
          exact_mod_cast le_trans (Nat.le_succ _) hT
        linarith
      have hsqrt_le : H / (delta - delta1) ≤ Real.sqrt T := by
        rw [← Real.sqrt_sq (div_nonneg hH_nonneg hgap.le)]
        exact Real.sqrt_le_sqrt hceil_le
      have hmul := (div_le_iff₀ hgap).mp hsqrt_le
      linarith
    let v : ℕ → ℝ := fun k ↦ -delta1 * q k + (1 - delta1) * ej k
    have hx_eq : ∀ k ≤ T, scalarTrajectory a 1 q v k = (1 - delta1) * z k := by
      intro k hk
      induction k with
      | zero => simp [hz0]
      | succ k ih =>
        have hkT : k < T := hk
        rw [scalarTrajectory_succ, ih (Nat.le_of_succ_le hk)]
        have hfk := hf_eq k hkT
        dsimp [f] at hfk
        have hzk1 : z (k + 1) = a * z k + q k + ej k := by linarith
        dsimp [v]
        rw [hzk1]
        ring
    have hv_norm : l2Norm T v ≤ delta * Real.sqrt T := by
      calc
        l2Norm T v ≤ l2Norm T (fun k ↦ -delta1 * q k) +
            l2Norm T (fun k ↦ (1 - delta1) * ej k) := l2Norm_add_le T _ _
        _ = |-delta1| * l2Norm T q + |1 - delta1| * l2Norm T ej := by
            rw [l2Norm_smul, l2Norm_smul]
        _ = delta1 * l2Norm T q + (1 - delta1) * |h| := by
            rw [abs_neg, abs_of_pos hdelta1_pos, abs_of_pos (sub_pos.mpr hdelta1_lt_one),
              l2Norm_single_impulse hjT h]
        _ ≤ delta1 * (1 * Real.sqrt T) + 1 * H :=
            add_le_add
              (mul_le_mul_of_nonneg_left
                (l2Norm_le_of_isBoundedInput zero_le_one hqb) hdelta1_pos.le)
              (mul_le_mul (by linarith) hh_le (abs_nonneg h) zero_le_one)
        _ ≤ delta1 * Real.sqrt T + (delta - delta1) * Real.sqrt T := by linarith
        _ = delta * Real.sqrt T := by ring
    have hf_norm : l2Norm T f ≤ Real.sqrt T + H := by
      have hf_eq' : l2Norm T f = l2Norm T (fun k ↦ q k + ej k) := by
        simp only [l2Norm_def, l2NormSq_def]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hf_eq k (Finset.mem_range.mp hk)]
      rw [hf_eq']
      calc
        l2Norm T (fun k ↦ q k + ej k) ≤ l2Norm T q + l2Norm T ej := l2Norm_add_le T q ej
        _ ≤ 1 * Real.sqrt T + |h| := by
            rw [l2Norm_single_impulse hjT h]
            exact add_le_add (l2Norm_le_of_isBoundedInput zero_le_one hqb) le_rfl
        _ ≤ Real.sqrt T + H := by linarith
    have h1md1 : 1 - delta1 = delta1 * s := by
      dsimp [delta1]
      field_simp [h1s_pos.ne']
      ring
    have hres_norm : l2Norm T (fun k ↦ scalarTrajectory a 1 q v (k + 1) -
        σ * scalarTrajectory a 1 q v k) ≤ delta * Real.sqrt T := by
      have hres_eq : l2Norm T (fun k ↦ scalarTrajectory a 1 q v (k + 1) -
          σ * scalarTrajectory a 1 q v k) =
          l2Norm T (fun k ↦ (1 - delta1) * (z (k + 1) - σ * z k)) := by
        simp only [l2Norm_def, l2NormSq_def]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : k + 1 ≤ T := Finset.mem_range.mp hk
        rw [hx_eq (k + 1) hk1, hx_eq k (Nat.le_of_succ_le hk1)]
        ring
      rw [hres_eq, l2Norm_smul, abs_of_pos (sub_pos.mpr hdelta1_lt_one), h1md1, mul_assoc]
      calc
        delta1 * (s * R) ≤ delta1 * l2Norm T f :=
          mul_le_mul_of_nonneg_left hsR_le_f hdelta1_pos.le
        _ ≤ delta1 * (Real.sqrt T + H) :=
          mul_le_mul_of_nonneg_left hf_norm hdelta1_pos.le
        _ = delta1 * Real.sqrt T + delta1 * H := by ring
        _ ≤ delta1 * Real.sqrt T + 1 * H :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hdelta1_lt_one.le hH_nonneg)
        _ ≤ delta1 * Real.sqrt T + (delta - delta1) * Real.sqrt T := by linarith
        _ = delta * Real.sqrt T := by ring
    exact ⟨v, σ, hdelta_pos.le, hσ_abs, hv_norm, hres_norm⟩

/-- Converse half of Theorem 2 (`\label{thm:individual-limit}`) in normalized coordinates:
for every `a ∈ ℝ` and `δ > (1 + √((1 + a²)/2))⁻¹`, no normalized input succeeds at level 1 on any
sufficiently long horizon `T ≥ T₀`. -/
theorem not_isSuccessfulInput_individual_eventually (a delta : ℝ)
    (hdelta : (1 + Real.sqrt ((1 + a ^ 2) / 2))⁻¹ < delta) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T → ∀ q : ℕ → ℝ,
      ¬ IsSuccessfulInput .individual a 1 1 T q delta := by
  obtain ⟨T₀, hT₀, hobs⟩ := exists_normalized_longHorizon_obstruction a delta hdelta
  refine ⟨T₀, hT₀, fun T hT q hsucc ↦ ?_⟩
  rw [isSuccessfulInput_def] at hsucc
  obtain ⟨hdelta0, hqb, hcert⟩ := hsucc
  obtain ⟨v, σ, _, hσ_abs, hv_norm, hres_norm⟩ := hobs T hT q hqb
  have hv_adm : isAdmissibleDisturbance delta T v :=
    (isAdmissibleDisturbance_def delta T v).mpr ⟨hdelta0, hv_norm⟩
  have hσ_mem : (σ, (0 : ℝ)) ∈ consistentModels T q (scalarTrajectory a 1 q v) delta := by
    rw [mem_consistentModels_iff_l2Norm hdelta0]
    simpa only [zero_mul, sub_zero] using hres_norm
  have hbad := (isIndividuallyStabilizable_iff _).mp
    (by simpa only [levelProp_individual] using hcert v hv_adm) (σ, 0) hσ_mem
  exact hbad ⟨rfl, by rw [hσ_abs]⟩

/-- Unnormalized asymptotic upper bound for Theorem 2 (`\label{thm:individual-limit}`): for every
`ε > |b| uBar / (1 + √((1 + a²)/2))`, `ε_1(T) ≤ ε` for all sufficiently large `T`. -/
theorem noiseThreshold_individual_eventually_le {a b uBar eps : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar)
    (heps : |b| * uBar / (1 + Real.sqrt ((1 + a ^ 2) / 2)) < eps) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T → noiseThreshold .individual a b uBar T ≤ eps := by
  have hbu : 0 < |b| * uBar := mul_pos (abs_pos.mpr hb) huBar
  have hdelta : (1 + Real.sqrt ((1 + a ^ 2) / 2))⁻¹ < eps / (|b| * uBar) := by
    rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) hbu]
    rw [div_lt_iff₀ (by positivity)] at heps
    linarith
  obtain ⟨T₀, hT₀, hfail⟩ :=
    not_isSuccessfulInput_individual_eventually a (eps / (|b| * uBar)) hdelta
  refine ⟨T₀, hT₀, fun T hT ↦ ?_⟩
  rw [noiseThreshold_def]
  by_cases hemp : { r : ℝ | ∃ u : ℕ → ℝ, IsSuccessfulInput .individual a b uBar T u r } = ∅
  · rw [hemp, Real.sSup_empty]
    exact le_trans (by positivity) heps.le
  · refine csSup_le (Set.nonempty_iff_ne_empty.mpr hemp) fun r ⟨u, hsucc⟩ ↦ ?_
    by_contra hgt
    push Not at hgt
    have heps0 : 0 ≤ eps := le_trans (by positivity) heps.le
    have hsucc_eps := isSuccessfulInput_mono_eps heps0 hgt.le hsucc
    rw [isSuccessfulInput_norm_iff hb huBar] at hsucc_eps
    exact hfail T hT _ hsucc_eps

private lemma noiseThreshold_individual_nonneg {a b uBar : ℝ} (hb : b ≠ 0) (huBar : 0 < uBar)
    (T : ℕ) :
    0 ≤ noiseThreshold .individual a b uBar T := by
  rw [noiseThreshold_def]
  by_cases hemp : { r : ℝ | ∃ u : ℕ → ℝ, IsSuccessfulInput .individual a b uBar T u r } = ∅
  · rw [hemp, Real.sSup_empty]
  · obtain ⟨r, u, hsucc⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    have hbu : 0 < |b| * uBar := mul_pos (abs_pos.mpr hb) huBar
    have hbdd : BddAbove
        { r : ℝ | ∃ u : ℕ → ℝ, IsSuccessfulInput .individual a b uBar T u r } := by
      refine ⟨|b| * uBar, fun r' ⟨u', hu'⟩ ↦ ?_⟩
      by_contra hgt
      push Not at hgt
      by_cases hT0 : T = 0
      · subst hT0
        rw [isSuccessfulInput_def] at hu'
        have h0_adm := isAdmissibleDisturbance_zero hu'.1 0
        have h10 : ((1 : ℝ), (0 : ℝ)) ∈
            consistentModels 0 u' (scalarTrajectory a b u' (fun _ ↦ 0)) r' := by
          simp [l2NormSq_def]
        have hbad := (isIndividuallyStabilizable_iff _).mp
          (by simpa only [levelProp_individual] using hu'.2.2 (fun _ ↦ 0) h0_adm) (1, 0) h10
        simp at hbad
      · have heps : individualCeilingFormula a b uBar ≤ r' := by
          rw [individualCeilingFormula_def]
          split_ifs
          · have h1 : |b| * uBar / (1 + Real.sqrt ((1 + a ^ 2) / 2)) ≤ |b| * uBar :=
              div_le_self hbu.le (by linarith [Real.sqrt_nonneg ((1 + a ^ 2) / 2)])
            linarith
          · linarith
        exact not_isSuccessfulInput_individual_of_ge hb huBar
          (Nat.one_le_iff_ne_zero.mpr hT0) u' heps hu'
    have hr0 : 0 ≤ r := by
      rw [isSuccessfulInput_def] at hsucc; exact hsucc.1
    exact le_trans hr0 (le_csSup hbdd ⟨u, hsucc⟩)

/-- Asymptotic upper bound half of Theorem 2 (`\label{thm:individual-limit}`,
`\eqref{eq:individual-limit}`): `limsup_{T → ∞} ε_1(T) ≤ |b| uBar / (1 + √((1 + a²)/2))`. -/
theorem limsup_noiseThreshold_individual_le {a b uBar : ℝ} (hb : b ≠ 0) (huBar : 0 < uBar) :
    Filter.limsup (noiseThreshold .individual a b uBar) Filter.atTop ≤
      |b| * uBar / (1 + Real.sqrt ((1 + a ^ 2) / 2)) := by
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (noiseThreshold .individual a b uBar) :=
    ⟨0, Filter.eventually_map.mpr
      (Filter.Eventually.of_forall (fun T ↦ noiseThreshold_individual_nonneg hb huBar T))⟩
  refine le_of_forall_gt_imp_ge_of_dense fun eps heps ↦ ?_
  obtain ⟨T₀, _, hle⟩ := noiseThreshold_individual_eventually_le hb huBar heps
  exact Filter.limsup_le_of_le hbdd_below.isCoboundedUnder_le
    (Filter.eventually_atTop.mpr ⟨T₀, hle⟩)

end Papers.arxiv_2609_39895
