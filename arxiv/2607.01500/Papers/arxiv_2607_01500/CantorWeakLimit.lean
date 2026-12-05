module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Chun-Kit Lai,
   Kailing Lai, Jinjun Li, "Spectrality of factors of product spectral measures",
   arXiv:2607.01500v1, https://arxiv.org/abs/2607.01500v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01500.WeakConvergence

/-!
# Non-Spectral Weak Limit of Cantor Spectra (Example 4.4)

Continuation of Subsection 4.1 (`\label{3.1}`, Example 4.4) of `arXiv:2607.01500` (*"Spectrality
of factors of product spectral measures"* by Mihail N. Kolountzakis, Chun-Kit Lai, Kailing Lai,
and Jinjun Li), formalized in Lean under standard Lean axioms:

1. **Weak convergence to $\Lambda = \{0, 3\} + 4\{0, 3\} + \cdots$**:
   `weaklyConvergesTo_cantorApproxSpectrum_cantorLimitSet`.
2. **Orthogonality and non-spectrality of the weak limit $\Lambda$**:
   `isExpOrthogonalSet_quarterCantorMeasure_cantorLimitSet` and
   `not_isSpectrumOf_quarterCantorMeasure_cantorLimitSet`.
3. **Spectrality of every approximating set $\Lambda_n$ ($n \ge 1$)**:
   `isSpectrumOf_quarterCantorMeasure_cantorApproxSpectrum`.

## Main declarations

* `Papers.«arxiv-2607.01500».weaklyConvergesTo_cantorApproxSpectrum_cantorLimitSet`
* `Papers.«arxiv-2607.01500».isExpOrthogonalSet_quarterCantorMeasure_cantorLimitSet`
* `Papers.«arxiv-2607.01500».not_isSpectrumOf_quarterCantorMeasure_cantorLimitSet`
* `Papers.«arxiv-2607.01500».isSpectrumOf_quarterCantorMeasure_cantorApproxSpectrum`

## Source correspondence

* `factor.tex`:
  * Example 4.4 (lines 1007–1044): `weaklyConvergesTo_cantorApproxSpectrum_cantorLimitSet`,
    `isExpOrthogonalSet_quarterCantorMeasure_cantorLimitSet`,
    `not_isSpectrumOf_quarterCantorMeasure_cantorLimitSet`,
    `isSpectrumOf_quarterCantorMeasure_cantorApproxSpectrum`
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2607_01500

section Example44Limit

private lemma three_mul_sum_three_four_pow (n : ℕ) :
    3 * ∑ j ∈ Finset.range n, 3 * 4 ^ j = 3 * (4 ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
    rw [pow_succ]
    omega

private lemma three_mul_sum_Ico_four_pow (n k : ℕ) :
    3 * ∑ j ∈ Finset.Ico n (n + k + 1), 4 ^ j = 4 ^ (n + k + 1) - 4 ^ n := by
  induction k with
  | zero => simp [pow_succ]; omega
  | succ k ih =>
    have hle : n ≤ n + k + 1 := by omega
    rw [show n + (k + 1) + 1 = (n + k + 1) + 1 by omega, Finset.sum_Ico_succ_top hle, mul_add, ih]
    have h1 : 4 ^ n ≤ 4 ^ (n + k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]
    omega

private lemma eight_mul_cantorApproxNat_lt (n k : ℕ) (hk : 1 ≤ k) (ε : Fin (n + k + 1) → Bool) :
    8 * cantorApproxNat n k ε < 3 * 4 ^ (n + k + 1) := by
  have hsum_le : cantorApproxNat n k ε ≤
      ∑ j ∈ Finset.range (n + k + 1), (if j < n then 3 else 1) * 4 ^ j := by
    rw [cantorApproxNat_def,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ (if j < n then 3 else 1) * 4 ^ j) (n + k + 1)]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs <;> simp
  have hsplit : ∑ j ∈ Finset.range (n + k + 1), (if j < n then 3 else 1) * 4 ^ j =
      (∑ j ∈ Finset.range n, 3 * 4 ^ j) + ∑ j ∈ Finset.Ico n (n + k + 1), 4 ^ j := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : n ≤ n + k + 1)]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Finset.mem_range.mp hj]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Nat.not_lt.mpr (Finset.mem_Ico.mp hj).1]
  have h3 : 3 * cantorApproxNat n k ε ≤ 4 ^ (n + k + 1) + 2 * 4 ^ n - 3 := by
    have hmul3 := Nat.mul_le_mul_left 3 (hsum_le.trans_eq hsplit)
    rw [mul_add, three_mul_sum_three_four_pow, three_mul_sum_Ico_four_pow] at hmul3
    have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
    have h2 : 4 ^ n ≤ 4 ^ (n + k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h4n : 16 * 4 ^ n ≤ 4 ^ (n + k + 1) :=
    (show 16 * 4 ^ n = 4 ^ (n + 2) by rw [pow_add, mul_comm]; norm_num).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h4pos : 4 ≤ 4 ^ (n + k + 1) := by
    have : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
    omega
  omega

private lemma fourierMeasure_quarterCantorMeasure_eq_zero_of_odd_four_pow
    {ξ : EuclideanSpace ℝ (Fin 1)} (h : ∃ (j₀ : ℕ) (m : ℤ), Odd m ∧ ξ 0 = (m : ℝ) * (4 : ℝ) ^ j₀) :
    MeasureTheory.fourierMeasure quarterCantorMeasure ξ = 0 := by
  rcases h with ⟨j₀, m, ⟨r, rfl⟩, hξ⟩
  have hcos0 : |Real.cos (2 * Real.pi * ξ 0 / (4 : ℝ) ^ (j₀ + 1))| = 0 := by
    rw [hξ, pow_succ, abs_eq_zero]
    have h4 : (4 : ℝ) ^ j₀ ≠ 0 := by positivity
    have harg : 2 * Real.pi * (((2 * r + 1 : ℤ) : ℝ) * (4 : ℝ) ^ j₀) / ((4 : ℝ) ^ j₀ * 4) =
        (r : ℝ) * Real.pi + Real.pi / 2 := by
      push_cast; field_simp [h4]; ring
    rw [harg, Real.cos_add_pi_div_two]
    simp [Real.sin_int_mul_pi]
  have ht := (hasProd_norm_fourierMeasure_quarterCantorMeasure ξ).tendsto_prod_nat
  have hev : ∀ᶠ n : ℕ in atTop,
      (∏ j ∈ Finset.range n, |Real.cos (2 * Real.pi * ξ 0 / (4 : ℝ) ^ (j + 1))|) = 0 := by
    filter_upwards [eventually_ge_atTop (j₀ + 1)] with n hn
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self j₀) hn))
      hcos0
  have hnorm0 : ‖MeasureTheory.fourierMeasure quarterCantorMeasure ξ‖ = 0 :=
    tendsto_nhds_unique ht (tendsto_const_nhds.congr' (by
      filter_upwards [hev] with n hn; exact hn.symm))
  exact norm_eq_zero.mp hnorm0

private lemma even_finset_sum {α M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → M)
    (hf : ∀ i ∈ s, Even (f i)) : Even (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (S : Set α) : (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private def digitSeq {M : ℕ} (d : Fin M → ℕ) (j : ℕ) : ℕ :=
  if h : j < M then d ⟨j, h⟩ else 0

private lemma sum_digits_eq_sum_range {M K : ℕ} (hMK : M ≤ K) (d : Fin M → ℕ) :
    (∑ j : Fin M, d j * 4 ^ j.1) = ∑ j ∈ Finset.range K, digitSeq d j * 4 ^ j := by
  have h1 : (∑ j : Fin M, d j * 4 ^ j.1) = ∑ j : Fin M, digitSeq d j.1 * 4 ^ j.1 :=
    Finset.sum_congr rfl fun j _ ↦ by simp [digitSeq, j.2]
  have htail : ∑ j ∈ Finset.Ico M K, digitSeq d j * 4 ^ j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp [digitSeq, Nat.not_lt.mpr (Finset.mem_Ico.mp hj).1]
  rw [h1, Fin.sum_univ_eq_sum_range (fun j ↦ digitSeq d j * 4 ^ j) M,
    ← Finset.sum_range_add_sum_Ico _ hMK, htail, add_zero]

private lemma sum_digits_eq_of_digitSeq_eq {M₁ M₂ : ℕ} {d₁ : Fin M₁ → ℕ} {d₂ : Fin M₂ → ℕ}
    (h : ∀ j, digitSeq d₁ j = digitSeq d₂ j) :
    (∑ j : Fin M₁, d₁ j * 4 ^ j.1) = ∑ j : Fin M₂, d₂ j * 4 ^ j.1 := by
  rw [sum_digits_eq_sum_range (le_max_left M₁ M₂) d₁,
    sum_digits_eq_sum_range (le_max_right M₁ M₂) d₂]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h j]

/-- The approximating spectra $\Lambda_n$ converge weakly to $\Lambda = \{0, 3\} + 4\{0, 3\} +
\cdots$ as $n \to \infty$. -/
theorem weaklyConvergesTo_cantorApproxSpectrum_cantorLimitSet :
    WeaklyConvergesTo cantorApproxSpectrum cantorLimitSet := by
  intro ε hε R hR
  let N : ℕ := ⌈max R 0⌉₊ + 1
  have hRN : R < (4 : ℝ) ^ N := by
    have h1 : R ≤ (⌈max R 0⌉₊ : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
    have h2 : (N : ℝ) ≤ (4 : ℝ) ^ N := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le
    have h3 : (⌈max R 0⌉₊ : ℝ) < (N : ℝ) := by
      simp only [N, Nat.cast_add, Nat.cast_one]
      linarith
    linarith
  refine ⟨N, fun n hn ↦ ⟨?_, ?_⟩⟩
  · intro x hx
    rcases hx with ⟨hxΛ, hxB⟩
    rw [Metric.mem_ball, dist_zero_right] at hxB
    rw [cantorApproxSpectrum_def, Set.mem_iUnion] at hxΛ
    rcases hxΛ with ⟨k, hk⟩
    rw [Set.mem_iUnion] at hk
    rcases hk with ⟨_, hxnk⟩
    rw [Finset.mem_coe, cantorApproxSpectrumFin_def, Finset.mem_image] at hxnk
    rcases hxnk with ⟨δ, _, rfl⟩
    have hpow_le : (4 : ℝ) ^ N ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn.le
    have hlt_pow : cantorApproxNat n k δ < 4 ^ n := by
      have ha := PiLp.norm_apply_le
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ (cantorApproxNat n k δ : ℝ))) (0 : Fin 1)
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)] at ha
      have hreal : (cantorApproxNat n k δ : ℝ) < (4 : ℝ) ^ n := by linarith
      exact_mod_cast hreal
    have hzero_tail : ∀ j : Fin (n + k + 1), n ≤ j.1 → δ j = false := by
      intro j hj
      by_contra htrue
      have hdt : δ j = true := Bool.eq_true_of_not_eq_false htrue
      have hge : 4 ^ n ≤ cantorApproxNat n k δ := by
        have hle := Finset.single_le_sum
          (f := fun i : Fin (n + k + 1) ↦ (if δ i then (if i.1 < n then 3 else 1) else 0) * 4 ^ i.1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        have hnot : ¬ j.1 < n := Nat.not_lt.mpr hj
        simp only [hdt, ↓reduceIte, hnot, one_mul] at hle
        exact (Nat.pow_le_pow_right (by norm_num) hj).trans hle
      omega
    let ε' : Fin n → Bool := fun i ↦ δ ⟨i.1, by omega⟩
    have hsum_eq : cantorApproxNat n k δ = ∑ i : Fin n, (if ε' i then 3 else 0) * 4 ^ i.1 := by
      refine sum_digits_eq_of_digitSeq_eq fun j ↦ ?_
      dsimp only [digitSeq, ε']
      by_cases hj1 : j < n + k + 1 <;> by_cases hj2 : j < n <;>
        simp only [hj1, hj2, ↓reduceDIte, ↓reduceIte]
      · rw [hzero_tail ⟨j, hj1⟩ (Nat.not_lt.mp hj2)]; simp
      · omega
    refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (cantorApproxNat n k δ : ℝ)), ?_, by simp [hε]⟩
    rw [cantorLimitSet_def]
    exact ⟨n, ε', by rw [hsum_eq]⟩
  · intro x hx
    rcases hx with ⟨hxΛ, hxB⟩
    rw [Metric.mem_ball, dist_zero_right] at hxB
    rw [cantorLimitSet_def] at hxΛ
    rcases hxΛ with ⟨M, ε', rfl⟩
    have hpow_le : (4 : ℝ) ^ N ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn.le
    have hlt_pow : (∑ j : Fin M, (if ε' j then 3 else 0) * 4 ^ j.1) < 4 ^ n := by
      have ha := PiLp.norm_apply_le (WithLp.toLp 2 (fun _ : Fin 1 ↦
          ((∑ j : Fin M, (if ε' j then 3 else 0) * 4 ^ j.1 : ℕ) : ℝ))) (0 : Fin 1)
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)] at ha
      have hreal : ((∑ j : Fin M, (if ε' j then 3 else 0) * 4 ^ j.1 : ℕ) : ℝ) < (4 : ℝ) ^ n := by
        linarith
      exact_mod_cast hreal
    have hzero_tail : ∀ j : Fin M, n ≤ j.1 → ε' j = false := by
      intro j hj
      by_contra htrue
      have hdt : ε' j = true := Bool.eq_true_of_not_eq_false htrue
      have hge : 4 ^ n ≤ ∑ i : Fin M, (if ε' i then 3 else 0) * 4 ^ i.1 := by
        have hle := Finset.single_le_sum
          (f := fun i : Fin M ↦ (if ε' i then 3 else 0) * 4 ^ i.1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        simp only [hdt, ↓reduceIte] at hle
        have h1 : 4 ^ n ≤ 4 ^ j.1 := Nat.pow_le_pow_right (by norm_num) hj
        omega
      omega
    let δ : Fin (n + 1 + 1) → Bool := fun j ↦ if h : j.1 < M then ε' ⟨j.1, h⟩ else false
    have hsum_eq : cantorApproxNat n 1 δ = ∑ j : Fin M, (if ε' j then 3 else 0) * 4 ^ j.1 := by
      refine sum_digits_eq_of_digitSeq_eq fun j ↦ ?_
      dsimp only [digitSeq, δ]
      by_cases hj1 : j < n + 1 + 1
      · by_cases hj2 : j < M
        · simp only [hj1, hj2, ↓reduceDIte]
          by_cases hjn : j < n
          · simp [hjn]
          · rw [hzero_tail ⟨j, hj2⟩ (Nat.not_lt.mp hjn)]; simp
        · simp only [hj1, hj2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      · by_cases hj2 : j < M
        · simp only [hj1, hj2, ↓reduceDIte]
          rw [hzero_tail ⟨j, hj2⟩ (show n ≤ j by omega)]; simp
        · simp only [hj1, hj2, ↓reduceDIte]
    refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦
      ((∑ j : Fin M, (if ε' j then 3 else 0) * 4 ^ j.1 : ℕ) : ℝ)), ?_, by simp [hε]⟩
    rw [cantorApproxSpectrum_def, Set.mem_iUnion]
    refine ⟨1, Set.mem_iUnion.mpr ⟨le_rfl, ?_⟩⟩
    rw [Finset.mem_coe, cantorApproxSpectrumFin_def, Finset.mem_image]
    exact ⟨δ, Finset.mem_univ _, by rw [hsum_eq]⟩

/-- The weak limit set $\Lambda = \{0, 3\} + 4\{0, 3\} + \cdots$ is a mutually orthogonal
exponential set for the one-quarter Cantor measure. -/
theorem isExpOrthogonalSet_quarterCantorMeasure_cantorLimitSet :
    IsExpOrthogonalSet quarterCantorMeasure cantorLimitSet := by
  intro l₁ hl₁ l₂ hl₂ hne
  rw [cantorLimitSet_def] at hl₁ hl₂
  rcases hl₁ with ⟨M₁, ε₁, rfl⟩
  rcases hl₂ with ⟨M₂, ε₂, rfl⟩
  let M : ℕ := max M₁ M₂
  let d₁ : ℕ → ℕ := digitSeq fun j : Fin M₁ ↦ if ε₁ j then 3 else 0
  let d₂ : ℕ → ℕ := digitSeq fun j : Fin M₂ ↦ if ε₂ j then 3 else 0
  have hsum₁ : (∑ j : Fin M₁, (if ε₁ j then 3 else 0) * 4 ^ j.1) =
      ∑ j ∈ Finset.range M, d₁ j * 4 ^ j :=
    sum_digits_eq_sum_range (le_max_left M₁ M₂) _
  have hsum₂ : (∑ j : Fin M₂, (if ε₂ j then 3 else 0) * 4 ^ j.1) =
      ∑ j ∈ Finset.range M, d₂ j * 4 ^ j :=
    sum_digits_eq_sum_range (le_max_right M₁ M₂) _
  have hex_diff : ∃ j, d₁ j ≠ d₂ j := by
    by_contra hall
    push Not at hall
    apply hne
    congr 2
    ext1
    rw [hsum₁, hsum₂]
    exact congrArg Nat.cast (Finset.sum_congr rfl fun j _ ↦ by rw [hall j])
  classical
  let j₀ : ℕ := Nat.find hex_diff
  have hj₀_ne : d₁ j₀ ≠ d₂ j₀ := Nat.find_spec hex_diff
  have hj₀_lt : j₀ < M := by
    by_contra hge
    have hnot : ¬ j₀ < M₁ ∧ ¬ j₀ < M₂ := ⟨by omega, by omega⟩
    exact hj₀_ne (by simp [d₁, d₂, digitSeq, hnot.1, hnot.2])
  have hbefore : ∀ j < j₀, d₁ j = d₂ j := fun j hj ↦ by
    by_contra hne_j
    exact Nat.find_min hex_diff hj hne_j
  apply fourierMeasure_quarterCantorMeasure_eq_zero_of_odd_four_pow
  let m : ℤ := ((d₁ j₀ : ℤ) - (d₂ j₀ : ℤ)) +
    ∑ j ∈ Finset.Ico (j₀ + 1) M, ((d₁ j : ℤ) - (d₂ j : ℤ)) * (4 : ℤ) ^ (j - j₀)
  refine ⟨j₀, m, ?_, ?_⟩
  · have hhead : Odd ((d₁ j₀ : ℤ) - (d₂ j₀ : ℤ)) := by
      have hd₁ : d₁ j₀ = 0 ∨ d₁ j₀ = 3 := by dsimp only [d₁, digitSeq]; split_ifs <;> simp
      have hd₂ : d₂ j₀ = 0 ∨ d₂ j₀ = 3 := by dsimp only [d₂, digitSeq]; split_ifs <;> simp
      rcases hd₁ with h1 | h1 <;> rcases hd₂ with h2 | h2
      · exact False.elim (hj₀_ne (h1.trans h2.symm))
      · rw [h1, h2]; exact ⟨-2, by norm_num⟩
      · rw [h1, h2]; exact ⟨1, by norm_num⟩
      · exact False.elim (hj₀_ne (h1.trans h2.symm))
    have htail : Even (∑ j ∈ Finset.Ico (j₀ + 1) M,
        ((d₁ j : ℤ) - (d₂ j : ℤ)) * (4 : ℤ) ^ (j - j₀)) := by
      refine even_finset_sum _ _ fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      refine Even.mul_left ?_ _
      have hsub : 1 ≤ j - j₀ := by omega
      rw [← Nat.sub_add_cancel hsub, pow_succ]
      exact Even.mul_left (⟨2, by norm_num⟩ : Even _) _
    exact hhead.add_even htail
  · rw [PiLp.sub_apply, hsum₁, hsum₂]
    push_cast
    rw [← Finset.sum_sub_distrib,
      ← Finset.sum_range_add_sum_Ico _ (by omega : j₀ + 1 ≤ M),
      ← Finset.sum_range_add_sum_Ico _ (Nat.le_succ j₀),
      Finset.sum_Ico_succ_top (le_rfl), Finset.Ico_self, Finset.sum_empty, zero_add]
    have hpre0 : ∑ j ∈ Finset.range j₀, ((d₁ j : ℝ) * 4 ^ j - (d₂ j : ℝ) * 4 ^ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hbefore j (Finset.mem_range.mp hj), sub_self]
    rw [hpre0, zero_add]
    have htail_eq : ∑ j ∈ Finset.Ico (j₀ + 1) M, ((d₁ j : ℝ) * 4 ^ j - (d₂ j : ℝ) * 4 ^ j) =
        (∑ j ∈ Finset.Ico (j₀ + 1) M,
          ((d₁ j : ℝ) - (d₂ j : ℝ)) * (4 : ℝ) ^ (j - j₀)) * (4 : ℝ) ^ j₀ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hj_eq : (4 : ℝ) ^ j = (4 : ℝ) ^ (j - j₀) * (4 : ℝ) ^ j₀ := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hj_eq]
      ring
    rw [htail_eq]
    dsimp only [m]
    push_cast
    ring

/-- The weak limit set $\Lambda = \{0, 3\} + 4\{0, 3\} + \cdots$ is not a spectrum of the
one-quarter Cantor measure (at $\xi = 1$, every $1 + \lambda$ has an odd-position $4$-adic digit,
so $\widehat{\nu}(1 + \lambda) = 0$ for all $\lambda \in \Lambda$ and $Q_\Lambda(1) = 0 \ne 1$). -/
theorem not_isSpectrumOf_quarterCantorMeasure_cantorLimitSet :
    ¬ IsSpectrumOf quarterCantorMeasure cantorLimitSet := by
  intro hspec
  rw [isSpectrumOf_iff_spectralSum_eq] at hspec
  let ξ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
  have h1 := hspec ξ₀
  have hterm0 : ∀ l : cantorLimitSet,
      ‖MeasureTheory.fourierMeasure quarterCantorMeasure (ξ₀ + l.1)‖ ^ 2 = 0 := by
    rintro ⟨_, M, ε, rfl⟩
    suffices h0 : MeasureTheory.fourierMeasure quarterCantorMeasure
        (ξ₀ + WithLp.toLp 2 (fun _ : Fin 1 ↦
          ((∑ j : Fin M, (if ε j then 3 else 0) * 4 ^ j.1 : ℕ) : ℝ))) = 0 by
      rw [h0, norm_zero, zero_pow two_ne_zero]
    let d : ℕ → ℕ := digitSeq fun j : Fin M ↦ if ε j then 3 else 0
    have hex0 : ∃ j, d j = 0 := ⟨M, by simp [d, digitSeq]⟩
    classical
    let j₀ : ℕ := Nat.find hex0
    have hj₀ : d j₀ = 0 := Nat.find_spec hex0
    have hbefore : ∀ j < j₀, d j = 3 := fun j hj ↦ by
      have hne0 : d j ≠ 0 := Nat.find_min hex0 hj
      dsimp only [d, digitSeq] at hne0 ⊢
      split_ifs at hne0 ⊢ <;> simp_all
    let K : ℕ := max M (j₀ + 1)
    have hsum_eq : (∑ j : Fin M, (if ε j then 3 else 0) * 4 ^ j.1) =
        ∑ j ∈ Finset.range K, d j * 4 ^ j :=
      sum_digits_eq_sum_range (le_max_left M (j₀ + 1)) _
    let u : ℕ := 1 + ∑ j ∈ Finset.Ico (j₀ + 1) K, d j * 4 ^ (j - j₀)
    apply fourierMeasure_quarterCantorMeasure_eq_zero_of_odd_four_pow
    refine ⟨j₀, (u : ℤ), ?_, ?_⟩
    · have heven : Even (∑ j ∈ Finset.Ico (j₀ + 1) K, d j * 4 ^ (j - j₀)) := by
        refine even_finset_sum _ _ fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        refine Even.mul_left ?_ _
        have hsub : 1 ≤ j - j₀ := by omega
        rw [← Nat.sub_add_cancel hsub, pow_succ]
        exact Even.mul_left (⟨2, by norm_num⟩ : Even _) _
      exact_mod_cast odd_one.add_even heven
    · have hnat : 1 + ∑ j ∈ Finset.range K, d j * 4 ^ j = u * 4 ^ j₀ := by
        rw [← Finset.sum_range_add_sum_Ico _ (le_max_right M (j₀ + 1)),
          ← Finset.sum_range_add_sum_Ico _ (Nat.le_succ j₀),
          Finset.sum_Ico_succ_top (le_rfl), Finset.Ico_self, Finset.sum_empty, zero_add, hj₀,
          zero_mul, add_zero]
        have hpre : ∑ j ∈ Finset.range j₀, d j * 4 ^ j = ∑ j ∈ Finset.range j₀, 3 * 4 ^ j :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hbefore j (Finset.mem_range.mp hj)]
        have h3pre : 3 * (1 + ∑ j ∈ Finset.range j₀, 3 * 4 ^ j) = 3 * 4 ^ j₀ := by
          rw [mul_add, mul_one, three_mul_sum_three_four_pow]
          have h1 : 1 ≤ 4 ^ j₀ := Nat.one_le_pow j₀ 4 (by norm_num)
          omega
        have hpre_eq : 1 + ∑ j ∈ Finset.range j₀, d j * 4 ^ j = 4 ^ j₀ := by
          rw [hpre]
          omega
        have htail_nat : ∑ j ∈ Finset.Ico (j₀ + 1) K, d j * 4 ^ j =
            (∑ j ∈ Finset.Ico (j₀ + 1) K, d j * 4 ^ (j - j₀)) * 4 ^ j₀ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
        calc 1 + ((∑ j ∈ Finset.range j₀, d j * 4 ^ j) +
              ∑ j ∈ Finset.Ico (j₀ + 1) K, d j * 4 ^ j)
            = (1 + ∑ j ∈ Finset.range j₀, d j * 4 ^ j) +
                ∑ j ∈ Finset.Ico (j₀ + 1) K, d j * 4 ^ j := by ring
          _ = 4 ^ j₀ + (∑ j ∈ Finset.Ico (j₀ + 1) K, d j * 4 ^ (j - j₀)) * 4 ^ j₀ := by
              rw [hpre_eq, htail_nat]
          _ = u * 4 ^ j₀ := by dsimp only [u]; ring
      have hreal : ((1 + ∑ j ∈ Finset.range K, d j * 4 ^ j : ℕ) : ℝ) = ((u * 4 ^ j₀ : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      push_cast at hreal
      rw [PiLp.add_apply, hsum_eq]
      simpa [ξ₀] using hreal
  rw [MeasureTheory.spectralSum_def] at h1
  simp_rw [hterm0, tsum_zero] at h1
  simp at h1

private lemma sum_four_pow_digits_injective : ∀ {M : ℕ} {a b : Fin M → ℕ},
    (∀ j, a j < 4) → (∀ j, b j < 4) →
    (∑ j : Fin M, a j * 4 ^ j.1) = (∑ j : Fin M, b j * 4 ^ j.1) → a = b
  | 0, _, _, _, _, _ => Subsingleton.elim _ _
  | M + 1, a, b, ha, hb, heq => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at heq
    have hsum_eq : (∑ i : Fin M, a i.succ * (4 * 4 ^ i.1)) =
        4 * ∑ i : Fin M, a i.succ * 4 ^ i.1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_eq' : (∑ i : Fin M, b i.succ * (4 * 4 ^ i.1)) =
        4 * ∑ i : Fin M, b i.succ * 4 ^ i.1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq, hsum_eq'] at heq
    have ha0 := ha 0; have hb0 := hb 0
    have h0 : a 0 = b 0 := by omega
    have htail : (∑ i : Fin M, a i.succ * 4 ^ i.1) = ∑ i : Fin M, b i.succ * 4 ^ i.1 := by omega
    ext j
    exact Fin.cases h0 (fun i ↦ congrFun
      (sum_four_pow_digits_injective (fun i ↦ ha i.succ) (fun i ↦ hb i.succ) htail) i) j

private lemma cantorApproxNat_injective (n k : ℕ) : Function.Injective (cantorApproxNat n k) := by
  intro ε₁ ε₂ h
  have hdig := sum_four_pow_digits_injective
    (a := fun j : Fin (n + k + 1) ↦ if ε₁ j then (if j.1 < n then 3 else 1) else 0)
    (b := fun j : Fin (n + k + 1) ↦ if ε₂ j then (if j.1 < n then 3 else 1) else 0)
    (fun j ↦ by split_ifs <;> omega) (fun j ↦ by split_ifs <;> omega) h
  ext j
  have hj := congrFun hdig j
  cases h1 : ε₁ j <;> cases h2 : ε₂ j <;> simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hj
  all_goals first | rfl | split_ifs at hj

private lemma card_cantorApproxSpectrumFin (n k : ℕ) :
    (cantorApproxSpectrumFin n k).card = 2 ^ (n + k + 1) := by
  rw [cantorApproxSpectrumFin_def, Finset.card_image_of_injective]
  · simp
  · intro ε₁ ε₂ h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    dsimp only at h0
    have hnat : cantorApproxNat n k ε₁ = cantorApproxNat n k ε₂ := by
      exact_mod_cast h0
    exact cantorApproxNat_injective n k hnat

private def cantorPartialSum (M : ℕ) (δ : Fin M → Bool) : EuclideanSpace ℝ (Fin 1) :=
  ∑ j : Fin M, if δ j then WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * (4 : ℝ)⁻¹ ^ (j.1 + 1)) else 0

private lemma seqConv_quarterCantorStep_eq (M : ℕ) :
    MeasureTheory.seqConv quarterCantorStep M =
      ((2 ^ M : ℝ≥0∞))⁻¹ • ∑ δ : Fin M → Bool, Measure.dirac (cantorPartialSum M δ) := by
  have hfinite : IsFiniteMeasure
      (((2 ^ M : ℝ≥0∞))⁻¹ • ∑ δ : Fin M → Bool, Measure.dirac (cantorPartialSum M δ)) := by
    refine ⟨?_⟩
    rw [smul_apply, finset_sum_measure_apply, smul_eq_mul]
    simp only [Measure.dirac_apply_of_mem (mem_univ _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    rw [ENNReal.inv_mul_cancel (by positivity) (by simp)]
    exact ENNReal.one_lt_top
  refine MeasureTheory.Measure.ext_of_fourierMeasure (funext fun ξ ↦ ?_)
  rw [MeasureTheory.fourierMeasure_eq_charFun, MeasureTheory.charFun_seqConv]
  simp_rw [← MeasureTheory.fourierMeasure_eq_charFun]
  rw [MeasureTheory.fourierMeasure_smul]
  have hsum_dirac : MeasureTheory.fourierMeasure
      (∑ δ : Fin M → Bool, Measure.dirac (cantorPartialSum M δ)) ξ =
      ∑ δ : Fin M → Bool,
        ((1 : ℝ≥0∞).toReal : ℂ) * MeasureTheory.expChar ξ (cantorPartialSum M δ) := by
    have h1 : (∑ δ : Fin M → Bool, Measure.dirac (cantorPartialSum M δ)) =
        ∑ δ : Fin M → Bool, (1 : ℝ≥0∞) • Measure.dirac (cantorPartialSum M δ) := by
      simp only [one_smul]
    rw [h1, MeasureTheory.fourierMeasure_finset_sum_dirac _ _ (fun _ _ ↦ ENNReal.one_ne_top)]
  rw [hsum_dirac]
  simp only [ENNReal.toReal_one]
  have hprod :
      (∏ j ∈ Finset.range M, MeasureTheory.fourierMeasure (quarterCantorStep j) ξ) =
      ((2 ^ M : ℝ)⁻¹ : ℂ) * ∏ j : Fin M,
        (1 + MeasureTheory.expChar ξ
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * (4 : ℝ)⁻¹ ^ (j.1 + 1)))) := by
    rw [← Fin.prod_univ_eq_prod_range
      (fun j ↦ MeasureTheory.fourierMeasure (quarterCantorStep j) ξ) M]
    have hstep : ∀ j : Fin M, MeasureTheory.fourierMeasure (quarterCantorStep j.1) ξ =
        (1 / 2 : ℂ) * (1 + MeasureTheory.expChar ξ
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * (4 : ℝ)⁻¹ ^ (j.1 + 1)))) := fun j ↦ by
      rw [quarterCantorStep_def, MeasureTheory.fourierMeasure_smul,
        MeasureTheory.fourierMeasure_add, MeasureTheory.fourierMeasure_dirac,
        MeasureTheory.fourierMeasure_dirac, MeasureTheory.expChar_zero_right]
      congr 1
      norm_num
    simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    push_cast
    rw [one_div, inv_pow]
  rw [hprod]
  have htoReal : ((((2 ^ M : ℝ≥0∞))⁻¹).toReal : ℂ) = ((2 ^ M : ℝ)⁻¹ : ℂ) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    push_cast
    rfl
  rw [htoReal]
  congr 1
  have hexp_prod : ∀ δ : Fin M → Bool,
      MeasureTheory.expChar ξ (cantorPartialSum M δ) =
        ∏ j : Fin M, (if δ j then MeasureTheory.expChar ξ
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * (4 : ℝ)⁻¹ ^ (j.1 + 1))) else 1) := fun δ ↦ by
    dsimp only [cantorPartialSum]
    induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, MeasureTheory.expChar_add_right, ih]
      congr 1
      cases δ a <;> simp
  simp_rw [hexp_prod]
  have hbool_sum : ∀ j : Fin M,
      (1 + MeasureTheory.expChar ξ
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * (4 : ℝ)⁻¹ ^ (j.1 + 1)))) =
      ∑ b : Bool, (if b then MeasureTheory.expChar ξ
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * (4 : ℝ)⁻¹ ^ (j.1 + 1))) else 1) := fun j ↦ by
    simp [add_comm]
  simp_rw [hbool_sum]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  simp

private lemma spectralSum_seqConv_quarterCantorStep_eq_one (n k : ℕ)
    (ζ : EuclideanSpace ℝ (Fin 1)) :
    ∑ l ∈ cantorApproxSpectrumFin n k,
      ‖MeasureTheory.fourierMeasure
        (MeasureTheory.seqConv quarterCantorStep (n + k + 1)) (ζ + l)‖ ^ 2 = 1 := by
  let M : ℕ := n + k + 1
  let μM : Measure (EuclideanSpace ℝ (Fin 1)) := MeasureTheory.seqConv quarterCantorStep M
  let A : Finset (EuclideanSpace ℝ (Fin 1)) := cantorApproxSpectrumFin n k
  have horth : IsExpOrthogonalSet μM (A : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro l₁ hl₁ l₂ hl₂ hne
    rw [Finset.mem_coe] at hl₁ hl₂
    dsimp only [A] at hl₁ hl₂
    rw [cantorApproxSpectrumFin_def, Finset.mem_image] at hl₁ hl₂
    rcases hl₁ with ⟨ε₁, _, rfl⟩
    rcases hl₂ with ⟨ε₂, _, rfl⟩
    have hε_ne : ε₁ ≠ ε₂ := fun heq ↦ hne (by rw [heq])
    have hex_ne : ∃ j : Fin M, ε₁ j ≠ ε₂ j := Function.ne_iff.mp hε_ne
    classical
    let j₀ : Fin M := Finset.min' (Finset.univ.filter fun j : Fin M ↦ ε₁ j ≠ ε₂ j)
      (by rcases hex_ne with ⟨j, hj⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
    have hj₀_mem := Finset.min'_mem (Finset.univ.filter fun j : Fin M ↦ ε₁ j ≠ ε₂ j)
      (by rcases hex_ne with ⟨j, hj⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
    have hj₀_ne : ε₁ j₀ ≠ ε₂ j₀ := (Finset.mem_filter.mp hj₀_mem).2
    have hbefore : ∀ j : Fin M, j < j₀ → ε₁ j = ε₂ j := fun j hj ↦ by
      by_contra hne_j
      have hle := Finset.min'_le (Finset.univ.filter fun i : Fin M ↦ ε₁ i ≠ ε₂ i) j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩)
      exact not_lt_of_ge hle hj
    let d₁ : Fin M → ℤ := fun j ↦ if ε₁ j then (if j.1 < n then 3 else 1) else 0
    let d₂ : Fin M → ℤ := fun j ↦ if ε₂ j then (if j.1 < n then 3 else 1) else 0
    let m : ℤ := (d₁ j₀ - d₂ j₀) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j₀ < j), (d₁ j - d₂ j) * (4 : ℤ) ^ (j.1 - j₀.1)
    have hm_odd : Odd m := by
      have hhead : Odd (d₁ j₀ - d₂ j₀) := by
        dsimp only [d₁, d₂]
        cases h1 : ε₁ j₀ <;> cases h2 : ε₂ j₀
        · exact False.elim (hj₀_ne (h1.trans h2.symm))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · exact ⟨-2, by norm_num⟩
          · exact ⟨-1, by norm_num⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · exact ⟨1, by norm_num⟩
          · exact ⟨0, by norm_num⟩
        · exact False.elim (hj₀_ne (h1.trans h2.symm))
      have htail : Even (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j₀ < j),
          (d₁ j - d₂ j) * (4 : ℤ) ^ (j.1 - j₀.1)) := by
        refine even_finset_sum _ _ fun j hj ↦ ?_
        have hlt : j₀.1 < j.1 := (Finset.mem_filter.mp hj).2
        refine Even.mul_left ?_ _
        have hsub : 1 ≤ j.1 - j₀.1 := by omega
        rw [← Nat.sub_add_cancel hsub, pow_succ]
        exact Even.mul_left (⟨2, by norm_num⟩ : Even _) _
      exact hhead.add_even htail
    have hstep0 : MeasureTheory.fourierMeasure (quarterCantorStep j₀.1)
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ (cantorApproxNat n k ε₁ : ℝ)) -
          WithLp.toLp 2 (fun _ : Fin 1 ↦ (cantorApproxNat n k ε₂ : ℝ))) = 0 := by
      rw [← norm_eq_zero, norm_fourierMeasure_quarterCantorStep, abs_eq_zero]
      rcases hm_odd with ⟨r, hr⟩
      have hdiff : ((WithLp.toLp 2 (fun _ : Fin 1 ↦ (cantorApproxNat n k ε₁ : ℝ)) -
          WithLp.toLp 2 (fun _ : Fin 1 ↦ (cantorApproxNat n k ε₂ : ℝ)) :
          EuclideanSpace ℝ (Fin 1)) 0) = (m : ℝ) * (4 : ℝ) ^ j₀.1 := by
        rw [PiLp.sub_apply]
        dsimp only [cantorApproxNat_def]
        push_cast
        rw [← Finset.sum_sub_distrib]
        have hsplit : (Finset.univ : Finset (Fin M)) =
            (Finset.univ.filter fun j : Fin M ↦ j < j₀) ∪ ({j₀} ∪
              Finset.univ.filter fun j : Fin M ↦ j₀ < j) := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
            true_and, true_iff]
          rcases lt_trichotomy j j₀ with hlt | rfl | hgt
          · exact Or.inl hlt
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr hgt)
        have hdisj1 : Disjoint (Finset.univ.filter fun j : Fin M ↦ j < j₀)
            ({j₀} ∪ Finset.univ.filter fun j : Fin M ↦ j₀ < j) := by
          rw [Finset.disjoint_left]
          intro j hj hmem
          have hlt := (Finset.mem_filter.mp hj).2
          rcases Finset.mem_union.mp hmem with hsing | hgt
          · rw [Finset.mem_singleton] at hsing; omega
          · have hgt' := (Finset.mem_filter.mp hgt).2; omega
        have hdisj2 : Disjoint ({j₀} : Finset (Fin M))
            (Finset.univ.filter fun j : Fin M ↦ j₀ < j) := by
          rw [Finset.disjoint_singleton_left, Finset.mem_filter]
          intro ⟨_, hgt⟩
          exact lt_irrefl _ hgt
        rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
        have hpre0 : ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j < j₀),
            (((if ε₁ j then (if j.1 < n then 3 else 1) else 0 : ℕ) : ℝ) * 4 ^ j.1 -
              ((if ε₂ j then (if j.1 < n then 3 else 1) else 0 : ℕ) : ℝ) * 4 ^ j.1) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [hbefore j (Finset.mem_filter.mp hj).2, sub_self]
        push_cast at hpre0
        rw [hpre0, zero_add]
        have htail_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j₀ < j),
            (((if ε₁ j then (if j.1 < n then 3 else 1) else 0 : ℕ) : ℝ) * 4 ^ j.1 -
              ((if ε₂ j then (if j.1 < n then 3 else 1) else 0 : ℕ) : ℝ) * 4 ^ j.1) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j₀ < j),
              ((d₁ j : ℝ) - (d₂ j : ℝ)) * (4 : ℝ) ^ (j.1 - j₀.1)) * (4 : ℝ) ^ j₀.1 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hlt : j₀.1 < j.1 := (Finset.mem_filter.mp hj).2
          have hj_eq : (4 : ℝ) ^ j.1 = (4 : ℝ) ^ (j.1 - j₀.1) * (4 : ℝ) ^ j₀.1 := by
            rw [← pow_add, Nat.sub_add_cancel hlt.le]
          dsimp only [d₁, d₂]
          split_ifs <;> push_cast <;> rw [hj_eq] <;> ring
        push_cast at htail_eq
        rw [htail_eq]
        dsimp only [m, d₁, d₂]
        split_ifs <;> push_cast <;> ring
      rw [hdiff, hr, pow_succ]
      have h4 : (4 : ℝ) ^ j₀.1 ≠ 0 := by positivity
      have harg : 2 * Real.pi * (((2 * r + 1 : ℤ) : ℝ) * (4 : ℝ) ^ j₀.1) / ((4 : ℝ) ^ j₀.1 * 4) =
          (r : ℝ) * Real.pi + Real.pi / 2 := by
        push_cast
        field_simp [h4]
        ring
      rw [harg, Real.cos_add_pi_div_two]
      simp [Real.sin_int_mul_pi]
    dsimp only [μM]
    rw [MeasureTheory.fourierMeasure_eq_charFun, MeasureTheory.charFun_seqConv]
    simp_rw [← MeasureTheory.fourierMeasure_eq_charFun]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr j₀.2) hstep0
  have horth_u : Orthonormal ℂ (fun l : A ↦ expFuncLp μM l.1) := by
    rw [orthonormal_iff_ite]
    intro l₁ l₂
    by_cases heq : l₁ = l₂
    · subst heq
      simp only [↓reduceIte, inner_expFuncLp, sub_self, MeasureTheory.fourierMeasure_zero_eq_one]
    · simp only [heq, ↓reduceIte, inner_expFuncLp]
      exact horth l₁.1 l₁.2 l₂.1 l₂.2 (fun hv ↦ heq (Subtype.ext hv))
  have hμM : μM = ((2 ^ M : ℝ≥0∞))⁻¹ •
      ∑ δ : Fin M → Bool, Measure.dirac (cantorPartialSum M δ) :=
    seqConv_quarterCantorStep_eq M
  have hpt_of_ae : ∀ {f g : EuclideanSpace ℝ (Fin 1) → ℂ}, f =ᵐ[μM] g →
      ∀ δ : Fin M → Bool, f (cantorPartialSum M δ) = g (cantorPartialSum M δ) := by
    intro f g hae δ
    by_contra hne_pt
    have hle0 : μM {cantorPartialSum M δ} ≤ 0 := by
      calc μM {cantorPartialSum M δ}
          ≤ μM {x | f x ≠ g x} := measure_mono fun x hx ↦ by
            rw [Set.mem_singleton_iff] at hx; subst hx; exact hne_pt
        _ = 0 := ae_iff.mp hae
    have hge_pos : 0 < μM {cantorPartialSum M δ} := by
      rw [hμM, smul_apply, finset_sum_measure_apply, smul_eq_mul]
      refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)) ?_
      have hle_sum : Measure.dirac (cantorPartialSum M δ) {cantorPartialSum M δ} ≤
          ∑ δ' : Fin M → Bool, Measure.dirac (cantorPartialSum M δ') {cantorPartialSum M δ} :=
        Finset.single_le_sum
          (f := fun δ' : Fin M → Bool ↦
            Measure.dirac (cantorPartialSum M δ') {cantorPartialSum M δ})
          (fun _ _ ↦ zero_le) (Finset.mem_univ δ)
      rw [Measure.dirac_apply_of_mem (Set.mem_singleton _)] at hle_sum
      exact (zero_lt_one.trans_le hle_sum).ne'
    exact not_lt_of_ge hle0 hge_pos
  let eval : Lp ℂ 2 μM →ₗ[ℂ] ((Fin M → Bool) → ℂ) :=
    { toFun := fun f δ ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (cantorPartialSum M δ)
      map_add' := fun f g ↦ funext fun δ ↦ hpt_of_ae (Lp.coeFn_add f g) δ
      map_smul' := fun c f ↦ funext fun δ ↦ by
        simpa using hpt_of_ae (Lp.coeFn_smul c f) δ }
  have heval_inj : Function.Injective eval := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    have hpt : ∀ δ : Fin M → Bool,
        (f : EuclideanSpace ℝ (Fin 1) → ℂ) (cantorPartialSum M δ) = 0 := fun δ ↦ congrFun hf δ
    have hae0 : (f : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[μM] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      conv_lhs => arg 1; rw [hμM]
      rw [smul_apply, finset_sum_measure_apply, smul_eq_mul]
      have hsum0 : ∑ δ : Fin M → Bool,
          Measure.dirac (cantorPartialSum M δ)
            {x | ¬ (f : EuclideanSpace ℝ (Fin 1) → ℂ) x =
              (0 : EuclideanSpace ℝ (Fin 1) → ℂ) x} = 0 :=
        Finset.sum_eq_zero fun δ _ ↦ by
          rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp [hpt δ])]
      rw [hsum0, mul_zero]
    exact Lp.ext (hae0.trans (Lp.coeFn_zero ℂ 2 μM).symm)
  have hfin_dim : FiniteDimensional ℂ (Lp ℂ 2 μM) :=
    FiniteDimensional.of_injective eval heval_inj
  have hfinrank_le : Module.finrank ℂ (Lp ℂ 2 μM) ≤ 2 ^ M := by
    have hle := LinearMap.finrank_le_finrank_of_injective heval_inj
    simpa [Module.finrank_fintype_fun_eq_card] using hle
  have hspan_top : Submodule.span ℂ
      (Set.range fun l : (A : Set (EuclideanSpace ℝ (Fin 1))) ↦ expFuncLp μM l.1) = ⊤ := by
    refine horth_u.linearIndependent.span_eq_top_of_card_eq_finrank' ?_
    have hcard : Fintype.card A = 2 ^ M := by
      rw [Fintype.card_coe]
      exact card_cantorApproxSpectrumFin n k
    have hle1 : Fintype.card A ≤ Module.finrank ℂ (Lp ℂ 2 μM) :=
      horth_u.linearIndependent.fintype_card_le_finrank
    refine le_antisymm hle1 ?_
    rw [hcard]
    exact hfinrank_le
  have hspec_M : IsSpectrumOf μM (A : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [isSpectrumOf_iff]
    refine ⟨NeZero.ne μM, A.countable_toSet, horth, ?_⟩
    rw [hspan_top]
    exact top_le_iff.mp (Submodule.le_topologicalClosure _)
  have hsum_M := (isSpectrumOf_iff_spectralSum_eq μM (A : Set (EuclideanSpace ℝ (Fin 1)))).mp
    hspec_M ζ
  rw [MeasureTheory.spectralSum_eq_sum_of_finset] at hsum_M
  simpa [μM, M] using hsum_M

private lemma fourierMeasure_quarterCantorMeasure_split (M : ℕ) (t : EuclideanSpace ℝ (Fin 1)) :
    MeasureTheory.fourierMeasure quarterCantorMeasure t =
      MeasureTheory.fourierMeasure (MeasureTheory.seqConv quarterCantorStep M) t *
        MeasureTheory.fourierMeasure quarterCantorMeasure (((4 : ℝ) ^ M)⁻¹ • t) := by
  let T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ((4 : ℝ) ^ M)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  have hmap_step : ∀ m : ℕ, quarterCantorStep (M + m) = (quarterCantorStep m).map T := fun m ↦ by
    rw [quarterCantorStep_def, quarterCantorStep_def,
      Measure.map_smul, Measure.map_add _ _ T.continuous.measurable,
      Measure.map_dirac' T.continuous.measurable, Measure.map_dirac' T.continuous.measurable,
      map_zero]
    swap
    · exact T.continuous.aemeasurable
    congr 3
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    change 2 * (4 : ℝ)⁻¹ ^ (M + m + 1) = ((4 : ℝ) ^ M)⁻¹ * (2 * (4 : ℝ)⁻¹ ^ (m + 1))
    rw [show M + m + 1 = M + (m + 1) by omega, pow_add, inv_pow]
    ring
  have hconv_map : MeasureTheory.HasInfiniteConv (fun m ↦ quarterCantorStep (M + m))
      (quarterCantorMeasure.map T) := by
    have hfun : (fun m ↦ quarterCantorStep (M + m)) = (fun m ↦ (quarterCantorStep m).map T) :=
      funext hmap_step
    rw [hfun]
    exact hasInfiniteConv_quarterCantorMeasure.map_continuousLinearMap T
  obtain ⟨μ_tail, htail, hsplit⟩ := hasInfiniteConv_quarterCantorMeasure.exists_tail M
  have hμ_eq : μ_tail = quarterCantorMeasure.map T := htail.unique hconv_map
  conv_lhs => rw [hsplit, hμ_eq]
  rw [MeasureTheory.fourierMeasure_conv, MeasureTheory.fourierMeasure_map_continuousLinearMap]
  congr 2
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  change (T.adjoint t) 0 = (((4 : ℝ) ^ M)⁻¹ • t) 0
  have hadj : ⟪T.adjoint t, EuclideanSpace.single (0 : Fin 1) 1⟫_ℝ =
      ⟪t, T (EuclideanSpace.single (0 : Fin 1) 1)⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left T _ _
  rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at hadj
  rw [hadj]
  simp [T, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private lemma cantorApproxNat_eq_sum_range (n k : ℕ) (ε : Fin (n + k + 1) → Bool) :
    cantorApproxNat n k ε =
      ∑ j ∈ Finset.range (n + k + 1),
        (if h : j < n + k + 1 then (if ε ⟨j, h⟩ then (if j < n then 3 else 1) else 0) * 4 ^ j
          else 0) := by
  rw [cantorApproxNat_def]
  have h1 : (∑ j : Fin (n + k + 1),
      (if ε j then (if j.1 < n then 3 else 1) else 0) * 4 ^ j.1) =
      ∑ j : Fin (n + k + 1),
        (if h : j.1 < n + k + 1 then
          (if ε ⟨j.1, h⟩ then (if j.1 < n then 3 else 1) else 0) * 4 ^ j.1 else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  rw [h1, Fin.sum_univ_eq_sum_range (fun j ↦
    if h : j < n + k + 1 then (if ε ⟨j, h⟩ then (if j < n then 3 else 1) else 0) * 4 ^ j
    else 0) (n + k + 1)]

private lemma cantorApproxNat_lt_four_pow (n r : ℕ) (ε : Fin (n + r + 1) → Bool) :
    cantorApproxNat n r ε < 4 ^ (n + r + 1) := by
  have hle : cantorApproxNat n r ε ≤ ∑ j ∈ Finset.range (n + r + 1), 3 * 4 ^ j := by
    rw [cantorApproxNat_eq_sum_range]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    simp only [hj, ↓reduceDIte]
    split_ifs <;> omega
  have h3 : 3 * ∑ j ∈ Finset.range (n + r + 1), 3 * 4 ^ j = 3 * (4 ^ (n + r + 1) - 1) :=
    three_mul_sum_three_four_pow (n + r + 1)
  have hpos : 1 ≤ 4 ^ (n + r + 1) := Nat.one_le_pow _ 4 (by norm_num)
  omega

private lemma cantorApproxSpectrumFin_mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    cantorApproxSpectrumFin n k₁ ⊆ cantorApproxSpectrumFin n k₂ := by
  intro x hx
  rw [cantorApproxSpectrumFin_def, Finset.mem_image] at hx ⊢
  rcases hx with ⟨ε, _, rfl⟩
  let ε' : Fin (n + k₂ + 1) → Bool := fun j ↦ if h : j.1 < n + k₁ + 1 then ε ⟨j.1, h⟩ else false
  refine ⟨ε', Finset.mem_univ _, ?_⟩
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  change (cantorApproxNat n k₂ ε' : ℝ) = (cantorApproxNat n k₁ ε : ℝ)
  congr 1
  rw [cantorApproxNat_eq_sum_range, cantorApproxNat_eq_sum_range,
    ← Finset.sum_range_add_sum_Ico _ (by omega : n + k₁ + 1 ≤ n + k₂ + 1)]
  have htail0 : ∑ j ∈ Finset.Ico (n + k₁ + 1) (n + k₂ + 1),
      (if h : j < n + k₂ + 1 then
        (if ε' ⟨j, h⟩ then (if j < n then 3 else 1) else 0) * 4 ^ j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      have hnot : ¬ j < n + k₁ + 1 := Nat.not_lt.mpr hj.1
      simp only [ε', hj.2, hnot, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, zero_mul]
  rw [htail0, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hj2 : j < n + k₂ + 1 := by omega
  simp only [ε', hj, hj2, ↓reduceDIte]

private lemma isExpOrthogonalSet_cantorApproxSpectrum (n : ℕ) :
    IsExpOrthogonalSet quarterCantorMeasure (cantorApproxSpectrum n) := by
  rw [isExpOrthogonalSet_iff_spectralSum_le]
  intro ξ
  have hfin_le : ∀ F : Finset (cantorApproxSpectrum n),
      ∑ l ∈ F, ‖MeasureTheory.fourierMeasure quarterCantorMeasure (ξ + l.1)‖ ^ 2 ≤ 1 := by
    intro F
    have hex_k : ∃ k ≥ 1, ∀ l ∈ F, l.1 ∈ cantorApproxSpectrumFin n k := by
      induction F using Finset.induction_on with
      | empty => exact ⟨1, le_rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
      | @insert a s _ ih =>
        rcases ih with ⟨k₁, hk₁, hs⟩
        have ha : a.1 ∈ ⋃ k ≥ 1, (cantorApproxSpectrumFin n k : Set (EuclideanSpace ℝ (Fin 1))) :=
          a.2
        rw [Set.mem_iUnion] at ha
        rcases ha with ⟨k₂, hk₂⟩
        rw [Set.mem_iUnion] at hk₂
        rcases hk₂ with ⟨hk₂_ge, ha_mem⟩
        refine ⟨max k₁ k₂, le_trans hk₁ (le_max_left k₁ k₂), fun l hl ↦ ?_⟩
        rcases Finset.mem_insert.mp hl with rfl | hl_s
        · exact cantorApproxSpectrumFin_mono (le_max_right k₁ k₂) ha_mem
        · exact cantorApproxSpectrumFin_mono (le_max_left k₁ k₂) (hs l hl_s)
    rcases hex_k with ⟨k, _, hsub⟩
    let F' : Finset (EuclideanSpace ℝ (Fin 1)) := F.image Subtype.val
    have hF'_sub : F' ⊆ cantorApproxSpectrumFin n k := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
      exact hsub l hl
    have hsum_F : ∑ l ∈ F, ‖MeasureTheory.fourierMeasure quarterCantorMeasure (ξ + l.1)‖ ^ 2 =
        ∑ x ∈ F', ‖MeasureTheory.fourierMeasure quarterCantorMeasure (ξ + x)‖ ^ 2 := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact Subtype.ext hab
    rw [hsum_F]
    calc ∑ x ∈ F', ‖MeasureTheory.fourierMeasure quarterCantorMeasure (ξ + x)‖ ^ 2
        ≤ ∑ x ∈ cantorApproxSpectrumFin n k,
            ‖MeasureTheory.fourierMeasure quarterCantorMeasure (ξ + x)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hF'_sub fun _ _ _ ↦ sq_nonneg _
      _ = ∑ x ∈ cantorApproxSpectrumFin n k,
            ‖MeasureTheory.fourierMeasure
              (MeasureTheory.seqConv quarterCantorStep (n + k + 1)) (ξ + x)‖ ^ 2 *
            ‖MeasureTheory.fourierMeasure quarterCantorMeasure
              (((4 : ℝ) ^ (n + k + 1))⁻¹ • (ξ + x))‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [fourierMeasure_quarterCantorMeasure_split (n + k + 1) (ξ + x), norm_mul, mul_pow]
      _ ≤ ∑ x ∈ cantorApproxSpectrumFin n k,
            ‖MeasureTheory.fourierMeasure
              (MeasureTheory.seqConv quarterCantorStep (n + k + 1)) (ξ + x)‖ ^ 2 * 1 := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hb := MeasureTheory.norm_fourierMeasure_le_one quarterCantorMeasure
            (((4 : ℝ) ^ (n + k + 1))⁻¹ • (ξ + x))
          nlinarith [norm_nonneg (MeasureTheory.fourierMeasure quarterCantorMeasure
            (((4 : ℝ) ^ (n + k + 1))⁻¹ • (ξ + x)))]
      _ = 1 := by
          simp_rw [mul_one]
          exact spectralSum_seqConv_quarterCantorStep_eq_one n k ξ
  have hsummable : Summable fun l : cantorApproxSpectrum n ↦
      ‖MeasureTheory.fourierMeasure quarterCantorMeasure (ξ + l.1)‖ ^ 2 :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin_le
  exact ⟨hsummable, (hsummable.tsum_le_of_sum_le hfin_le).trans_eq (by simp)⟩

private lemma cantorApproxSpectrum_bijective {n m : ℕ} (hm : n ≤ m) :
    ∃ (φ : cantorApproxSpectrumFin n (m - n) × cantorApproxSpectrum 0 →
      EuclideanSpace ℝ (Fin 1)) (hφ : ∀ p, φ p ∈ cantorApproxSpectrum n),
      (∀ p, φ p = p.1.1 + ((4 : ℝ) ^ (m + 1)) • p.2.1) ∧
      Function.Bijective (fun p ↦ (⟨φ p, hφ p⟩ : cantorApproxSpectrum n)) := by
  have hm_eq : n + (m - n) + 1 = m + 1 := by omega
  have hmn : n + (m - n) = m := Nat.add_sub_of_le hm
  let φ : cantorApproxSpectrumFin n (m - n) × cantorApproxSpectrum 0 →
      EuclideanSpace ℝ (Fin 1) :=
    fun p ↦ p.1.1 + ((4 : ℝ) ^ (m + 1)) • p.2.1
  have hφ_mem : ∀ p : cantorApproxSpectrumFin n (m - n) × cantorApproxSpectrum 0,
      φ p ∈ cantorApproxSpectrum n := by
    rintro ⟨⟨_, h0⟩, ⟨_, h1⟩⟩
    rw [cantorApproxSpectrumFin_def, Finset.mem_image] at h0
    rcases h0 with ⟨ε₀, _, rfl⟩
    rw [cantorApproxSpectrum_def, Set.mem_iUnion] at h1
    rcases h1 with ⟨k, hk⟩
    rw [Set.mem_iUnion] at hk
    rcases hk with ⟨hk_ge, h1_fin⟩
    rw [cantorApproxSpectrumFin_def, Finset.mem_coe, Finset.mem_image] at h1_fin
    rcases h1_fin with ⟨ε₁, _, rfl⟩
    let k' : ℕ := m - n + 1 + k
    let ε' : Fin (n + k' + 1) → Bool := fun j ↦
      if h : j.1 < n + (m - n) + 1 then ε₀ ⟨j.1, h⟩ else ε₁ ⟨j.1 - (m + 1), by omega⟩
    have hnat_eq : cantorApproxNat n k' ε' =
        cantorApproxNat n (m - n) ε₀ + 4 ^ (m + 1) * cantorApproxNat 0 k ε₁ := by
      rw [cantorApproxNat_eq_sum_range, cantorApproxNat_eq_sum_range, cantorApproxNat_eq_sum_range,
        ← Finset.sum_range_add_sum_Ico _ (by dsimp only [k']; omega : m + 1 ≤ n + k' + 1)]
      congr 1
      · refine Finset.sum_congr (by rw [hm_eq]) fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hj1 : j < n + k' + 1 := by dsimp only [k']; omega
        have hj2 : j < n + (m - n) + 1 := by omega
        simp only [ε', hj1, hj2, ↓reduceDIte]
      · rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr (congrArg Finset.range (by dsimp only [k']; omega)) fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hj1 : m + 1 + j < n + k' + 1 := by dsimp only [k']; omega
        have hnot1 : ¬ m + 1 + j < n + (m - n) + 1 := by omega
        have hnot2 : ¬ m + 1 + j < n := by omega
        have hnot3 : ¬ j < 0 := by omega
        simp only [hj1, ↓reduceDIte, ε', hnot1, hnot2, ↓reduceIte, hj, hnot3,
          Nat.add_sub_cancel_left]
        rw [pow_add]; ring
    rw [cantorApproxSpectrum_def, Set.mem_iUnion]
    refine ⟨k', Set.mem_iUnion.mpr ⟨by omega, ?_⟩⟩
    rw [cantorApproxSpectrumFin_def, Finset.mem_coe, Finset.mem_image]
    refine ⟨ε', Finset.mem_univ _, PiLp.ext fun i ↦ ?_⟩
    fin_cases i
    change ((cantorApproxNat n k' ε' : ℕ) : ℝ) =
      ((cantorApproxNat n (m - n) ε₀ : ℕ) : ℝ) +
        (4 : ℝ) ^ (m + 1) * ((cantorApproxNat 0 k ε₁ : ℕ) : ℝ)
    have hcast : ((cantorApproxNat n k' ε' : ℕ) : ℝ) =
        ((cantorApproxNat n (m - n) ε₀ + 4 ^ (m + 1) * cantorApproxNat 0 k ε₁ : ℕ) : ℝ) :=
      congrArg Nat.cast hnat_eq
    push_cast at hcast; exact hcast
  refine ⟨φ, hφ_mem, fun _ ↦ rfl, ?_, ?_⟩
  · rintro ⟨⟨_, h0a⟩, ⟨_, h1a⟩⟩ ⟨⟨_, h0b⟩, ⟨_, h1b⟩⟩ heq
    have hval : φ (⟨_, h0a⟩, ⟨_, h1a⟩) = φ (⟨_, h0b⟩, ⟨_, h1b⟩) := congrArg Subtype.val heq
    rw [cantorApproxSpectrumFin_def, Finset.mem_image] at h0a h0b
    rcases h0a with ⟨ε₀a, _, rfl⟩
    rcases h0b with ⟨ε₀b, _, rfl⟩
    rw [cantorApproxSpectrum_def, Set.mem_iUnion] at h1a h1b
    rcases h1a with ⟨ka, hka⟩
    rcases h1b with ⟨kb, hkb⟩
    rw [Set.mem_iUnion] at hka hkb
    rcases hka with ⟨_, h1a_fin⟩
    rcases hkb with ⟨_, h1b_fin⟩
    rw [cantorApproxSpectrumFin_def, Finset.mem_coe, Finset.mem_image] at h1a_fin h1b_fin
    rcases h1a_fin with ⟨ε₁a, _, rfl⟩
    rcases h1b_fin with ⟨ε₁b, _, rfl⟩
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hval
    dsimp only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcoord
    have hnat : cantorApproxNat n (m - n) ε₀a + 4 ^ (m + 1) * cantorApproxNat 0 ka ε₁a =
        cantorApproxNat n (m - n) ε₀b + 4 ^ (m + 1) * cantorApproxNat 0 kb ε₁b := by
      exact_mod_cast hcoord
    have hlt_a : cantorApproxNat n (m - n) ε₀a < 4 ^ (m + 1) :=
      hm_eq ▸ cantorApproxNat_lt_four_pow n (m - n) ε₀a
    have hlt_b : cantorApproxNat n (m - n) ε₀b < 4 ^ (m + 1) :=
      hm_eq ▸ cantorApproxNat_lt_four_pow n (m - n) ε₀b
    have h0_eq : cantorApproxNat n (m - n) ε₀a = cantorApproxNat n (m - n) ε₀b := by
      rcases lt_trichotomy (cantorApproxNat 0 ka ε₁a) (cantorApproxNat 0 kb ε₁b) with
        hlt | heq | hgt
      · exfalso
        have hstep : 4 ^ (m + 1) * (cantorApproxNat 0 ka ε₁a + 1) ≤
            4 ^ (m + 1) * cantorApproxNat 0 kb ε₁b := Nat.mul_le_mul_left _ hlt
        nlinarith
      · rw [heq] at hnat; exact Nat.add_right_cancel hnat
      · exfalso
        have hstep : 4 ^ (m + 1) * (cantorApproxNat 0 kb ε₁b + 1) ≤
            4 ^ (m + 1) * cantorApproxNat 0 ka ε₁a := Nat.mul_le_mul_left _ hgt
        nlinarith
    have h1_eq : cantorApproxNat 0 ka ε₁a = cantorApproxNat 0 kb ε₁b := by
      have h4pos : 0 < 4 ^ (m + 1) := Nat.pow_pos (by norm_num)
      have hmul_eq : 4 ^ (m + 1) * cantorApproxNat 0 ka ε₁a =
          4 ^ (m + 1) * cantorApproxNat 0 kb ε₁b := by
        have hsub := hnat; rw [h0_eq] at hsub; exact Nat.add_left_cancel hsub
      exact Nat.eq_of_mul_eq_mul_left h4pos hmul_eq
    ext1 <;> ext1 <;> refine PiLp.ext fun i ↦ ?_ <;> fin_cases i
    · exact congrArg Nat.cast h0_eq
    · exact congrArg Nat.cast h1_eq
  · rintro ⟨_, hl⟩
    rw [cantorApproxSpectrum_def, Set.mem_iUnion] at hl
    rcases hl with ⟨k, hk⟩
    rw [Set.mem_iUnion] at hk
    rcases hk with ⟨hk_ge, hl_fin⟩
    rw [cantorApproxSpectrumFin_def, Finset.mem_coe, Finset.mem_image] at hl_fin
    rcases hl_fin with ⟨ε, _, rfl⟩
    let ε₀ : Fin (n + (m - n) + 1) → Bool := fun j ↦
      if h : j.1 < n + k + 1 then ε ⟨j.1, h⟩ else false
    let ε₁ : Fin (0 + k + 1) → Bool := fun j ↦
      if h : m + 1 + j.1 < n + k + 1 then ε ⟨m + 1 + j.1, h⟩ else false
    refine ⟨(⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ε₀)⟩,
      ⟨_, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk_ge,
        Finset.mem_image_of_mem _ (Finset.mem_univ ε₁)⟩⟩⟩), ?_⟩
    ext1
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    change (cantorApproxNat n (m - n) ε₀ : ℝ) +
      (4 : ℝ) ^ (m + 1) * (cantorApproxNat 0 k ε₁ : ℝ) = (cantorApproxNat n k ε : ℝ)
    have hnat : cantorApproxNat n (m - n) ε₀ + 4 ^ (m + 1) * cantorApproxNat 0 k ε₁ =
        cantorApproxNat n k ε := by
      rw [cantorApproxNat_eq_sum_range, cantorApproxNat_eq_sum_range, cantorApproxNat_eq_sum_range]
      by_cases hle : m + 1 ≤ n + k + 1
      · rw [← Finset.sum_range_add_sum_Ico _ hle, Finset.sum_Ico_eq_sum_range]
        congr 1
        · refine Finset.sum_congr (by rw [hm_eq]) fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hj1 : j < n + (m - n) + 1 := by omega
          have hj2 : j < n + k + 1 := by omega
          simp only [ε₀, hj1, hj2, ↓reduceDIte]
        · have hrem_le : n + k + 1 - (m + 1) ≤ 0 + k + 1 := by omega
          have hsum_split :
              (∑ j ∈ Finset.range (0 + k + 1),
                (if h : j < 0 + k + 1 then
                  (if ε₁ ⟨j, h⟩ then (if j < 0 then 3 else 1) else 0) * 4 ^ j else 0)) =
              ∑ j ∈ Finset.range (n + k + 1 - (m + 1)),
                (if h : j < 0 + k + 1 then
                  (if ε₁ ⟨j, h⟩ then (if j < 0 then 3 else 1) else 0) * 4 ^ j else 0) := by
            rw [← Finset.sum_range_add_sum_Ico _ hrem_le, add_eq_left]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rw [Finset.mem_Ico] at hj
            have hnot : ¬ m + 1 + j < n + k + 1 := by omega
            simp only [hj.2, ↓reduceDIte, ε₁, hnot, ↓reduceIte, Bool.false_eq_true, zero_mul]
          rw [hsum_split, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hj1 : j < 0 + k + 1 := by omega
          have hj2 : m + 1 + j < n + k + 1 := by omega
          have hnot1 : ¬ j < 0 := by omega
          have hnot2 : ¬ m + 1 + j < n := by omega
          simp only [hj1, ↓reduceDIte, ε₁, hj2, hnot1, ↓reduceIte, hnot2]
          rw [pow_add]; ring
      · have hlt_m : n + k + 1 < m + 1 := Nat.not_le.mp hle
        have hlt : n + k + 1 ≤ n + (m - n) + 1 := by linarith [hlt_m, hmn]
        rw [← Finset.sum_range_add_sum_Ico _ hlt]
        have htail1 : ∑ j ∈ Finset.Ico (n + k + 1) (n + (m - n) + 1),
            (if h : j < n + (m - n) + 1 then
              (if ε₀ ⟨j, h⟩ then (if j < n then 3 else 1) else 0) * 4 ^ j else 0) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [Finset.mem_Ico] at hj
            have hnot : ¬ j < n + k + 1 := Nat.not_lt.mpr hj.1
            simp only [ε₀, hj.2, hnot, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, zero_mul]
        have htail2 : ∑ j ∈ Finset.range (0 + k + 1),
            (if h : j < 0 + k + 1 then
              (if ε₁ ⟨j, h⟩ then (if j < 0 then 3 else 1) else 0) * 4 ^ j else 0) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [Finset.mem_range] at hj
            have hnot : ¬ m + 1 + j < n + k + 1 := by omega
            simp only [ε₁, hj, hnot, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, zero_mul]
        rw [htail1, htail2, add_zero, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hj1 : j < n + (m - n) + 1 := by omega
        simp only [ε₀, hj, hj1, ↓reduceDIte]
    have hcast : ((cantorApproxNat n (m - n) ε₀ + 4 ^ (m + 1) * cantorApproxNat 0 k ε₁ : ℕ) : ℝ) =
        ((cantorApproxNat n k ε : ℕ) : ℝ) := congrArg Nat.cast hnat
    push_cast at hcast; exact hcast

private lemma fourierMeasure_seqConv_quarterCantorStep_periodic (m : ℕ)
    (ξ l₀ : EuclideanSpace ℝ (Fin 1)) (l₁ : cantorApproxSpectrum 0) :
    MeasureTheory.fourierMeasure (MeasureTheory.seqConv quarterCantorStep (m + 1))
      (ξ + (l₀ + ((4 : ℝ) ^ (m + 1)) • l₁.1)) =
    MeasureTheory.fourierMeasure (MeasureTheory.seqConv quarterCantorStep (m + 1)) (ξ + l₀) := by
  rw [MeasureTheory.fourierMeasure_eq_charFun, MeasureTheory.fourierMeasure_eq_charFun,
    MeasureTheory.charFun_seqConv, MeasureTheory.charFun_seqConv]
  simp_rw [← MeasureTheory.fourierMeasure_eq_charFun]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [quarterCantorStep_def, MeasureTheory.fourierMeasure_smul, MeasureTheory.fourierMeasure_add,
    MeasureTheory.fourierMeasure_dirac, MeasureTheory.fourierMeasure_dirac,
    MeasureTheory.fourierMeasure_smul, MeasureTheory.fourierMeasure_add,
    MeasureTheory.fourierMeasure_dirac, MeasureTheory.fourierMeasure_dirac]
  congr 2
  · simp
  · rw [MeasureTheory.expChar_def, MeasureTheory.expChar_def, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [RCLike.inner_apply, conj_trivial]
    rcases l₁ with ⟨_, hl₁⟩
    rw [cantorApproxSpectrum_def, Set.mem_iUnion] at hl₁
    rcases hl₁ with ⟨k₁, hk₁⟩
    rw [Set.mem_iUnion] at hk₁
    rcases hk₁ with ⟨_, hk₁_fin⟩
    rw [cantorApproxSpectrumFin_def, Finset.mem_coe, Finset.mem_image] at hk₁_fin
    rcases hk₁_fin with ⟨ε₁, _, rfl⟩
    have hexp1 : Complex.exp (-(2 * Real.pi * Complex.I) *
        ((2 * (4 : ℝ)⁻¹ ^ (j + 1) *
          ((4 : ℝ) ^ (m + 1) * (cantorApproxNat 0 k₁ ε₁ : ℝ)) : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨-(2 * (4 ^ (m - j) * cantorApproxNat 0 k₁ ε₁ : ℕ) : ℤ), ?_⟩
      have hpow_eq : (4 : ℝ) ^ (m + 1) = (4 : ℝ) ^ (j + 1) * (4 : ℝ) ^ (m - j) := by
        rw [← pow_add, show j + 1 + (m - j) = m + 1 by omega]
      have h4pos : (4 : ℝ) ^ (j + 1) ≠ 0 := by positivity
      have hreal : 2 * (4 : ℝ)⁻¹ ^ (j + 1) *
          ((4 : ℝ) ^ (m + 1) * (cantorApproxNat 0 k₁ ε₁ : ℝ)) =
          2 * (4 : ℝ) ^ (m - j) * (cantorApproxNat 0 k₁ ε₁ : ℝ) := by
        rw [hpow_eq, inv_pow,
          show 2 * ((4 : ℝ) ^ (j + 1))⁻¹ *
            ((4 : ℝ) ^ (j + 1) * (4 : ℝ) ^ (m - j) * (cantorApproxNat 0 k₁ ε₁ : ℝ)) =
            (((4 : ℝ) ^ (j + 1))⁻¹ * (4 : ℝ) ^ (j + 1)) *
              (2 * (4 : ℝ) ^ (m - j) * (cantorApproxNat 0 k₁ ε₁ : ℝ)) by ring,
          inv_mul_cancel₀ h4pos, one_mul]
      rw [hreal]; push_cast; ring
    have hsplit_exp : Complex.exp (-(2 * Real.pi * Complex.I) *
        ((2 * (4 : ℝ)⁻¹ ^ (j + 1) *
          (ξ 0 + (l₀ 0 + (4 : ℝ) ^ (m + 1) * (cantorApproxNat 0 k₁ ε₁ : ℝ))) : ℝ) : ℂ)) =
        Complex.exp (-(2 * Real.pi * Complex.I) *
          ((2 * (4 : ℝ)⁻¹ ^ (j + 1) * (ξ 0 + l₀ 0) : ℝ) : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I) *
          ((2 * (4 : ℝ)⁻¹ ^ (j + 1) *
            ((4 : ℝ) ^ (m + 1) * (cantorApproxNat 0 k₁ ε₁ : ℝ)) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hcoord_lhs : (ξ + (l₀ + ((4 : ℝ) ^ (m + 1)) •
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (cantorApproxNat 0 k₁ ε₁ : ℝ)))) 0 =
        ξ 0 + (l₀ 0 + (4 : ℝ) ^ (m + 1) * (cantorApproxNat 0 k₁ ε₁ : ℝ)) := by
      rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hcoord_rhs : (ξ + l₀) 0 = ξ 0 + l₀ 0 := by rw [PiLp.add_apply]
    change Complex.exp (-(2 * Real.pi * Complex.I) *
        ((2 * (4 : ℝ)⁻¹ ^ (j + 1) *
          (ξ + (l₀ + ((4 : ℝ) ^ (m + 1)) •
            WithLp.toLp 2 (fun _ : Fin 1 ↦ (cantorApproxNat 0 k₁ ε₁ : ℝ)))) 0 : ℝ) : ℂ)) =
      Complex.exp (-(2 * Real.pi * Complex.I) *
        ((2 * (4 : ℝ)⁻¹ ^ (j + 1) * (ξ + l₀) 0 : ℝ) : ℂ))
    rw [hcoord_lhs, hcoord_rhs, hsplit_exp, hexp1, mul_one]

private lemma tsum_prod_finset_subtype {α : Type*} (s : Finset α) {β : Type*} (g : α → β → ℝ)
    (hg0 : ∀ a ∈ s, ∀ b, 0 ≤ g a b) (hg_sum : ∀ a ∈ s, Summable (g a)) :
    (∑' p : s × β, g p.1.1 p.2) = ∑ a ∈ s, ∑' b : β, g a b := by
  have hs : Summable fun p : s × β ↦ g p.1.1 p.2 :=
    (summable_prod_of_nonneg fun (p : s × β) ↦ hg0 p.1.1 p.1.2 p.2).mpr
      ⟨fun (a : s) ↦ hg_sum a.1 a.2, Summable.of_finite⟩
  rw [hs.tsum_prod, tsum_fintype, Finset.sum_coe_sort s fun a ↦ ∑' b : β, g a b]

private lemma spectralSum_cantorApproxSpectrum_split {n m : ℕ} (hm : n ≤ m)
    (ξ : EuclideanSpace ℝ (Fin 1)) :
    MeasureTheory.spectralSum quarterCantorMeasure (cantorApproxSpectrum n) ξ =
      ∑ l₀ ∈ cantorApproxSpectrumFin n (m - n),
        ‖MeasureTheory.fourierMeasure
          (MeasureTheory.seqConv quarterCantorStep (m + 1)) (ξ + l₀)‖ ^ 2 *
          MeasureTheory.spectralSum quarterCantorMeasure (cantorApproxSpectrum 0)
            (((4 : ℝ) ^ (m + 1))⁻¹ • (ξ + l₀)) := by
  obtain ⟨φ, hφ_mem, hφ_eq, hφ_bij⟩ := cantorApproxSpectrum_bijective hm
  let e : cantorApproxSpectrumFin n (m - n) × cantorApproxSpectrum 0 ≃ cantorApproxSpectrum n :=
    Equiv.ofBijective _ hφ_bij
  rw [MeasureTheory.spectralSum_def,
    ← Equiv.tsum_eq e (fun l : cantorApproxSpectrum n ↦
      ‖MeasureTheory.fourierMeasure quarterCantorMeasure (ξ + l.1)‖ ^ 2)]
  have hterm : ∀ p : cantorApproxSpectrumFin n (m - n) × cantorApproxSpectrum 0,
      ‖MeasureTheory.fourierMeasure quarterCantorMeasure (ξ + (e p).1)‖ ^ 2 =
        ‖MeasureTheory.fourierMeasure
          (MeasureTheory.seqConv quarterCantorStep (m + 1)) (ξ + p.1.1)‖ ^ 2 *
        ‖MeasureTheory.fourierMeasure quarterCantorMeasure
          (((4 : ℝ) ^ (m + 1))⁻¹ • (ξ + p.1.1) + p.2.1)‖ ^ 2 := by
    rintro ⟨l₀, l₁⟩
    change ‖MeasureTheory.fourierMeasure quarterCantorMeasure (ξ + φ (l₀, l₁))‖ ^ 2 = _
    rw [hφ_eq, fourierMeasure_quarterCantorMeasure_split (m + 1),
      fourierMeasure_seqConv_quarterCantorStep_periodic m ξ l₀.1 l₁, norm_mul, mul_pow]
    congr 4
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    change ((4 : ℝ) ^ (m + 1))⁻¹ * (ξ 0 + (l₀.1 0 + (4 : ℝ) ^ (m + 1) * l₁.1 0)) =
      ((4 : ℝ) ^ (m + 1))⁻¹ * (ξ 0 + l₀.1 0) + l₁.1 0
    have h4pos : (4 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    rw [show ((4 : ℝ) ^ (m + 1))⁻¹ * (ξ 0 + (l₀.1 0 + (4 : ℝ) ^ (m + 1) * l₁.1 0)) =
        ((4 : ℝ) ^ (m + 1))⁻¹ * (ξ 0 + l₀.1 0) +
          (((4 : ℝ) ^ (m + 1))⁻¹ * (4 : ℝ) ^ (m + 1)) * l₁.1 0 by ring,
      inv_mul_cancel₀ h4pos, one_mul]
  simp_rw [hterm]
  have horth0 := isExpOrthogonalSet_cantorApproxSpectrum 0
  let g : EuclideanSpace ℝ (Fin 1) → cantorApproxSpectrum 0 → ℝ := fun l₀ l₁ ↦
    ‖MeasureTheory.fourierMeasure (MeasureTheory.seqConv quarterCantorStep (m + 1)) (ξ + l₀)‖ ^ 2 *
      ‖MeasureTheory.fourierMeasure quarterCantorMeasure
        (((4 : ℝ) ^ (m + 1))⁻¹ • (ξ + l₀) + l₁.1)‖ ^ 2
  change (∑' p : cantorApproxSpectrumFin n (m - n) × cantorApproxSpectrum 0, g p.1.1 p.2) = _
  rw [tsum_prod_finset_subtype (cantorApproxSpectrumFin n (m - n)) g
    (fun _ _ _ ↦ by positivity)
    (fun l₀ _ ↦ (((isExpOrthogonalSet_iff_spectralSum_le quarterCantorMeasure
      (cantorApproxSpectrum 0)).mp horth0
      (((4 : ℝ) ^ (m + 1))⁻¹ • (ξ + l₀))).1.mul_left _))]
  refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
  dsimp only [g]
  rw [tsum_mul_left, ← MeasureTheory.spectralSum_def]

private lemma isCompact_support_quarterCantorMeasure :
    IsCompact (Measure.support quarterCantorMeasure) := by
  have hsub : Measure.support quarterCantorMeasure ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let S_lim : (ℕ → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
      fun ω ↦ limUnder atTop (fun n ↦ ∑ k ∈ Finset.range n, ω k)
    have hlaw := MeasureTheory.hasLaw_limUnder_of_hasInfiniteConv
      (X := fun k (ω : ℕ → EuclideanSpace ℝ (Fin 1)) ↦ ω k)
      (fun k ↦ (measurable_pi_apply k).aemeasurable)
      (ProbabilityTheory.iIndepFun_infinitePi
        (X := fun _ (x : EuclideanSpace ℝ (Fin 1)) ↦ x) (fun _ ↦ measurable_id))
      (fun k ↦ Measure.infinitePi_map_eval quarterCantorStep k)
      hasInfiniteConv_quarterCantorMeasure
    have hae_coord : ∀ k : ℕ, ∀ᵐ ω ∂(Measure.infinitePi quarterCantorStep),
        ‖ω k‖ ≤ 2 * (4 : ℝ)⁻¹ ^ (k + 1) := fun k ↦ by
      let Sk : Set (EuclideanSpace ℝ (Fin 1)) := {x | ‖x‖ ≤ 2 * (4 : ℝ)⁻¹ ^ (k + 1)}
      have hSk_meas : MeasurableSet Sk :=
        (isClosed_le continuous_norm continuous_const).measurableSet
      have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Sk := by
        rw [Set.mem_ofPred_eq, norm_zero]; positivity
      have ha : WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * (4 : ℝ)⁻¹ ^ (k + 1)) ∈ Sk := by
        rw [Set.mem_ofPred_eq, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
          Real.sqrt_sq_eq_abs, abs_abs, abs_of_nonneg (by positivity)]
      rw [inv_pow] at ha
      rw [ae_iff, show {ω : ℕ → EuclideanSpace ℝ (Fin 1) | ¬ ‖ω k‖ ≤ 2 * (4 : ℝ)⁻¹ ^ (k + 1)} =
        (fun ω ↦ ω k) ⁻¹' Skᶜ from rfl,
        ← Measure.map_apply (measurable_pi_apply k) hSk_meas.compl,
        Measure.infinitePi_map_eval, quarterCantorStep_def, smul_apply, add_apply,
        Measure.dirac_apply' _ hSk_meas.compl, Measure.dirac_apply' _ hSk_meas.compl]
      simp [h0, ha]
    have hsum_bound : Summable (fun k : ℕ ↦ 2 * (4 : ℝ)⁻¹ ^ (k + 1)) := by
      have hg : Summable (fun k : ℕ ↦ (4 : ℝ)⁻¹ ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      simpa [pow_succ', mul_assoc] using (hg.mul_left ((4 : ℝ)⁻¹)).mul_left 2
    have hae_mem : ∀ᵐ ω ∂(Measure.infinitePi quarterCantorStep), S_lim ω ∈ B := by
      filter_upwards [ae_all_iff.mpr hae_coord] with ω hω
      have hsum : Summable ω := Summable.of_norm_bounded hsum_bound hω
      have htend : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ω k) atTop (𝓝 (∑' k : ℕ, ω k)) :=
        hsum.hasSum.tendsto_sum_nat
      dsimp only [S_lim]
      rw [htend.limUnder_eq]
      refine Metric.isClosed_closedBall.mem_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
      rw [Metric.mem_closedBall, dist_zero_right]
      have hgeom : ∑ k ∈ Finset.range n, 2 * (4 : ℝ)⁻¹ ^ (k + 1) ≤ 1 := by
        rw [← Finset.mul_sum]
        have h3 : 3 * ∑ k ∈ Finset.range n, (4 : ℝ)⁻¹ ^ (k + 1) = 1 - (4 : ℝ)⁻¹ ^ n := by
          induction n with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
            ring
        have hnonneg : 0 ≤ (4 : ℝ)⁻¹ ^ n := by positivity
        linarith
      exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hω k)).trans hgeom
    have hcompl0 : quarterCantorMeasure Bᶜ = 0 := by
      rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable
        Metric.isClosed_closedBall.isOpen_compl.measurableSet]
      exact ae_iff.mp hae_mem
    intro x hx
    by_contra hnot
    have hnot_supp : x ∉ Measure.support quarterCantorMeasure := by
      rw [Measure.notMem_support_iff, Filter.eventually_smallSets]
      exact ⟨Bᶜ, Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot,
        fun u hu ↦ measure_mono_null hu hcompl0⟩
    exact hnot_supp hx
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).of_isClosed_subset
    Measure.isClosed_support hsub

private lemma spectralSum_cantorApproxSpectrum_zero_eq_one_of_abs_le_half
    {ζ : EuclideanSpace ℝ (Fin 1)} (hζ : |ζ 0| ≤ 1 / 2) :
    MeasureTheory.spectralSum quarterCantorMeasure (cantorApproxSpectrum 0) ζ = 1 := by
  have horth0 := isExpOrthogonalSet_cantorApproxSpectrum 0
  have hle0 : ∀ η, MeasureTheory.spectralSum quarterCantorMeasure (cantorApproxSpectrum 0) η ≤ 1 :=
    fun η ↦ by
      simpa using ((isExpOrthogonalSet_iff_spectralSum_le quarterCantorMeasure
        (cantorApproxSpectrum 0)).mp horth0 η).2
  obtain ⟨F, hF_diff, hF_eq⟩ :=
    exists_entire_extension_spectralSum quarterCantorMeasure isCompact_support_quarterCantorMeasure
      horth0
  let g : ℝ → ℝ := fun t ↦ 1 - MeasureTheory.spectralSum quarterCantorMeasure
    (cantorApproxSpectrum 0) (WithLp.toLp 2 (fun _ : Fin 1 ↦ t))
  have hg_cont : Continuous g := by
    have hq_cont : Continuous (fun t : ℝ ↦
        (MeasureTheory.spectralSum quarterCantorMeasure (cantorApproxSpectrum 0)
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) : ℂ)) := by
      have hfun : (fun t : ℝ ↦
          (MeasureTheory.spectralSum quarterCantorMeasure (cantorApproxSpectrum 0)
            (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) : ℂ)) =
          fun t : ℝ ↦ F (fun _ : Fin 1 ↦ (t : ℂ)) :=
        funext fun t ↦ (hF_eq (WithLp.toLp 2 (fun _ : Fin 1 ↦ t))).symm
      rw [hfun]
      exact hF_diff.continuous.comp (continuous_pi fun _ ↦ Complex.continuous_ofReal)
    exact continuous_const.sub (Complex.continuous_re.comp hq_cont)
  have hg_nonneg : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), 0 ≤ g t := fun t _ ↦ by
    dsimp only [g]
    linarith [hle0 (WithLp.toLp 2 (fun _ : Fin 1 ↦ t))]
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ))).exists_isMaxOn
      (Set.nonempty_Icc.mpr (by norm_num)) hg_cont.continuousOn
  have hg_step : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), g t = g t₀ → g (t / 16) = g t₀ := by
    intro t ht hgt
    let η : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
    have hsplit := spectralSum_cantorApproxSpectrum_split (n := 0) (m := 1) (by omega) η
    have hsum1 := spectralSum_seqConv_quarterCantorStep_eq_one 0 1 η
    simp only [Nat.zero_add] at hsum1
    have h0mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ cantorApproxSpectrumFin 0 1 := by
      rw [cantorApproxSpectrumFin_def, Finset.mem_image]
      refine ⟨fun _ ↦ false, Finset.mem_univ _, PiLp.ext fun i ↦ ?_⟩
      fin_cases i; simp [cantorApproxNat_def]
    have hw0_pos : 0 < ‖MeasureTheory.fourierMeasure
        (MeasureTheory.seqConv quarterCantorStep (1 + 1)) (η + 0)‖ ^ 2 := by
      rw [add_zero, MeasureTheory.fourierMeasure_eq_charFun, MeasureTheory.charFun_seqConv]
      simp_rw [← MeasureTheory.fourierMeasure_eq_charFun]
      rw [norm_prod, Finset.prod_range_succ, Finset.prod_range_one,
        norm_fourierMeasure_quarterCantorStep, norm_fourierMeasure_quarterCantorStep]
      have hc0 : 0 < Real.cos (2 * Real.pi * η 0 / (4 : ℝ) ^ 1) := by
        refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
        · have := ht.1; dsimp only [η]; nlinarith [Real.pi_pos]
        · have := ht.2; dsimp only [η]; nlinarith [Real.pi_pos]
      have hc1 : 0 < Real.cos (2 * Real.pi * η 0 / (4 : ℝ) ^ 2) := by
        refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
        · have := ht.1; dsimp only [η]; nlinarith [Real.pi_pos]
        · have := ht.2; dsimp only [η]; nlinarith [Real.pi_pos]
      exact sq_pos_of_pos (mul_pos (abs_pos_of_pos hc0) (abs_pos_of_pos hc1))
    have hnext_mem : ∀ l₀ ∈ cantorApproxSpectrumFin 0 1,
        ((((4 : ℝ) ^ (1 + 1))⁻¹ • (η + l₀)) : EuclideanSpace ℝ (Fin 1)) 0 ∈
          Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      intro l₀ hl₀
      rw [cantorApproxSpectrumFin_def, Finset.mem_image] at hl₀
      rcases hl₀ with ⟨ε₀, _, rfl⟩
      have hlt := eight_mul_cantorApproxNat_lt 0 1 le_rfl ε₀
      have hlt6 : (cantorApproxNat 0 1 ε₀ : ℝ) < 6 := by
        have : cantorApproxNat 0 1 ε₀ < 6 := by omega
        exact_mod_cast this
      have hnonneg : (0 : ℝ) ≤ (cantorApproxNat 0 1 ε₀ : ℝ) := Nat.cast_nonneg _
      have ht1 := ht.1
      have ht2 := ht.2
      rw [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply]
      dsimp only [η]
      constructor <;> nlinarith [show ((4 : ℝ) ^ (1 + 1))⁻¹ = 1 / 16 by norm_num]
    have hgt_eq : g t = ∑ l₀ ∈ cantorApproxSpectrumFin 0 1,
        ‖MeasureTheory.fourierMeasure
          (MeasureTheory.seqConv quarterCantorStep (1 + 1)) (η + l₀)‖ ^ 2 *
          g ((((4 : ℝ) ^ (1 + 1))⁻¹ • (η + l₀)) 0) := by
      have hsplit' : MeasureTheory.spectralSum quarterCantorMeasure (cantorApproxSpectrum 0) η =
          ∑ l₀ ∈ cantorApproxSpectrumFin 0 1,
            ‖MeasureTheory.fourierMeasure
              (MeasureTheory.seqConv quarterCantorStep (1 + 1)) (η + l₀)‖ ^ 2 *
              MeasureTheory.spectralSum quarterCantorMeasure (cantorApproxSpectrum 0)
                (((4 : ℝ) ^ (1 + 1))⁻¹ • (η + l₀)) := hsplit
      calc g t
          = 1 - MeasureTheory.spectralSum quarterCantorMeasure (cantorApproxSpectrum 0) η := by
              dsimp only [g]
        _ = (∑ l₀ ∈ cantorApproxSpectrumFin 0 1,
              ‖MeasureTheory.fourierMeasure
                (MeasureTheory.seqConv quarterCantorStep (1 + 1)) (η + l₀)‖ ^ 2) -
              ∑ l₀ ∈ cantorApproxSpectrumFin 0 1,
                ‖MeasureTheory.fourierMeasure
                  (MeasureTheory.seqConv quarterCantorStep (1 + 1)) (η + l₀)‖ ^ 2 *
                  MeasureTheory.spectralSum quarterCantorMeasure (cantorApproxSpectrum 0)
                    (((4 : ℝ) ^ (1 + 1))⁻¹ • (η + l₀)) := by rw [hsum1, hsplit']
        _ = ∑ l₀ ∈ cantorApproxSpectrumFin 0 1,
              ‖MeasureTheory.fourierMeasure
                (MeasureTheory.seqConv quarterCantorStep (1 + 1)) (η + l₀)‖ ^ 2 *
                g ((((4 : ℝ) ^ (1 + 1))⁻¹ • (η + l₀)) 0) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
              have hvec : WithLp.toLp 2 (fun _ : Fin 1 ↦
                  ((((4 : ℝ) ^ (1 + 1))⁻¹ • (η + l₀)) : EuclideanSpace ℝ (Fin 1)) 0) =
                  ((4 : ℝ) ^ (1 + 1))⁻¹ • (η + l₀) :=
                PiLp.ext fun i ↦ by fin_cases i; rfl
              dsimp only [g]; rw [hvec]; ring
    by_contra hlt_step
    have h0_coord : ((((4 : ℝ) ^ (1 + 1))⁻¹ • (η + 0)) : EuclideanSpace ℝ (Fin 1)) 0 = t / 16 := by
      rw [add_zero, PiLp.smul_apply, smul_eq_mul]; dsimp only [η]; ring
    have hne_le : g (t / 16) < g t₀ :=
      lt_of_le_of_ne (h0_coord ▸ ht₀_max (hnext_mem 0 h0mem)) hlt_step
    have hsum_lt : ∑ l₀ ∈ cantorApproxSpectrumFin 0 1,
        ‖MeasureTheory.fourierMeasure
          (MeasureTheory.seqConv quarterCantorStep (1 + 1)) (η + l₀)‖ ^ 2 *
          g ((((4 : ℝ) ^ (1 + 1))⁻¹ • (η + l₀)) 0) <
        ∑ l₀ ∈ cantorApproxSpectrumFin 0 1,
          ‖MeasureTheory.fourierMeasure
            (MeasureTheory.seqConv quarterCantorStep (1 + 1)) (η + l₀)‖ ^ 2 * g t₀ :=
      Finset.sum_lt_sum (fun l₀ hl₀ ↦ mul_le_mul_of_nonneg_left
        (ht₀_max (hnext_mem l₀ hl₀)) (sq_nonneg _))
        ⟨0, h0mem, mul_lt_mul_of_pos_left (h0_coord.symm ▸ hne_le) hw0_pos⟩
    rw [← hgt_eq, ← Finset.sum_mul, hsum1, one_mul] at hsum_lt
    linarith
  have hiter : ∀ r : ℕ, g (t₀ / (16 : ℝ) ^ r) = g t₀ := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hmem_r : t₀ / (16 : ℝ) ^ r ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
        have h1 : (1 : ℝ) ≤ (16 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        have hpos : (0 : ℝ) < (16 : ℝ) ^ r := by positivity
        have ht1 := ht₀_mem.1; have ht2 := ht₀_mem.2
        exact ⟨(le_div_iff₀ hpos).mpr (by nlinarith), (div_le_iff₀ hpos).mpr (by nlinarith)⟩
      rw [pow_succ, ← div_div]
      exact hg_step (t₀ / (16 : ℝ) ^ r) hmem_r ih
  have ht_lim : Tendsto (fun r : ℕ ↦ t₀ / (16 : ℝ) ^ r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hg0_eq : g 0 = g t₀ :=
    tendsto_nhds_unique ((hg_cont.tendsto 0).comp ht_lim)
      (tendsto_const_nhds.congr fun r ↦ (hiter r).symm)
  have hg0_zero : g 0 = 0 := by
    have h0mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ cantorApproxSpectrum 0 := by
      rw [cantorApproxSpectrum_def, Set.mem_iUnion]
      refine ⟨1, Set.mem_iUnion.mpr ⟨le_rfl, ?_⟩⟩
      rw [cantorApproxSpectrumFin_def, Finset.mem_coe, Finset.mem_image]
      refine ⟨fun _ ↦ false, Finset.mem_univ _, PiLp.ext fun i ↦ ?_⟩
      fin_cases i; simp [cantorApproxNat_def]
    have hge1 : 1 ≤ MeasureTheory.spectralSum quarterCantorMeasure (cantorApproxSpectrum 0) 0 := by
      rw [MeasureTheory.spectralSum_def]
      have hs := ((isExpOrthogonalSet_iff_spectralSum_le quarterCantorMeasure
        (cantorApproxSpectrum 0)).mp horth0 0).1
      simpa [MeasureTheory.fourierMeasure_zero_eq_one] using
        hs.le_tsum (⟨0, h0mem⟩ : cantorApproxSpectrum 0) fun _ _ ↦ sq_nonneg _
    have hvec0 : WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := PiLp.ext fun i ↦ by fin_cases i; rfl
    dsimp only [g]; rw [hvec0]; linarith [hle0 0]
  have hζ_vec : WithLp.toLp 2 (fun _ : Fin 1 ↦ ζ 0) = ζ := PiLp.ext fun i ↦ by fin_cases i; rfl
  have hgζ : g (ζ 0) ≤ 0 := by rw [← hg0_zero, hg0_eq]; exact ht₀_max (abs_le.mp hζ)
  dsimp only [g] at hgζ; rw [hζ_vec] at hgζ; linarith [hle0 ζ]

/-- For every $n \ge 1$, the set $\Lambda_n = \bigcup_{k \ge 1} \Lambda_{n,k}$ is a spectrum of
the one-quarter Cantor measure (`factor.tex` lines 1022–1043). -/
theorem isSpectrumOf_quarterCantorMeasure_cantorApproxSpectrum {n : ℕ} (hn : 1 ≤ n) :
    IsSpectrumOf quarterCantorMeasure (cantorApproxSpectrum n) := by
  rw [isSpectrumOf_iff_spectralSum_eq]
  intro ξ
  obtain ⟨m, hm_ge, hm_ξ⟩ : ∃ m ≥ n + 1, |ξ 0| ≤ (1 / 8 : ℝ) * (4 : ℝ) ^ (m + 1) := by
    let M₀ : ℕ := max (n + 1) (⌈8 * |ξ 0|⌉₊ + 1)
    refine ⟨M₀, le_max_left _ _, ?_⟩
    have h1 : 8 * |ξ 0| ≤ (M₀ : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (Nat.le_succ _).trans (le_max_right (n + 1) _))
    have h2 : (M₀ : ℝ) ≤ (4 : ℝ) ^ (M₀ + 1) := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M₀))
    linarith
  rw [spectralSum_cantorApproxSpectrum_split (n := n) (m := m) (by omega) ξ]
  have hsum_m := spectralSum_seqConv_quarterCantorStep_eq_one n (m - n) ξ
  rw [show n + (m - n) + 1 = m + 1 by omega] at hsum_m
  have hterm : ∀ l₀ ∈ cantorApproxSpectrumFin n (m - n),
      MeasureTheory.spectralSum quarterCantorMeasure (cantorApproxSpectrum 0)
        (((4 : ℝ) ^ (m + 1))⁻¹ • (ξ + l₀)) = 1 := by
    intro l₀ hl₀
    apply spectralSum_cantorApproxSpectrum_zero_eq_one_of_abs_le_half
    obtain ⟨h0, hlt⟩ :=
      cantorApproxSpectrumFin_div_pow_lt_three_eighths hn (by omega : 1 ≤ m - n) hl₀
    rw [show n + (m - n) + 1 = m + 1 by omega] at h0 hlt
    rw [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < ((4 : ℝ) ^ (m + 1))⁻¹)]
    have habs : |ξ 0 + l₀ 0| ≤ |ξ 0| + |l₀ 0| := abs_add_le _ _
    have hl0_abs : |l₀ 0| = l₀ 0 := abs_of_nonneg
      ((div_nonneg_iff.mp h0).resolve_right (fun h ↦ not_lt_of_ge h.2 (by positivity))).1
    have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ (m + 1) := by positivity
    rw [hl0_abs] at habs
    rw [← div_eq_inv_mul, div_le_iff₀ hpow_pos]
    rw [div_lt_div_iff₀ hpow_pos (by norm_num : (0 : ℝ) < 8)] at hlt
    linarith
  have hsum_eq : ∑ l₀ ∈ cantorApproxSpectrumFin n (m - n),
      ‖MeasureTheory.fourierMeasure
        (MeasureTheory.seqConv quarterCantorStep (m + 1)) (ξ + l₀)‖ ^ 2 *
        MeasureTheory.spectralSum quarterCantorMeasure (cantorApproxSpectrum 0)
          (((4 : ℝ) ^ (m + 1))⁻¹ • (ξ + l₀)) =
      ∑ l₀ ∈ cantorApproxSpectrumFin n (m - n),
        ‖MeasureTheory.fourierMeasure
          (MeasureTheory.seqConv quarterCantorStep (m + 1)) (ξ + l₀)‖ ^ 2 :=
    Finset.sum_congr rfl fun l₀ hl₀ ↦ by rw [hterm l₀ hl₀, mul_one]
  rw [hsum_eq, hsum_m]; simp

end Example44Limit
end Papers.arxiv_2607_01500
