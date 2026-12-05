module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29935.ComplexIto
public import Papers.arxiv_2610_29935.NormalFormContinuity
public import Papers.arxiv_2610_29935.NoiseOperators

/-!
# Algebraic Series Identities and Modewise Majorants for the Two-Step Normal Form Reduction

This module proves the exact finite-cutoff algebraic identities and uniform modewise majorant
estimates needed to pass from the finite-box Itô integration-by-parts expansions in Section 3
(`\label{NF1a}` and `\label{NF2a}`) to the full series in `\label{NF1f}` and `\label{NF2f}`.

## Source correspondence

* Section 3 (`\label{NF1}`–`\label{NF2e}`) and Section 5.1 of
  `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Real Set Topology

namespace Papers.arxiv_2610_29935

/-! ### Section 1: Frequency-Set Symmetries and Prefactor Identities -/

section Symmetries

theorem memA1c_symm (K : ℝ) (M : Option ℕ) (n n₁ : ℤ) :
    memA1c K M n (n - n₁) n₁ ↔ memA1c K M n n₁ (n - n₁) := by
  simp only [memA1c_iff]
  rw [modulation_comm n (n - n₁) n₁]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h2, h1, by omega, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h2, h1, by omega, h4, h5⟩⟩

theorem memA1c_modulation_ne_zero {K : ℝ} (hK : 0 ≤ K) {M : Option ℕ} {n n₁ : ℤ}
    (h : memA1c K M n n₁ (n - n₁)) :
    modulation n n₁ (n - n₁) ≠ 0 := by
  intro h0
  have hlt := ((memA1c_iff _ _ _ _ _).1 h).2.2.2.1
  rw [h0, Int.cast_zero, abs_zero] at hlt
  linarith

theorem step1_prefactor_eq {K : ℝ} (hK : 0 ≤ K) {M : Option ℕ} {n n₁ : ℤ}
    (h : memA1c K M n n₁ (n - n₁)) :
    (-Complex.I * (n : ℂ)) / (Complex.I * (modulation n n₁ (n - n₁) : ℂ)) =
      1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) := by
  have hn : n ≠ 0 := fun h0 ↦ not_memA1c_zero hK M n₁ (n - n₁) (h0 ▸ h)
  obtain ⟨hn1, hn2, hsum, _, _⟩ := (memA1c_iff _ _ _ _ _).1 h
  rw [modulation_eq_neg_three_mul hsum]
  have hnc : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
  have hn1c : (n₁ : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn1
  have hn2c : ((n - n₁ : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn2
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  push_cast
  field_simp [hnc, hn1c, hn2c, hI]

theorem memA2c_swap (K : ℝ) (M : Option ℕ) (n p₁ p₂ : ℤ) :
    memA2c K M n p₂ p₁ (n - p₂ - p₁) ↔ memA2c K M n p₁ p₂ (n - p₁ - p₂) := by
  have hsub : n - p₂ - p₁ = n - p₁ - p₂ := by ring
  have hadd : p₂ + p₁ = p₁ + p₂ := by ring
  have hprod : (p₁ + p₂) * (p₁ + (n - p₁ - p₂)) * (p₂ + (n - p₁ - p₂)) =
      (p₁ + p₂) * (p₂ + (n - p₁ - p₂)) * (p₁ + (n - p₁ - p₂)) := by ring
  rw [hsub, memA2c_iff, memA2c_iff, hadd, hprod]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h2, h1, h3, by omega, h5, h6, h7, h8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h2, h1, h3, by omega, h5, h6, h7, h8⟩⟩

theorem memA2c_phase_ne_zero {K : ℝ} (hK : 0 ≤ K) {M : Option ℕ} {n p₁ p₂ : ℤ}
    (h : memA2c K M n p₁ p₂ (n - p₁ - p₂)) :
    (-3 * (p₁ + p₂) * (n - p₁) * (n - p₂) : ℤ) ≠ 0 := by
  obtain ⟨_, h12, h23, h13, _⟩ := memA2c_denoms_ne_zero hK h
  have hn1 : n - p₁ ≠ 0 := by simpa [show p₂ + (n - p₁ - p₂) = n - p₁ by ring] using h23
  have hn2 : n - p₂ ≠ 0 := by simpa [show p₁ + (n - p₁ - p₂) = n - p₂ by ring] using h13
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) h12) hn1) hn2

theorem step2_prefactor_eq {K : ℝ} (hK : 0 ≤ K) {M : Option ℕ} {n p₁ p₂ : ℤ}
    (h : memA2c K M n p₁ p₂ (n - p₁ - p₂)) :
    ((2 * Complex.I / 3) / ((n - p₁ - p₂ : ℤ) : ℂ)) /
        (Complex.I * ((-3 * (p₁ + p₂) * (n - p₁) * (n - p₂) : ℤ) : ℂ)) =
      -(2 / 9 : ℂ) /
        (((n - p₁ - p₂ : ℤ) : ℂ) * ((p₁ + p₂ : ℤ) : ℂ) * ((n - p₁ : ℤ) : ℂ) *
          ((n - p₂ : ℤ) : ℂ)) := by
  obtain ⟨_, h12, h23, h13, h3⟩ := memA2c_denoms_ne_zero hK h
  have hn1 : n - p₁ ≠ 0 := by simpa [show p₂ + (n - p₁ - p₂) = n - p₁ by ring] using h23
  have hn2 : n - p₂ ≠ 0 := by simpa [show p₁ + (n - p₁ - p₂) = n - p₂ by ring] using h13
  have h3c : ((n - p₁ - p₂ : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 h3
  have h12c : ((p₁ + p₂ : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 h12
  have hn1c : ((n - p₁ : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn1
  have hn2c : ((n - p₂ : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn2
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  push_cast at h3c h12c hn1c hn2c ⊢
  field_simp [h3c, h12c, hn1c, hn2c, hI]
  ring

end Symmetries

/-! ### Section 2: Step-1 Finite-Truncation Series Identities -/

section Step1Identities

/-- Finite set $S_1(L, K, M, n) = \{ n_1 \in [-L, L] : (n_1, n - n_1) \in A_1(n)^c \text{ and }
|n - n_1| \le L \}$, invariant under $n_1 \mapsto n - n_1$. -/
def step1Finset (L : ℕ) (K : ℝ) (M : Option ℕ) (n : ℤ) : Finset ℤ :=
  (Finset.Icc (-(L : ℤ)) (L : ℤ)).filter fun n₁ ↦
    memA1c K M n n₁ (n - n₁) ∧ |n - n₁| ≤ (L : ℤ)

theorem mem_step1Finset_iff (L : ℕ) (K : ℝ) (M : Option ℕ) (n n₁ : ℤ) :
    n₁ ∈ step1Finset L K M n ↔
      memA1c K M n n₁ (n - n₁) ∧ |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) := by
  simp only [step1Finset, Finset.mem_filter, Finset.mem_Icc, ← abs_le]
  tauto

theorem mem_step1Finset_sub (L : ℕ) (K : ℝ) (M : Option ℕ) (n n₁ : ℤ) :
    n - n₁ ∈ step1Finset L K M n ↔ n₁ ∈ step1Finset L K M n := by
  rw [mem_step1Finset_iff, mem_step1Finset_iff, show n - (n - n₁) = n₁ by ring,
    memA1c_symm]
  tauto

theorem sum_step1Finset_sub (L : ℕ) (K : ℝ) (M : Option ℕ) (n : ℤ) (g : ℤ → ℂ) :
    (∑ n₁ ∈ step1Finset L K M n, g (n - n₁)) = ∑ n₁ ∈ step1Finset L K M n, g n₁ := by
  refine Finset.sum_bij (fun n₁ _ ↦ n - n₁)
    (fun n₁ hn₁ ↦ (mem_step1Finset_sub L K M n n₁).2 hn₁)
    (fun a _ b _ hab ↦ by omega)
    (fun b hb ↦ ⟨n - b, (mem_step1Finset_sub L K M n b).2 hb, by ring⟩)
    (fun _ _ ↦ rfl)

theorem sum_step1Finset_eq_tsum (L : ℕ) (K : ℝ) (M : Option ℕ) (n : ℤ) (g : ℤ → ℂ) :
    (∑ n₁ ∈ step1Finset L K M n, g n₁) =
      ∑' n₁ : ℤ, if |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) then
        (if memA1c K M n n₁ (n - n₁) then g n₁ else 0) else 0 := by
  symm
  refine (tsum_eq_sum (s := step1Finset L K M n) fun n₁ hn₁ ↦ ?_).trans
    (Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_)
  · rw [mem_step1Finset_iff] at hn₁
    by_cases hle : |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ)
    · have hnot : ¬ memA1c K M n n₁ (n - n₁) := fun hm ↦ hn₁ ⟨hm, hle.1, hle.2⟩
      simp [hle, hnot]
    · simp [hle]
  · obtain ⟨hm, h1, h2⟩ := (mem_step1Finset_iff L K M n n₁).1 hn₁
    simp [hm, h1, h2]

/-- Step-1 drift identity on `step1Finset`: rewrites the symmetrized Itô drift into the
$L$-filtered `opN2Coeff` series. -/
theorem step1_drift_trunc_eq (L : ℕ) {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (s : ℝ) {a : ℤ → ℂ}
    (ha0 : a 0 = 0) (ha : Summable (fun k ↦ ‖a k‖ ^ 2)) (n : ℤ) :
    (∑ n₁ ∈ step1Finset L K M n,
        -(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
          (oscPhase s (modulation n n₁ (n - n₁)) *
            (a n₁ * opN1Coeff M s a a (n - n₁) + a (n - n₁) * opN1Coeff M s a a n₁))) =
      (2 * Complex.I / 3) *
        ∑' p : ℤ × ℤ, if |p.1 + p.2| ≤ (L : ℤ) ∧ |n - p.1 - p.2| ≤ (L : ℤ) then
          (if memN2 K M n p.1 p.2 (n - p.1 - p.2) then
            oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
              ((n - p.1 - p.2 : ℤ) : ℂ) * a p.1 * a p.2 * a (n - p.1 - p.2)
          else 0) else 0 := by
  have hsym : (∑ n₁ ∈ step1Finset L K M n,
        -(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
          (oscPhase s (modulation n n₁ (n - n₁)) * (a n₁ * opN1Coeff M s a a (n - n₁)))) =
      ∑ n₁ ∈ step1Finset L K M n,
        -(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
          (oscPhase s (modulation n n₁ (n - n₁)) * (a (n - n₁) * opN1Coeff M s a a n₁)) := by
    rw [← sum_step1Finset_sub L K M n]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [show n - (n - n₁) = n₁ by ring, modulation_comm n (n - n₁) n₁]
    push_cast; ring
  have hdouble : (∑ n₁ ∈ step1Finset L K M n,
        -(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
          (oscPhase s (modulation n n₁ (n - n₁)) *
            (a n₁ * opN1Coeff M s a a (n - n₁) + a (n - n₁) * opN1Coeff M s a a n₁))) =
      ∑ n₁ ∈ step1Finset L K M n,
        (-(2 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)))) *
          (oscPhase s (modulation n n₁ (n - n₁)) * a (n - n₁) * opN1Coeff M s a a n₁) := by
    have hsplit : ∀ n₁ : ℤ,
        -(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
          (oscPhase s (modulation n n₁ (n - n₁)) *
            (a n₁ * opN1Coeff M s a a (n - n₁) + a (n - n₁) * opN1Coeff M s a a n₁)) =
        (-(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
            (oscPhase s (modulation n n₁ (n - n₁)) * (a n₁ * opN1Coeff M s a a (n - n₁)))) +
          (-(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
            (oscPhase s (modulation n n₁ (n - n₁)) * (a (n - n₁) * opN1Coeff M s a a n₁))) :=
      fun _ ↦ by ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, hsym, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdouble]
  let F : ℤ × ℤ → ℂ := fun p ↦
    if |p.1 + p.2| ≤ (L : ℤ) ∧ |n - p.1 - p.2| ≤ (L : ℤ) then
      (if memN2 K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
          ((n - p.1 - p.2 : ℤ) : ℂ) * a p.1 * a p.2 * a (n - p.1 - p.2)
      else 0) else 0
  have hF_sum : Summable F := by
    refine Summable.of_norm_bounded (summable_opN2Coeff_terms K M s ha ha ha n).norm fun p ↦ ?_
    dsimp only [F]
    by_cases hL : |p.1 + p.2| ≤ (L : ℤ) ∧ |n - p.1 - p.2| ≤ (L : ℤ)
    · simp [hL]
    · simp [hL, norm_nonneg]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun q ↦ (q.2, q.1 - q.2)
      invFun := fun p ↦ (p.1 + p.2, p.1)
      left_inv := fun ⟨n₁, p₁⟩ ↦ Prod.ext (by ring) rfl
      right_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext rfl (by ring) }
  have hFe_sum : Summable (F ∘ e) := e.summable_iff.2 hF_sum
  have hprod_eq : (∑' p : ℤ × ℤ, F p) = ∑' n₁ : ℤ, ∑' p₁ : ℤ, F (e (n₁, p₁)) :=
    (e.tsum_eq F).symm.trans hFe_sum.tsum_prod
  rw [hprod_eq, ← tsum_mul_left]
  symm
  refine (tsum_eq_sum (s := step1Finset L K M n) fun n₁ hn₁ ↦ ?_).trans
    (Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_)
  · rw [mem_step1Finset_iff] at hn₁
    have hzero : ∀ p₁ : ℤ, F (e (n₁, p₁)) = 0 := fun p₁ ↦ by
      dsimp only [F, Function.comp_apply, e, Equiv.coe_fn_mk]
      rw [show p₁ + (n₁ - p₁) = n₁ by ring, show n - p₁ - (n₁ - p₁) = n - n₁ by ring]
      by_cases hle : |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ)
      · have hnotA : ¬ memA1c K M n n₁ (n - n₁) := fun hm ↦ hn₁ ⟨hm, hle.1, hle.2⟩
        have hnotN : ¬ memN2 K M n p₁ (n₁ - p₁) (n - n₁) := fun hmN ↦ by
          obtain ⟨_, _, h3, hsum, hmod, hin_n, _⟩ := (memN2_iff _ _ _ _ _ _).1 hmN
          rw [show p₁ + (n₁ - p₁) = n₁ by ring] at hsum hmod
          have hn1_ne : n₁ ≠ 0 := fun h0 ↦ by
            rw [h0, modulation_eq_neg_three_mul (by omega : n = 0 + (n - 0))] at hmod
            simp only [mul_zero, zero_mul, Int.cast_zero, abs_zero] at hmod
            linarith
          exact hnotA ((memA1c_iff _ _ _ _ _).2 ⟨hn1_ne, h3, hsum, hmod, hin_n⟩)
        simp [hle, hnotN]
      · simp [hle]
    simp [hzero]
  · obtain ⟨hmA, h1, h2⟩ := (mem_step1Finset_iff L K M n n₁).1 hn₁
    obtain ⟨hn1_ne, hn2_ne, hsum_n, hmod_n, hin_n⟩ := (memA1c_iff _ _ _ _ _).1 hmA
    have hn1c : (n₁ : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn1_ne
    have hn2c : ((n - n₁ : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn2_ne
    rw [opN1Coeff_def]
    by_cases hin1 : inMode M n₁
    · simp only [hin1, ↓reduceIte]
      rw [show (-(2 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)))) *
          (oscPhase s (modulation n n₁ (n - n₁)) * a (n - n₁) *
            (-Complex.I * (n₁ : ℂ) *
              ∑' p₁ : ℤ, oscPhase s (modulation n₁ p₁ (n₁ - p₁)) * a p₁ * a (n₁ - p₁))) =
        ((-(2 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)))) *
          oscPhase s (modulation n n₁ (n - n₁)) * a (n - n₁) * (-Complex.I * (n₁ : ℂ))) *
          ∑' p₁ : ℤ, oscPhase s (modulation n₁ p₁ (n₁ - p₁)) * a p₁ * a (n₁ - p₁) by ring,
        ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun p₁ ↦ ?_
      dsimp only [F, Function.comp_apply, e, Equiv.coe_fn_mk]
      rw [show p₁ + (n₁ - p₁) = n₁ by ring, show n - p₁ - (n₁ - p₁) = n - n₁ by ring]
      simp only [h1, h2, and_self, ↓reduceIte]
      by_cases hp1 : p₁ = 0
      · simp [hp1, ha0]
      · by_cases hp2 : n₁ - p₁ = 0
        · simp [hp2, ha0]
        · have hmN : memN2 K M n p₁ (n₁ - p₁) (n - n₁) :=
            (memN2_iff _ _ _ _ _ _).2 ⟨hp1, hp2, hn2_ne, by omega,
              by simpa [show p₁ + (n₁ - p₁) = n₁ by ring] using hmod_n,
              hin_n, by simpa [show p₁ + (n₁ - p₁) = n₁ by ring] using hin1⟩
          simp only [hmN, ↓reduceIte]
          have hph : oscPhase s (modulation n n₁ (n - n₁)) *
              oscPhase s (modulation n₁ p₁ (n₁ - p₁)) =
              oscPhase s (-3 * n₁ * (n - p₁) * (n - (n₁ - p₁))) := by
            rw [← oscPhase_add_freq]
            congr 1
            have hm := modulation_add_modulation p₁ (n₁ - p₁) (n - n₁)
            rw [show p₁ + (n₁ - p₁) + (n - n₁) = n by ring,
              show p₁ + (n₁ - p₁) = n₁ by ring,
              show (n₁ - p₁) + (n - n₁) = n - p₁ by ring,
              show p₁ + (n - n₁) = n - (n₁ - p₁) by ring] at hm
            linarith
          have hlin : (2 * Complex.I / 3 : ℂ) *
              (oscPhase s (-3 * n₁ * (n - p₁) * (n - (n₁ - p₁))) /
                ((n - n₁ : ℤ) : ℂ) * a p₁ * a (n₁ - p₁) * a (n - n₁)) =
              -(2 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
                ((oscPhase s (modulation n n₁ (n - n₁)) *
                  oscPhase s (modulation n₁ p₁ (n₁ - p₁))) *
                  a (n - n₁) * (-Complex.I * (n₁ : ℂ)) * a p₁ * a (n₁ - p₁)) := by
            rw [hph]
            field_simp [hn1c, hn2c]
          exact hlin.trans (by ring)
    · simp only [hin1, ↓reduceIte, mul_zero]
      have hzero : ∀ p₁ : ℤ, F (e (n₁, p₁)) = 0 := fun p₁ ↦ by
        dsimp only [F, Function.comp_apply, e, Equiv.coe_fn_mk]
        rw [show p₁ + (n₁ - p₁) = n₁ by ring, show n - p₁ - (n₁ - p₁) = n - n₁ by ring]
        have hnotN : ¬ memN2 K M n p₁ (n₁ - p₁) (n - n₁) := fun h ↦
          hin1 (by simpa [show p₁ + (n₁ - p₁) = n₁ by ring] using
            ((memN2_iff _ _ _ _ _ _).1 h).2.2.2.2.2.2)
        simp [h1, h2, hnotN]
      simp [hzero]

/-- Step-1 covariation identity on `step1Finset`. -/
theorem step1_covar_trunc_eq (L : ℕ) (K : ℝ) (M : Option ℕ) (s : ℝ)
    (Φ0 : RealHSpace 0 →L[ℝ] RealHSpace 0) (n : ℤ) :
    (∑ n₁ ∈ step1Finset L K M n,
        -(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
          (oscPhase s (modulation n n₁ (n - n₁)) *
            hsCovarComplex ((modeEvalRealCLM 0 s n₁).comp Φ0)
              ((modeEvalRealCLM 0 s (n - n₁)).comp Φ0))) =
      -(1 / 3 : ℂ) *
        ∑' n₁ : ℤ, if |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) then
          (if memA1c K M n n₁ (n - n₁) then
            oscPhase s (-(n ^ 3)) / ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
              phiPhiStar Φ0 n₁ (n - n₁)
          else 0) else 0 := by
  rw [← sum_step1Finset_eq_tsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
  rw [hsCovarComplex_mode Φ0 s n₁ (n - n₁)]
  have hph : oscPhase s (modulation n n₁ (n - n₁)) * oscPhase s (-(n₁ ^ 3 + (n - n₁) ^ 3)) =
      oscPhase s (-(n ^ 3)) := by
    rw [← oscPhase_add_freq]
    congr 1; rw [modulation_def]; ring
  calc -(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
        (oscPhase s (modulation n n₁ (n - n₁)) *
          (oscPhase s (-(n₁ ^ 3 + (n - n₁) ^ 3)) * phiPhiStar Φ0 n₁ (n - n₁)))
      = -(1 / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ))) *
          ((oscPhase s (modulation n n₁ (n - n₁)) * oscPhase s (-(n₁ ^ 3 + (n - n₁) ^ 3))) *
            phiPhiStar Φ0 n₁ (n - n₁)) := by ring
    _ = -(1 / 3 : ℂ) *
          (oscPhase s (-(n ^ 3)) / ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
            phiPhiStar Φ0 n₁ (n - n₁)) := by rw [hph]; ring

/-- Step-1 stochastic integrand identity on `step1Finset`: matches `opGamma2Trunc` mode `n`. -/
theorem step1_stoch_trunc_eq (L : ℕ) {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (s : ℝ)
    (v : RealHSpaceZero 0) (Φ0 : RealHSpace 0 →L[ℝ] RealHSpace 0) (f : RealHSpace 0) (n : ℤ) :
    (∑ n₁ ∈ step1Finset L K M n,
        (-Complex.I * (n : ℂ)) *
          ((-(oscPhase s (modulation n n₁ (n - n₁)) /
              (Complex.I * (modulation n n₁ (n - n₁) : ℂ)))) *
            (v.coeff n₁ * ((modeEvalRealCLM 0 s (n - n₁)).comp Φ0 f) +
              v.coeff (n - n₁) * ((modeEvalRealCLM 0 s n₁).comp Φ0 f)))) =
      (opGamma2Trunc L K M s v Φ0 f).coeff n := by
  have hpre : ∀ n₁ ∈ step1Finset L K M n,
      (-Complex.I * (n : ℂ)) *
        ((-(oscPhase s (modulation n n₁ (n - n₁)) /
            (Complex.I * (modulation n n₁ (n - n₁) : ℂ)))) *
          (v.coeff n₁ * ((modeEvalRealCLM 0 s (n - n₁)).comp Φ0 f) +
            v.coeff (n - n₁) * ((modeEvalRealCLM 0 s n₁).comp Φ0 f))) =
      (-(1 / 3 : ℂ) * (oscPhase s (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) /
          ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * v.coeff n₁ * (Φ0 f).coeff (n - n₁))) +
      (-(1 / 3 : ℂ) * (oscPhase s (modulation n n₁ (n - n₁) - n₁ ^ 3) /
          ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * v.coeff (n - n₁) * (Φ0 f).coeff n₁)) := by
    intro n₁ hn₁
    have hm := ((mem_step1Finset_iff L K M n n₁).1 hn₁).1
    have hp := step1_prefactor_eq hK hm
    simp only [ContinuousLinearMap.comp_apply, modeEvalRealCLM_apply]
    have hph1 : oscPhase s (modulation n n₁ (n - n₁)) * airyPhase (-s) (n - n₁) =
        oscPhase s (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) := by
      rw [← oscPhase_cube_eq_airyPhase,
        show (-s) = s * (-1) by ring]
      have h1 : oscPhase (s * (-1)) ((n - n₁) ^ 3) = oscPhase s (-((n - n₁) ^ 3)) := by
        simp only [oscPhase_def]; congr 1; push_cast; ring
      rw [h1, ← oscPhase_add_freq, ← sub_eq_add_neg]
    have hph2 : oscPhase s (modulation n n₁ (n - n₁)) * airyPhase (-s) n₁ =
        oscPhase s (modulation n n₁ (n - n₁) - n₁ ^ 3) := by
      rw [← oscPhase_cube_eq_airyPhase]
      have h1 : oscPhase (-s) (n₁ ^ 3) = oscPhase s (-(n₁ ^ 3)) := by
        simp only [oscPhase_def]; congr 1; push_cast; ring
      rw [h1, ← oscPhase_add_freq, ← sub_eq_add_neg]
    calc (-Complex.I * (n : ℂ)) *
          ((-(oscPhase s (modulation n n₁ (n - n₁)) /
              (Complex.I * (modulation n n₁ (n - n₁) : ℂ)))) *
            (v.coeff n₁ * (airyPhase (-s) (n - n₁) * (Φ0 f).coeff (n - n₁)) +
              v.coeff (n - n₁) * (airyPhase (-s) n₁ * (Φ0 f).coeff n₁)))
        = -(((-Complex.I * (n : ℂ)) / (Complex.I * (modulation n n₁ (n - n₁) : ℂ))) *
            (v.coeff n₁ * (oscPhase s (modulation n n₁ (n - n₁)) * airyPhase (-s) (n - n₁)) *
              (Φ0 f).coeff (n - n₁) +
            v.coeff (n - n₁) * (oscPhase s (modulation n n₁ (n - n₁)) * airyPhase (-s) n₁) *
              (Φ0 f).coeff n₁)) := by ring
      _ = _ := by rw [hp, hph1, hph2]; ring
  rw [Finset.sum_congr rfl hpre, Finset.sum_add_distrib]
  have hsym : (∑ n₁ ∈ step1Finset L K M n,
        -(1 / 3 : ℂ) * (oscPhase s (modulation n n₁ (n - n₁) - n₁ ^ 3) /
          ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * v.coeff (n - n₁) * (Φ0 f).coeff n₁)) =
      ∑ n₁ ∈ step1Finset L K M n,
        -(1 / 3 : ℂ) * (oscPhase s (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) /
          ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * v.coeff n₁ * (Φ0 f).coeff (n - n₁)) := by
    rw [← sum_step1Finset_sub L K M n]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [show n - (n - n₁) = n₁ by ring, modulation_comm n (n - n₁) n₁]
    push_cast; ring
  rw [hsym, ← Finset.sum_add_distrib, coeff_opGamma2Trunc L hK M s v Φ0 f n, opGamma2TruncCoeff_def]
  have hcomb : (∑ n₁ ∈ step1Finset L K M n,
        (-(1 / 3 : ℂ) * (oscPhase s (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) /
            ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * v.coeff n₁ * (Φ0 f).coeff (n - n₁)) +
          -(1 / 3 : ℂ) * (oscPhase s (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) /
            ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * v.coeff n₁ * (Φ0 f).coeff (n - n₁)))) =
      -(2 / 3 : ℂ) * ∑ n₁ ∈ step1Finset L K M n,
        oscPhase s (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) /
          ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * v.coeff n₁ * (Φ0 f).coeff (n - n₁) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcomb, sum_step1Finset_eq_tsum]
  congr 1; refine tsum_congr fun n₁ ↦ ?_
  by_cases hm : memA1c K M n n₁ (n - n₁) <;>
    by_cases hL : |n₁| ≤ (L : ℤ) ∧ |n - n₁| ≤ (L : ℤ) <;> simp [hm, hL]

end Step1Identities

/-! ### Section 3: Step-2 Finite-Truncation Series Identities -/

section Step2Identities

/-- Finite index set $S_2(L, K, M, n) = \{ (p_1, p_2) \in [-L, L]^2 : (p_1, p_2, n - p_1 - p_2)
\in A_2(n)^c \}$, invariant under $(p_1, p_2) \mapsto (p_2, p_1)$. -/
def step2Finset (L : ℕ) (K : ℝ) (M : Option ℕ) (n : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter fun p ↦
    memA2c K M n p.1 p.2 (n - p.1 - p.2)

theorem mem_step2Finset_iff (L : ℕ) (K : ℝ) (M : Option ℕ) (n : ℤ) (p : ℤ × ℤ) :
    p ∈ step2Finset L K M n ↔
      memA2c K M n p.1 p.2 (n - p.1 - p.2) ∧ |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) := by
  simp only [step2Finset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, ← abs_le]
  tauto

theorem mem_step2Finset_swap (L : ℕ) (K : ℝ) (M : Option ℕ) (n : ℤ) (p : ℤ × ℤ) :
    p.swap ∈ step2Finset L K M n ↔ p ∈ step2Finset L K M n := by
  rw [mem_step2Finset_iff, mem_step2Finset_iff]
  simp only [Prod.fst_swap, Prod.snd_swap, memA2c_swap]
  tauto

theorem sum_step2Finset_swap (L : ℕ) (K : ℝ) (M : Option ℕ) (n : ℤ) (g : ℤ × ℤ → ℂ) :
    (∑ p ∈ step2Finset L K M n, g p.swap) = ∑ p ∈ step2Finset L K M n, g p := by
  refine Finset.sum_bij (fun p _ ↦ p.swap)
    (fun p hp ↦ (mem_step2Finset_swap L K M n p).2 hp)
    (fun a _ b _ hab ↦ Prod.swap_injective hab)
    (fun b hb ↦ ⟨b.swap, (mem_step2Finset_swap L K M n b).2 hb, Prod.swap_swap b⟩)
    (fun _ _ ↦ rfl)

theorem sum_step2Finset_eq_tsum (L : ℕ) (K : ℝ) (M : Option ℕ) (n : ℤ) (g : ℤ × ℤ → ℂ) :
    (∑ p ∈ step2Finset L K M n, g p) =
      ∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
        (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then g p else 0) else 0 := by
  symm
  refine (tsum_eq_sum (s := step2Finset L K M n) fun p hp ↦ ?_).trans
    (Finset.sum_congr rfl fun p hp ↦ ?_)
  · rw [mem_step2Finset_iff] at hp
    by_cases hle : |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ)
    · have hnot : ¬ memA2c K M n p.1 p.2 (n - p.1 - p.2) := fun hm ↦ hp ⟨hm, hle.1, hle.2⟩
      simp [hle, hnot]
    · simp [hle]
  · obtain ⟨hm, h1, h2⟩ := (mem_step2Finset_iff L K M n p).1 hp
    simp [hm, h1, h2]

/-- Step-2 first quadrilinear drift identity (`Y Z b_X + X Z b_Y` -> `opN31Coeff` filtered). -/
theorem step2_drift_N31_trunc_eq (L : ℕ) {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (s : ℝ)
    {a : ℤ → ℂ} (ha0 : a 0 = 0) (ha : Summable (fun k ↦ ‖a k‖ ^ 2)) (n : ℤ) :
    (∑ q ∈ step2Finset L K M n,
        ((2 / 9 : ℂ) /
          (((n - q.1 - q.2 : ℤ) : ℂ) * ((q.1 + q.2 : ℤ) : ℂ) * ((n - q.1 : ℤ) : ℂ) *
            ((n - q.2 : ℤ) : ℂ))) *
          (oscPhase s (-3 * (q.1 + q.2) * (n - q.1) * (n - q.2)) *
            (a q.2 * a (n - q.1 - q.2) * opN1Coeff M s a a q.1 +
              a q.1 * a (n - q.1 - q.2) * opN1Coeff M s a a q.2))) =
      -(4 * Complex.I / 9) *
        ∑' p : ℤ × ℤ × ℤ, if |p.1 + p.2.1| ≤ (L : ℤ) ∧ |p.2.2| ≤ (L : ℤ) then
          (if memA31 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
            (((p.1 + p.2.1 : ℤ) : ℂ) *
              oscPhase s (-3 * ((p.1 + p.2.1 + p.2.2) * (n - p.1 - p.2.1) * (n - p.2.2) +
                (p.1 + p.2.1) * p.1 * p.2.1))) /
                (((n - p.1 - p.2.1 - p.2.2 : ℤ) : ℂ) * ((p.1 + p.2.1 + p.2.2 : ℤ) : ℂ) *
                  ((n - p.1 - p.2.1 : ℤ) : ℂ) * ((n - p.2.2 : ℤ) : ℂ)) *
              a p.1 * a p.2.1 * a p.2.2 * a (n - p.1 - p.2.1 - p.2.2)
          else 0) else 0 := by
  have hsym : (∑ q ∈ step2Finset L K M n,
        ((2 / 9 : ℂ) /
          (((n - q.1 - q.2 : ℤ) : ℂ) * ((q.1 + q.2 : ℤ) : ℂ) * ((n - q.1 : ℤ) : ℂ) *
            ((n - q.2 : ℤ) : ℂ))) *
          (oscPhase s (-3 * (q.1 + q.2) * (n - q.1) * (n - q.2)) *
            (a q.1 * a (n - q.1 - q.2) * opN1Coeff M s a a q.2))) =
      ∑ q ∈ step2Finset L K M n,
        ((2 / 9 : ℂ) /
          (((n - q.1 - q.2 : ℤ) : ℂ) * ((q.1 + q.2 : ℤ) : ℂ) * ((n - q.1 : ℤ) : ℂ) *
            ((n - q.2 : ℤ) : ℂ))) *
          (oscPhase s (-3 * (q.1 + q.2) * (n - q.1) * (n - q.2)) *
            (a q.2 * a (n - q.1 - q.2) * opN1Coeff M s a a q.1)) := by
    rw [← sum_step2Finset_swap L K M n]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [show n - q.2 - q.1 = n - q.1 - q.2 by ring,
      show q.2 + q.1 = q.1 + q.2 by ring,
      show -3 * (q.1 + q.2) * (n - q.2) * (n - q.1) =
        -3 * (q.1 + q.2) * (n - q.1) * (n - q.2) by ring]
    push_cast; ring
  have hdouble : (∑ q ∈ step2Finset L K M n,
        ((2 / 9 : ℂ) /
          (((n - q.1 - q.2 : ℤ) : ℂ) * ((q.1 + q.2 : ℤ) : ℂ) * ((n - q.1 : ℤ) : ℂ) *
            ((n - q.2 : ℤ) : ℂ))) *
          (oscPhase s (-3 * (q.1 + q.2) * (n - q.1) * (n - q.2)) *
            (a q.2 * a (n - q.1 - q.2) * opN1Coeff M s a a q.1 +
              a q.1 * a (n - q.1 - q.2) * opN1Coeff M s a a q.2))) =
      ∑ q ∈ step2Finset L K M n,
        ((4 / 9 : ℂ) /
          (((n - q.1 - q.2 : ℤ) : ℂ) * ((q.1 + q.2 : ℤ) : ℂ) * ((n - q.1 : ℤ) : ℂ) *
            ((n - q.2 : ℤ) : ℂ))) *
          (oscPhase s (-3 * (q.1 + q.2) * (n - q.1) * (n - q.2)) *
            a q.2 * a (n - q.1 - q.2) * opN1Coeff M s a a q.1) := by
    have hsplit : ∀ q : ℤ × ℤ,
        ((2 / 9 : ℂ) /
          (((n - q.1 - q.2 : ℤ) : ℂ) * ((q.1 + q.2 : ℤ) : ℂ) * ((n - q.1 : ℤ) : ℂ) *
            ((n - q.2 : ℤ) : ℂ))) *
          (oscPhase s (-3 * (q.1 + q.2) * (n - q.1) * (n - q.2)) *
            (a q.2 * a (n - q.1 - q.2) * opN1Coeff M s a a q.1 +
              a q.1 * a (n - q.1 - q.2) * opN1Coeff M s a a q.2)) =
        (((2 / 9 : ℂ) /
          (((n - q.1 - q.2 : ℤ) : ℂ) * ((q.1 + q.2 : ℤ) : ℂ) * ((n - q.1 : ℤ) : ℂ) *
            ((n - q.2 : ℤ) : ℂ))) *
          (oscPhase s (-3 * (q.1 + q.2) * (n - q.1) * (n - q.2)) *
            (a q.2 * a (n - q.1 - q.2) * opN1Coeff M s a a q.1))) +
        (((2 / 9 : ℂ) /
          (((n - q.1 - q.2 : ℤ) : ℂ) * ((q.1 + q.2 : ℤ) : ℂ) * ((n - q.1 : ℤ) : ℂ) *
            ((n - q.2 : ℤ) : ℂ))) *
          (oscPhase s (-3 * (q.1 + q.2) * (n - q.1) * (n - q.2)) *
            (a q.1 * a (n - q.1 - q.2) * opN1Coeff M s a a q.2))) := fun _ ↦ by ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, hsym, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdouble]
  have ha_w : Summable (fun k : ℤ ↦ TauCeti.CircleSobolev.weight (2 * (0 : ℝ)) k * ‖a k‖ ^ 2) :=
    ha.congr fun k ↦ by simp [TauCeti.CircleSobolev.weight_zero_left]
  let F : ℤ × ℤ × ℤ → ℂ := fun p ↦
    if |p.1 + p.2.1| ≤ (L : ℤ) ∧ |p.2.2| ≤ (L : ℤ) then
      (if memA31 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
        (((p.1 + p.2.1 : ℤ) : ℂ) *
          oscPhase s (-3 * ((p.1 + p.2.1 + p.2.2) * (n - p.1 - p.2.1) * (n - p.2.2) +
            (p.1 + p.2.1) * p.1 * p.2.1))) /
            (((n - p.1 - p.2.1 - p.2.2 : ℤ) : ℂ) * ((p.1 + p.2.1 + p.2.2 : ℤ) : ℂ) *
              ((n - p.1 - p.2.1 : ℤ) : ℂ) * ((n - p.2.2 : ℤ) : ℂ)) *
          a p.1 * a p.2.1 * a p.2.2 * a (n - p.1 - p.2.1 - p.2.2)
      else 0) else 0
  have hF_sum : Summable F := by
    refine Summable.of_norm_bounded
      ((opN31Coeff_l2s_bound le_rfl hK M s ha_w ha_w ha_w ha_w).1 n).norm fun p ↦ ?_
    dsimp only [F]
    by_cases hL : |p.1 + p.2.1| ≤ (L : ℤ) ∧ |p.2.2| ≤ (L : ℤ) <;> simp [hL, norm_nonneg]
  let e : (ℤ × ℤ) × ℤ ≃ ℤ × ℤ × ℤ :=
    { toFun := fun x ↦ (x.2, x.1.1 - x.2, x.1.2)
      invFun := fun p ↦ ((p.1 + p.2.1, p.2.2), p.1)
      left_inv := fun ⟨⟨q₁, q₂⟩, k₁⟩ ↦ Prod.ext (Prod.ext (by ring) rfl) rfl
      right_inv := fun ⟨k₁, k₂, k₃⟩ ↦ Prod.ext rfl (Prod.ext (by ring) rfl) }
  have hFe_sum : Summable (F ∘ e) := e.summable_iff.2 hF_sum
  have hprod_eq : (∑' p : ℤ × ℤ × ℤ, F p) = ∑' q : ℤ × ℤ, ∑' k₁ : ℤ, F (e (q, k₁)) :=
    (e.tsum_eq F).symm.trans hFe_sum.tsum_prod
  rw [hprod_eq, ← tsum_mul_left]
  symm
  refine (tsum_eq_sum (s := step2Finset L K M n) fun q hq ↦ ?_).trans
    (Finset.sum_congr rfl fun q hq ↦ ?_)
  · rw [mem_step2Finset_iff] at hq
    have hzero : ∀ k₁ : ℤ, F (e (q, k₁)) = 0 := fun k₁ ↦ by
      dsimp only [F, Function.comp_apply, e, Equiv.coe_fn_mk]
      rw [show k₁ + (q.1 - k₁) = q.1 by ring,
        show n - k₁ - (q.1 - k₁) - q.2 = n - q.1 - q.2 by ring]
      by_cases hle : |q.1| ≤ (L : ℤ) ∧ |q.2| ≤ (L : ℤ)
      · by_cases hq1_0 : q.1 = 0
        · simp [hle, hq1_0]
        · have hnotA2c : ¬ memA2c K M n q.1 q.2 (n - q.1 - q.2) := fun hm ↦ hq ⟨hm, hle.1, hle.2⟩
          have hnot31 : ¬ memA31 K M n k₁ (q.1 - k₁) q.2 (n - q.1 - q.2) := fun hm31 ↦ by
            obtain ⟨_, _, h3, h4, hsum, hmod1, hmod2, hin_n, hin123, _⟩ :=
              (memA31_iff _ _ _ _ _ _ _).1 hm31
            rw [show k₁ + (q.1 - k₁) = q.1 by ring] at hmod1 hmod2 hin123
            exact hnotA2c ((memA2c_iff _ _ _ _ _ _).2
              ⟨hq1_0, h3, h4, by omega, hmod1, hmod2, hin_n, hin123⟩)
          simp [hle, hnot31]
      · simp [hle]
    simp [hzero]
  · obtain ⟨hmA2c, h1, h2⟩ := (mem_step2Finset_iff L K M n q).1 hq
    obtain ⟨hq1, hq2, hq3, hsum_q, hmod1, hmod2, hin_n, hin12⟩ := (memA2c_iff _ _ _ _ _ _).1 hmA2c
    rw [opN1Coeff_def]
    by_cases hin_q1 : inMode M q.1
    · simp only [hin_q1, ↓reduceIte]
      rw [show ((4 / 9 : ℂ) /
          (((n - q.1 - q.2 : ℤ) : ℂ) * ((q.1 + q.2 : ℤ) : ℂ) * ((n - q.1 : ℤ) : ℂ) *
            ((n - q.2 : ℤ) : ℂ))) *
          (oscPhase s (-3 * (q.1 + q.2) * (n - q.1) * (n - q.2)) *
            a q.2 * a (n - q.1 - q.2) *
            (-Complex.I * (q.1 : ℂ) *
              ∑' k₁ : ℤ, oscPhase s (modulation q.1 k₁ (q.1 - k₁)) * a k₁ * a (q.1 - k₁))) =
        (((4 / 9 : ℂ) /
          (((n - q.1 - q.2 : ℤ) : ℂ) * ((q.1 + q.2 : ℤ) : ℂ) * ((n - q.1 : ℤ) : ℂ) *
            ((n - q.2 : ℤ) : ℂ))) *
          oscPhase s (-3 * (q.1 + q.2) * (n - q.1) * (n - q.2)) *
          a q.2 * a (n - q.1 - q.2) * (-Complex.I * (q.1 : ℂ))) *
          ∑' k₁ : ℤ, oscPhase s (modulation q.1 k₁ (q.1 - k₁)) * a k₁ * a (q.1 - k₁) by ring,
        ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun k₁ ↦ ?_
      dsimp only [F, Function.comp_apply, e, Equiv.coe_fn_mk]
      rw [show k₁ + (q.1 - k₁) = q.1 by ring,
        show n - k₁ - (q.1 - k₁) = n - q.1 by ring,
        show n - q.1 - q.2 = n - q.1 - q.2 from rfl]
      simp only [h1, h2, and_self, ↓reduceIte]
      by_cases hk1 : k₁ = 0
      · simp [hk1, ha0]
      · by_cases hk2 : q.1 - k₁ = 0
        · simp [hk2, ha0]
        · have hm31 : memA31 K M n k₁ (q.1 - k₁) q.2 (n - q.1 - q.2) := by
            refine (memA31_iff _ _ _ _ _ _ _).2 ⟨hk1, hk2, hq2, hq3, by omega, ?_, ?_,
              hin_n, ?_, ?_⟩
            · simpa [show k₁ + (q.1 - k₁) + q.2 = q.1 + q.2 by ring] using hmod1
            · simpa [show k₁ + (q.1 - k₁) + q.2 = q.1 + q.2 by ring,
                show k₁ + (q.1 - k₁) + (n - q.1 - q.2) = q.1 + (n - q.1 - q.2) by ring] using hmod2
            · simpa [show k₁ + (q.1 - k₁) + q.2 = q.1 + q.2 by ring] using hin12
            · simpa [show k₁ + (q.1 - k₁) = q.1 by ring] using hin_q1
          simp only [hm31, ↓reduceIte]
          have hph : oscPhase s (-3 * (q.1 + q.2) * (n - q.1) * (n - q.2)) *
              oscPhase s (modulation q.1 k₁ (q.1 - k₁)) =
              oscPhase s (-3 * ((q.1 + q.2) * (n - q.1) * (n - q.2) +
                q.1 * k₁ * (q.1 - k₁))) := by
            rw [← oscPhase_add_freq,
              modulation_eq_neg_three_mul (by ring : q.1 = k₁ + (q.1 - k₁))]
            congr 1; ring
          calc -(4 * Complex.I / 9 : ℂ) *
                (((q.1 : ℂ) * oscPhase s (-3 * ((q.1 + q.2) * (n - q.1) * (n - q.2) +
                    q.1 * k₁ * (q.1 - k₁)))) /
                  (((n - q.1 - q.2 : ℤ) : ℂ) * ((q.1 + q.2 : ℤ) : ℂ) *
                    ((n - q.1 : ℤ) : ℂ) * ((n - q.2 : ℤ) : ℂ)) *
                  a k₁ * a (q.1 - k₁) * a q.2 * a (n - q.1 - q.2))
              = ((4 / 9 : ℂ) /
                  (((n - q.1 - q.2 : ℤ) : ℂ) * ((q.1 + q.2 : ℤ) : ℂ) *
                    ((n - q.1 : ℤ) : ℂ) * ((n - q.2 : ℤ) : ℂ))) *
                ((oscPhase s (-3 * (q.1 + q.2) * (n - q.1) * (n - q.2)) *
                    oscPhase s (modulation q.1 k₁ (q.1 - k₁))) *
                  a q.2 * a (n - q.1 - q.2) * (-Complex.I * (q.1 : ℂ)) *
                  a k₁ * a (q.1 - k₁)) := by rw [hph]; ring
            _ = _ := by ring
    · simp only [hin_q1, ↓reduceIte, mul_zero]
      have hzero : ∀ k₁ : ℤ, F (e (q, k₁)) = 0 := fun k₁ ↦ by
        dsimp only [F, Function.comp_apply, e, Equiv.coe_fn_mk]
        rw [show k₁ + (q.1 - k₁) = q.1 by ring,
          show n - k₁ - (q.1 - k₁) - q.2 = n - q.1 - q.2 by ring]
        have hnot31 : ¬ memA31 K M n k₁ (q.1 - k₁) q.2 (n - q.1 - q.2) := fun h ↦
          hin_q1 (by simpa [show k₁ + (q.1 - k₁) = q.1 by ring] using
            ((memA31_iff _ _ _ _ _ _ _).1 h).2.2.2.2.2.2.2.2.2)
        simp [h1, h2, hnot31]
      simp [hzero]

/-- Step-2 second quadrilinear drift identity (`X Y b_Z` -> `opN32Coeff` filtered). -/
theorem step2_drift_N32_trunc_eq (L : ℕ) {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (s : ℝ)
    {a : ℤ → ℂ} (ha0 : a 0 = 0) (ha : Summable (fun k ↦ ‖a k‖ ^ 2)) (n : ℤ) :
    (∑ q ∈ step2Finset L K M n,
        ((2 / 9 : ℂ) /
          (((n - q.1 - q.2 : ℤ) : ℂ) * ((q.1 + q.2 : ℤ) : ℂ) * ((n - q.1 : ℤ) : ℂ) *
            ((n - q.2 : ℤ) : ℂ))) *
          (oscPhase s (-3 * (q.1 + q.2) * (n - q.1) * (n - q.2)) *
            (a q.1 * a q.2 * opN1Coeff M s a a (n - q.1 - q.2)))) =
      -(2 * Complex.I / 9) *
        ∑' p : ℤ × ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2.1| ≤ (L : ℤ) then
          (if memA32 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
            oscPhase s (-3 * ((p.1 + p.2.1) * (n - p.1) * (n - p.2.1) +
                (n - p.1 - p.2.1) * p.2.2 * (n - p.1 - p.2.1 - p.2.2))) /
                (((p.1 + p.2.1 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) * ((n - p.2.1 : ℤ) : ℂ)) *
              a p.1 * a p.2.1 * a p.2.2 * a (n - p.1 - p.2.1 - p.2.2)
          else 0) else 0 := by
  have ha_w : Summable (fun k : ℤ ↦ TauCeti.CircleSobolev.weight (2 * (0 : ℝ)) k * ‖a k‖ ^ 2) :=
    ha.congr fun k ↦ by simp [TauCeti.CircleSobolev.weight_zero_left]
  let F : ℤ × ℤ × ℤ → ℂ := fun p ↦
    if |p.1| ≤ (L : ℤ) ∧ |p.2.1| ≤ (L : ℤ) then
      (if memA32 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
        oscPhase s (-3 * ((p.1 + p.2.1) * (n - p.1) * (n - p.2.1) +
            (n - p.1 - p.2.1) * p.2.2 * (n - p.1 - p.2.1 - p.2.2))) /
            (((p.1 + p.2.1 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) * ((n - p.2.1 : ℤ) : ℂ)) *
          a p.1 * a p.2.1 * a p.2.2 * a (n - p.1 - p.2.1 - p.2.2)
      else 0) else 0
  have hF_sum : Summable F := by
    refine Summable.of_norm_bounded
      ((opN32Coeff_l2s_bound le_rfl hK M s ha_w ha_w ha_w ha_w).1 n).norm fun p ↦ ?_
    dsimp only [F]
    by_cases hL : |p.1| ≤ (L : ℤ) ∧ |p.2.1| ≤ (L : ℤ) <;> simp [hL, norm_nonneg]
  let e : (ℤ × ℤ) × ℤ ≃ ℤ × ℤ × ℤ :=
    { toFun := fun x ↦ (x.1.1, x.1.2, x.2)
      invFun := fun p ↦ ((p.1, p.2.1), p.2.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hFe_sum : Summable (F ∘ e) := e.summable_iff.2 hF_sum
  have hprod_eq : (∑' p : ℤ × ℤ × ℤ, F p) = ∑' q : ℤ × ℤ, ∑' k₃ : ℤ, F (e (q, k₃)) :=
    (e.tsum_eq F).symm.trans hFe_sum.tsum_prod
  rw [hprod_eq, ← tsum_mul_left]
  symm
  refine (tsum_eq_sum (s := step2Finset L K M n) fun q hq ↦ ?_).trans
    (Finset.sum_congr rfl fun q hq ↦ ?_)
  · rw [mem_step2Finset_iff] at hq
    have hzero : ∀ k₃ : ℤ, F (e (q, k₃)) = 0 := fun k₃ ↦ by
      dsimp only [F, Function.comp_apply, e, Equiv.coe_fn_mk]
      by_cases hle : |q.1| ≤ (L : ℤ) ∧ |q.2| ≤ (L : ℤ)
      · have hnotA2c : ¬ memA2c K M n q.1 q.2 (n - q.1 - q.2) := fun hm ↦ hq ⟨hm, hle.1, hle.2⟩
        have hnot32 : ¬ memA32 K M n q.1 q.2 k₃ (n - q.1 - q.2 - k₃) := fun hm32 ↦ by
          obtain ⟨_, _, h34, _, _⟩ := memA32_denoms_ne_zero hK hm32
          obtain ⟨h1, h2, _, _, hsum, hmod1, hmod2, hin_n, hin12, _⟩ :=
            (memA32_iff _ _ _ _ _ _ _).1 hm32
          rw [show k₃ + (n - q.1 - q.2 - k₃) = n - q.1 - q.2 by ring] at h34 hmod1
          rw [show q.2 + k₃ + (n - q.1 - q.2 - k₃) = q.2 + (n - q.1 - q.2) by ring,
            show q.1 + k₃ + (n - q.1 - q.2 - k₃) = q.1 + (n - q.1 - q.2) by ring] at hmod2
          exact hnotA2c ((memA2c_iff _ _ _ _ _ _).2
            ⟨h1, h2, h34, by omega, hmod1, hmod2, hin_n, hin12⟩)
        simp [hle, hnot32]
      · simp [hle]
    simp [hzero]
  · obtain ⟨hmA2c, h1, h2⟩ := (mem_step2Finset_iff L K M n q).1 hq
    obtain ⟨hq1, hq2, hq3, hsum_q, hmod1, hmod2, hin_n, hin12⟩ := (memA2c_iff _ _ _ _ _ _).1 hmA2c
    have hq3c : ((n - q.1 - q.2 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 hq3
    obtain ⟨_, h12_ne, h23_ne, h13_ne, _⟩ := memA2c_denoms_ne_zero hK hmA2c
    have h12c : ((q.1 + q.2 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 h12_ne
    have hn1c : ((n - q.1 : ℤ) : ℂ) ≠ 0 :=
      Int.cast_ne_zero.2 (by simpa [show q.2 + (n - q.1 - q.2) = n - q.1 by ring] using h23_ne)
    have hn2c : ((n - q.2 : ℤ) : ℂ) ≠ 0 :=
      Int.cast_ne_zero.2 (by simpa [show q.1 + (n - q.1 - q.2) = n - q.2 by ring] using h13_ne)
    rw [opN1Coeff_def]
    by_cases hin_q3 : inMode M (n - q.1 - q.2)
    · simp only [hin_q3, ↓reduceIte]
      rw [show ((2 / 9 : ℂ) /
          (((n - q.1 - q.2 : ℤ) : ℂ) * ((q.1 + q.2 : ℤ) : ℂ) * ((n - q.1 : ℤ) : ℂ) *
            ((n - q.2 : ℤ) : ℂ))) *
          (oscPhase s (-3 * (q.1 + q.2) * (n - q.1) * (n - q.2)) *
            (a q.1 * a q.2 *
              (-Complex.I * ((n - q.1 - q.2 : ℤ) : ℂ) *
                ∑' k₃ : ℤ, oscPhase s (modulation (n - q.1 - q.2) k₃ (n - q.1 - q.2 - k₃)) *
                  a k₃ * a (n - q.1 - q.2 - k₃)))) =
        (((2 / 9 : ℂ) /
          (((n - q.1 - q.2 : ℤ) : ℂ) * ((q.1 + q.2 : ℤ) : ℂ) * ((n - q.1 : ℤ) : ℂ) *
            ((n - q.2 : ℤ) : ℂ))) *
          oscPhase s (-3 * (q.1 + q.2) * (n - q.1) * (n - q.2)) *
          a q.1 * a q.2 * (-Complex.I * ((n - q.1 - q.2 : ℤ) : ℂ))) *
          ∑' k₃ : ℤ, oscPhase s (modulation (n - q.1 - q.2) k₃ (n - q.1 - q.2 - k₃)) *
            a k₃ * a (n - q.1 - q.2 - k₃) by ring,
        ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun k₃ ↦ ?_
      dsimp only [F, Function.comp_apply, e, Equiv.coe_fn_mk]
      simp only [h1, h2, and_self, ↓reduceIte]
      by_cases hk3 : k₃ = 0
      · simp [hk3, ha0]
      · by_cases hk4 : n - q.1 - q.2 - k₃ = 0
        · simp [hk4, ha0]
        · have hm32 : memA32 K M n q.1 q.2 k₃ (n - q.1 - q.2 - k₃) := by
            refine (memA32_iff _ _ _ _ _ _ _).2 ⟨hq1, hq2, hk3, hk4, by omega, ?_, ?_,
              hin_n, hin12, ?_⟩
            · simpa [show k₃ + (n - q.1 - q.2 - k₃) = n - q.1 - q.2 by ring] using hmod1
            · simpa [show q.2 + k₃ + (n - q.1 - q.2 - k₃) = q.2 + (n - q.1 - q.2) by ring,
                show q.1 + k₃ + (n - q.1 - q.2 - k₃) = q.1 + (n - q.1 - q.2) by ring] using hmod2
            · simpa [show k₃ + (n - q.1 - q.2 - k₃) = n - q.1 - q.2 by ring] using hin_q3
          simp only [hm32, ↓reduceIte]
          have hph : oscPhase s (-3 * (q.1 + q.2) * (n - q.1) * (n - q.2)) *
              oscPhase s (modulation (n - q.1 - q.2) k₃ (n - q.1 - q.2 - k₃)) =
              oscPhase s (-3 * ((q.1 + q.2) * (n - q.1) * (n - q.2) +
                (n - q.1 - q.2) * k₃ * (n - q.1 - q.2 - k₃))) := by
            rw [← oscPhase_add_freq, modulation_eq_neg_three_mul
              (by ring : n - q.1 - q.2 = k₃ + (n - q.1 - q.2 - k₃))]
            congr 1; ring
          have hlin : -(2 * Complex.I / 9 : ℂ) *
              (oscPhase s (-3 * ((q.1 + q.2) * (n - q.1) * (n - q.2) +
                  (n - q.1 - q.2) * k₃ * (n - q.1 - q.2 - k₃))) /
                (((q.1 + q.2 : ℤ) : ℂ) * ((n - q.1 : ℤ) : ℂ) * ((n - q.2 : ℤ) : ℂ)) *
                a q.1 * a q.2 * a k₃ * a (n - q.1 - q.2 - k₃)) =
              ((2 / 9 : ℂ) /
                (((n - q.1 - q.2 : ℤ) : ℂ) * ((q.1 + q.2 : ℤ) : ℂ) *
                  ((n - q.1 : ℤ) : ℂ) * ((n - q.2 : ℤ) : ℂ))) *
                ((oscPhase s (-3 * (q.1 + q.2) * (n - q.1) * (n - q.2)) *
                    oscPhase s (modulation (n - q.1 - q.2) k₃ (n - q.1 - q.2 - k₃))) *
                  a q.1 * a q.2 * (-Complex.I * ((n - q.1 - q.2 : ℤ) : ℂ)) *
                  a k₃ * a (n - q.1 - q.2 - k₃)) := by
            rw [hph]
            field_simp [hq3c, h12c, hn1c, hn2c]
          exact hlin.trans (by ring)
    · simp only [hin_q3, ↓reduceIte, mul_zero]
      have hzero : ∀ k₃ : ℤ, F (e (q, k₃)) = 0 := fun k₃ ↦ by
        dsimp only [F, Function.comp_apply, e, Equiv.coe_fn_mk]
        have hnot32 : ¬ memA32 K M n q.1 q.2 k₃ (n - q.1 - q.2 - k₃) := fun h ↦
          hin_q3 (by simpa [show k₃ + (n - q.1 - q.2 - k₃) = n - q.1 - q.2 by ring] using
            ((memA32_iff _ _ _ _ _ _ _).1 h).2.2.2.2.2.2.2.2.2)
        simp [h1, h2, hnot32]
      simp [hzero]

/-- Step-2 covariation identity on `step2Finset` (`opQ31Coeff` + `opQ32Coeff` filtered). -/
theorem step2_covar_trunc_eq (L : ℕ) (K : ℝ) (M : Option ℕ) (s : ℝ) (a : ℤ → ℂ)
    (Φ0 : RealHSpace 0 →L[ℝ] RealHSpace 0) (n : ℤ) :
    (∑ p ∈ step2Finset L K M n,
        ((2 / 9 : ℂ) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ))) *
          (oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
            (a (n - p.1 - p.2) *
                hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
                  ((modeEvalRealCLM 0 s p.2).comp Φ0) +
              a p.2 *
                hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
                  ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0) +
              a p.1 *
                hsCovarComplex ((modeEvalRealCLM 0 s p.2).comp Φ0)
                  ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0)))) =
      (4 / 9 : ℂ) *
        (∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
          (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
            oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 +
                (n - p.1 - p.2) ^ 3)) /
              (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                ((n - p.2 : ℤ) : ℂ)) *
              phiPhiStar Φ0 p.1 (n - p.1 - p.2) * a p.2
          else 0) else 0) +
      (2 / 9 : ℂ) *
        (∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
          (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
            oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + p.2 ^ 3)) /
              (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                ((n - p.2 : ℤ) : ℂ)) *
              phiPhiStar Φ0 p.1 p.2 * a (n - p.1 - p.2)
          else 0) else 0) := by
  rw [← sum_step2Finset_eq_tsum, ← sum_step2Finset_eq_tsum, Finset.mul_sum, Finset.mul_sum]
  have hsym : (∑ p ∈ step2Finset L K M n,
        ((2 / 9 : ℂ) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ))) *
          (oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
            (a p.1 * hsCovarComplex ((modeEvalRealCLM 0 s p.2).comp Φ0)
              ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0)))) =
      ∑ p ∈ step2Finset L K M n,
        ((2 / 9 : ℂ) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ))) *
          (oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
            (a p.2 * hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
              ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0))) := by
    rw [← sum_step2Finset_swap L K M n]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [show n - p.2 - p.1 = n - p.1 - p.2 by ring,
      show p.2 + p.1 = p.1 + p.2 by ring,
      show -3 * (p.1 + p.2) * (n - p.2) * (n - p.1) =
        -3 * (p.1 + p.2) * (n - p.1) * (n - p.2) by ring]
    push_cast; ring
  have hsplit : ∀ p : ℤ × ℤ,
      ((2 / 9 : ℂ) /
        (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
          ((n - p.2 : ℤ) : ℂ))) *
        (oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
          (a (n - p.1 - p.2) *
              hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
                ((modeEvalRealCLM 0 s p.2).comp Φ0) +
            a p.2 *
              hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
                ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0) +
            a p.1 *
              hsCovarComplex ((modeEvalRealCLM 0 s p.2).comp Φ0)
                ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0))) =
      (((2 / 9 : ℂ) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ))) *
        (oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
          (a p.2 * hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
            ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0))) +
        ((2 / 9 : ℂ) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ))) *
        (oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
          (a p.1 * hsCovarComplex ((modeEvalRealCLM 0 s p.2).comp Φ0)
            ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0)))) +
      (((2 / 9 : ℂ) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ))) *
        (oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
          (a (n - p.1 - p.2) * hsCovarComplex ((modeEvalRealCLM 0 s p.1).comp Φ0)
            ((modeEvalRealCLM 0 s p.2).comp Φ0)))) := fun _ ↦ by ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsym, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hsCovarComplex_mode Φ0 s p.1 (n - p.1 - p.2)]
    have hph : oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
        oscPhase s (-(p.1 ^ 3 + (n - p.1 - p.2) ^ 3)) =
        oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 +
          (n - p.1 - p.2) ^ 3)) := by
      rw [← oscPhase_add_freq]; congr 1; ring
    calc _ = (4 / 9 : ℂ) *
          ((oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
              oscPhase s (-(p.1 ^ 3 + (n - p.1 - p.2) ^ 3))) /
            (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
              ((n - p.2 : ℤ) : ℂ)) *
            phiPhiStar Φ0 p.1 (n - p.1 - p.2) * a p.2) := by ring
      _ = _ := by rw [hph]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hsCovarComplex_mode Φ0 s p.1 p.2]
    have hph : oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
        oscPhase s (-(p.1 ^ 3 + p.2 ^ 3)) =
        oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + p.2 ^ 3)) := by
      rw [← oscPhase_add_freq]; congr 1; ring
    calc _ = (2 / 9 : ℂ) *
          ((oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) *
              oscPhase s (-(p.1 ^ 3 + p.2 ^ 3))) /
            (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
              ((n - p.2 : ℤ) : ℂ)) *
            phiPhiStar Φ0 p.1 p.2 * a (n - p.1 - p.2)) := by ring
      _ = _ := by rw [hph]

/-- Step-2 stochastic integrand identity on `step2Finset` (`opGamma31Coeff` + `opGamma32Coeff`
filtered). -/
theorem step2_stoch_trunc_eq (L : ℕ) {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (s : ℝ)
    (v : RealHSpaceZero 0) (Φ0 : RealHSpace 0 →L[ℝ] RealHSpace 0) (f : RealHSpace 0) (n : ℤ) :
    (∑ p ∈ step2Finset L K M n,
        ((2 * Complex.I / 3) / ((n - p.1 - p.2 : ℤ) : ℂ)) *
          ((-(oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
              (Complex.I * ((-3 * (p.1 + p.2) * (n - p.1) * (n - p.2) : ℤ) : ℂ)))) *
            ((v.coeff p.2 * v.coeff (n - p.1 - p.2)) * ((modeEvalRealCLM 0 s p.1).comp Φ0 f) +
              (v.coeff p.1 * v.coeff (n - p.1 - p.2)) * ((modeEvalRealCLM 0 s p.2).comp Φ0 f) +
              (v.coeff p.1 * v.coeff p.2) *
                ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0 f)))) =
      (4 / 9 : ℂ) *
        (∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
          (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
            oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.2 ^ 3)) /
              (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                ((n - p.2 : ℤ) : ℂ)) *
              v.coeff p.1 * v.coeff (n - p.1 - p.2) * (Φ0 f).coeff p.2
          else 0) else 0) +
      (2 / 9 : ℂ) *
        (∑' p : ℤ × ℤ, if |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) then
          (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
            oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + (n - p.1 - p.2) ^ 3)) /
              (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                ((n - p.2 : ℤ) : ℂ)) *
              v.coeff p.1 * v.coeff p.2 * (Φ0 f).coeff (n - p.1 - p.2)
          else 0) else 0) := by
  rw [← sum_step2Finset_eq_tsum, ← sum_step2Finset_eq_tsum, Finset.mul_sum, Finset.mul_sum]
  have hphase_airy : ∀ k : ℤ, ∀ μ : ℤ,
      oscPhase s μ * airyPhase (-s) k = oscPhase s (μ - k ^ 3) := fun k μ ↦ by
    rw [← oscPhase_cube_eq_airyPhase]
    have h1 : oscPhase (-s) (k ^ 3) = oscPhase s (-(k ^ 3)) := by
      simp only [oscPhase_def]; congr 1; push_cast; ring
    rw [h1, ← oscPhase_add_freq, ← sub_eq_add_neg]
  have hpre : ∀ p ∈ step2Finset L K M n,
      ((2 * Complex.I / 3) / ((n - p.1 - p.2 : ℤ) : ℂ)) *
        ((-(oscPhase s (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
            (Complex.I * ((-3 * (p.1 + p.2) * (n - p.1) * (n - p.2) : ℤ) : ℂ)))) *
          ((v.coeff p.2 * v.coeff (n - p.1 - p.2)) * ((modeEvalRealCLM 0 s p.1).comp Φ0 f) +
            (v.coeff p.1 * v.coeff (n - p.1 - p.2)) * ((modeEvalRealCLM 0 s p.2).comp Φ0 f) +
            (v.coeff p.1 * v.coeff p.2) *
              ((modeEvalRealCLM 0 s (n - p.1 - p.2)).comp Φ0 f))) =
      ((2 / 9 : ℂ) * (oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) * v.coeff p.2 * v.coeff (n - p.1 - p.2) * (Φ0 f).coeff p.1) +
        (2 / 9 : ℂ) * (oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.2 ^ 3)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) * v.coeff p.1 * v.coeff (n - p.1 - p.2) * (Φ0 f).coeff p.2)) +
      (2 / 9 : ℂ) * (oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) +
          (n - p.1 - p.2) ^ 3)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) * v.coeff p.1 * v.coeff p.2 * (Φ0 f).coeff (n - p.1 - p.2)) := by
    intro p hp
    have hm := ((mem_step2Finset_iff L K M n p).1 hp).1
    have hc := step2_prefactor_eq hK hm
    simp only [ContinuousLinearMap.comp_apply, modeEvalRealCLM_apply]
    set ν : ℤ := -3 * (p.1 + p.2) * (n - p.1) * (n - p.2)
    have hp1 := hphase_airy p.1 ν
    have hp2 := hphase_airy p.2 ν
    have hp3 := hphase_airy (n - p.1 - p.2) ν
    have he1 : ν - p.1 ^ 3 = -(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3) := by
      dsimp only [ν]; ring
    have he2 : ν - p.2 ^ 3 = -(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.2 ^ 3) := by
      dsimp only [ν]; ring
    have he3 : ν - (n - p.1 - p.2) ^ 3 =
        -(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + (n - p.1 - p.2) ^ 3) := by
      dsimp only [ν]; ring
    rw [he1] at hp1; rw [he2] at hp2; rw [he3] at hp3
    calc ((2 * Complex.I / 3) / ((n - p.1 - p.2 : ℤ) : ℂ)) *
          ((-(oscPhase s ν / (Complex.I * (ν : ℂ)))) *
            ((v.coeff p.2 * v.coeff (n - p.1 - p.2)) *
                (airyPhase (-s) p.1 * (Φ0 f).coeff p.1) +
              (v.coeff p.1 * v.coeff (n - p.1 - p.2)) *
                (airyPhase (-s) p.2 * (Φ0 f).coeff p.2) +
              (v.coeff p.1 * v.coeff p.2) *
                (airyPhase (-s) (n - p.1 - p.2) * (Φ0 f).coeff (n - p.1 - p.2))))
        = -((((2 * Complex.I / 3) / ((n - p.1 - p.2 : ℤ) : ℂ)) / (Complex.I * (ν : ℂ))) *
            ((oscPhase s ν * airyPhase (-s) p.1) * v.coeff p.2 * v.coeff (n - p.1 - p.2) *
              (Φ0 f).coeff p.1 +
            (oscPhase s ν * airyPhase (-s) p.2) * v.coeff p.1 * v.coeff (n - p.1 - p.2) *
              (Φ0 f).coeff p.2 +
            (oscPhase s ν * airyPhase (-s) (n - p.1 - p.2)) * v.coeff p.1 * v.coeff p.2 *
              (Φ0 f).coeff (n - p.1 - p.2))) := by ring
      _ = _ := by rw [hc, hp1, hp2, hp3]; ring
  rw [Finset.sum_congr rfl hpre, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  have hsym : (∑ p ∈ step2Finset L K M n,
        (2 / 9 : ℂ) * (oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) * v.coeff p.2 * v.coeff (n - p.1 - p.2) * (Φ0 f).coeff p.1)) =
      ∑ p ∈ step2Finset L K M n,
        (2 / 9 : ℂ) * (oscPhase s (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.2 ^ 3)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) * v.coeff p.1 * v.coeff (n - p.1 - p.2) * (Φ0 f).coeff p.2) := by
    rw [← sum_step2Finset_swap L K M n]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [show n - p.2 - p.1 = n - p.1 - p.2 by ring,
      show p.2 + p.1 = p.1 + p.2 by ring,
      show -(3 * (p.1 + p.2) * (n - p.2) * (n - p.1) + p.2 ^ 3) =
        -(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.2 ^ 3) by ring]
    push_cast; ring
  rw [hsym, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Step2Identities

end Papers.arxiv_2610_29935
