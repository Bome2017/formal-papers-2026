module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snehasis Bera, Sourav Das, Abhijit
   Banerjee, "A new class of coherent states involving Fox-Wright functions and their
   generalization in the bicomplex framework", arXiv:2602.23764 (v1),
   https://arxiv.org/abs/2602.23764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23764.BicomplexGamma
public import Papers.arxiv_2602_23764.FoxWrightConvergence

/-!
# Bicomplex Fox–Wright Function and Nine-Case Convergence Classification

Formalizes the bicomplex Fox–Wright function ${}_m\Psi_n$ from Section 3 of `arXiv:2602.23764v1`
on `Multicomplex ℝ 2` and `Multicomplex.multiperplex ℝ 2` under standard Lean axioms: series terms
and idempotent decomposition, hyperbolic slope $\Upsilon$, critical radius $\mathcal{V}$, boundary
exponent $\Lambda$, root-test asymptotics, convergence regions $\mathcal{B}_1,\dots,\mathcal{B}_6$,
and Theorem 1 nine-case convergence classification with closed-ball boundary
M-test.

## Source correspondence
- `main.tex`: Section 3 (`\label{eq:fw}`, Theorem 1
  `\label{th:a5}`, `\label{eq:so}`–`\label{eq:s6}`, lines 431–476).

## Formalization Notes
None.
-/

public section

open Complex Real Filter Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2602_23764

/-! ### Bicomplex Fox–Wright Function and Convergence Parameters -/

/-- The `k`-th series term of the bicomplex Fox–Wright function ${}_m\Psi_n$. -/
noncomputable def bicomplexFoxWrightTerm {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic)
    (Z : Bicomplex) (k : ℕ) : Bicomplex :=
  bicomplexDiv (∏ i : Fin m, bicomplexGamma (μ i + (k : ℂ) • (M i : Bicomplex)))
      (∏ j : Fin n, bicomplexGamma (ν j + (k : ℂ) • (N j : Bicomplex))) *
    (((k.factorial : ℂ)⁻¹) • (Z ^ k))
/-- The bicomplex Fox–Wright function ${}_m\Psi_n$. -/
noncomputable def bicomplexFoxWright {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic)
    (Z : Bicomplex) : Bicomplex :=
  ofIdem
    (foxWright (fun i ↦ bicomplexProj 0 (μ i)) (fun i ↦ hyperbolicProj 0 (M i))
      (fun j ↦ bicomplexProj 0 (ν j)) (fun j ↦ hyperbolicProj 0 (N j)) (bicomplexProj 0 Z))
    (foxWright (fun i ↦ bicomplexProj 1 (μ i)) (fun i ↦ hyperbolicProj 1 (M i))
      (fun j ↦ bicomplexProj 1 (ν j)) (fun j ↦ hyperbolicProj 1 (N j)) (bicomplexProj 1 Z))
theorem bicomplexFoxWrightTerm_def {m n : ℕ} (μ : Fin m → Bicomplex) (M : Fin m → Hyperbolic)
    (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (Z : Bicomplex) (k : ℕ) :
    bicomplexFoxWrightTerm μ M ν N Z k =
      bicomplexDiv (∏ i : Fin m, bicomplexGamma (μ i + (k : ℂ) • (M i : Bicomplex)))
          (∏ j : Fin n, bicomplexGamma (ν j + (k : ℂ) • (N j : Bicomplex))) *
        (((k.factorial : ℂ)⁻¹) • (Z ^ k)) := by
  rfl
theorem bicomplexFoxWright_def {m n : ℕ} (μ : Fin m → Bicomplex) (M : Fin m → Hyperbolic)
    (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (Z : Bicomplex) :
    bicomplexFoxWright μ M ν N Z =
      ofIdem
        (foxWright (fun i ↦ bicomplexProj 0 (μ i)) (fun i ↦ hyperbolicProj 0 (M i))
          (fun j ↦ bicomplexProj 0 (ν j)) (fun j ↦ hyperbolicProj 0 (N j)) (bicomplexProj 0 Z))
        (foxWright (fun i ↦ bicomplexProj 1 (μ i)) (fun i ↦ hyperbolicProj 1 (M i))
          (fun j ↦ bicomplexProj 1 (ν j)) (fun j ↦ hyperbolicProj 1 (N j))
          (bicomplexProj 1 Z)) := by
  rfl
@[simp] theorem bicomplexProj_foxWrightTerm (p : Fin 2) {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic)
    (Z : Bicomplex) (k : ℕ) :
    bicomplexProj p (bicomplexFoxWrightTerm μ M ν N Z k) =
      foxWrightTerm (fun i ↦ bicomplexProj p (μ i)) (fun i ↦ hyperbolicProj p (M i))
        (fun j ↦ bicomplexProj p (ν j)) (fun j ↦ hyperbolicProj p (N j))
        (bicomplexProj p Z) k := by
  have htail : (k.factorial : ℂ)⁻¹ * (bicomplexProj p Z) ^ k =
      (bicomplexProj p Z) ^ k / (k.factorial : ℂ) := by rw [div_eq_mul_inv, mul_comm]
  rw [bicomplexFoxWrightTerm_def, map_mul, bicomplexProj_div, map_prod, map_prod, map_smul,
    smul_eq_mul, map_pow, htail, foxWrightTerm_def]
  congr 2 <;> refine Finset.prod_congr rfl fun _ _ ↦ by
    rw [bicomplexProj_gamma, map_add, map_smul, smul_eq_mul, ← Multicomplex.projPerplex_real_coe]
@[simp] theorem bicomplexProj_foxWright (p : Fin 2) {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic)
    (Z : Bicomplex) :
    bicomplexProj p (bicomplexFoxWright μ M ν N Z) =
      foxWright (fun i ↦ bicomplexProj p (μ i)) (fun i ↦ hyperbolicProj p (M i))
        (fun j ↦ bicomplexProj p (ν j)) (fun j ↦ hyperbolicProj p (N j))
        (bicomplexProj p Z) := by
  fin_cases p <;> simp [bicomplexFoxWright_def]
/-- Summability of `bicomplexFoxWrightTerm` implies `HasSum` to `bicomplexFoxWright`. -/
theorem hasSum_bicomplexFoxWrightTerm_of_summable {m n : ℕ} {μ : Fin m → Bicomplex}
    {M : Fin m → Hyperbolic} {ν : Fin n → Bicomplex} {N : Fin n → Hyperbolic} {Z : Bicomplex}
    (hsum : Summable (bicomplexFoxWrightTerm μ M ν N Z)) :
    HasSum (bicomplexFoxWrightTerm μ M ν N Z) (bicomplexFoxWright μ M ν N Z) ∧
      bicomplexFoxWright μ M ν N Z = ∑' k : ℕ, bicomplexFoxWrightTerm μ M ν N Z k := by
  have hcomp := summable_bicomplex_iff.mp hsum; simp only [bicomplexProj_foxWrightTerm] at hcomp
  have hh : HasSum (bicomplexFoxWrightTerm μ M ν N Z) (bicomplexFoxWright μ M ν N Z) := by
    rw [hasSum_bicomplex_iff]
    simp only [bicomplexProj_foxWrightTerm, bicomplexProj_foxWright, foxWright_def]
    exact ⟨hcomp.1.hasSum, hcomp.2.hasSum⟩
  exact ⟨hh, hh.tsum_eq.symm⟩
/-- Upper non-pole condition for bicomplex Fox–Wright parameters. -/
def BicomplexFoxWrightNumerNonPole {m : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) : Prop :=
  ∀ p : Fin 2, FoxWrightNumerNonPole (fun i ↦ bicomplexProj p (μ i))
    (fun i ↦ hyperbolicProj p (M i))
/-- Lower non-pole condition for bicomplex Fox–Wright parameters. -/
def BicomplexFoxWrightDenomNonPole {n : ℕ} (ν : Fin n → Bicomplex)
    (N : Fin n → Hyperbolic) : Prop :=
  ∀ p : Fin 2, FoxWrightDenomNonPole (fun j ↦ bicomplexProj p (ν j))
    (fun j ↦ hyperbolicProj p (N j))
@[simp] theorem bicomplexFoxWrightNumerNonPole_iff {m : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) :
    BicomplexFoxWrightNumerNonPole μ M ↔
      ∀ p : Fin 2, FoxWrightNumerNonPole (fun i ↦ bicomplexProj p (μ i))
        (fun i ↦ hyperbolicProj p (M i)) := by
  rfl
@[simp] theorem bicomplexFoxWrightDenomNonPole_iff {n : ℕ} (ν : Fin n → Bicomplex)
    (N : Fin n → Hyperbolic) :
    BicomplexFoxWrightDenomNonPole ν N ↔
      ∀ p : Fin 2, FoxWrightDenomNonPole (fun j ↦ bicomplexProj p (ν j))
        (fun j ↦ hyperbolicProj p (N j)) := by
  rfl
/-- Under `BicomplexFoxWrightDenomNonPole`, denominator Gamma products are units. -/
theorem bicomplexFoxWrightTerm_eq_ringInverse {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) {ν : Fin n → Bicomplex} {N : Fin n → Hyperbolic}
    (hden : BicomplexFoxWrightDenomNonPole ν N) (Z : Bicomplex) (k : ℕ) :
    IsUnit (∏ j : Fin n, bicomplexGamma (ν j + (k : ℂ) • (N j : Bicomplex))) ∧
      bicomplexFoxWrightTerm μ M ν N Z k =
        (∏ i : Fin m, bicomplexGamma (μ i + (k : ℂ) • (M i : Bicomplex))) *
          Ring.inverse (∏ j : Fin n, bicomplexGamma (ν j + (k : ℂ) • (N j : Bicomplex))) *
          (((k.factorial : ℂ)⁻¹) • (Z ^ k)) := by
  have hunit : IsUnit (∏ j : Fin n, bicomplexGamma (ν j + (k : ℂ) • (N j : Bicomplex))) := by
    rw [Multicomplex.isUnit_iff_forall_projℂ_ne_zero 1]; intro p
    change bicomplexProj p
      (∏ j : Fin n, bicomplexGamma (ν j + (k : ℂ) • (N j : Bicomplex))) ≠ 0
    rw [map_prod, Finset.prod_ne_zero_iff]; intro j _ h0
    rw [bicomplexProj_gamma, map_add, map_smul, smul_eq_mul, ← Multicomplex.projPerplex_real_coe]
      at h0
    obtain ⟨m, hm⟩ := (Complex.Gamma_eq_zero_iff _).mp h0
    exact (hden p).ne_neg_nat j k m hm
  exact ⟨hunit, by rw [bicomplexFoxWrightTerm_def, bicomplexDiv_eq_mul_ringInverse hunit]⟩
/-- Hyperbolic slope parameter $\Upsilon = \sum_j N_j - \sum_i M_i \in \mathbb{D}$. -/
noncomputable def bicomplexUpsilon {m n : ℕ} (M : Fin m → Hyperbolic)
    (N : Fin n → Hyperbolic) : Hyperbolic :=
  (∑ j : Fin n, N j) - (∑ i : Fin m, M i)
/-- Componentwise real power $X^Y = x_1^{y_1} e_1 + x_2^{y_2} e_2$ in $\mathbb{D}$. -/
noncomputable def hyperbolicRpow (X Y : Hyperbolic) : Hyperbolic :=
  hyperbolicOfIdem ((hyperbolicProj 0 X) ^ (hyperbolicProj 0 Y))
    ((hyperbolicProj 1 X) ^ (hyperbolicProj 1 Y))
/-- Hyperbolic critical radius $\mathcal{V} = \prod_j |N_j|_h^{N_j} \prod_i |M_i|_h^{-M_i}$. -/
noncomputable def bicomplexCriticalRadius {m n : ℕ} (M : Fin m → Hyperbolic)
    (N : Fin n → Hyperbolic) : Hyperbolic :=
  (∏ j : Fin n, hyperbolicRpow (hyperbolicNorm (N j : Bicomplex)) (N j)) *
    (∏ i : Fin m, hyperbolicRpow (hyperbolicNorm (M i : Bicomplex)) (-M i))
/-- Bicomplex boundary exponent $\Lambda = \sum_j \nu_j - \sum_i \mu_i - (n - m)/2$. -/
noncomputable def bicomplexLambda {m n : ℕ} (μ : Fin m → Bicomplex) (ν : Fin n → Bicomplex) :
    Bicomplex :=
  (∑ j : Fin n, ν j) - (∑ i : Fin m, μ i) - (((n : ℂ) - (m : ℂ)) / 2) • 1
theorem bicomplexUpsilon_def {m n : ℕ} (M : Fin m → Hyperbolic) (N : Fin n → Hyperbolic) :
    bicomplexUpsilon M N = (∑ j : Fin n, N j) - (∑ i : Fin m, M i) := by
  rfl
theorem hyperbolicRpow_def (X Y : Hyperbolic) :
    hyperbolicRpow X Y = hyperbolicOfIdem ((hyperbolicProj 0 X) ^ (hyperbolicProj 0 Y))
      ((hyperbolicProj 1 X) ^ (hyperbolicProj 1 Y)) := by
  rfl
@[simp] theorem hyperbolicProj_hyperbolicRpow (p : Fin 2) (X Y : Hyperbolic) :
    hyperbolicProj p (hyperbolicRpow X Y) = (hyperbolicProj p X) ^ (hyperbolicProj p Y) := by
  fin_cases p <;> simp [hyperbolicRpow_def]
theorem bicomplexCriticalRadius_def {m n : ℕ} (M : Fin m → Hyperbolic)
    (N : Fin n → Hyperbolic) :
    bicomplexCriticalRadius M N =
      (∏ j : Fin n, hyperbolicRpow (hyperbolicNorm (N j : Bicomplex)) (N j)) *
        (∏ i : Fin m, hyperbolicRpow (hyperbolicNorm (M i : Bicomplex)) (-M i)) := by
  rfl
theorem bicomplexLambda_def {m n : ℕ} (μ : Fin m → Bicomplex) (ν : Fin n → Bicomplex) :
    bicomplexLambda μ ν =
      (∑ j : Fin n, ν j) - (∑ i : Fin m, μ i) - (((n : ℂ) - (m : ℂ)) / 2) • 1 := by
  rfl
@[simp] theorem hyperbolicProj_bicomplexUpsilon (p : Fin 2) {m n : ℕ} (M : Fin m → Hyperbolic)
    (N : Fin n → Hyperbolic) :
    hyperbolicProj p (bicomplexUpsilon M N) =
      foxWrightUpsilon (fun i ↦ hyperbolicProj p (M i)) (fun j ↦ hyperbolicProj p (N j)) := by
  rw [bicomplexUpsilon_def, foxWrightUpsilon_def, map_sub, map_sum, map_sum]
/-- Component projections and positivity of `bicomplexCriticalRadius`. -/
theorem hyperbolicProj_bicomplexCriticalRadius {m n : ℕ} {M : Fin m → Hyperbolic}
    {N : Fin n → Hyperbolic} (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) :
    (∀ p : Fin 2, hyperbolicProj p (bicomplexCriticalRadius M N) =
        foxWrightRadius (fun i ↦ hyperbolicProj p (M i)) (fun j ↦ hyperbolicProj p (N j))) ∧
      IsPosHyperbolic (bicomplexCriticalRadius M N) := by
  have hp : ∀ p : Fin 2, hyperbolicProj p (bicomplexCriticalRadius M N) =
      foxWrightRadius (fun i ↦ hyperbolicProj p (M i))
        (fun j ↦ hyperbolicProj p (N j)) := fun p ↦ by
    rw [bicomplexCriticalRadius_def, foxWrightRadius_def, map_mul, map_prod, map_prod,
      div_eq_mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hyperbolicProj_hyperbolicRpow, hyperbolicNorm_coe_of_nonneg
        (Multicomplex.nonneg_iff_forall_projPerplex_nonneg.mpr fun q ↦ ((hN j).proj q).le)]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hyperbolicProj_hyperbolicRpow, hyperbolicNorm_coe_of_nonneg
        (Multicomplex.nonneg_iff_forall_projPerplex_nonneg.mpr fun q ↦ ((hM i).proj q).le),
        map_neg, Real.rpow_neg ((hM i).proj _).le]
  exact ⟨hp, (isPosHyperbolic_def_iff _).mpr fun p ↦ by
    rw [hp p]; exact foxWrightRadius_pos (fun i ↦ (hM i).proj p) (fun j ↦ (hN j).proj p)⟩
@[simp] theorem bicomplexProj_bicomplexLambda (p : Fin 2) {m n : ℕ} (μ : Fin m → Bicomplex)
    (ν : Fin n → Bicomplex) :
    bicomplexProj p (bicomplexLambda μ ν) =
      foxWrightLambda (fun i ↦ bicomplexProj p (μ i)) (fun j ↦ bicomplexProj p (ν j)) := by
  rw [bicomplexLambda_def, foxWrightLambda_def, map_sub, map_sub, map_sum, map_sum, map_smul,
    map_one, smul_eq_mul, mul_one]
/-- Boundary exponent criterion $\mathrm{Re}(\Lambda_1) - 1/2 > |\mathrm{Im}(\Lambda_2)|$. -/
theorem bicomplexLambda_boundary_iff (Λ : Bicomplex) :
    (bicomplexProj 0 Λ).re = (bicomplexComplexRe Λ).re + (bicomplexComplexIm Λ).im ∧
      (bicomplexProj 1 Λ).re = (bicomplexComplexRe Λ).re - (bicomplexComplexIm Λ).im ∧
      ((1 : ℝ) / 2 < (bicomplexComplexRe Λ).re - |(bicomplexComplexIm Λ).im| ↔
        (1 : ℝ) / 2 < (bicomplexProj 0 Λ).re ∧ (1 : ℝ) / 2 < (bicomplexProj 1 Λ).re) := by
  have h0 : (bicomplexProj 0 Λ).re = (bicomplexComplexRe Λ).re + (bicomplexComplexIm Λ).im := by
    rw [bicomplexProj_zero_eq_complexRe_sub]; simp
  have h1 : (bicomplexProj 1 Λ).re = (bicomplexComplexRe Λ).re - (bicomplexComplexIm Λ).im := by
    rw [bicomplexProj_one_eq_complexRe_add]; simp [sub_eq_add_neg]
  refine ⟨h0, h1, ?_⟩; rw [h0, h1]
  refine ⟨fun h ↦ ?_, fun ⟨h_add, h_sub⟩ ↦ ?_⟩
  · have hb := abs_lt.mp (by linarith : |(bicomplexComplexIm Λ).im| <
      (bicomplexComplexRe Λ).re - 1 / 2)
    exact ⟨by linarith, by linarith⟩
  · have hb : |(bicomplexComplexIm Λ).im| < (bicomplexComplexRe Λ).re - 1 / 2 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
/-- Root-test asymptotic for the `p`-th component of `bicomplexFoxWrightTerm`. -/
theorem tendsto_bicomplexFoxWright_coeff_root {m n : ℕ} {μ : Fin m → Bicomplex}
    {M : Fin m → Hyperbolic} {ν : Fin n → Bicomplex} {N : Fin n → Hyperbolic}
    (hM : ∀ i, IsPosHyperbolic (M i)) (hN : ∀ j, IsPosHyperbolic (N j))
    (hnum : BicomplexFoxWrightNumerNonPole μ M) (hden : BicomplexFoxWrightDenomNonPole ν N)
    (p : Fin 2) :
    Tendsto (fun k : ℕ ↦ ‖bicomplexProj p (bicomplexFoxWrightTerm μ M ν N 1 k)‖ ^
        ((1 : ℝ) / (k : ℝ)) * (k : ℝ) ^ (hyperbolicProj p (bicomplexUpsilon M N) + 1)) atTop
      (𝓝 (Real.exp (hyperbolicProj p (bicomplexUpsilon M N) + 1) /
        hyperbolicProj p (bicomplexCriticalRadius M N))) := by
  obtain ⟨K, c₁, c₂, hK1, hc1, hc2, hbounds⟩ := exists_foxWrightTerm_norm_bounds
    (fun i ↦ (hM i).proj p) (fun j ↦ (hN j).proj p) (hnum p) (hden p)
  set α : ℝ := -(foxWrightLambda (fun i ↦ bicomplexProj p (μ i))
    (fun j ↦ bicomplexProj p (ν j))).re - 1 / 2
  set L : ℝ := Real.exp (hyperbolicProj p (bicomplexUpsilon M N) + 1) /
    hyperbolicProj p (bicomplexCriticalRadius M N)
  have hrad_eq := (hyperbolicProj_bicomplexCriticalRadius hM hN).1 p
  have hL_pos : 0 < L :=
    div_pos (Real.exp_pos _) ((hyperbolicProj_bicomplexCriticalRadius hM hN).2.proj p)
  have hfactor : ∀ {c : ℝ}, 0 < c →
      Tendsto (fun k : ℕ ↦ ((c * (k : ℝ) ^ α) ^ ((1 : ℝ) / (k : ℝ))) * L) atTop (𝓝 L) := by
    intro c hc
    have hlog0 : Tendsto (fun k : ℕ ↦
        Real.log c / (k : ℝ) + α * (Real.log (k : ℝ) / (k : ℝ))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
          (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
          tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add (h2.const_mul α)
    have hexp1 : Tendsto (fun k : ℕ ↦
        Real.exp (Real.log c / (k : ℝ) + α * (Real.log (k : ℝ) / (k : ℝ)))) atTop (𝓝 1) := by
      rw [← Real.exp_zero]; exact (Real.continuous_exp.tendsto 0).comp hlog0
    conv in 𝓝 L => rw [← one_mul L]
    refine (hexp1.mul_const L).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [Real.rpow_def_of_pos (mul_pos hc (Real.rpow_pos_of_pos hk_pos α)), Real.log_mul hc.ne'
      (Real.rpow_pos_of_pos hk_pos α).ne', Real.log_rpow hk_pos]; congr 2; ring
  have hBk : ∀ {c : ℝ} {k : ℕ}, 0 < c → (0 : ℝ) < (k : ℝ) →
      ((c * (k : ℝ) ^ α * (L / (k : ℝ) ^ (hyperbolicProj p (bicomplexUpsilon M N) + 1)) ^ k) ^
          ((1 : ℝ) / (k : ℝ))) * (k : ℝ) ^ (hyperbolicProj p (bicomplexUpsilon M N) + 1) =
        ((c * (k : ℝ) ^ α) ^ ((1 : ℝ) / (k : ℝ))) * L := by
    intro c k hc hk_pos
    have hB_pos : 0 < L / (k : ℝ) ^ (hyperbolicProj p (bicomplexUpsilon M N) + 1) :=
      div_pos hL_pos (Real.rpow_pos_of_pos hk_pos _)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast _ k,
      ← Real.rpow_mul hB_pos.le, mul_one_div_cancel hk_pos.ne', Real.rpow_one,
      mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hk_pos _).ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hfactor hc1) (hfactor hc2) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop K] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr ((Nat.zero_lt_of_lt hK1).trans_le hk)
    have hlow := (hbounds k 1 hk).1
    simp only [bicomplexProj_foxWrightTerm, map_one, norm_one, mul_one, ←
      hyperbolicProj_bicomplexUpsilon p M N, ← hrad_eq, ← div_div] at hlow ⊢
    exact (hBk hc1 hk_pos).symm.trans_le (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) hlow (by positivity)) (Real.rpow_nonneg hk_pos.le _))
  · filter_upwards [Filter.eventually_ge_atTop K] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr ((Nat.zero_lt_of_lt hK1).trans_le hk)
    have hupp := (hbounds k 1 hk).2
    simp only [bicomplexProj_foxWrightTerm, map_one, norm_one, mul_one, ←
      hyperbolicProj_bicomplexUpsilon p M N, ← hrad_eq, ← div_div] at hupp ⊢
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hupp (by positivity))
      (Real.rpow_nonneg hk_pos.le _)).trans_eq (hBk hc2 hk_pos)

/-! ### Nine-Case Hyperbolic Convergence and Boundary Classification -/

/-- Convergence region $\mathcal{B}_1 = \{z_1 e_1 + z_2 e_2 : |z_1| < \mathcal{V}_1\}$. -/
def bicomplexRegionB1 (V : Hyperbolic) : Set Bicomplex :=
  {Z | ‖bicomplexProj 0 Z‖ < hyperbolicProj 0 V}
/-- Convergence region $\mathcal{B}_2 = \{z_1 e_1 + z_2 e_2 : |z_2| < \mathcal{V}_2\}$. -/
def bicomplexRegionB2 (V : Hyperbolic) : Set Bicomplex :=
  {Z | ‖bicomplexProj 1 Z‖ < hyperbolicProj 1 V}
/-- Convergence region $\mathcal{B}_3 = \{z_1 e_1 : |z_1| < \mathcal{V}_1\}$. -/
def bicomplexRegionB3 (V : Hyperbolic) : Set Bicomplex :=
  {Z | ‖bicomplexProj 0 Z‖ < hyperbolicProj 0 V ∧ bicomplexProj 1 Z = 0}
/-- Convergence region $\mathcal{B}_4 = \{z_2 e_2 : |z_2| < \mathcal{V}_2\}$. -/
def bicomplexRegionB4 (V : Hyperbolic) : Set Bicomplex :=
  {Z | bicomplexProj 0 Z = 0 ∧ ‖bicomplexProj 1 Z‖ < hyperbolicProj 1 V}
/-- Convergence region $\mathcal{B}_5 = \mathbb{BC}_{e_1} = \{z_1 e_1 : z_1 \in \mathbb{C}\}$. -/
def bicomplexRegionB5 : Set Bicomplex := bicomplexIdemPlane1
/-- Convergence region $\mathcal{B}_6 = \mathbb{BC}_{e_2} = \{z_2 e_2 : z_2 \in \mathbb{C}\}$. -/
def bicomplexRegionB6 : Set Bicomplex := bicomplexIdemPlane2
@[simp] theorem mem_bicomplexRegionB1_iff (V : Hyperbolic) (Z : Bicomplex) :
    Z ∈ bicomplexRegionB1 V ↔ ‖bicomplexProj 0 Z‖ < hyperbolicProj 0 V := by
  rfl
@[simp] theorem mem_bicomplexRegionB2_iff (V : Hyperbolic) (Z : Bicomplex) :
    Z ∈ bicomplexRegionB2 V ↔ ‖bicomplexProj 1 Z‖ < hyperbolicProj 1 V := by
  rfl
@[simp] theorem mem_bicomplexRegionB3_iff (V : Hyperbolic) (Z : Bicomplex) :
    Z ∈ bicomplexRegionB3 V ↔ ‖bicomplexProj 0 Z‖ < hyperbolicProj 0 V ∧ bicomplexProj 1 Z = 0 :=
  by rfl
@[simp] theorem mem_bicomplexRegionB4_iff (V : Hyperbolic) (Z : Bicomplex) :
    Z ∈ bicomplexRegionB4 V ↔ bicomplexProj 0 Z = 0 ∧ ‖bicomplexProj 1 Z‖ < hyperbolicProj 1 V :=
  by rfl
theorem bicomplexRegionB5_def : bicomplexRegionB5 = bicomplexIdemPlane1 := by rfl
theorem bicomplexRegionB6_def : bicomplexRegionB6 = bicomplexIdemPlane2 := by rfl
@[simp] theorem mem_bicomplexRegionB5_iff (Z : Bicomplex) :
    Z ∈ bicomplexRegionB5 ↔ bicomplexProj 1 Z = 0 := by
  rw [bicomplexRegionB5_def, mem_bicomplexIdemPlane1_iff]
@[simp] theorem mem_bicomplexRegionB6_iff (Z : Bicomplex) :
    Z ∈ bicomplexRegionB6 ↔ bicomplexProj 0 Z = 0 := by
  rw [bicomplexRegionB6_def, mem_bicomplexIdemPlane2_iff]
/-- Closure and frontier of `hyperbolicBall 0 R` for positive hyperbolic radius `R`. -/
theorem closure_hyperbolicBall_zero_eq {R : Hyperbolic} (hR : IsPosHyperbolic R) :
    closure (hyperbolicBall 0 R) = hyperbolicClosedBall 0 R ∧
      frontier (hyperbolicBall 0 R) ⊆ hyperbolicClosedBall 0 R ∧
      hyperbolicDistinguishedSphere 0 R ⊆ frontier (hyperbolicBall 0 R) := by
  have hclosed : IsClosed (hyperbolicClosedBall 0 R) := by
    rw [show hyperbolicClosedBall 0 R = {Z | ‖bicomplexProj 0 Z‖ ≤ hyperbolicProj 0 R} ∩
      {Z | ‖bicomplexProj 1 Z‖ ≤ hyperbolicProj 1 R} by ext Z; simp]
    exact (isClosed_le (continuous_bicomplexProj 0).norm continuous_const).inter (isClosed_le
      (continuous_bicomplexProj 1).norm continuous_const)
  have hopen : IsOpen (hyperbolicBall 0 R) := by
    rw [show hyperbolicBall 0 R = {Z | ‖bicomplexProj 0 Z‖ < hyperbolicProj 0 R} ∩
      {Z | ‖bicomplexProj 1 Z‖ < hyperbolicProj 1 R} by ext Z; simp]
    exact (isOpen_lt (continuous_bicomplexProj 0).norm continuous_const).inter (isOpen_lt
      (continuous_bicomplexProj 1).norm continuous_const)
  have hcl : closure (hyperbolicBall 0 R) = hyperbolicClosedBall 0 R := by
    refine Subset.antisymm (closure_minimal (fun Z hZ ↦ by
      simp only [mem_hyperbolicBall_iff, mem_hyperbolicClosedBall_iff, sub_zero] at hZ ⊢
      exact ⟨hZ.1.le, hZ.2.le⟩) hclosed) fun Z hZ ↦ ?_
    simp only [mem_hyperbolicClosedBall_iff, sub_zero] at hZ
    have htend : Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 1) : ℝ) : ℂ) • Z) atTop (𝓝 Z) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa using ((Complex.continuous_ofReal.tendsto _).comp h1).smul_const Z
    refine mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
    set t : ℝ := 1 - 1 / ((n : ℝ) + 1)
    simp only [mem_hyperbolicBall_iff, sub_zero]
    have ht_nn : 0 ≤ t := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
    have ht_lt : t < 1 := sub_lt_self 1 (by positivity)
    have hp : ∀ p : Fin 2, ‖bicomplexProj p ((t : ℂ) • Z)‖ < hyperbolicProj p R := fun p ↦ by
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_nn]
      exact (mul_le_mul_of_nonneg_left (by fin_cases p <;> [exact hZ.1; exact hZ.2])
        ht_nn).trans_lt ((mul_lt_iff_lt_one_left (hR.proj p)).mpr ht_lt)
    exact ⟨hp 0, hp 1⟩
  refine ⟨hcl, by rw [frontier, hcl]; exact Set.sdiff_subset, fun Z hZ ↦ ?_⟩
  rw [frontier, hcl, hopen.interior_eq]
  simp only [mem_hyperbolicDistinguishedSphere_iff, Set.mem_sdiff, mem_hyperbolicClosedBall_iff,
    mem_hyperbolicBall_iff, sub_zero] at hZ ⊢
  exact ⟨⟨hZ.1.le, hZ.2.le⟩, fun h ↦ lt_irrefl _ (hZ.1 ▸ h.1)⟩
/-- Exhaustive and mutually exclusive nine-case partition of $\Upsilon \in \mathbb{D}$. -/
theorem bicomplexUpsilon_nine_cases_partition (Υ : Hyperbolic) :
    ∃! idx : Fin 9, ![(-1 : Hyperbolic) <_h Υ, hyperbolicProj 0 Υ = -1 ∧ -1 < hyperbolicProj 1 Υ,
      -1 < hyperbolicProj 0 Υ ∧ hyperbolicProj 1 Υ = -1,
      hyperbolicProj 0 Υ = -1 ∧ hyperbolicProj 1 Υ < -1,
      hyperbolicProj 0 Υ < -1 ∧ hyperbolicProj 1 Υ = -1,
      -1 < hyperbolicProj 0 Υ ∧ hyperbolicProj 1 Υ < -1,
      hyperbolicProj 0 Υ < -1 ∧ -1 < hyperbolicProj 1 Υ, Υ = -1,
      Υ <_h (-1 : Hyperbolic)] idx := by
  have heq : Υ = -1 ↔ hyperbolicProj 0 Υ = -1 ∧ hyperbolicProj 1 Υ = -1 :=
    ⟨fun h ↦ by subst h; simp, fun ⟨h0, h1⟩ ↦ hyperbolic_ext (by simpa using h0)
      (by simpa using h1)⟩
  simp_rw [show ((-1 : Hyperbolic) <_h Υ) ↔ -1 < hyperbolicProj 0 Υ ∧ -1 < hyperbolicProj 1 Υ by
      simp,
    show (Υ <_h (-1 : Hyperbolic)) ↔ hyperbolicProj 0 Υ < -1 ∧ hyperbolicProj 1 Υ < -1 by simp,
    heq]
  rcases lt_trichotomy (-1) (hyperbolicProj 0 Υ) with h0 | h0 | h0 <;>
    rcases lt_trichotomy (-1) (hyperbolicProj 1 Υ) with h1 | h1 | h1
  · exact ⟨0, ⟨h0, h1⟩, fun i hi ↦ by fin_cases i <;> first | rfl | (dsimp at hi; linarith)⟩
  · exact ⟨2, ⟨h0, h1.symm⟩, fun i hi ↦ by fin_cases i <;> first | rfl | (dsimp at hi; linarith)⟩
  · exact ⟨5, ⟨h0, h1⟩, fun i hi ↦ by fin_cases i <;> first | rfl | (dsimp at hi; linarith)⟩
  · exact ⟨1, ⟨h0.symm, h1⟩, fun i hi ↦ by fin_cases i <;> first | rfl | (dsimp at hi; linarith)⟩
  · exact ⟨7, ⟨h0.symm, h1.symm⟩, fun i hi ↦ by
      fin_cases i <;> first | rfl | (dsimp at hi; linarith)⟩
  · exact ⟨3, ⟨h0.symm, h1⟩, fun i hi ↦ by fin_cases i <;> first | rfl | (dsimp at hi; linarith)⟩
  · exact ⟨6, ⟨h0, h1⟩, fun i hi ↦ by fin_cases i <;> first | rfl | (dsimp at hi; linarith)⟩
  · exact ⟨4, ⟨h0, h1.symm⟩, fun i hi ↦ by fin_cases i <;> first | rfl | (dsimp at hi; linarith)⟩
  · exact ⟨8, ⟨h0, h1⟩, fun i hi ↦ by fin_cases i <;> first | rfl | (dsimp at hi; linarith)⟩
section NineCases
variable {m n : ℕ} {μ : Fin m → Bicomplex} {M : Fin m → Hyperbolic}
  {ν : Fin n → Bicomplex} {N : Fin n → Hyperbolic}
private lemma comp_summable_of_zero {p : Fin 2} {Z : Bicomplex} (hZ : bicomplexProj p Z = 0) :
    Summable fun k : ℕ ↦ ‖bicomplexProj p (bicomplexFoxWrightTerm μ M ν N Z k)‖ := by
  simp only [bicomplexProj_foxWrightTerm, hZ]; rw [← summable_nat_add_iff 1]
  rw [show (fun k : ℕ ↦ ‖foxWrightTerm _ _ _ _ 0 (k + 1)‖) = fun _ ↦ 0 from
    funext fun k ↦ by simp [foxWrightTerm_def, zero_pow (Nat.succ_ne_zero k)]]
  exact summable_zero
private lemma comp_summable_of_gt (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) (hnum : BicomplexFoxWrightNumerNonPole μ M)
    (hden : BicomplexFoxWrightDenomNonPole ν N) {p : Fin 2}
    (hΥ : -1 < hyperbolicProj p (bicomplexUpsilon M N)) (Z : Bicomplex) :
    Summable fun k : ℕ ↦ ‖bicomplexProj p (bicomplexFoxWrightTerm μ M ν N Z k)‖ := by
  simp only [bicomplexProj_foxWrightTerm]
  exact summable_norm_foxWrightTerm_of_delta_pos (fun i ↦ (hM i).proj p) (fun j ↦ (hN j).proj p)
    (hnum p) (hden p) ((foxWrightDelta_pos_iff _ _).mpr (by simpa using hΥ)) _
private lemma comp_summable_of_eq (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) (hnum : BicomplexFoxWrightNumerNonPole μ M)
    (hden : BicomplexFoxWrightDenomNonPole ν N) {p : Fin 2}
    (hΥ : hyperbolicProj p (bicomplexUpsilon M N) = -1) {Z : Bicomplex}
    (hZ : ‖bicomplexProj p Z‖ < hyperbolicProj p (bicomplexCriticalRadius M N)) :
    Summable fun k : ℕ ↦ ‖bicomplexProj p (bicomplexFoxWrightTerm μ M ν N Z k)‖ := by
  simp only [bicomplexProj_foxWrightTerm]
  rw [(hyperbolicProj_bicomplexCriticalRadius hM hN).1 p] at hZ
  exact summable_norm_foxWrightTerm_of_delta_zero_of_norm_lt (fun i ↦ (hM i).proj p)
    (fun j ↦ (hN j).proj p) (hnum p) (hden p)
    ((foxWrightDelta_eq_zero_iff _ _).mpr (by simpa using hΥ)) hZ
private lemma not_summable_of_eq_gt (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) (hnum : BicomplexFoxWrightNumerNonPole μ M)
    (hden : BicomplexFoxWrightDenomNonPole ν N) {p : Fin 2}
    (hΥ : hyperbolicProj p (bicomplexUpsilon M N) = -1) {Z : Bicomplex}
    (hZ : hyperbolicProj p (bicomplexCriticalRadius M N) < ‖bicomplexProj p Z‖) :
    ¬ Summable (bicomplexFoxWrightTerm μ M ν N Z) := by
  intro hsum
  have hp : Summable fun k ↦ bicomplexProj p (bicomplexFoxWrightTerm μ M ν N Z k) := by
    fin_cases p <;> [exact (summable_bicomplex_iff.mp hsum).1;
      exact (summable_bicomplex_iff.mp hsum).2]
  simp only [bicomplexProj_foxWrightTerm] at hp
  rw [(hyperbolicProj_bicomplexCriticalRadius hM hN).1 p] at hZ
  exact not_summable_foxWrightTerm_of_delta_zero_of_norm_gt (fun i ↦ (hM i).proj p)
    (fun j ↦ (hN j).proj p) (hnum p) (hden p)
    ((foxWrightDelta_eq_zero_iff _ _).mpr (by simpa using hΥ)) hZ hp
private lemma not_summable_of_lt_ne_zero (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) (hnum : BicomplexFoxWrightNumerNonPole μ M)
    (hden : BicomplexFoxWrightDenomNonPole ν N) {p : Fin 2}
    (hΥ : hyperbolicProj p (bicomplexUpsilon M N) < -1) {Z : Bicomplex}
    (hZ : bicomplexProj p Z ≠ 0) : ¬ Summable (bicomplexFoxWrightTerm μ M ν N Z) := by
  intro hsum
  have hp : Summable fun k ↦ bicomplexProj p (bicomplexFoxWrightTerm μ M ν N Z k) := by
    fin_cases p <;> [exact (summable_bicomplex_iff.mp hsum).1;
      exact (summable_bicomplex_iff.mp hsum).2]
  simp only [bicomplexProj_foxWrightTerm] at hp
  exact not_summable_foxWrightTerm_of_delta_neg (fun i ↦ (hM i).proj p) (fun j ↦ (hN j).proj p)
    (hnum p) (hden p) ((foxWrightDelta_neg_iff _ _).mpr (by simpa using hΥ)) hZ hp
private lemma absConv_and_hasSum_of_comp {Z : Bicomplex}
    (h0 : Summable fun k ↦ ‖bicomplexProj 0 (bicomplexFoxWrightTerm μ M ν N Z k)‖)
    (h1 : Summable fun k ↦ ‖bicomplexProj 1 (bicomplexFoxWrightTerm μ M ν N Z k)‖) :
    HyperbolicAbsConvergent (bicomplexFoxWrightTerm μ M ν N Z) ∧
      HasSum (bicomplexFoxWrightTerm μ M ν N Z) (bicomplexFoxWright μ M ν N Z) :=
  let habs := (hyperbolicAbsConvergent_iff _).1.mpr ⟨h0, h1⟩
  ⟨habs, (hasSum_bicomplexFoxWrightTerm_of_summable
    ((hyperbolicAbsConvergent_iff _).2.2 habs)).1⟩
/-- When $\Upsilon >_h -1$, ${}_m\Psi_n$ converges hyperbolic absolutely on $\mathbb{BC}$. -/
theorem bicomplexFoxWright_case_i (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) (hnum : BicomplexFoxWrightNumerNonPole μ M)
    (hden : BicomplexFoxWrightDenomNonPole ν N) (hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M N)
    (Z : Bicomplex) :
    HyperbolicAbsConvergent (bicomplexFoxWrightTerm μ M ν N Z) ∧
      HasSum (bicomplexFoxWrightTerm μ M ν N Z) (bicomplexFoxWright μ M ν N Z) := by
  simp only [hyperbolicStrictLt_iff, map_neg, map_one] at hΥ
  exact absConv_and_hasSum_of_comp (comp_summable_of_gt hM hN hnum hden hΥ.1 Z)
    (comp_summable_of_gt hM hN hnum hden hΥ.2 Z)
/-- Convergence on $\mathcal{B}_1$ and divergence outside ($\Upsilon_1 = -1, \Upsilon_2 > -1$). -/
theorem bicomplexFoxWright_case_ii (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) (hnum : BicomplexFoxWrightNumerNonPole μ M)
    (hden : BicomplexFoxWrightDenomNonPole ν N)
    (hΥ0 : hyperbolicProj 0 (bicomplexUpsilon M N) = -1)
    (hΥ1 : -1 < hyperbolicProj 1 (bicomplexUpsilon M N)) :
    (∀ Z ∈ bicomplexRegionB1 (bicomplexCriticalRadius M N),
        HyperbolicAbsConvergent (bicomplexFoxWrightTerm μ M ν N Z) ∧
          HasSum (bicomplexFoxWrightTerm μ M ν N Z) (bicomplexFoxWright μ M ν N Z)) ∧
      (∀ Z : Bicomplex, hyperbolicProj 0 (bicomplexCriticalRadius M N) < ‖bicomplexProj 0 Z‖ →
        ¬ Summable (bicomplexFoxWrightTerm μ M ν N Z)) :=
  ⟨fun Z hZ ↦ absConv_and_hasSum_of_comp (comp_summable_of_eq hM hN hnum hden hΥ0 hZ)
    (comp_summable_of_gt hM hN hnum hden hΥ1 Z),
   fun _ hZ ↦ not_summable_of_eq_gt hM hN hnum hden hΥ0 hZ⟩
/-- Convergence on $\mathcal{B}_2$ and divergence outside ($\Upsilon_1 > -1, \Upsilon_2 = -1$). -/
theorem bicomplexFoxWright_case_iii (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) (hnum : BicomplexFoxWrightNumerNonPole μ M)
    (hden : BicomplexFoxWrightDenomNonPole ν N)
    (hΥ0 : -1 < hyperbolicProj 0 (bicomplexUpsilon M N))
    (hΥ1 : hyperbolicProj 1 (bicomplexUpsilon M N) = -1) :
    (∀ Z ∈ bicomplexRegionB2 (bicomplexCriticalRadius M N),
        HyperbolicAbsConvergent (bicomplexFoxWrightTerm μ M ν N Z) ∧
          HasSum (bicomplexFoxWrightTerm μ M ν N Z) (bicomplexFoxWright μ M ν N Z)) ∧
      (∀ Z : Bicomplex, hyperbolicProj 1 (bicomplexCriticalRadius M N) < ‖bicomplexProj 1 Z‖ →
        ¬ Summable (bicomplexFoxWrightTerm μ M ν N Z)) :=
  ⟨fun Z hZ ↦ absConv_and_hasSum_of_comp (comp_summable_of_gt hM hN hnum hden hΥ0 Z)
    (comp_summable_of_eq hM hN hnum hden hΥ1 hZ),
   fun _ hZ ↦ not_summable_of_eq_gt hM hN hnum hden hΥ1 hZ⟩
/-- Disk convergence on $\mathcal{B}_3$ when $\Upsilon_1 = -1$ and $\Upsilon_2 < -1$. -/
theorem bicomplexFoxWright_case_iv (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) (hnum : BicomplexFoxWrightNumerNonPole μ M)
    (hden : BicomplexFoxWrightDenomNonPole ν N)
    (hΥ0 : hyperbolicProj 0 (bicomplexUpsilon M N) = -1)
    (hΥ1 : hyperbolicProj 1 (bicomplexUpsilon M N) < -1) :
    bicomplexRegionB3 (bicomplexCriticalRadius M N) =
        bicomplexIdemDisk1 (hyperbolicProj 0 (bicomplexCriticalRadius M N) / Real.sqrt 2) ∧
      (∀ Z ∈ bicomplexRegionB3 (bicomplexCriticalRadius M N),
        HyperbolicAbsConvergent (bicomplexFoxWrightTerm μ M ν N Z) ∧
          HasSum (bicomplexFoxWrightTerm μ M ν N Z) (bicomplexFoxWright μ M ν N Z)) ∧
      (∀ Z : Bicomplex,
        (hyperbolicProj 0 (bicomplexCriticalRadius M N) < ‖bicomplexProj 0 Z‖ ∨
            bicomplexProj 1 Z ≠ 0) → ¬ Summable (bicomplexFoxWrightTerm μ M ν N Z)) :=
  ⟨bicomplexIdemDisk1_eq _, fun _ ⟨hZ0, hZ1⟩ ↦ absConv_and_hasSum_of_comp
    (comp_summable_of_eq hM hN hnum hden hΥ0 hZ0) (comp_summable_of_zero hZ1),
   fun _ hZ ↦ hZ.elim (not_summable_of_eq_gt hM hN hnum hden hΥ0)
    (not_summable_of_lt_ne_zero hM hN hnum hden hΥ1)⟩
/-- Disk convergence on $\mathcal{B}_4$ when $\Upsilon_1 < -1$ and $\Upsilon_2 = -1$. -/
theorem bicomplexFoxWright_case_v (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) (hnum : BicomplexFoxWrightNumerNonPole μ M)
    (hden : BicomplexFoxWrightDenomNonPole ν N)
    (hΥ0 : hyperbolicProj 0 (bicomplexUpsilon M N) < -1)
    (hΥ1 : hyperbolicProj 1 (bicomplexUpsilon M N) = -1) :
    bicomplexRegionB4 (bicomplexCriticalRadius M N) =
        bicomplexIdemDisk2 (hyperbolicProj 1 (bicomplexCriticalRadius M N) / Real.sqrt 2) ∧
      (∀ Z ∈ bicomplexRegionB4 (bicomplexCriticalRadius M N),
        HyperbolicAbsConvergent (bicomplexFoxWrightTerm μ M ν N Z) ∧
          HasSum (bicomplexFoxWrightTerm μ M ν N Z) (bicomplexFoxWright μ M ν N Z)) ∧
      (∀ Z : Bicomplex,
        (bicomplexProj 0 Z ≠ 0 ∨
            hyperbolicProj 1 (bicomplexCriticalRadius M N) < ‖bicomplexProj 1 Z‖) →
          ¬ Summable (bicomplexFoxWrightTerm μ M ν N Z)) :=
  ⟨bicomplexIdemDisk2_eq _, fun _ ⟨hZ0, hZ1⟩ ↦ absConv_and_hasSum_of_comp
    (comp_summable_of_zero hZ0) (comp_summable_of_eq hM hN hnum hden hΥ1 hZ1),
   fun _ hZ ↦ hZ.elim (not_summable_of_lt_ne_zero hM hN hnum hden hΥ0)
    (not_summable_of_eq_gt hM hN hnum hden hΥ1)⟩
/-- Plane convergence on $\mathcal{B}_5$ when $\Upsilon_1 > -1$ and $\Upsilon_2 < -1$. -/
theorem bicomplexFoxWright_case_vi (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) (hnum : BicomplexFoxWrightNumerNonPole μ M)
    (hden : BicomplexFoxWrightDenomNonPole ν N)
    (hΥ0 : -1 < hyperbolicProj 0 (bicomplexUpsilon M N))
    (hΥ1 : hyperbolicProj 1 (bicomplexUpsilon M N) < -1) :
    (∀ Z ∈ bicomplexRegionB5,
        HyperbolicAbsConvergent (bicomplexFoxWrightTerm μ M ν N Z) ∧
          HasSum (bicomplexFoxWrightTerm μ M ν N Z) (bicomplexFoxWright μ M ν N Z)) ∧
      (∀ Z ∉ bicomplexRegionB5, ¬ Summable (bicomplexFoxWrightTerm μ M ν N Z)) :=
  ⟨fun Z hZ1 ↦ absConv_and_hasSum_of_comp (comp_summable_of_gt hM hN hnum hden hΥ0 Z)
    (comp_summable_of_zero ((mem_bicomplexRegionB5_iff Z).mp hZ1)),
   fun Z hZ ↦ not_summable_of_lt_ne_zero hM hN hnum hden hΥ1
    (mt (mem_bicomplexRegionB5_iff Z).mpr hZ)⟩
/-- Plane convergence on $\mathcal{B}_6$ when $\Upsilon_1 < -1$ and $\Upsilon_2 > -1$. -/
theorem bicomplexFoxWright_case_vii (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) (hnum : BicomplexFoxWrightNumerNonPole μ M)
    (hden : BicomplexFoxWrightDenomNonPole ν N)
    (hΥ0 : hyperbolicProj 0 (bicomplexUpsilon M N) < -1)
    (hΥ1 : -1 < hyperbolicProj 1 (bicomplexUpsilon M N)) :
    (∀ Z ∈ bicomplexRegionB6,
        HyperbolicAbsConvergent (bicomplexFoxWrightTerm μ M ν N Z) ∧
          HasSum (bicomplexFoxWrightTerm μ M ν N Z) (bicomplexFoxWright μ M ν N Z)) ∧
      (∀ Z ∉ bicomplexRegionB6, ¬ Summable (bicomplexFoxWrightTerm μ M ν N Z)) :=
  ⟨fun Z hZ0 ↦ absConv_and_hasSum_of_comp
    (comp_summable_of_zero ((mem_bicomplexRegionB6_iff Z).mp hZ0))
    (comp_summable_of_gt hM hN hnum hden hΥ1 Z),
   fun Z hZ ↦ not_summable_of_lt_ne_zero hM hN hnum hden hΥ0
    (mt (mem_bicomplexRegionB6_iff Z).mpr hZ)⟩
/-- Ball convergence on $B_h(0, \mathcal{V})$ and exterior divergence when $\Upsilon = -1$. -/
theorem bicomplexFoxWright_case_viii (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) (hnum : BicomplexFoxWrightNumerNonPole μ M)
    (hden : BicomplexFoxWrightDenomNonPole ν N) (hΥ : bicomplexUpsilon M N = -1) :
    (∀ Z ∈ hyperbolicBall 0 (bicomplexCriticalRadius M N),
        HyperbolicAbsConvergent (bicomplexFoxWrightTerm μ M ν N Z) ∧
          HasSum (bicomplexFoxWrightTerm μ M ν N Z) (bicomplexFoxWright μ M ν N Z)) ∧
      (∀ Z ∉ closure (hyperbolicBall 0 (bicomplexCriticalRadius M N)),
        ¬ Summable (bicomplexFoxWrightTerm μ M ν N Z)) := by
  refine ⟨fun Z hZ ↦ ?_, fun Z hZ ↦ ?_⟩
  · simp only [mem_hyperbolicBall_iff, sub_zero] at hZ
    exact absConv_and_hasSum_of_comp (comp_summable_of_eq hM hN hnum hden (by simp [hΥ]) hZ.1)
      (comp_summable_of_eq hM hN hnum hden (by simp [hΥ]) hZ.2)
  · rw [(closure_hyperbolicBall_zero_eq (hyperbolicProj_bicomplexCriticalRadius hM hN).2).1,
      mem_hyperbolicClosedBall_iff, sub_zero, not_and_or, not_le, not_le] at hZ
    exact hZ.elim (not_summable_of_eq_gt hM hN hnum hden (by simp [hΥ]))
      (not_summable_of_eq_gt hM hN hnum hden (by simp [hΥ]))
/-- Closed-ball uniform absolute convergence when $\Upsilon = -1$ under boundary condition. -/
theorem bicomplexFoxWright_case_viii_boundary (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) (hnum : BicomplexFoxWrightNumerNonPole μ M)
    (hden : BicomplexFoxWrightDenomNonPole ν N) (hΥ : bicomplexUpsilon M N = -1)
    (hΛ : (1 : ℝ) / 2 < (bicomplexComplexRe (bicomplexLambda μ ν)).re -
      |(bicomplexComplexIm (bicomplexLambda μ ν)).im|) :
    HyperbolicUniformAbsConvergentOn (bicomplexFoxWrightTerm μ M ν N)
        (hyperbolicClosedBall 0 (bicomplexCriticalRadius M N)) ∧
      HyperbolicUniformAbsConvergentOn (bicomplexFoxWrightTerm μ M ν N)
        (frontier (hyperbolicBall 0 (bicomplexCriticalRadius M N))) ∧
      HyperbolicUniformAbsConvergentOn (bicomplexFoxWrightTerm μ M ν N)
        (hyperbolicDistinguishedSphere 0 (bicomplexCriticalRadius M N)) ∧
      TendstoUniformlyOn
        (fun K : ℕ ↦ fun Z : Bicomplex ↦ ∑ k ∈ Finset.range K, bicomplexFoxWrightTerm μ M ν N Z k)
        (bicomplexFoxWright μ M ν N) atTop
        (hyperbolicClosedBall 0 (bicomplexCriticalRadius M N)) := by
  obtain ⟨hl0, hl1⟩ := (bicomplexLambda_boundary_iff (bicomplexLambda μ ν)).2.2.mp hΛ
  rw [bicomplexProj_bicomplexLambda 0] at hl0; rw [bicomplexProj_bicomplexLambda 1] at hl1
  have hΔ : ∀ p : Fin 2, foxWrightDelta (fun i ↦ hyperbolicProj p (M i))
      (fun j ↦ hyperbolicProj p (N j)) = 0 := fun p ↦
    (foxWrightDelta_eq_zero_iff _ _).mpr (by simp [← hyperbolicProj_bicomplexUpsilon, hΥ])
  obtain ⟨u₀, hu₀, hb₀⟩ := exists_summable_bound_foxWrightTerm_of_delta_zero_closedBall
    (fun i ↦ (hM i).proj 0) (fun j ↦ (hN j).proj 0) (hnum 0) (hden 0) (hΔ 0) hl0
  obtain ⟨u₁, hu₁, hb₁⟩ := exists_summable_bound_foxWrightTerm_of_delta_zero_closedBall
    (fun i ↦ (hM i).proj 1) (fun j ↦ (hN j).proj 1) (hnum 1) (hden 1) (hΔ 1) hl1
  have hrad := (hyperbolicProj_bicomplexCriticalRadius hM hN).1
  have hrad_pos := (hyperbolicProj_bicomplexCriticalRadius hM hN).2
  have hunif : HyperbolicUniformAbsConvergentOn (bicomplexFoxWrightTerm μ M ν N)
      (hyperbolicClosedBall 0 (bicomplexCriticalRadius M N)) := by
    rw [hyperbolicUniformAbsConvergentOn_iff]
    refine ⟨fun k ↦ hyperbolicOfIdem (u₀ k) (u₁ k), fun k ↦ ?_, fun p ↦ ?_, fun Z hZ k ↦ ?_⟩
    · have h0_le (p : Fin 2) : ‖(0 : ℂ)‖ ≤ foxWrightRadius (fun i ↦ hyperbolicProj p (M i))
          (fun j ↦ hyperbolicProj p (N j)) := by
        rw [norm_zero, ← hrad p]; exact (hrad_pos.proj p).le
      rw [hyperbolic_le_iff_two]
      exact ⟨by simpa using (norm_nonneg _).trans (hb₀ 0 (h0_le 0) k),
        by simpa using (norm_nonneg _).trans (hb₁ 0 (h0_le 1) k)⟩
    · fin_cases p <;> [simpa using hu₀; simpa using hu₁]
    · simp only [mem_hyperbolicClosedBall_iff, sub_zero, hrad 0, hrad 1] at hZ
      rw [hyperbolic_le_iff_two]
      simpa [Multicomplex.projPerplex_mplexNorm] using ⟨hb₀ _ hZ.1 k, hb₁ _ hZ.2 k⟩
  have hcl := closure_hyperbolicBall_zero_eq hrad_pos
  have hmono : ∀ {T : Set Bicomplex}, T ⊆ hyperbolicClosedBall 0 (bicomplexCriticalRadius M N) →
      HyperbolicUniformAbsConvergentOn (bicomplexFoxWrightTerm μ M ν N) T := fun hsub ↦ by
    obtain ⟨𝓜, h1, h2, h3⟩ := (hyperbolicUniformAbsConvergentOn_iff _ _).mp hunif
    exact (hyperbolicUniformAbsConvergentOn_iff _ _).mpr ⟨𝓜, h1, h2, fun Z hZ ↦ h3 Z (hsub hZ)⟩
  obtain ⟨hpt, htend⟩ := tendstoUniformlyOn_of_hyperbolicUniformAbsConvergentOn hunif
  refine ⟨hunif, hmono hcl.2.1, hmono (hcl.2.2.trans hcl.2.1), htend.congr_right fun Z hZ ↦ ?_⟩
  exact (hasSum_bicomplexFoxWrightTerm_of_summable ((hyperbolicAbsConvergent_iff _).2.2 (hpt Z
    hZ))).2.symm
/-- Divergence on $\mathbb{BC} \setminus \{0\}$ and convergence at $0$ when $\Upsilon <_h -1$. -/
theorem bicomplexFoxWright_case_ix (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) (hnum : BicomplexFoxWrightNumerNonPole μ M)
    (hden : BicomplexFoxWrightDenomNonPole ν N)
    (hΥ : bicomplexUpsilon M N <_h (-1 : Hyperbolic)) :
    (∀ Z : Bicomplex, Z ≠ 0 → ¬ Summable (bicomplexFoxWrightTerm μ M ν N Z)) ∧
      HyperbolicAbsConvergent (bicomplexFoxWrightTerm μ M ν N 0) := by
  simp only [hyperbolicStrictLt_iff, map_neg, map_one] at hΥ
  refine ⟨fun Z hZ ↦ ?_, (hyperbolicAbsConvergent_iff _).1.mpr ⟨comp_summable_of_zero (map_zero
    _), comp_summable_of_zero (map_zero _)⟩⟩
  by_cases h0 : bicomplexProj 0 Z = 0
  · exact not_summable_of_lt_ne_zero hM hN hnum hden hΥ.2 fun h1 ↦
      hZ (bicomplex_ext (by simpa using h0) (by simpa using h1))
  · exact not_summable_of_lt_ne_zero hM hN hnum hden hΥ.1 h0
end NineCases

end Papers.arxiv_2602_23764
