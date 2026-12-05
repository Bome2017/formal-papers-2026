module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daozhi Han, Nan Jiang, Jonah H. Nissan,
   Sayantan Sarkar, "A family of second order, linear, unconditionally stable methods for the
   Cahn-Hilliard-Navier-Stokes equations", arXiv:2608.26046, https://arxiv.org/abs/2608.26046.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26046.WeakStepIdentities

/-!
# Weak Sobolev Unconditional Long-Time Stability

Formalizes the weak Sobolev variational energy-stability proof from `arXiv:2608.26046`
(`CHNS_final.tex`, Section `\label{uncon_stab}`, Theorem
`\label{main-th}`) on any bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$
($1 \le d \le 3$) with $\phi^k, \mu^k \in W^{1,2}(\Omega)$, $q^k \in L^2(\Omega)$, and
$u^k \in V(\Omega) = \mathrm{solenoidalH10Submodule}\,\Omega$:
- weak telescoping sum `\eqref{cpf7}` over $1 \le n \le N - 1$ built on the step-level energy
  identities in `WeakStepIdentities.lean`;
- weak unconditional long-time stability theorem `unconditional_stability_weak`.

## Main declarations

- **Telescoping & main weak stability theorem (`\eqref{cpf7}`)**:
  `weak_telescoping_cpf7`, `unconditional_stability_weak`.

## Source correspondence

- `CHNS_final.tex` (Section `\label{uncon_stab}`):
  - Weak telescoping energy equality `\eqref{cpf7}`: `weak_telescoping_cpf7`.
  - Weak Sobolev formulation of Theorem `\label{main-th}`: `unconditional_stability_weak`.

## Formalization Notes

None (note that Lemma `\label{lm:G-form}` non-negativity of the $G$-norm, correcting the remark on
line 276 of `CHNS_final.tex`, is established in `DiscreteOperators.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_26046

open InnerProductSpace MeasureTheory Set TauCeti TopologicalSpace
open scoped RealInnerProductSpace

section WeakStability

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma tel_succ_alg
    {gNext gCurr gZero lam η cf s1 d1 s2 d2 s3 d3 dt nu s4 d4 M s5 d5 : ℝ}
    (hstep : (gNext - gCurr) + ((lam / 4) * (cf * d1) +
      (lam * η ^ 2 / 8) * (cf * d2) + (1 / 4 : ℝ) * (cf * d3) +
      dt * nu * d4 + dt * M * d5) = 0)
    (him : gCurr + (lam / 4) * (cf * s1) + (lam * η ^ 2 / 8) * (cf * s2) +
      (1 / 4 : ℝ) * (cf * s3) + dt * nu * s4 + dt * M * s5 = gZero) :
    gNext + (lam / 4) * (cf * (s1 + d1)) + (lam * η ^ 2 / 8) * (cf * (s2 + d2)) +
      (1 / 4 : ℝ) * (cf * (s3 + d3)) + dt * nu * (s4 + d4) + dt * M * (s5 + d5) = gZero := by
  linarith

/-- **Weak telescoping energy identity `\eqref{cpf7}`**: summing `weak_step_identity_cpf6` over
$1 \le n \le N - 1$ for any $N \ge 1$. -/
theorem weak_telescoping_cpf7
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {Δt θ ν ε M lam η : ℝ} {φ μ : ℕ → W1p volume Ω 2}
    {q : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω} {N : ℕ}
    (hs : IsChnsSchemeWeak hd1 hd3 hΩ Δt θ ν ε M lam η φ μ q u N)
    (hΔt : Δt ≠ 0) (hν : ν ≠ 0) (hη : η ≠ 0) (hN : 1 ≤ N) :
    weakInitialPairEnergyG θ ν ε lam η (φ (N - 1)) (φ N) (q (N - 1)) (q N)
        (u (N - 1)) (u N) +
      (lam / 4) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
        ‖W1p.gradient (φ (n + 1)) - (2 : ℝ) • W1p.gradient (φ n) +
          W1p.gradient (φ (n - 1))‖ ^ 2) +
      (lam * η ^ 2 / 8) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
        ‖q (n + 1) - (2 : ℝ) • q n + q (n - 1)‖ ^ 2) +
      (1 / 4 : ℝ) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
        weakVelocitySecondDiffNormSq (u (n - 1)) (u n) (u (n + 1))) +
      Δt * ν * ∑ n ∈ Finset.Ico 1 N, weakVelocityInterpGradNormSq θ ν ε u n +
      Δt * M * ∑ n ∈ Finset.Ico 1 N, ‖W1p.gradient (extrapOpSeq θ μ n)‖ ^ 2 =
      weakInitialPairEnergyG θ ν ε lam η (φ 0) (φ 1) (q 0) (q 1) (u 0) (u 1) := by
  revert hs
  induction N, hN using Nat.le_induction with
  | base => intro _; simp
  | succ m hm ih =>
    intro hs
    have hs_m : IsChnsSchemeWeak hd1 hd3 hΩ Δt θ ν ε M lam η φ μ q u m := by
      rw [IsChnsSchemeWeak_def] at hs ⊢
      exact fun n hn ↦ hs n (Finset.Ico_subset_Ico_right (by omega) hn)
    have hstep :=
      weak_step_identity_cpf6 hs hΔt hν hη (Finset.mem_Ico.mpr ⟨hm, Nat.lt_succ_self m⟩)
    have him := ih hs_m
    rw [Nat.add_sub_cancel, Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm,
      Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm]
    exact tel_succ_alg hstep him

private lemma rescale_stability_ineq
    {EN d1 d2 d3 d4 d5 r E0 G1 lam η cf dt nu M th : ℝ} (hden : 2 * th + 1 ≠ 0)
    (hind : EN + (4 / (2 * th + 1)) * ((lam / 4) * (cf * d1) +
      (lam * η ^ 2 / 8) * (cf * d2) + (1 / 4 : ℝ) * (cf * d3) +
      dt * nu * d4 + dt * M * d5) ≤ r * E0 + 2 * (1 - r) * G1) :
    EN + (lam / (2 * th + 1)) * (cf * d1) +
      (lam * η ^ 2 / (2 * (2 * th + 1))) * (cf * d2) +
      (1 / (2 * th + 1)) * (cf * d3) +
      (4 * dt * nu / (2 * th + 1)) * d4 +
      (4 * dt * M / (2 * th + 1)) * d5 ≤
      r * E0 + 2 * (1 - r) * G1 := by
  have h1 : (4 / (2 * th + 1)) * ((lam / 4) * (cf * d1)) =
      (lam / (2 * th + 1)) * (cf * d1) := by field_simp [hden]
  have h2 : (4 / (2 * th + 1)) * ((lam * η ^ 2 / 8) * (cf * d2)) =
      (lam * η ^ 2 / (2 * (2 * th + 1))) * (cf * d2) := by field_simp [hden]; ring
  have h3 : (4 / (2 * th + 1)) * ((1 / 4 : ℝ) * (cf * d3)) =
      (1 / (2 * th + 1)) * (cf * d3) := by field_simp [hden]
  have h4 : (4 / (2 * th + 1)) * (dt * nu * d4) =
      (4 * dt * nu / (2 * th + 1)) * d4 := by field_simp [hden]
  have h5 : (4 / (2 * th + 1)) * (dt * M * d5) =
      (4 * dt * M / (2 * th + 1)) * d5 := by field_simp [hden]
  linarith

private lemma finite_horizon_energy_stability
    {E Gpair D1 D2 D3 D4 D5 : ℕ → ℝ} {N : ℕ}
    {Δt θ ν ε M lam η : ℝ}
    (hN : 2 ≤ N) (hΔt : 0 < Δt) (hθ1 : 1 / 2 < θ) (hε : 0 ≤ ε)
    (hν : 0 < ν) (hM : 0 < M) (hlam : 0 < lam)
    (hD1_nn : ∀ n, 0 ≤ D1 n) (hD2_nn : ∀ n, 0 ≤ D2 n)
    (hD3_nn : ∀ n, 0 ≤ D3 n) (hD4_nn : ∀ n, 0 ≤ D4 n) (hD5_nn : ∀ n, 0 ≤ D5 n)
    (hE_nn : ∀ k ≤ N, 0 ≤ E k) (hGpairN_nn : 0 ≤ Gpair N)
    (hEG_raw : ∀ n, 1 ≤ n → n ≤ N →
      (2 * θ + 1) / 4 * E n - (2 * θ - 1) / 4 * E (n - 1) ≤ Gpair n)
    (hstep_raw : ∀ n ∈ Finset.Ico 1 N,
      (Gpair (n + 1) - Gpair n) +
        ((lam / 4) * (coeffF θ ν ε * D1 n) +
          (lam * η ^ 2 / 8) * (coeffF θ ν ε * D2 n) +
          (1 / 4 : ℝ) * (coeffF θ ν ε * D3 n) +
          Δt * ν * D4 n + Δt * M * D5 n) = 0)
    (htel_raw :
      Gpair N +
        (lam / 4) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N, D1 n) +
        (lam * η ^ 2 / 8) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N, D2 n) +
        (1 / 4 : ℝ) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N, D3 n) +
        Δt * ν * ∑ n ∈ Finset.Ico 1 N, D4 n +
        Δt * M * ∑ n ∈ Finset.Ico 1 N, D5 n = Gpair 1) :
    E N +
      (lam / (2 * θ + 1)) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N, D1 n) +
      (lam * η ^ 2 / (2 * (2 * θ + 1))) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N, D2 n) +
      (1 / (2 * θ + 1)) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N, D3 n) +
      (4 * Δt * ν / (2 * θ + 1)) * ∑ n ∈ Finset.Ico 1 N, D4 n +
      (4 * Δt * M / (2 * θ + 1)) * ∑ n ∈ Finset.Ico 1 N, D5 n ≤
      ((2 * θ - 1) / (2 * θ + 1)) ^ N * E 0 +
      2 * (1 - ((2 * θ - 1) / (2 * θ + 1)) ^ N) * Gpair 1 := by
  have hden_pos : 0 < 2 * θ + 1 := by linarith
  let E_ext : ℕ → ℝ := fun k ↦ if k ≤ N then E k else 0
  let Dstep : ℕ → ℝ := fun n ↦
    if n < N then
      (lam / 4) * (coeffF θ ν ε * D1 n) +
      (lam * η ^ 2 / 8) * (coeffF θ ν ε * D2 n) +
      (1 / 4 : ℝ) * (coeffF θ ν ε * D3 n) +
      Δt * ν * D4 n + Δt * M * D5 n
    else 0
  let G_ext : ℕ → ℝ := fun k ↦
    if k ≤ N then Gpair k else Gpair 1 - ∑ n ∈ Finset.Ico 1 k, Dstep n
  have hD_nn : ∀ n ≥ 1, 0 ≤ Dstep n := fun n _ ↦ by
    dsimp only [Dstep]
    split_ifs with hnN
    · have hcF := coeffF_nonneg hθ1.le hε hν
      have ht1 : 0 ≤ (lam / 4) * (coeffF θ ν ε * D1 n) :=
        mul_nonneg (by positivity) (mul_nonneg hcF (hD1_nn n))
      have ht2 : 0 ≤ (lam * η ^ 2 / 8) * (coeffF θ ν ε * D2 n) :=
        mul_nonneg (by positivity) (mul_nonneg hcF (hD2_nn n))
      have ht3 : 0 ≤ (1 / 4 : ℝ) * (coeffF θ ν ε * D3 n) :=
        mul_nonneg (by positivity) (mul_nonneg hcF (hD3_nn n))
      have ht4 : 0 ≤ Δt * ν * D4 n := mul_nonneg (by positivity) (hD4_nn n)
      have ht5 : 0 ≤ Δt * M * D5 n := mul_nonneg (by positivity) (hD5_nn n)
      linarith
    · exact le_rfl
  have hsum_eq : ∑ n ∈ Finset.Ico 1 N, Dstep n =
      (lam / 4) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N, D1 n) +
      (lam * η ^ 2 / 8) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N, D2 n) +
      (1 / 4 : ℝ) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N, D3 n) +
      Δt * ν * ∑ n ∈ Finset.Ico 1 N, D4 n +
      Δt * M * ∑ n ∈ Finset.Ico 1 N, D5 n := by
    have hcongr : ∑ n ∈ Finset.Ico 1 N, Dstep n =
        ∑ n ∈ Finset.Ico 1 N,
          ((lam / 4) * (coeffF θ ν ε * D1 n) +
          (lam * η ^ 2 / 8) * (coeffF θ ν ε * D2 n) +
          (1 / 4 : ℝ) * (coeffF θ ν ε * D3 n) +
          Δt * ν * D4 n + Δt * M * D5 n) :=
      Finset.sum_congr rfl fun n hn ↦ by
        simp only [Dstep, (Finset.mem_Ico.mp hn).2, ↓reduceIte]
    rw [hcongr]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have htel_N : Gpair N + ∑ n ∈ Finset.Ico 1 N, Dstep n = Gpair 1 := by linarith
  have hGD : ∀ n ≥ 1, G_ext (n + 1) - G_ext n + Dstep n = 0 := fun n hn1 ↦ by
    by_cases hn_lt : n < N
    · have h1 : n + 1 ≤ N := by omega
      have h2 : n ≤ N := by omega
      have hstep := hstep_raw n (Finset.mem_Ico.mpr ⟨hn1, hn_lt⟩)
      dsimp only [G_ext, Dstep]
      simp only [h1, h2, hn_lt, ↓reduceIte]
      exact hstep
    · by_cases hn_eq : n = N
      · subst n
        dsimp only [G_ext, Dstep]
        simp only [Nat.not_add_one_le_self, le_rfl, lt_self_iff_false, ↓reduceIte,
          Finset.sum_Ico_succ_top (by omega : 1 ≤ N)]
        linarith
      · dsimp only [G_ext, Dstep]
        have h1 : ¬(n + 1 ≤ N) := by omega
        have h2 : ¬(n ≤ N) := by omega
        simp only [h1, h2, hn_lt, ↓reduceIte, Finset.sum_Ico_succ_top hn1]
        ring
  have hEG : ∀ n ≥ 1, (2 * θ + 1) / 4 * E_ext n - (2 * θ - 1) / 4 * E_ext (n - 1) ≤ G_ext n :=
    fun n hn1 ↦ by
      by_cases hnN : n ≤ N
      · have hnm1 : n - 1 ≤ N := by omega
        dsimp only [E_ext, G_ext]
        simp only [hnN, hnm1, ↓reduceIte]
        exact hEG_raw n hn1 hnN
      · have hGn_eq : G_ext n = Gpair N := by
          have hsum_cut : ∑ j ∈ Finset.Ico 1 n, Dstep j = ∑ j ∈ Finset.Ico 1 N, Dstep j := by
            symm
            refine Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) fun j hj hjn ↦ ?_
            rw [Finset.mem_Ico] at hj hjn
            have hnotlt : ¬j < N := by omega
            dsimp only [Dstep]
            simp only [hnotlt, ↓reduceIte]
          dsimp only [G_ext]
          simp only [hnN, ↓reduceIte, hsum_cut]
          linarith
        have hE_prev_nn : 0 ≤ E_ext (n - 1) := by
          dsimp only [E_ext]
          split_ifs with hle
          · exact hE_nn (n - 1) hle
          · exact le_rfl
        dsimp only [E_ext]
        simp only [hnN, ↓reduceIte, hGn_eq]
        have hcoef_nn : 0 ≤ (2 * θ - 1) / 4 := by linarith
        nlinarith
  have hind := energy_stability_induction hθ1 hD_nn hEG hGD (by omega : 1 ≤ N)
  dsimp only [E_ext, G_ext] at hind
  simp only [le_rfl, Nat.zero_le N, (by omega : 1 ≤ N), ↓reduceIte] at hind
  rw [hsum_eq] at hind
  exact rescale_stability_ineq hden_pos.ne' hind

private lemma weak_E_nonneg
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {lam η : ℝ} (hlam : 0 ≤ lam)
    (φ : W1p volume Ω 2)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : TauCeti.PDE.solenoidalH10Submodule Ω) :
    0 ≤ weakSpatialEnergy lam η φ q u := by
  rw [weakSpatialEnergy_def]
  have hw : 0 ≤ lam * η ^ 2 / 2 := by positivity
  exact add_nonneg
    (add_nonneg (mul_nonneg hlam (sq_nonneg _)) (mul_nonneg hw (sq_nonneg _)))
    (sq_nonneg _)

private lemma weak_G_nonneg
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {θ ν ε lam η : ℝ} (hθ1 : 1 / 2 < θ) (hε : 0 ≤ ε) (hν : 0 < ν) (hlam : 0 ≤ lam)
    (φ₀ φ₁ : W1p volume Ω 2)
    (q₀ q₁ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u₀ u₁ : TauCeti.PDE.solenoidalH10Submodule Ω) :
    0 ≤ weakInitialPairEnergyG θ ν ε lam η φ₀ φ₁ q₀ q₁ u₀ u₁ := by
  rw [weakInitialPairEnergyG_def]
  have h1 := gNormSq_matG2_nonneg hθ1 hε hν ![W1p.gradient φ₁, W1p.gradient φ₀]
  have h2 := gNormSq_matG2_nonneg hθ1 hε hν ![q₁, q₀]
  have h3 := gNormSq_matG2_nonneg hθ1 hε hν
    ![TauCeti.PDE.sobolevH10VecValueL (u₁ : TauCeti.PDE.SobolevH10Vec Ω),
      TauCeti.PDE.sobolevH10VecValueL (u₀ : TauCeti.PDE.SobolevH10Vec Ω)]
  have hw : 0 ≤ lam * η ^ 2 / 2 := by positivity
  exact add_nonneg (add_nonneg (mul_nonneg hlam h1) (mul_nonneg hw h2)) h3

private lemma eg_rearrange_alg {c1 c2 lam w a1 b1 c1' a0 b0 c0 : ℝ} :
    c1 * (lam * a1 + w * b1 + c1') - c2 * (lam * a0 + w * b0 + c0) =
      lam * (c1 * a1 - c2 * a0) + w * (c1 * b1 - c2 * b0) + (c1 * c1' - c2 * c0) := by
  ring

private lemma weak_EG_lower_bound
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {θ ν ε lam η : ℝ} (hθ1 : 1 / 2 ≤ θ) (hε : 0 ≤ ε) (hν : 0 < ν) (hlam : 0 ≤ lam)
    (φ₀ φ₁ : W1p volume Ω 2)
    (q₀ q₁ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u₀ u₁ : TauCeti.PDE.solenoidalH10Submodule Ω) :
    (2 * θ + 1) / 4 * weakSpatialEnergy lam η φ₁ q₁ u₁ -
      (2 * θ - 1) / 4 * weakSpatialEnergy lam η φ₀ q₀ u₀ ≤
      weakInitialPairEnergyG θ ν ε lam η φ₀ φ₁ q₀ q₁ u₀ u₁ := by
  rw [weakSpatialEnergy_def, weakSpatialEnergy_def, eg_rearrange_alg, weakInitialPairEnergyG_def]
  exact add_le_add
    (add_le_add
      (mul_le_mul_of_nonneg_left (lm_G_form_eq_and_ge hθ1 hε hν _ _).2 hlam)
      (mul_le_mul_of_nonneg_left (lm_G_form_eq_and_ge hθ1 hε hν _ _).2 (by positivity)))
    (lm_G_form_eq_and_ge hθ1 hε hν _ _).2

/-- **Theorem `\label{main-th}` (Unconditional long-time energy stability — weak Sobolev
formulation)**: for any bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ ($1 \le d \le 3$),
any step count $N \ge 2$, and parameters $\Delta t > 0$, $\theta > 1/2$ (in particular
$\theta \in (1/2, 1]$), $\varepsilon \ge 0$, $\nu > 0$, $M > 0$, $\lambda > 0$, $\eta \ne 0$,
every weak Sobolev solution trajectory of Algorithm `\label{Algo-CHNS}` satisfies
Theorem `\label{main-th}` in Hilbert Sobolev norms. -/
theorem unconditional_stability_weak
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {Δt θ ν ε M lam η : ℝ} {φ μ : ℕ → W1p volume Ω 2}
    {q : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω} {N : ℕ}
    (hs : IsChnsSchemeWeak hd1 hd3 hΩ Δt θ ν ε M lam η φ μ q u N)
    (hN : 2 ≤ N) (hΔt : 0 < Δt) (hθ1 : 1 / 2 < θ)
    (hε : 0 ≤ ε) (hν : 0 < ν) (hM : 0 < M) (hlam : 0 < lam) (hη : η ≠ 0) :
    weakSpatialEnergy lam η (φ N) (q N) (u N) +
      (lam / (2 * θ + 1)) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
        ‖W1p.gradient (φ (n + 1)) - (2 : ℝ) • W1p.gradient (φ n) +
          W1p.gradient (φ (n - 1))‖ ^ 2) +
      (lam * η ^ 2 / (2 * (2 * θ + 1))) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
        ‖q (n + 1) - (2 : ℝ) • q n + q (n - 1)‖ ^ 2) +
      (1 / (2 * θ + 1)) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
        weakVelocitySecondDiffNormSq (u (n - 1)) (u n) (u (n + 1))) +
      (4 * Δt * ν / (2 * θ + 1)) * ∑ n ∈ Finset.Ico 1 N, weakVelocityInterpGradNormSq θ ν ε u n +
      (4 * Δt * M / (2 * θ + 1)) * ∑ n ∈ Finset.Ico 1 N, ‖W1p.gradient (extrapOpSeq θ μ n)‖ ^ 2 ≤
      ((2 * θ - 1) / (2 * θ + 1)) ^ N * weakSpatialEnergy lam η (φ 0) (q 0) (u 0) +
      2 * (1 - ((2 * θ - 1) / (2 * θ + 1)) ^ N) *
        weakInitialPairEnergyG θ ν ε lam η (φ 0) (φ 1) (q 0) (q 1) (u 0) (u 1) := by
  have htel0 :
      weakInitialPairEnergyG θ ν ε lam η (φ (N - 1)) (φ N) (q (N - 1)) (q N) (u (N - 1)) (u N) +
        (lam / 4) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
          ‖W1p.gradient (φ (n + 1)) - (2 : ℝ) • W1p.gradient (φ n) +
            W1p.gradient (φ (n - 1))‖ ^ 2) +
        (lam * η ^ 2 / 8) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
          ‖q (n + 1) - (2 : ℝ) • q n + q (n - 1)‖ ^ 2) +
        (1 / 4 : ℝ) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
          weakVelocitySecondDiffNormSq (u (n - 1)) (u n) (u (n + 1))) +
        Δt * ν * ∑ n ∈ Finset.Ico 1 N, weakVelocityInterpGradNormSq θ ν ε u n +
        Δt * M * ∑ n ∈ Finset.Ico 1 N, ‖W1p.gradient (extrapOpSeq θ μ n)‖ ^ 2 =
        weakInitialPairEnergyG θ ν ε lam η (φ 0) (φ 1) (q 0) (q 1) (u 0) (u 1) :=
    weak_telescoping_cpf7 hs hΔt.ne' hν.ne' hη (by omega : 1 ≤ N)
  let Gpair : ℕ → ℝ := fun k ↦ if k = 1 then
      weakInitialPairEnergyG θ ν ε lam η (φ 0) (φ 1) (q 0) (q 1) (u 0) (u 1)
    else
      weakInitialPairEnergyG θ ν ε lam η (φ (k - 1)) (φ k) (q (k - 1)) (q k) (u (k - 1)) (u k)
  have hG_eq : ∀ k ≥ 1, Gpair k = weakInitialPairEnergyG θ ν ε lam η
      (φ (k - 1)) (φ k) (q (k - 1)) (q k) (u (k - 1)) (u k) := fun k hk ↦ by
    dsimp only [Gpair]
    split_ifs with hk1
    · subst hk1; rfl
    · rfl
  have hG_succ : ∀ n, Gpair (n + 1) = weakInitialPairEnergyG θ ν ε lam η
      (φ n) (φ (n + 1)) (q n) (q (n + 1)) (u n) (u (n + 1)) := fun n ↦ by
    rw [hG_eq (n + 1) (by omega), Nat.add_sub_cancel]
  have hG_one : Gpair 1 = weakInitialPairEnergyG θ ν ε lam η
      (φ 0) (φ 1) (q 0) (q 1) (u 0) (u 1) := by
    dsimp only [Gpair]; simp only [ite_true]
  have hG_N : Gpair N = weakInitialPairEnergyG θ ν ε lam η
      (φ (N - 1)) (φ N) (q (N - 1)) (q N) (u (N - 1)) (u N) := by
    dsimp only [Gpair]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  refine (finite_horizon_energy_stability
    (E := fun k ↦ weakSpatialEnergy lam η (φ k) (q k) (u k))
    (Gpair := Gpair)
    (D1 := fun n ↦ ‖W1p.gradient (φ (n + 1)) - (2 : ℝ) • W1p.gradient (φ n) +
      W1p.gradient (φ (n - 1))‖ ^ 2)
    (D2 := fun n ↦ ‖q (n + 1) - (2 : ℝ) • q n + q (n - 1)‖ ^ 2)
    (D3 := fun n ↦ weakVelocitySecondDiffNormSq (u (n - 1)) (u n) (u (n + 1)))
    (D4 := fun n ↦ weakVelocityInterpGradNormSq θ ν ε u n)
    (D5 := fun n ↦ ‖W1p.gradient (extrapOpSeq θ μ n)‖ ^ 2)
    hN hΔt hθ1 hε hν hM hlam
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
    (fun n ↦ by rw [weakVelocitySecondDiffNormSq_def]; exact sq_nonneg _)
    (fun n ↦ by rw [weakVelocityInterpGradNormSq_def]; exact sq_nonneg _)
    (fun _ ↦ sq_nonneg _)
    (fun k _ ↦ weak_E_nonneg hlam.le (φ k) (q k) (u k))
    (by rw [hG_N]; exact weak_G_nonneg hθ1 hε hν hlam.le _ _ _ _ _ _)
    (fun n hn1 _ ↦ by
      rw [hG_eq n hn1]
      exact weak_EG_lower_bound hθ1.le hε hν hlam.le _ _ _ _ _ _)
    (fun n hn ↦ by
      have hn1 := (Finset.mem_Ico.mp hn).1
      rw [hG_succ n, hG_eq n hn1]
      exact weak_step_identity_cpf6 hs hΔt.ne' hν.ne' hη hn)
    (by rw [hG_N, hG_one]; exact htel0)).trans_eq (by rw [hG_one])

end WeakStability

end Papers.arxiv_2608_26046

end
