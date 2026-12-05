module

/-
Source paper attribution (adapted work):
* Authors: Evagoras Stylianou, Holger Boche
* Title: Bounds for Pure Disjoint (r, δ)-Quantum Locally Recoverable Codes
* Source: arXiv:2608.10922 (v1), https://arxiv.org/abs/2608.10922
* Copyright: Copyright © 2026 Evagoras Stylianou, Holger Boche. Retained under CC BY 4.0.
* License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
* Disclaimer of warranties: Provided "as-is" without warranty of any kind; see Section 5
  of the CC BY 4.0 legal code.
* Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the
  source preprint above.
* Non-endorsement: The authors and attribution parties do not endorse this adaptation.
-/

public import Papers.arxiv_2608_10922.Defs

/-!
# Local and Global Knill–Laflamme Conditions for Disjoint qLRCs

This module formalizes Section III (*KL Conditions for Disjoint qLRCs*) of `arXiv:2608.10922v1`
under standard Lean axioms, together with the general Knill–Laflamme condition, Weyl–Heisenberg
subset expansions, replacement channels, and the exact operational equivalence between Definition 2
(`IsDisjointQuantumLRC`) and local minimum distance (`HasLocalDistanceAtLeast`).

## Main definitions and theorems

* `Papers.arxiv_2608_10922.replacementKraus`: complete state-replacement Kraus family.
* `Papers.arxiv_2608_10922.local_kl_projector_iff_onb`,
  `Papers.arxiv_2608_10922.local_kl_condition`: Theorem 1, local KL
  characterization on block $J_\ell$.
* `Papers.arxiv_2608_10922.kl_condition`: general Knill–Laflamme theorem.
* `Papers.arxiv_2608_10922.blockSubsetLift_eq_sum_errorBasisOp`,
  `Papers.arxiv_2608_10922.subsetLift_block_eq_sum_blockBasisOp`: Weyl–Heisenberg expansions.
* `Papers.arxiv_2608_10922.isErasureCorrectable_iff_forall_detectable`: erasure correctability
  iff KL detectability of Weyl–Heisenberg basis operators supported in $S$.
* `Papers.arxiv_2608_10922.isDisjointQuantumLRC_uniformBlock_iff_hasLocalDistanceAtLeast`:
  exact bridge between `IsDisjointQuantumLRC` on uniform blocks and `HasLocalDistanceAtLeast`.
* `Papers.arxiv_2608_10922.detectable_errorBasisOp_of_mem_correctablePatterns`: local-plus-global
  KL detectability on $\mathcal{T}_{d,\delta}$.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_10922

open Finset Matrix
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### 1. Theorem 1 (Local KL Condition) and General Knill–Laflamme Theorem -/

/-- Equivalence between the local projector form and the local ONB form of the local
Knill–Laflamme condition in Theorem 1:
$$P_\ell (K_a^{(\ell)})^\dagger K_b^{(\ell)} P_\ell = \widetilde{C}_{ab}^{(\ell)} P_\ell
\quad\Longleftrightarrow\quad
\langle \alpha_t^{(\ell)} | (K_a^{(\ell)})^\dagger K_b^{(\ell)} | \alpha_{t'}^{(\ell)} \rangle
= \widetilde{C}_{ab}^{(\ell)} \delta_{tt'}.$$ -/
theorem local_kl_projector_iff_onb {s N q : ℕ} [NeZero q] {A : Type*}
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} (hP : P.PosSemidef) (ℓ : Fin s)
    (K : A → Matrix (Fin N → ZMod q) (Fin N → ZMod q) ℂ) (C : A → A → ℂ) :
    (∀ a b : A,
        localProjector hP ℓ * (K a)ᴴ * K b * localProjector hP ℓ =
          C a b • localProjector hP ℓ) ↔
      (∀ a b : A,
        (localSupportBasis hP ℓ)ᴴ * (K a)ᴴ * K b * localSupportBasis hP ℓ = C a b • 1) := by
  let W := localSupportBasis hP ℓ
  let Pℓ := localProjector hP ℓ
  refine ⟨fun hproj a b ↦ ?_, fun honb a b ↦ ?_⟩
  · have h1 := congrArg (fun M ↦ Wᴴ * M * W) (hproj a b)
    have hL : Wᴴ * (Pℓ * (K a)ᴴ * K b * Pℓ) * W = Wᴴ * (K a)ᴴ * K b * W := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wᴴ Pℓ, conjTranspose_localSupportBasis_mul_localProjector,
        localProjector_mul_localSupportBasis]
    have hR : Wᴴ * (C a b • Pℓ) * W = C a b • 1 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, conjTranspose_localSupportBasis_mul_localProjector,
        conjTranspose_mul_localSupportBasis]
    exact hL.symm.trans (h1.trans hR)
  · have h1 := congrArg (fun M ↦ W * M * Wᴴ) (honb a b)
    have hL : W * (Wᴴ * (K a)ᴴ * K b * W) * Wᴴ = Pℓ * (K a)ᴴ * K b * Pℓ := by
      dsimp only [Pℓ, W]; rw [localProjector_def]; simp only [Matrix.mul_assoc]
    have hR : W * (C a b • (1 : Matrix (SupportIdx (hP.marginal (i := ℓ))) _ ℂ)) * Wᴴ =
        C a b • Pℓ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]; dsimp only [Pℓ, W]
      rw [localProjector_def]
    exact hL.symm.trans (h1.trans hR)

/-- Normalize a nonzero complex vector `v` to a unit vector `w = (r : ℂ)⁻¹ • v` with `v = r • w`. -/
private lemma exists_unit_vec_of_ne_zero {Ω : Type*} [Fintype Ω] {v : Ω → ℂ} (hv : v ≠ 0) :
    ∃ (r : ℝ) (w : Ω → ℂ), 0 < r ∧ w = ((r : ℂ)⁻¹) • v ∧ v = (r : ℂ) • w ∧ star w ⬝ᵥ w = 1 := by
  have hnn := dotProduct_star_self_nonneg v
  have him0 : (star v ⬝ᵥ v).im = 0 := (Complex.nonneg_iff.mp hnn).2.symm
  have hre_pos : 0 < (star v ⬝ᵥ v).re :=
    lt_of_le_of_ne (Complex.nonneg_iff.mp hnn).1
      (fun h0 ↦ hv (dotProduct_star_self_eq_zero.mp (Complex.ext h0.symm him0)))
  let r : ℝ := Real.sqrt (star v ⬝ᵥ v).re
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hre_pos
  refine ⟨r, ((r : ℂ)⁻¹) • v, hr_pos, rfl,
    by ext x; simp [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne')], ?_⟩
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    RCLike.star_def, Complex.conj_inv, Complex.conj_ofReal]
  have hr2 : r⁻¹ * (r⁻¹ * (star v ⬝ᵥ v).re) = 1 := by
    dsimp [r]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hre_pos.le, inv_mul_cancel₀ hre_pos.ne']
  rw [show star v ⬝ᵥ v = ((star v ⬝ᵥ v).re : ℂ) from Complex.ext rfl him0]
  exact_mod_cast hr2

/-- Auxiliary lemma for Knill–Laflamme necessity: if a family $\{L_j\}_{j \in J}$ satisfies
$\sum_j L_j \rho L_j^\dagger = \rho$ on $\mathcal{D}(P)$, then $L_j P = c_j P$ for each $j$. -/
private lemma exists_scalar_mul_projector_of_kraus_fix {Ω J : Type*} [Fintype Ω] [Fintype J]
    {P : Matrix Ω Ω ℂ} (hPHerm : P.IsHermitian) (hPidem : P * P = P)
    (L : J → Matrix Ω Ω ℂ)
    (hfix : ∀ ρ ∈ CodeDensityStates P, ∑ j : J, L j * ρ * (L j)ᴴ = ρ) (j : J) :
    ∃ c : ℂ, L j * P = c • P := by
  classical
  have hstar_dot (a b : Ω → ℂ) : star (star a ⬝ᵥ b) = star b ⬝ᵥ a := by
    simp [dotProduct, mul_comm]
  have heig (v : Ω → ℂ) (hPv : P *ᵥ v = v) : ∃ μ : ℂ, L j *ᵥ v = μ • v := by
    by_cases hv0 : v = 0
    · exact ⟨0, by simp [hv0]⟩
    · obtain ⟨r, w, _, hw_def, hv_eq, hwnorm⟩ := exists_unit_vec_of_ne_zero hv0
      have hPw : P *ᵥ w = w := by rw [hw_def, mulVec_smul, hPv]
      have hρw := hfix (vecMulVec w (star w)) (vecMulVec_mem_codeDensityStates hPHerm hPw hwnorm)
      let μ : ℂ := star w ⬝ᵥ (L j *ᵥ w)
      let u : Ω → ℂ := L j *ᵥ w - μ • w
      have huw : star u ⬝ᵥ w = 0 := by
        dsimp [u, μ]
        rw [star_sub, sub_dotProduct, star_smul, smul_dotProduct, hwnorm, smul_eq_mul, mul_one,
          ← hstar_dot w (L j *ᵥ w), sub_self]
      have hquad : star u ⬝ᵥ ((vecMulVec w (star w)) *ᵥ u) = 0 := by
        have hmul : (vecMulVec w (star w)) *ᵥ u = (star w ⬝ᵥ u) • w := by
          ext x; simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply,
            Pi.star_apply, smul_eq_mul, Finset.sum_mul]
          exact sum_congr rfl fun y _ ↦ by ring
        rw [hmul, dotProduct_smul, huw, smul_zero]
      rw [← hρw, sum_mulVec, dotProduct_sum] at hquad
      let Wcol : Matrix Ω Unit ℂ := of fun x _ ↦ w x
      have hWcol : Wcol * Wcolᴴ = vecMulVec w (star w) := by
        ext x y; simp [Wcol, Matrix.mul_apply, vecMulVec_apply]
      have hLWcol (i : J) :
          L i * vecMulVec w (star w) * (L i)ᴴ = (L i * Wcol) * (L i * Wcol)ᴴ := by
        rw [← hWcol, ← Matrix.mul_assoc, Matrix.mul_assoc (L i * Wcol) Wcolᴴ, ← conjTranspose_mul]
      have hterm_nonneg (i : J) :
          0 ≤ star u ⬝ᵥ ((L i * vecMulVec w (star w) * (L i)ᴴ) *ᵥ u) := by
        rw [hLWcol i]
        exact (by simpa using posSemidef_conjTranspose_mul_self (L i * Wcol)ᴴ :
          ((L i * Wcol) * (L i * Wcol)ᴴ).PosSemidef).dotProduct_mulVec_nonneg u
      have hj_zero :=
        sum_eq_zero_iff_of_nonneg (fun i _ ↦ hterm_nonneg i) |>.mp hquad j (mem_univ j)
      have hj_eval :
          star u ⬝ᵥ ((L j * vecMulVec w (star w) * (L j)ᴴ) *ᵥ u) =
            (star u ⬝ᵥ (L j *ᵥ w)) * star (star u ⬝ᵥ (L j *ᵥ w)) := by
        have hLW_entry (x : Ω) : (L j * Wcol) x () = (L j *ᵥ w) x := rfl
        have hvec : (L j * vecMulVec w (star w) * (L j)ᴴ) *ᵥ u =
            (star (L j *ᵥ w) ⬝ᵥ u) • (L j *ᵥ w) := by
          rw [hLWcol j]; ext x
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, conjTranspose_apply,
            Fintype.sum_unique, hLW_entry, Pi.smul_apply, Pi.star_apply, smul_eq_mul]
          rw [Finset.sum_mul]; exact sum_congr rfl fun y _ ↦ by ring
        rw [hvec, dotProduct_smul, smul_eq_mul, mul_comm, ← hstar_dot u (L j *ᵥ w)]
      rw [hj_eval, mul_eq_zero, star_eq_zero, or_self] at hj_zero
      have huu : star u ⬝ᵥ u = 0 := by
        change star u ⬝ᵥ (L j *ᵥ w - μ • w) = 0
        rw [dotProduct_sub, dotProduct_smul, hj_zero, huw, smul_zero, sub_zero]
      exact ⟨μ, by rw [hv_eq, mulVec_smul, sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp huu),
        smul_comm]⟩
  by_cases hP0 : P = 0
  · exact ⟨0, by simp [hP0]⟩
  · obtain ⟨x₀, y₀, hxy₀⟩ : ∃ x₀ y₀, P x₀ y₀ ≠ 0 := by
      by_contra h; push Not at h; exact hP0 (Matrix.ext h)
    let v₀ : Ω → ℂ := fun x ↦ P x y₀
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hxy₀ (congrFun h0 x₀)
    have hPv₀ : P *ᵥ v₀ = v₀ := by ext x; change (P * P) x y₀ = P x y₀; rw [hPidem]
    obtain ⟨c, hc⟩ := heig v₀ hPv₀
    refine ⟨c, ?_⟩
    have hmulVec_eq (z : Ω → ℂ) : (L j * P) *ᵥ z = (c • P) *ᵥ z := by
      let v : Ω → ℂ := P *ᵥ z
      have hPv : P *ᵥ v = v := by dsimp [v]; rw [mulVec_mulVec, hPidem]
      obtain ⟨μ, hμ⟩ := heig v hPv
      obtain ⟨ν, hν⟩ := heig (v₀ + v) (by rw [mulVec_add, hPv₀, hPv])
      have hsum : ν • v₀ + ν • v = c • v₀ + μ • v := by
        rw [← smul_add, ← hν, mulVec_add, hc, hμ]
      have hEq : (ν - c) • v₀ = (μ - ν) • v := by
        ext x; have hx := congrFun hsum x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢; linear_combination hx
      have hμv : μ • v = c • v := by
        by_cases hνc : ν = c
        · subst hνc
          simpa [sub_smul, sub_eq_zero] using
            (by rw [← hEq, sub_self, zero_smul] : (μ - ν) • v = 0)
        · have hv₀_col : v₀ = ((ν - c)⁻¹ * (μ - ν)) • v := by
            calc v₀ = (ν - c)⁻¹ • ((ν - c) • v₀) := by
                  rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hνc), one_smul]
              _ = ((ν - c)⁻¹ * (μ - ν)) • v := by rw [hEq, smul_smul]
          have hcm : (c - μ) • v₀ = 0 := by
            rw [sub_smul, ← hc, ← (by rw [hv₀_col, mulVec_smul, hμ, smul_comm] :
              L j *ᵥ v₀ = μ • v₀), sub_self]
          rcases smul_eq_zero.mp hcm with hcm0 | hv0
          · rw [sub_eq_zero.mp hcm0]
          · exact (hv₀_ne hv0).elim
      rw [← mulVec_mulVec, hμ, hμv, smul_mulVec]
    ext x y
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
      congrFun (hmulVec_eq (Pi.single y 1)) x

/-- Shared necessity algebra: given `R r * K a * Q = c (r, a) • Q` with `R` a Kraus family and
`Q` an orthogonal projector, deduce `Q * (K a)ᴴ * K b * Q = C a b • Q`. -/
private lemma kl_necessity_of_mul_projector {β A B : Type*} [Fintype β] [DecidableEq β]
    [Fintype B] {Q : Matrix β β ℂ} (hQHerm : Q.IsHermitian) (hQidem : Q * Q = Q)
    {R : B → Matrix β β ℂ} (hR : IsKrausFamily R) (K : A → Matrix β β ℂ) (c : B × A → ℂ)
    (hlocal : ∀ r a, R r * K a * Q = c (r, a) • Q) :
    ∃ C : A → A → ℂ, ∀ a b : A, Q * (K a)ᴴ * K b * Q = C a b • Q := by
  refine ⟨fun a b ↦ ∑ r : B, star (c (r, a)) * c (r, b), fun a b ↦ ?_⟩
  have hsum : ∑ r : B, (R r * K a * Q)ᴴ * (R r * K b * Q) =
      (∑ r : B, star (c (r, a)) * c (r, b)) • Q := by
    rw [sum_smul]
    exact sum_congr rfl fun r _ ↦ by
      rw [hlocal r a, hlocal r b, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hQHerm.eq, hQidem]
  have hLHS : ∑ r : B, (R r * K a * Q)ᴴ * (R r * K b * Q) = Q * (K a)ᴴ * K b * Q := by
    have hterm (r : B) :
        (R r * K a * Q)ᴴ * (R r * K b * Q) = Q * (K a)ᴴ * ((R r)ᴴ * R r) * (K b * Q) := by
      rw [conjTranspose_mul, conjTranspose_mul, hQHerm.eq]; simp only [Matrix.mul_assoc]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [isKrausFamily_def] at hR; rw [hR, Matrix.mul_one, ← Matrix.mul_assoc]
  rw [← hLHS, hsum]

/-- Expand a composition of two Kraus channels lifted by a multiplicative map `φ`. -/
private lemma krausApply_comp_hom {β Ω A B : Type*} [Fintype β] [Fintype Ω] [Fintype A]
    [Fintype B] (φ : Matrix β β ℂ → Matrix Ω Ω ℂ) (hφ_mul : ∀ X Y, φ (X * Y) = φ X * φ Y)
    (R : B → Matrix β β ℂ) (K : A → Matrix β β ℂ) (X : Matrix Ω Ω ℂ) :
    ∑ p : B × A, φ (R p.1 * K p.2) * X * (φ (R p.1 * K p.2))ᴴ =
      krausApply (fun r ↦ φ (R r)) (krausApply (fun a ↦ φ (K a)) X) := by
  rw [krausApply_def, krausApply_def, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun a _ ↦ by
    rw [hφ_mul, conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- Unified spectral-recovery sufficiency proof for both `kl_condition` (`φ = id`) and
`local_kl_condition` (`φ = subsystemLift ℓ`). -/
private lemma kl_sufficiency_via_hom {β Ω A : Type*} [Fintype β] [DecidableEq β]
    [Fintype Ω] [Fintype A]
    {Q : Matrix β β ℂ} (hQHerm : Q.IsHermitian) (hQidem : Q * Q = Q)
    {P : Matrix Ω Ω ℂ} (hPidem : P * P = P)
    (φ : Matrix β β ℂ → Matrix Ω Ω ℂ)
    (hφ0 : φ 0 = 0) (hφ_add : ∀ X Y, φ (X + Y) = φ X + φ Y)
    (hφ_smul : ∀ (c : ℂ) X, φ (c • X) = c • φ X) (hφ_mul : ∀ X Y, φ (X * Y) = φ X * φ Y)
    (hφ_star : ∀ X, (φ X)ᴴ = φ Xᴴ)
    (hφQ_left : φ Q * P = P) (hφQ_right : P * φ Q = P)
    (K : A → Matrix β β ℂ) (hK : IsKrausFamily K)
    (Craw : A → A → ℂ) (hCraw : ∀ a b : A, Q * (K a)ᴴ * K b * Q = Craw a b • Q) :
    ∃ (m : ℕ) (R : Fin m → Matrix β β ℂ),
      IsKrausFamily R ∧
      ∀ ρ ∈ CodeDensityStates P,
        krausApply (fun r ↦ φ (R r)) (krausApply (fun a ↦ φ (K a)) ρ) = ρ := by
  classical
  by_cases hQ0 : Q = 0
  · refine ⟨1, fun _ ↦ 1, by simp [isKrausFamily_def], fun ρ hρ ↦ ?_⟩
    rw [mem_codeDensityStates_def] at hρ
    have hP0 : P = 0 := by
      have h := hφQ_left; rw [hQ0, hφ0, Matrix.zero_mul] at h; exact h.symm
    have hρ0 : ρ = 0 := by
      have h := hρ.2; rw [hP0, Matrix.zero_mul, Matrix.zero_mul] at h; exact h.symm
    have htr := hρ.1.trace; rw [hρ0, trace_zero] at htr; exact (zero_ne_one htr).elim
  · obtain ⟨x₀, y₀, hxy₀⟩ : ∃ x₀ y₀, Q x₀ y₀ ≠ 0 := by
      by_contra h; push Not at h; exact hQ0 (Matrix.ext h)
    let v : β → ℂ := fun x ↦ Q x y₀
    have hv_ne : v ≠ 0 := fun h0 ↦ hxy₀ (congrFun h0 x₀)
    have hQv : Q *ᵥ v = v := by ext x; change (Q * Q) x y₀ = Q x y₀; rw [hQidem]
    obtain ⟨_, w, _, hw_def, _, hwnorm⟩ := exists_unit_vec_of_ne_zero hv_ne
    have hQw : Q *ᵥ w = w := by rw [hw_def, mulVec_smul, hQv]
    let Cmat : Matrix A A ℂ := Matrix.of Craw
    let B : Matrix β A ℂ := Matrix.of fun x a ↦ (K a *ᵥ w) x
    have hC_entry (a b : A) : Cmat a b = star (K a *ᵥ w) ⬝ᵥ (K b *ᵥ w) := by
      have h1 := congrArg (fun M ↦ star w ⬝ᵥ (M *ᵥ w)) (hCraw a b)
      have hR : star w ⬝ᵥ ((Craw a b • Q) *ᵥ w) = Craw a b := by
        rw [smul_mulVec, hQw, dotProduct_smul, hwnorm, smul_eq_mul, mul_one]
      have hL : star w ⬝ᵥ ((Q * (K a)ᴴ * K b * Q) *ᵥ w) = star (K a *ᵥ w) ⬝ᵥ (K b *ᵥ w) := by
        have hQ_adj (z : β → ℂ) : star w ⬝ᵥ (Q *ᵥ z) = star w ⬝ᵥ z := by
          rw [dotProduct_mulVec, ← hQHerm.eq, ← star_mulVec, hQw]
        have hK_adj (z : β → ℂ) : star w ⬝ᵥ ((K a)ᴴ *ᵥ z) = star (K a *ᵥ w) ⬝ᵥ z := by
          rw [dotProduct_mulVec, ← star_mulVec]
        rw [← mulVec_mulVec, hQw, ← mulVec_mulVec, ← mulVec_mulVec, hQ_adj, hK_adj]
      exact (hL.symm.trans (h1.trans hR)).symm
    have hC_psd : Cmat.PosSemidef := by
      rw [show Cmat = Bᴴ * B by ext a b; rw [hC_entry a b]; simp [B, Matrix.mul_apply, dotProduct]]
      exact posSemidef_conjTranspose_mul_self B
    have hUUstar :
        (hC_psd.isHermitian.eigenvectorUnitary : Matrix A A ℂ) *
          (hC_psd.isHermitian.eigenvectorUnitary : Matrix A A ℂ)ᴴ = 1 :=
      Unitary.coe_mul_star_self hC_psd.isHermitian.eigenvectorUnitary
    have hUCU :
        (hC_psd.isHermitian.eigenvectorUnitary : Matrix A A ℂ)ᴴ * Cmat *
          (hC_psd.isHermitian.eigenvectorUnitary : Matrix A A ℂ) =
        diagonal (RCLike.ofReal ∘ hC_psd.isHermitian.eigenvalues) := by
      have hdiag := hC_psd.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
      rwa [Unitary.conjStarAlgAut_star_apply, ← Unitary.coe_star] at hdiag
    have hd_nonneg := hC_psd.eigenvalues_nonneg
    generalize (hC_psd.isHermitian.eigenvectorUnitary : Matrix A A ℂ) = U at hUUstar hUCU
    generalize hC_psd.isHermitian.eigenvalues = d at hUCU hd_nonneg
    obtain ⟨u, hu_eq⟩ : ∃ u : A → A → ℂ, U = Matrix.of u := ⟨fun a k ↦ U a k, rfl⟩
    rw [hu_eq] at hUUstar hUCU; clear U hu_eq
    let F : A → Matrix β β ℂ := fun k ↦ ∑ a : A, u a k • K a
    have hF_kl (k l : A) : Q * (F k)ᴴ * F l * Q = (if k = l then (d k : ℂ) else 0) • Q := by
      calc Q * (F k)ᴴ * F l * Q
          = ∑ a : A, ∑ b : A, (star (u a k) * Craw a b * u b l) • Q := by
            dsimp only [F]
            rw [conjTranspose_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_comm]
            refine sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            exact sum_congr rfl fun a _ ↦ by
              simp only [conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
              rw [hCraw a b, smul_smul]; congr 1; ring
        _ = (if k = l then (d k : ℂ) else 0) • Q := by
            simp_rw [← sum_smul]; congr 1
            have hkl := congr_fun₂ hUCU k l
            simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, RCLike.star_def,
              Finset.sum_mul, diagonal_apply, Function.comp_apply,
              Complex.coe_algebraMap, mul_assoc, Cmat] at hkl ⊢
            rw [Finset.sum_comm]; exact hkl
    let proj_k (k : A) : Matrix β β ℂ := if 0 < d k then (d k : ℂ)⁻¹ • (F k * Q * (F k)ᴴ) else 0
    let Ropt : Option A → Matrix β β ℂ := fun
      | some k => if 0 < d k then (Real.sqrt (d k) : ℂ)⁻¹ • (Q * (F k)ᴴ) else 0
      | none => 1 - ∑ k : A, proj_k k
    have hR_some_sq (k : A) : (Ropt (some k))ᴴ * Ropt (some k) = proj_k k := by
      dsimp [Ropt, proj_k]
      by_cases hk : 0 < d k
      · simp only [hk, ↓reduceIte, conjTranspose_smul, conjTranspose_mul,
          conjTranspose_conjTranspose, hQHerm.eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hsq : (Real.sqrt (d k) : ℂ)⁻¹ * star ((Real.sqrt (d k) : ℂ)⁻¹) = (d k : ℂ)⁻¹ := by
          rw [star_inv₀, RCLike.star_def, Complex.conj_ofReal, ← mul_inv,
            ← Complex.ofReal_mul, Real.mul_self_sqrt hk.le]
        rw [hsq]; congr 1; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q Q, hQidem]
      · simp [hk]
    have hproj_mul (k l : A) : proj_k k * proj_k l = if k = l then proj_k k else 0 := by
      dsimp [proj_k]
      by_cases hk : 0 < d k <;> by_cases hl : 0 < d l
      · simp only [hk, hl, ↓reduceIte, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hmid : (F k * Q * (F k)ᴴ) * (F l * Q * (F l)ᴴ) =
            (if k = l then (d k : ℂ) else 0) • (F k * Q * (F l)ᴴ) := by
          rw [show (F k * Q * (F k)ᴴ) * (F l * Q * (F l)ᴴ) =
              F k * (Q * (F k)ᴴ * F l * Q) * (F l)ᴴ by simp only [Matrix.mul_assoc],
            hF_kl k l, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        rw [hmid, smul_smul]
        by_cases hkl : k = l
        · subst hkl
          simp only [↓reduceIte, inv_mul_cancel_right₀ (Complex.ofReal_ne_zero.mpr hk.ne')]
        · simp [hkl]
      · by_cases hkl : k = l
        · subst hkl; exact (hl hk).elim
        · simp [hk, hl, hkl]
      · by_cases hkl : k = l
        · subst hkl; exact (hk hl).elim
        · simp [hk, hl, hkl]
      · simp [hk, hl]
    let proj_tot := ∑ k : A, proj_k k
    have hproj_tot_herm : proj_tot.IsHermitian := by
      rw [IsHermitian, conjTranspose_sum]
      exact sum_congr rfl fun k _ ↦ by
        rw [← hR_some_sq k]; exact (isHermitian_conjTranspose_mul_self _).eq
    have hproj_tot_idem : proj_tot * proj_tot = proj_tot := by
      dsimp [proj_tot]; rw [Finset.sum_mul]
      exact sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]; simp_rw [hproj_mul k]; simp
    have hRopt_kraus : IsKrausFamily Ropt := by
      rw [isKrausFamily_def, Fintype.sum_option]
      have hnone : (Ropt none)ᴴ * Ropt none = 1 - proj_tot := by
        change (1 - proj_tot)ᴴ * (1 - proj_tot) = 1 - proj_tot
        rw [conjTranspose_sub, conjTranspose_one, hproj_tot_herm.eq, sub_mul, mul_sub, mul_sub,
          Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hproj_tot_idem, sub_self, sub_zero]
      rw [hnone]; simp_rw [hR_some_sq]; exact sub_add_cancel 1 proj_tot
    have hR_some_F (k l : A) :
        Ropt (some k) * F l * Q =
          if k = l ∧ 0 < d k then (Real.sqrt (d k) : ℂ) • Q else 0 := by
      dsimp only [Ropt]
      by_cases hk : 0 < d k
      · simp only [hk, ↓reduceIte, Matrix.smul_mul, Matrix.mul_assoc]
        rw [show Q * ((F k)ᴴ * (F l * Q)) = Q * (F k)ᴴ * F l * Q by
          simp only [Matrix.mul_assoc], hF_kl k l, smul_smul]
        by_cases hkl : k = l
        · subst hkl
          have hsq : (d k : ℂ) = (Real.sqrt (d k) : ℂ) * (Real.sqrt (d k) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hk.le]
          simp only [↓reduceIte, true_and, hsq,
            inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk).ne')]
        · simp [hkl]
      · simp [hk]
    have hR_none_F (l : A) : Ropt none * F l * Q = 0 := by
      change (1 - proj_tot) * F l * Q = 0
      rw [sub_mul, sub_mul, Matrix.one_mul]
      by_cases hl : 0 < d l
      · have hprojF : proj_tot * F l * Q = F l * Q := by
          dsimp [proj_tot]; rw [Finset.sum_mul, Finset.sum_mul]
          have hterm (k : A) : proj_k k * F l * Q = if k = l then F l * Q else 0 := by
            dsimp [proj_k]
            by_cases hk : 0 < d k
            · simp only [hk, ↓reduceIte, Matrix.smul_mul, Matrix.mul_assoc]
              rw [show F k * (Q * ((F k)ᴴ * (F l * Q))) =
                  F k * (Q * (F k)ᴴ * F l * Q) by simp only [Matrix.mul_assoc],
                hF_kl k l, Matrix.mul_smul, smul_smul]
              by_cases hkl : k = l
              · subst hkl
                simp only [↓reduceIte, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hk.ne'),
                  one_smul]
              · simp [hkl]
            · by_cases hkl : k = l
              · subst hkl; exact (hk hl).elim
              · simp [hk, hkl]
          simp_rw [hterm]; simp
        rw [hprojF, sub_self]
      · have hdl0 : d l = 0 := le_antisymm (not_lt.mp hl) (hd_nonneg l)
        have hFQ0 : F l * Q = 0 := by
          have h0 := hF_kl l l
          simp only [↓reduceIte, hdl0, Complex.ofReal_zero, zero_smul] at h0
          exact conjTranspose_mul_self_eq_zero.mp (by
            rw [conjTranspose_mul, hQHerm.eq]; simpa only [Matrix.mul_assoc] using h0)
        rw [Matrix.mul_assoc proj_tot, hFQ0, Matrix.mul_zero, sub_zero]
    have hsum_d : ∑ k : A, (if 0 < d k then (d k : ℂ) else 0) = 1 := by
      have hsum_all : ∑ k : A, (if 0 < d k then (d k : ℂ) else 0) = ∑ k : A, (d k : ℂ) :=
        sum_congr rfl fun k _ ↦ by
          by_cases hk : 0 < d k
          · simp [hk]
          · simp [le_antisymm (not_lt.mp hk) (hd_nonneg k)]
      have hC_tr1 : Cmat.trace = 1 := by
        simp only [trace, diag_apply, hC_entry]
        have hterm (a : A) :
            star (K a *ᵥ w) ⬝ᵥ (K a *ᵥ w) = star w ⬝ᵥ (((K a)ᴴ * K a) *ᵥ w) := by
          rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
        simp_rw [hterm, ← dotProduct_sum, ← sum_mulVec]
        rw [isKrausFamily_def] at hK; rw [hK, one_mulVec, hwnorm]
      rw [hsum_all, show (∑ k : A, (d k : ℂ)) = ((Matrix.of u)ᴴ * Cmat * Matrix.of u).trace by
        rw [hUCU, trace_diagonal]; rfl, trace_mul_cycle, hUUstar, Matrix.one_mul, hC_tr1]
    have hφ_sum (s : Finset A) (f : A → Matrix β β ℂ) :
        φ (∑ a ∈ s, f a) = ∑ a ∈ s, φ (f a) := by
      induction s using Finset.induction with
      | empty => simpa using hφ0
      | insert a s ha ih => rw [sum_insert ha, hφ_add, ih, sum_insert ha]
    have hKF_channel (X : Matrix Ω Ω ℂ) :
        krausApply (fun a ↦ φ (K a)) X = krausApply (fun l ↦ φ (F l)) X := by
      rw [krausApply_def, krausApply_def]
      have hFl (l : A) : φ (F l) = ∑ a : A, u a l • φ (K a) := by
        dsimp only [F]; rw [hφ_sum]; exact sum_congr rfl fun a _ ↦ hφ_smul _ _
      simp_rw [hFl, conjTranspose_sum, conjTranspose_smul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hswap :
          (∑ a : A, ∑ l : A, ∑ b : A, (u a l • φ (K a)) * X * (star (u b l) • (φ (K b))ᴴ)) =
            ∑ a : A, ∑ b : A,
              ((∑ l : A, u a l * star (u b l)) • (φ (K a) * X * (φ (K b))ᴴ)) := by
        refine sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
        exact sum_congr rfl fun b _ ↦ by
          rw [sum_smul]
          exact sum_congr rfl fun l _ ↦ by
            rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
              mul_comm (star (u b l))]
      rw [hswap]
      refine (sum_congr rfl fun a _ ↦ ?_).symm
      rw [sum_eq_single a]
      · rw [show (∑ l : A, u a l * star (u a l)) = 1 by
          simpa [Matrix.mul_apply] using congr_fun₂ hUUstar a a, one_smul]
      · intro b _ hba
        rw [show (∑ l : A, u a l * star (u b l)) = 0 by
          simpa [Matrix.mul_apply, hba.symm] using congr_fun₂ hUUstar a b, zero_smul]
      · simp
    let e := Fintype.equivFin (Option A)
    refine ⟨Fintype.card (Option A), fun r ↦ Ropt (e.symm r), ?_, ?_⟩
    · rw [isKrausFamily_def] at hRopt_kraus ⊢
      exact (Equiv.sum_comp e.symm (fun x ↦ (Ropt x)ᴴ * Ropt x)).trans hRopt_kraus
    · intro ρ hρ
      rw [hKF_channel, krausApply_def, krausApply_def]
      refine (Equiv.sum_comp e.symm (fun x ↦
        φ (Ropt x) * (∑ a : A, φ (F a) * ρ * (φ (F a))ᴴ) * (φ (Ropt x))ᴴ)).trans ?_
      have hQ_ρ_left : φ Q * ρ = ρ := by
        rw [← mem_codeDensityStates_mul_left hPidem hρ, ← Matrix.mul_assoc, hφQ_left]
      have hQ_ρ_right : ρ * (φ Q)ᴴ = ρ := by
        rw [hφ_star, hQHerm.eq, ← mem_codeDensityStates_mul_right hPidem hρ, Matrix.mul_assoc,
          hφQ_right]
      have hterm (m : Option A) (l : A) :
          φ (Ropt m) * (φ (F l) * ρ * (φ (F l))ᴴ) * (φ (Ropt m))ᴴ =
            match m with
            | some k => if k = l ∧ 0 < d k then (d k : ℂ) • ρ else 0
            | none => 0 := by
        have hcomb :
            φ (Ropt m) * (φ (F l) * ρ * (φ (F l))ᴴ) * (φ (Ropt m))ᴴ =
              φ (Ropt m * F l * Q) * ρ * (φ (Ropt m * F l * Q))ᴴ := by
          conv_lhs => rw [← hQ_ρ_left]; lhs; rhs; lhs; rhs; rw [← hQ_ρ_right]
          simp only [hφ_mul, conjTranspose_mul, Matrix.mul_assoc]
        rw [hcomb]
        cases m with
        | none => rw [hR_none_F l, hφ0, Matrix.zero_mul, Matrix.zero_mul]
        | some k =>
          rw [hR_some_F k l]
          by_cases hkl : k = l ∧ 0 < d k
          · rcases hkl with ⟨rfl, hk⟩
            simp only [true_and, hk, ↓reduceIte, hφ_smul, conjTranspose_smul,
              Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQ_ρ_left, hQ_ρ_right]
            rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt hk.le]
          · simp [hkl, hφ0]
      rw [Fintype.sum_option]; simp_rw [Finset.mul_sum, Finset.sum_mul, hterm]
      simp only [sum_const_zero, zero_add]
      have hsum_k (k : A) :
          (∑ l : A, if k = l ∧ 0 < d k then (d k : ℂ) • ρ else 0) =
            (if 0 < d k then (d k : ℂ) else 0) • ρ := by
        rw [sum_eq_single k]
        · by_cases hk : 0 < d k <;> simp [hk]
        · intro l _ hlk; simp [hlk.symm]
        · simp
      simp_rw [hsum_k, ← sum_smul, hsum_d, one_smul]

/-- **Theorem 1 (`\label{thm:local-KL}`, Local Knill–Laflamme condition for disjoint qLRCs)**:
For a quantum code projector $P$ on `BlockCfg s N q` and a recovery block $\ell$, a CPTP channel
with Kraus operators $\{K_a \otimes \mathbb{I}_{J_\ell^c}\}_{a \in A}$ supported on $J_\ell$ is
perfectly correctable on $\mathcal{D}(P)$ by a CPTP recovery channel supported on $J_\ell$ if and
only if there exist scalars $C_{ab} \in \mathbb{C}$ such that
$$P_\ell K_a^\dagger K_b P_\ell = C_{ab} P_\ell \qquad \forall a, b \in A.$$ -/
theorem local_kl_condition {s N q : ℕ} [NeZero q] {A : Type*} [Fintype A]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hPHerm : P.IsHermitian) (hPidem : P * P = P)
    (hP : P.PosSemidef) (ℓ : Fin s)
    (K : A → Matrix (Fin N → ZMod q) (Fin N → ZMod q) ℂ)
    (hK : IsKrausFamily K) :
    (∃ (m : ℕ) (R : Fin m → Matrix (Fin N → ZMod q) (Fin N → ZMod q) ℂ),
        IsKrausFamily R ∧
        ∀ ρ ∈ CodeDensityStates P,
          krausApply (fun r ↦ subsystemLift ℓ (R r))
            (krausApply (fun a ↦ subsystemLift ℓ (K a)) ρ) = ρ) ↔
      (∃ C : A → A → ℂ,
        ∀ a b : A,
          localProjector hP ℓ * (K a)ᴴ * K b * localProjector hP ℓ =
            C a b • localProjector hP ℓ) := by
  classical
  let φ := subsystemLift (α := fun _ : Fin s ↦ Fin N → ZMod q) (R := ℂ) ℓ
  have hφ_mul : ∀ X Y, φ (X * Y) = φ X * φ Y :=
    subsystemLift_mul (α := fun _ : Fin s ↦ Fin N → ZMod q) ℓ
  refine ⟨?_, ?_⟩
  · rintro ⟨m, R, hR, hrec⟩
    let L : Fin m × A → Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ := fun p ↦ φ (R p.1 * K p.2)
    have hfix : ∀ ρ ∈ CodeDensityStates P, ∑ p : Fin m × A, L p * ρ * (L p)ᴴ = ρ :=
      fun ρ hρ ↦ (krausApply_comp_hom φ hφ_mul R K ρ).trans (hrec ρ hρ)
    choose c hc using fun p ↦ exists_scalar_mul_projector_of_kraus_fix hPHerm hPidem L hfix p
    obtain ⟨Mℓ, hMℓ⟩ := exists_marginal_mul_eq_localProjector hP ℓ
    have hlocal (r : Fin m) (a : A) :
        R r * K a * localProjector hP ℓ = c (r, a) • localProjector hP ℓ := by
      have hm := congrArg (fun X ↦ marginal ℓ X * Mℓ) (hc (r, a))
      dsimp only [L, φ] at hm
      rwa [marginal_subsystemLift_mul, marginal_smul, Matrix.mul_assoc, Matrix.smul_mul, hMℓ] at hm
    exact kl_necessity_of_mul_projector (isHermitian_localProjector hP ℓ)
      (localProjector_mul_self hP ℓ) hR K c hlocal
  · rintro ⟨Craw, hCraw⟩
    have hadd (X Y : Matrix (Fin N → ZMod q) (Fin N → ZMod q) ℂ) :
        φ (X + Y) = φ X + φ Y := by
      ext σ τ; simp only [φ, subsystemLift_apply, Matrix.add_apply]; split_ifs <;> simp
    exact kl_sufficiency_via_hom (isHermitian_localProjector hP ℓ) (localProjector_mul_self hP ℓ)
      hPidem φ (subsystemLift_zero (α := fun _ : Fin s ↦ Fin N → ZMod q) ℓ) hadd
      (subsystemLift_smul (α := fun _ : Fin s ↦ Fin N → ZMod q) ℓ) hφ_mul
      (fun X ↦ (subsystemLift_conjTranspose (α := fun _ : Fin s ↦ Fin N → ZMod q) ℓ X).symm)
      (subsystemLift_localProjector_mul_self hP ℓ).1
      (subsystemLift_localProjector_mul_self hP ℓ).2 K hK Craw hCraw

/-- **General Knill–Laflamme theorem**: on any finite basis type $\Omega$ with orthogonal code
projector $P$ ($P^\dagger = P$, $P^2 = P$) and CPTP error channel with Kraus operators
$\{K_a\}_{a \in A}$, there exists a CPTP recovery channel correcting $K$ on all
$\rho \in \mathcal{D}(P)$ if and only if $P K_a^\dagger K_b P = C_{ab} P$ for some scalar matrix
$C$. -/
theorem kl_condition {Ω A : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype A]
    {P : Matrix Ω Ω ℂ} (hPHerm : P.IsHermitian) (hPidem : P * P = P)
    (K : A → Matrix Ω Ω ℂ) (hK : IsKrausFamily K) :
    (∃ (m : ℕ) (R : Fin m → Matrix Ω Ω ℂ),
        IsKrausFamily R ∧
        ∀ ρ ∈ CodeDensityStates P, krausApply R (krausApply K ρ) = ρ) ↔
      (∃ C : A → A → ℂ, ∀ a b : A, P * (K a)ᴴ * K b * P = C a b • P) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨m, R, hR, hrec⟩
    let L : Fin m × A → Matrix Ω Ω ℂ := fun p ↦ R p.1 * K p.2
    have hfix : ∀ ρ ∈ CodeDensityStates P, ∑ p : Fin m × A, L p * ρ * (L p)ᴴ = ρ :=
      fun ρ hρ ↦ (krausApply_comp_hom id (fun _ _ ↦ rfl) R K ρ).trans (hrec ρ hρ)
    choose c hc using fun p ↦ exists_scalar_mul_projector_of_kraus_fix hPHerm hPidem L hfix p
    exact kl_necessity_of_mul_projector hPHerm hPidem hR K c (fun r a ↦ hc (r, a))
  · rintro ⟨Craw, hCraw⟩
    exact kl_sufficiency_via_hom hPHerm hPidem hPidem id rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ ↦ rfl) hPidem hPidem K hK Craw hCraw

/-! ### 2. Replacement Channel and Weyl–Heisenberg Subset Expansions -/

/-- Complete state-replacement (erasure) Kraus family on a finite basis type `α`, mapping every
operator $X$ to $\mathrm{Tr}(X) \ket{x_0}\bra{x_0}$. -/
def replacementKraus {α : Type*} [DecidableEq α] (x₀ : α) :
    α → Matrix α α ℂ :=
  fun x ↦ Matrix.single x₀ x 1

/-- Definitional characterization of `replacementKraus`. -/
theorem replacementKraus_def {α : Type*} [DecidableEq α] (x₀ : α) :
    replacementKraus x₀ = fun x ↦ Matrix.single x₀ x 1 := by rfl

/-- Evaluation of `replacementKraus` at an index `x`. -/
@[simp]
theorem replacementKraus_apply {α : Type*} [DecidableEq α] (x₀ x : α) :
    replacementKraus x₀ x = Matrix.single x₀ x 1 := by rfl

/-- The replacement channel `replacementKraus x₀` is a trace-preserving Kraus family. -/
theorem isKrausFamily_replacementKraus {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) :
    IsKrausFamily (replacementKraus x₀) := by
  rw [isKrausFamily_def]
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, replacementKraus_apply,
    Matrix.single_apply, Matrix.one_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single x₀]
  · simp only [true_and]
    by_cases hab : a = b
    · subst hab; rw [Finset.sum_eq_single a] <;> simp +contextual
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxa : x = a
      · subst hxa; simp [hab]
      · simp [hxa]
  · intro k _ hk; exact Finset.sum_eq_zero fun x _ ↦ by simp [Ne.symm hk]
  · simp

/-- Composing any CPTP channel `K` with `replacementKraus x₀` yields `replacementKraus x₀`. -/
theorem krausApply_replacementKraus_comp {α A : Type*} [Fintype α] [DecidableEq α] [Fintype A]
    (x₀ : α) {K : A → Matrix α α ℂ} (hK : IsKrausFamily K) (X : Matrix α α ℂ) :
    krausApply (replacementKraus x₀) (krausApply K X) = krausApply (replacementKraus x₀) X := by
  have heval (Y : Matrix α α ℂ) :
      krausApply (replacementKraus x₀) Y = Y.trace • Matrix.single x₀ x₀ 1 := by
    rw [krausApply_def]
    ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, replacementKraus_apply,
      Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, trace, diag_apply]
    by_cases ha : x₀ = a
    · subst ha
      by_cases hb : x₀ = b
      · subst hb
        simp only [true_and, ↓reduceIte, mul_one]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single x]
          · simp
          · intro i _ hi; simp [Ne.symm hi]
          · simp
        · intro j _ hj; simp [Ne.symm hj]
        · simp
      · simp only [hb, and_false, ↓reduceIte, mul_zero]
        exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp
    · simp only [ha, false_and, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [Finset.sum_eq_zero (fun i _ ↦ by simp), zero_mul]
  rw [heval, heval]; congr 1; rw [krausApply_def, trace_sum]
  have htr : (∑ a : A, (K a * X * (K a)ᴴ).trace) = ((∑ a : A, (K a)ᴴ * K a) * X).trace := by
    rw [Finset.sum_mul, trace_sum]; exact Finset.sum_congr rfl fun a _ ↦ trace_mul_cycle _ _ _
  rw [isKrausFamily_def] at hK; rw [htr, hK, Matrix.one_mul]

private lemma krausApply_kronecker_one_apply {α γ A : Type*} [Fintype α] [Fintype γ]
    [DecidableEq γ] [Fintype A] (K : A → Matrix α α ℂ) (X : Matrix (α × γ) (α × γ) ℂ)
    (x₁ x₂ : α) (y₁ y₂ : γ) :
    krausApply (fun a ↦ K a ⊗ₖ (1 : Matrix γ γ ℂ)) X (x₁, y₁) (x₂, y₂) =
      krausApply K (Matrix.of fun a b ↦ X (a, y₁) (b, y₂)) x₁ x₂ := by
  rw [krausApply_def, krausApply_def]
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_eq_single y₂]
  · simp only [↓reduceIte, mul_one]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1; rw [Finset.sum_comm, Finset.sum_eq_single y₁]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · simp
  · intro y _ hy; exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hy]
  · simp

private lemma krausApply_subsetLift_replacementKraus_comp {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] {q : ℕ} [NeZero q] (I : Finset ι) (x₀ : I → ZMod q)
    {K : A → Matrix (I → ZMod q) (I → ZMod q) ℂ} (hK : IsKrausFamily K)
    (X : Matrix (ι → ZMod q) (ι → ZMod q) ℂ) :
    krausApply (fun x ↦ subsetLift I (replacementKraus x₀ x))
        (krausApply (fun a ↦ subsetLift I (K a)) X) =
      krausApply (fun x ↦ subsetLift I (replacementKraus x₀ x)) X := by
  let e : (ι → ZMod q) ≃ (I → ZMod q) × ({j : ι // j ∉ I} → ZMod q) :=
    { toFun := fun σ ↦ (fun j : I ↦ σ j.1, fun j ↦ σ j.1)
      invFun := fun p j ↦ if h : j ∈ I then p.1 ⟨j, h⟩ else p.2 ⟨j, h⟩
      left_inv := fun σ ↦ by funext j; by_cases h : j ∈ I <;> simp [h]
      right_inv := fun ⟨f, g⟩ ↦ by ext j <;> simp [j.2] }
  have hsub (M : Matrix (I → ZMod q) (I → ZMod q) ℂ) :
      (subsetLift I M).submatrix e.symm e.symm =
        M ⊗ₖ (1 : Matrix ({j : ι // j ∉ I} → ZMod q) ({j : ι // j ∉ I} → ZMod q) ℂ) := by
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [submatrix_apply, subsetLift_apply, kroneckerMap_apply, Matrix.one_apply]
    have hcond : (∀ j ∉ I, e.symm (x₁, y₁) j = e.symm (x₂, y₂) j) ↔ y₁ = y₂ :=
      ⟨fun h ↦ funext fun j ↦ by simpa [e, j.2] using h j.1 j.2,
       fun h j hj ↦ by subst h; simp [e, hj]⟩
    split_ifs with h1 h2 h2
    · rw [show (fun j : I ↦ e.symm (x₁, y₁) j.1) = x₁ by funext j; simp [e, j.2],
        show (fun j : I ↦ e.symm (x₂, y₂) j.1) = x₂ by funext j; simp [e, j.2], mul_one]
    · exact (h2 (hcond.mp h1)).elim
    · exact (h1 (hcond.mpr h2)).elim
    · simp
  have hgoal :
      (krausApply (fun x ↦ subsetLift I (replacementKraus x₀ x))
          (krausApply (fun a ↦ subsetLift I (K a)) X)).submatrix e.symm e.symm =
        (krausApply (fun x ↦ subsetLift I (replacementKraus x₀ x)) X).submatrix e.symm e.symm := by
    rw [submatrix_krausApply_equiv e, submatrix_krausApply_equiv e, submatrix_krausApply_equiv e]
    simp_rw [hsub]; ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    rw [krausApply_kronecker_one_apply, krausApply_kronecker_one_apply]
    have hslice :
        (Matrix.of fun a b ↦
          krausApply (fun c ↦ K c ⊗ₖ (1 : Matrix ({j : ι // j ∉ I} → ZMod q) _ ℂ))
            (X.submatrix e.symm e.symm) (a, y₁) (b, y₂)) =
          krausApply K (Matrix.of fun a b ↦ X.submatrix e.symm e.symm (a, y₁) (b, y₂)) := by
      ext a b; exact krausApply_kronecker_one_apply K _ a b y₁ y₂
    rw [hslice, krausApply_replacementKraus_comp x₀ hK]
  simpa [submatrix_submatrix] using congrArg (fun M ↦ M.submatrix e e) hgoal

private lemma blockSubsetLift_eq_submatrix_subsetLift {s N q : ℕ}
    (S : Finset (Fin s × Fin N)) (M : Matrix (S → ZMod q) (S → ZMod q) ℂ) :
    blockSubsetLift S M =
      (subsetLift S M).submatrix
        (Equiv.curry (Fin s) (Fin N) (ZMod q)).symm
        (Equiv.curry (Fin s) (Fin N) (ZMod q)).symm := by
  ext σ τ; simp only [blockSubsetLift_apply, submatrix_apply, subsetLift_apply]; rfl

private lemma krausApply_blockSubsetLift_replacementKraus_comp {s N q : ℕ} [NeZero q] {A : Type*}
    [Fintype A] (S : Finset (Fin s × Fin N)) (x₀ : S → ZMod q)
    {K : A → Matrix (S → ZMod q) (S → ZMod q) ℂ} (hK : IsKrausFamily K)
    (X : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) :
    krausApply (fun x ↦ blockSubsetLift S (replacementKraus x₀ x))
        (krausApply (fun a ↦ blockSubsetLift S (K a)) X) =
      krausApply (fun x ↦ blockSubsetLift S (replacementKraus x₀ x)) X := by
  have hX : X = (X.submatrix (Equiv.curry (Fin s) (Fin N) (ZMod q))
      (Equiv.curry (Fin s) (Fin N) (ZMod q))).submatrix
      (Equiv.curry (Fin s) (Fin N) (ZMod q)).symm (Equiv.curry (Fin s) (Fin N) (ZMod q)).symm := by
    ext σ τ; simp only [submatrix_apply, Equiv.apply_symm_apply]
  conv_lhs => rw [hX]
  conv_rhs => rw [hX]
  simp_rw [blockSubsetLift_eq_submatrix_subsetLift,
    ← submatrix_krausApply_equiv (Equiv.curry (Fin s) (Fin N) (ZMod q))]
  rw [krausApply_subsetLift_replacementKraus_comp S x₀ hK]

private def whBasisOp {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]
    (u : ι → ZMod q × ZMod q) : Matrix (ι → ZMod q) (ι → ZMod q) ℂ :=
  piKronecker (fun i ↦ quditBasisOp (u i))

private lemma trace_conjTranspose_whBasisOp_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (u v : ι → ZMod q × ZMod q) :
    ((whBasisOp u)ᴴ * whBasisOp v).trace =
      if u = v then (q : ℂ) ^ Fintype.card ι else 0 := by
  dsimp [whBasisOp]; rw [piKronecker_conjTranspose, piKronecker_mul, trace_piKronecker]
  simp_rw [trace_conjTranspose_quditBasisOp_mul]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp huv; exact prod_eq_zero (mem_univ i) (by simp [hi])

private lemma linearIndependent_whBasisOp {ι : Type*} [Fintype ι]
    {q : ℕ} [NeZero q] : LinearIndependent ℂ (whBasisOp (ι := ι) (q := q)) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc u
  have htr : ((whBasisOp u)ᴴ * ∑ v : ι → ZMod q × ZMod q, c v • whBasisOp v).trace = 0 := by
    rw [hc, Matrix.mul_zero, trace_zero]
  rw [Finset.mul_sum, trace_sum] at htr
  simp only [Matrix.mul_smul, trace_smul, trace_conjTranspose_whBasisOp_mul, smul_eq_mul] at htr
  rw [Finset.sum_eq_single u] at htr
  · simp only [↓reduceIte] at htr
    exact (mul_eq_zero.mp htr).resolve_right (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  · intro v _ hvu; simp [hvu.symm]
  · simp

private lemma matrix_eq_sum_whBasisOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (A : Matrix (ι → ZMod q) (ι → ZMod q) ℂ) :
    A = ∑ u : ι → ZMod q × ZMod q,
      (((q : ℂ) ^ Fintype.card ι)⁻¹ * ((whBasisOp u)ᴴ * A).trace) • whBasisOp u := by
  let b : Module.Basis (ι → ZMod q × ZMod q) ℂ (Matrix (ι → ZMod q) (ι → ZMod q) ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank (linearIndependent_whBasisOp (ι := ι) (q := q)) <| by
      rw [Module.finrank_matrix, Module.finrank_self, mul_one]
      simp [Fintype.card_pi, ZMod.card q, ← mul_pow]
  have hrep : A = ∑ u : ι → ZMod q × ZMod q, b.repr A u • whBasisOp u := by
    simpa [b] using (b.sum_repr A).symm
  have hcoeff (v : ι → ZMod q × ZMod q) :
      b.repr A v = ((q : ℂ) ^ Fintype.card ι)⁻¹ * ((whBasisOp v)ᴴ * A).trace := by
    have htr : ((whBasisOp v)ᴴ * A).trace = b.repr A v * (q : ℂ) ^ Fintype.card ι := by
      conv_lhs => rw [hrep]
      rw [Finset.mul_sum, trace_sum]
      simp only [Matrix.mul_smul, trace_smul, trace_conjTranspose_whBasisOp_mul, smul_eq_mul]
      rw [Finset.sum_eq_single v]
      · simp
      · intro u _ huv; simp [huv.symm]
      · simp
    rw [htr, mul_comm (b.repr A v), ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))), one_mul]
  conv_lhs => rw [hrep]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [hcoeff u]

private lemma trace_conjTranspose_whBasisOp_mul_subsetLift_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {q : ℕ} [NeZero q] (I : Finset ι) (M : Matrix (I → ZMod q) (I → ZMod q) ℂ)
    {u : ι → ZMod q × ZMod q} {i₀ : ι} (hi₀I : i₀ ∉ I) (hi₀u : u i₀ ≠ 0) :
    ((whBasisOp u)ᴴ * subsetLift I M).trace = 0 := by
  let split : (ι → ZMod q) ≃ ZMod q × ({j : ι // j ≠ i₀} → ZMod q) :=
    { toFun := fun σ ↦ (σ i₀, fun j ↦ σ j.1)
      invFun := fun p j ↦ if h : j = i₀ then p.1 else p.2 ⟨j, h⟩
      left_inv := fun σ ↦ by funext j; by_cases h : j = i₀ <;> simp [h]
      right_inv := fun ⟨x, f⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2]) }
  have hwh_split :
      (whBasisOp u).submatrix split.symm split.symm =
        quditBasisOp (u i₀) ⊗ₖ whBasisOp (fun j : {j : ι // j ≠ i₀} ↦ u j.1) := by
    ext ⟨x₁, f₁⟩ ⟨x₂, f₂⟩
    simp only [submatrix_apply, whBasisOp, piKronecker_apply, kroneckerMap_apply]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
    exact congrArg₂ (· * ·) (by simp [split])
      (Finset.prod_congr rfl fun j _ ↦ by simp [split, j.2])
  let M' : Matrix ({j : ι // j ≠ i₀} → ZMod q) ({j : ι // j ≠ i₀} → ZMod q) ℂ :=
    Matrix.of fun f g ↦
      if ∀ j : {j : ι // j ≠ i₀}, j.1 ∉ I → f j = g j then
        M (fun j : I ↦ f ⟨j.1, fun h ↦ hi₀I (h ▸ j.2)⟩)
          (fun j : I ↦ g ⟨j.1, fun h ↦ hi₀I (h ▸ j.2)⟩)
      else 0
  have hsub_split :
      (subsetLift I M).submatrix split.symm split.symm =
        (1 : Matrix (ZMod q) (ZMod q) ℂ) ⊗ₖ M' := by
    ext ⟨x₁, f₁⟩ ⟨x₂, f₂⟩
    simp only [submatrix_apply, subsetLift_apply, kroneckerMap_apply, Matrix.one_apply, M',
      of_apply]
    have hcond :
        (∀ j ∉ I, split.symm (x₁, f₁) j = split.symm (x₂, f₂) j) ↔
          x₁ = x₂ ∧ ∀ j : {j : ι // j ≠ i₀}, j.1 ∉ I → f₁ j = f₂ j := by
      refine ⟨fun h ↦ ⟨by simpa [split] using h i₀ hi₀I,
        fun j hj ↦ by simpa [split, j.2] using h j.1 hj⟩, ?_⟩
      rintro ⟨hx, hf⟩ j hj
      by_cases hji : j = i₀
      · subst hji; simpa [split] using hx
      · simpa [split, hji] using hf ⟨j, hji⟩ hj
    by_cases hx : x₁ = x₂
    · subst hx
      by_cases hf : ∀ j : {j : ι // j ≠ i₀}, j.1 ∉ I → f₁ j = f₂ j
      · simp only [eq_true (hcond.mpr ⟨rfl, hf⟩), eq_true hf, ↓reduceIte, one_mul]
        congr 1 <;> funext j <;> simp [split, show j.1 ≠ i₀ from fun h ↦ hi₀I (h ▸ j.2)]
      · simp only [eq_false (fun h ↦ hf (hcond.mp h).2), eq_false hf, ↓reduceIte, mul_zero]
    · simp only [eq_false (fun h ↦ hx (hcond.mp h).1), eq_false hx, ↓reduceIte, zero_mul]
  have htr_eq :
      ((whBasisOp u)ᴴ * subsetLift I M).trace =
        (((whBasisOp u)ᴴ * subsetLift I M).submatrix split.symm split.symm).trace := by
    simp only [trace, diag_apply, submatrix_apply]
    exact (Fintype.sum_equiv split.symm _ _ fun _ ↦ rfl).symm
  rw [htr_eq, ← Matrix.submatrix_mul_equiv _ _ split.symm split.symm split.symm,
    ← Matrix.conjTranspose_submatrix, hwh_split, hsub_split, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker]
  have htr0 : ((quditBasisOp (u i₀))ᴴ).trace = 0 := by
    rw [Matrix.trace_conjTranspose, quditBasisOp_def, trace_weylHeisenberg]
    have hne : ¬((u i₀).1 = 0 ∧ (u i₀).2 = 0) := fun ⟨h1, h2⟩ ↦ hi₀u (Prod.ext h1 h2)
    simp [hne]
  rw [htr0, zero_mul]

/-- Weyl–Heisenberg expansion of a single-block operator lifted from a coordinate subset
$I \subseteq \mathrm{Fin}\; N$. -/
theorem subsetLift_block_eq_sum_blockBasisOp {N q : ℕ} [NeZero q]
    (I : Finset (Fin N)) (M : Matrix (I → ZMod q) (I → ZMod q) ℂ) :
    subsetLift I M =
      ∑ u ∈ univ.filter (fun u : Fin N → ZMod q × ZMod q ↦ blockOpSupport u ⊆ I),
        (((q : ℂ) ^ N)⁻¹ * ((blockBasisOp u)ᴴ * subsetLift I M).trace) • blockBasisOp u := by
  have hexp := matrix_eq_sum_whBasisOp (subsetLift I M)
  have hwh (u : Fin N → ZMod q × ZMod q) : whBasisOp u = blockBasisOp u := by
    rw [blockBasisOp_def]; rfl
  simp_rw [hwh, Fintype.card_fin] at hexp
  conv_lhs => rw [hexp]
  symm; refine Finset.sum_subset (filter_subset _ _) fun u _ hu ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hu
  obtain ⟨r₀, hr₀u, hr₀I⟩ := Finset.not_subset.mp hu
  rw [blockOpSupport_def, mem_filter] at hr₀u
  have htr0 := trace_conjTranspose_whBasisOp_mul_subsetLift_eq_zero I M hr₀I hr₀u.2
  rw [hwh] at htr0; rw [htr0, mul_zero, zero_smul]

/-- Weyl–Heisenberg expansion of a full-system operator lifted from a coordinate subset
$S \subseteq \mathrm{Fin}\; s \times \mathrm{Fin}\; N$. -/
theorem blockSubsetLift_eq_sum_errorBasisOp {s N q : ℕ} [NeZero q]
    (S : Finset (Fin s × Fin N)) (M : Matrix (S → ZMod q) (S → ZMod q) ℂ) :
    blockSubsetLift S M =
      ∑ u ∈ univ.filter (fun u : Fin s → Fin N → ZMod q × ZMod q ↦ errorOpSupport u ⊆ S),
        (((q : ℂ) ^ (s * N))⁻¹ * ((errorBasisOp u)ᴴ * blockSubsetLift S M).trace) •
          errorBasisOp u := by
  let e := Equiv.curry (Fin s) (Fin N) (ZMod q)
  have hcur := blockSubsetLift_eq_submatrix_subsetLift S M
  have hwh_err (u : Fin s → Fin N → ZMod q × ZMod q) :
      errorBasisOp u = (whBasisOp (Function.uncurry u)).submatrix e.symm e.symm := by
    ext σ τ; rw [errorBasisOp_def, submatrix_apply, whBasisOp]
    simp only [piKronecker_apply, blockBasisOp_def]
    exact (Fintype.prod_prod_type
      (fun p : Fin s × Fin N ↦ quditBasisOp (u p.1 p.2) (σ p.1 p.2) (τ p.1 p.2))).symm
  have htr_eq (u : Fin s → Fin N → ZMod q × ZMod q) :
      ((errorBasisOp u)ᴴ * blockSubsetLift S M).trace =
        ((whBasisOp (Function.uncurry u))ᴴ * subsetLift S M).trace := by
    rw [hwh_err u, hcur, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm]
    simp only [trace, diag_apply, submatrix_apply]; exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hexp := matrix_eq_sum_whBasisOp (subsetLift S M)
  rw [show Fintype.card (Fin s × Fin N) = s * N by simp] at hexp
  have hfull : blockSubsetLift S M = ∑ u : Fin s → Fin N → ZMod q × ZMod q,
      (((q : ℂ) ^ (s * N))⁻¹ * ((errorBasisOp u)ᴴ * blockSubsetLift S M).trace) •
        errorBasisOp u := by
    conv_lhs => rw [hcur, hexp]
    ext σ τ; simp only [submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Fintype.sum_equiv (Equiv.curry (Fin s) (Fin N) (ZMod q × ZMod q)) _ _ fun v ↦ ?_
    have hv : Function.uncurry (Equiv.curry (Fin s) (Fin N) (ZMod q × ZMod q) v) = v := rfl
    rw [htr_eq, hwh_err, hv, submatrix_apply]
  conv_lhs => rw [hfull]
  symm; refine Finset.sum_subset (filter_subset _ _) fun u _ hu ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hu
  obtain ⟨p₀, hp₀u, hp₀S⟩ := Finset.not_subset.mp hu
  rw [errorOpSupport_def, mem_filter] at hp₀u
  rw [htr_eq, trace_conjTranspose_whBasisOp_mul_subsetLift_eq_zero S M
    (u := Function.uncurry u) hp₀S hp₀u.2, mul_zero, zero_smul]

private lemma isDetectable_sum {Ω ι : Type*} [Fintype Ω] (P : Matrix Ω Ω ℂ) (s : Finset ι)
    (α : ι → ℂ) (E : ι → Matrix Ω Ω ℂ) (h : ∀ i ∈ s, IsDetectable P (E i)) :
    IsDetectable P (∑ i ∈ s, α i • E i) := by
  classical
  rw [isDetectable_def]
  have h' (i : ι) : ∃ c : ℂ, i ∈ s → P * E i * P = c • P := by
    by_cases hi : i ∈ s
    · obtain ⟨c, hc⟩ := (isDetectable_def _ _).mp (h i hi); exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨0, fun hmem ↦ (hi hmem).elim⟩
  choose c hc using h'
  refine ⟨∑ i ∈ s, α i * c i, ?_⟩
  rw [Finset.mul_sum, Finset.sum_mul, sum_smul]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [Matrix.mul_smul, Matrix.smul_mul, hc i hi, smul_smul]

/-- If every Weyl–Heisenberg basis operator supported in $S$ is detectable on $P$, then every
operator lifted from $S$ via `blockSubsetLift S` is detectable on $P$. -/
theorem isDetectable_blockSubsetLift_of_forall_detectable {s N q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} (S : Finset (Fin s × Fin N))
    (hdet : ∀ u : Fin s → Fin N → ZMod q × ZMod q,
      errorOpSupport u ⊆ S → IsDetectable P (errorBasisOp u))
    (M : Matrix (S → ZMod q) (S → ZMod q) ℂ) :
    IsDetectable P (blockSubsetLift S M) := by
  rw [blockSubsetLift_eq_sum_errorBasisOp S M]
  exact isDetectable_sum P _ _ _ fun u hu ↦ hdet u (by simpa using hu)

/-- If every single-block Weyl–Heisenberg basis operator supported in $I$ is locally detectable
on $P_\ell$, then every operator lifted from $I$ via `subsetLift I` is locally detectable on
$P_\ell$. -/
theorem isDetectable_subsetLift_block_of_forall_detectable {s N q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : P.PosSemidef) (ℓ : Fin s) (I : Finset (Fin N))
    (hdet : ∀ uℓ : Fin N → ZMod q × ZMod q,
      blockOpSupport uℓ ⊆ I → IsDetectable (localProjector hP ℓ) (blockBasisOp uℓ))
    (M : Matrix (I → ZMod q) (I → ZMod q) ℂ) :
    IsDetectable (localProjector hP ℓ) (subsetLift I M) := by
  rw [subsetLift_block_eq_sum_blockBasisOp I M]
  exact isDetectable_sum (localProjector hP ℓ) _ _ _ fun uℓ hu ↦ hdet uℓ (by simpa using hu)

/-! ### 3. Operational Erasure Correctability, KL Detectability, and Definition 2 Bridge -/

private lemma subsetLift_injective {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (I : Finset ι) : Function.Injective (subsetLift (ι := ι) (q := q) I) := by
  intro A B hAB
  let extI (σ : I → ZMod q) : ι → ZMod q := fun j ↦ if hj : j ∈ I then σ ⟨j, hj⟩ else 0
  ext σ τ
  have h := congr_fun₂ hAB (extI σ) (extI τ)
  have hcompl : ∀ j ∉ I, extI σ j = extI τ j := fun j hj ↦ by simp [extI, hj]
  have hσ : (fun j : I ↦ extI σ j.1) = σ := by funext j; simp [extI, j.2]
  have hτ : (fun j : I ↦ extI τ j.1) = τ := by funext j; simp [extI, j.2]
  simpa only [subsetLift_apply, eq_true hcompl, ↓reduceIte, hσ, hτ] using h

private lemma isKrausFamily_subsetRestrictLift {ι A : Type*} [Finite ι] [DecidableEq ι]
    [Fintype A] {q : ℕ} [NeZero q] {I J : Finset ι} (hIJ : I ⊆ J)
    {K : A → Matrix (I → ZMod q) (I → ZMod q) ℂ} (hK : IsKrausFamily K) :
    IsKrausFamily (fun a ↦ subsetRestrictLift hIJ (K a)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [isKrausFamily_def] at hK ⊢; apply subsetLift_injective J
  rw [subsetLift_sum, subsetLift_one]
  simp_rw [← subsetLift_mul, ← subsetLift_conjTranspose, subsetLift_mono hIJ,
    subsetLift_conjTranspose, subsetLift_mul]
  rw [← subsetLift_sum, hK, subsetLift_one]

/-- Monotonicity of operational erasure correctability: if $T \subseteq S$ and $S$ is erasure
correctable on $P$, then $T$ is erasure correctable on $P$. -/
theorem IsErasureCorrectable.mono {s N q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    {T S : Finset (Fin s × Fin N)} (hTS : T ⊆ S) (hS : IsErasureCorrectable P S) :
    IsErasureCorrectable P T := by
  rw [isErasureCorrectable_def] at hS ⊢
  rcases hS with ⟨m', Rec, hRec, hcorr⟩
  refine ⟨m', Rec, hRec, fun m K hK ρ hρ ↦ ?_⟩
  let K' : Fin m → Matrix (S → ZMod q) (S → ZMod q) ℂ := fun a ↦ subsetRestrictLift hTS (K a)
  have hlift (a : Fin m) : blockSubsetLift S (K' a) = blockSubsetLift T (K a) := by
    rw [blockSubsetLift_eq_submatrix_subsetLift, blockSubsetLift_eq_submatrix_subsetLift,
      subsetLift_mono hTS]
  simpa only [hlift] using hcorr m K' (isKrausFamily_subsetRestrictLift hTS hK) ρ hρ

private lemma subsetLift_piKronecker_quditBasisOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (I : Finset ι) (u : ι → ZMod q × ZMod q) (hu : ∀ i ∉ I, u i = 0) :
    subsetLift I (piKronecker (fun i : I ↦ quditBasisOp (u i.1))) = whBasisOp u := by
  ext σ τ; rw [subsetLift_apply, whBasisOp]; simp only [piKronecker_apply]
  rw [← Finset.prod_mul_prod_compl I, (Finset.prod_coe_sort I _).symm]
  by_cases hcompl : ∀ i ∉ I, σ i = τ i
  · simp only [eq_true hcompl, ↓reduceIte]
    have h1 : (∏ i ∈ Iᶜ, quditBasisOp (u i) (σ i) (τ i)) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have hiI := Finset.mem_compl.mp hi; simp [hu i hiI, hcompl i hiI]
    rw [h1, mul_one]
  · simp only [eq_false hcompl, ↓reduceIte]
    push Not at hcompl; obtain ⟨i, hiI, hne⟩ := hcompl
    have h0 : (∏ i' ∈ Iᶜ, quditBasisOp (u i') (σ i') (τ i')) = 0 :=
      Finset.prod_eq_zero (Finset.mem_compl.mpr hiI) (by simp [hu i hiI, hne])
    rw [h0, mul_zero]

private def twoKrausOfUnitary {α : Type*} [DecidableEq α] (U : Matrix α α ℂ) :
    Fin 2 → Matrix α α ℂ :=
  ![(Real.sqrt 2 : ℂ)⁻¹ • (1 : Matrix α α ℂ), (Real.sqrt 2 : ℂ)⁻¹ • U]

private lemma inv_sqrt_two_mul_star :
    (Real.sqrt 2 : ℂ)⁻¹ * star ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [star_inv₀, RCLike.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma isKrausFamily_twoKrausOfUnitary {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : Uᴴ * U = 1) : IsKrausFamily (twoKrausOfUnitary U) := by
  rw [isKrausFamily_def, Fin.sum_univ_two]
  simp only [twoKrausOfUnitary, Matrix.cons_val_zero, Matrix.cons_val_one, conjTranspose_smul,
    conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, hU, ← add_smul,
    inv_sqrt_two_mul_star]
  rw [show (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 by norm_num, one_smul]

private lemma isDetectable_of_twoKraus_kl {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P E : Matrix Ω Ω ℂ} {K : Fin 2 → Matrix Ω Ω ℂ}
    (hK0 : K 0 = (Real.sqrt 2 : ℂ)⁻¹ • (1 : Matrix Ω Ω ℂ))
    (hK1 : K 1 = (Real.sqrt 2 : ℂ)⁻¹ • E)
    (hkl : ∃ C : Fin 2 → Fin 2 → ℂ, ∀ a b, P * (K a)ᴴ * K b * P = C a b • P) :
    IsDetectable P E := by
  rcases hkl with ⟨C, hC⟩; have h01 := hC 0 1
  rw [hK0, hK1, conjTranspose_smul, conjTranspose_one] at h01
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
    inv_sqrt_two_mul_star] at h01
  rw [isDetectable_def]
  exact ⟨2 * C 0 1, by simpa [smul_smul] using congrArg (fun M ↦ (2 : ℂ) • M) h01⟩

private lemma exists_krausFamily_comp_hom {β Ω A B : Type*} [Fintype β] [DecidableEq β]
    [Fintype Ω] [Fintype A] [Fintype B] {R : A → Matrix β β ℂ} {D : B → Matrix β β ℂ}
    (hR : IsKrausFamily R) (hD : IsKrausFamily D)
    (φ : Matrix β β ℂ → Matrix Ω Ω ℂ) (hφ_mul : ∀ X Y, φ (X * Y) = φ X * φ Y) :
    ∃ (m : ℕ) (C : Fin m → Matrix β β ℂ), IsKrausFamily C ∧
      ∀ X : Matrix Ω Ω ℂ, krausApply (fun i ↦ φ (C i)) X =
        krausApply (fun a ↦ φ (R a)) (krausApply (fun b ↦ φ (D b)) X) := by
  let e := Fintype.equivFin (A × B)
  refine ⟨Fintype.card (A × B), fun i ↦ R (e.symm i).1 * D (e.symm i).2, ?_, ?_⟩
  · rw [isKrausFamily_def] at hR hD ⊢
    refine (Equiv.sum_comp e.symm (fun p : A × B ↦ (R p.1 * D p.2)ᴴ * (R p.1 * D p.2))).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner (b : B) : (∑ a : A, (R a * D b)ᴴ * (R a * D b)) = (D b)ᴴ * D b := by
      have hterm (a : A) : (R a * D b)ᴴ * (R a * D b) = (D b)ᴴ * ((R a)ᴴ * R a) * D b := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, hR, Matrix.mul_one]
    simp_rw [hinner, hD]
  · intro X; rw [krausApply_def]
    exact (Equiv.sum_comp e.symm (fun p : A × B ↦
      φ (R p.1 * D p.2) * X * (φ (R p.1 * D p.2))ᴴ)).trans (krausApply_comp_hom φ hφ_mul R D X)

/-- **Rains / Knill–Laflamme equivalence for operational erasure correctability**:
a coordinate subset $S \subseteq \mathrm{Fin}\; s \times \mathrm{Fin}\; N$ is erasure correctable
on an orthogonal code projector $P$ if and only if every Weyl–Heisenberg basis operator supported
in $S$ is detectable on $P$. -/
theorem isErasureCorrectable_iff_forall_detectable {s N q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hPHerm : P.IsHermitian) (hPidem : P * P = P) (S : Finset (Fin s × Fin N)) :
    IsErasureCorrectable P S ↔
      ∀ u : Fin s → Fin N → ZMod q × ZMod q,
        errorOpSupport u ⊆ S → IsDetectable P (errorBasisOp u) := by
  classical
  refine ⟨?_, ?_⟩
  · intro hcorr u huS
    rw [isErasureCorrectable_def] at hcorr; rcases hcorr with ⟨m', Rec, hRec, hfix⟩
    let US : Matrix (S → ZMod q) (S → ZMod q) ℂ :=
      piKronecker (fun p : S ↦ quditBasisOp (Function.uncurry u p.1))
    have hUS_lift : blockSubsetLift S US = errorBasisOp u := by
      rw [blockSubsetLift_eq_submatrix_subsetLift]
      have hu_zero : ∀ p ∉ S, Function.uncurry u p = 0 := fun p hp ↦ by
        by_contra hne
        exact hp (huS (by rw [errorOpSupport_def, mem_filter]; exact ⟨mem_univ p, hne⟩))
      rw [show US = piKronecker (fun p : S ↦ quditBasisOp (Function.uncurry u p.1)) from rfl,
        subsetLift_piKronecker_quditBasisOp S (Function.uncurry u) hu_zero]
      ext σ τ; rw [submatrix_apply, whBasisOp, errorBasisOp_def]
      simp only [piKronecker_apply, blockBasisOp_def]
      exact Fintype.prod_prod_type
        (fun p : Fin s × Fin N ↦ quditBasisOp (u p.1 p.2) (σ p.1 p.2) (τ p.1 p.2))
    let K := twoKrausOfUnitary US
    have hK : IsKrausFamily K := isKrausFamily_twoKrausOfUnitary
      (by simp [US, piKronecker_conjTranspose, piKronecker_mul, piKronecker_one])
    have hkl := (kl_condition hPHerm hPidem (fun a ↦ blockSubsetLift S (K a))
      (isKrausFamily_blockSubsetLift S hK)).mp ⟨m', Rec, hRec, hfix 2 K hK⟩
    exact isDetectable_of_twoKraus_kl
      (by simp [K, twoKrausOfUnitary, blockSubsetLift_smul])
      (by simp [K, twoKrausOfUnitary, blockSubsetLift_smul, hUS_lift]) hkl
  · intro hdet
    rw [isErasureCorrectable_def]
    let x₀ : S → ZMod q := 0
    let D (x : S → ZMod q) := blockSubsetLift S (replacementKraus x₀ x)
    have hD : IsKrausFamily D :=
      isKrausFamily_blockSubsetLift S (isKrausFamily_replacementKraus x₀)
    have hC_ex (x y : S → ZMod q) : ∃ c : ℂ, P * (D x)ᴴ * D y * P = c • P := by
      have hmul : (D x)ᴴ * D y =
          blockSubsetLift S ((replacementKraus x₀ x)ᴴ * replacementKraus x₀ y) := by simp [D]
      rw [Matrix.mul_assoc P (D x)ᴴ (D y), hmul]
      exact (isDetectable_def _ _).mp (isDetectable_blockSubsetLift_of_forall_detectable S hdet _)
    choose C hC using hC_ex
    obtain ⟨m', Rec', hRec', hfix'⟩ := (kl_condition hPHerm hPidem D hD).mpr ⟨C, hC⟩
    obtain ⟨m'', Rec, hRec, hcomp⟩ := exists_krausFamily_comp_hom hRec' hD id (fun _ _ ↦ rfl)
    refine ⟨m'', Rec, hRec, fun m K hK ρ hρ ↦ ?_⟩
    dsimp only [id] at hcomp
    rw [hcomp, krausApply_blockSubsetLift_replacementKraus_comp S x₀ hK ρ]; exact hfix' ρ hρ

private def blockRecEquiv (s N : ℕ) (i : Fin (s * N)) :
    uniformBlockRecoverySet s N i ≃ Fin N where
  toFun k := (finProdFinEquiv.symm k.1).2
  invFun r := ⟨finProdFinEquiv ((finProdFinEquiv.symm i).1, r), by
    rw [mem_uniformBlockRecoverySet_iff]; simp⟩
  left_inv k := Subtype.ext <| by
    change finProdFinEquiv ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm k.1).2) = k.1
    rw [← mem_uniformBlockRecoverySet_iff.mp k.2]
    exact Equiv.apply_symm_apply finProdFinEquiv k.1
  right_inv r := by simp

private lemma subsetLift_uniformBlockRecoverySet_eq {s N q : ℕ} (i : Fin (s * N))
    (M : Matrix (uniformBlockRecoverySet s N i → ZMod q)
      (uniformBlockRecoverySet s N i → ZMod q) ℂ) :
    let eCfg : (uniformBlockRecoverySet s N i → ZMod q) ≃ (Fin N → ZMod q) :=
      Equiv.arrowCongr (blockRecEquiv s N i) (Equiv.refl (ZMod q))
    subsetLift (uniformBlockRecoverySet s N i) M =
      (subsystemLift (finProdFinEquiv.symm i).1
        (M.submatrix eCfg.symm eCfg.symm)).submatrix
          (blockCfgEquiv s N q).symm (blockCfgEquiv s N q).symm := by
  intro eCfg
  let ℓ := (finProdFinEquiv.symm i).1
  ext σ τ; simp only [subsetLift_apply, submatrix_apply, subsystemLift_apply]
  have hiff : (∀ j ∉ uniformBlockRecoverySet s N i, σ j = τ j) ↔
      ∀ j ≠ ℓ, (blockCfgEquiv s N q).symm σ j = (blockCfgEquiv s N q).symm τ j := by
    refine ⟨fun h j hj ↦ funext fun r ↦ ?_, fun h j hj ↦ ?_⟩
    · rw [blockCfgEquiv_symm_apply, blockCfgEquiv_symm_apply]
      exact h _ (by rw [mem_uniformBlockRecoverySet_iff]; simpa [ℓ] using hj)
    · rw [mem_uniformBlockRecoverySet_iff] at hj
      have hr := congrFun (h (finProdFinEquiv.symm j).1 hj) (finProdFinEquiv.symm j).2
      rwa [blockCfgEquiv_symm_apply, blockCfgEquiv_symm_apply,
        Equiv.apply_symm_apply finProdFinEquiv j] at hr
  split_ifs with h1 h2 h2
  · congr 1 <;> funext k <;>
    · change _ =
        (blockCfgEquiv s N q).symm _ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm k.1).2
      rw [blockCfgEquiv_symm_apply, ← mem_uniformBlockRecoverySet_iff.mp k.2,
        Equiv.apply_symm_apply finProdFinEquiv k.1]
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h2)).elim
  · rfl

private lemma subsetLift_subset_uniformBlockRecoverySet_eq {s N q : ℕ} {i : Fin (s * N)}
    {I : Finset (Fin (s * N))} (hI : I ⊆ uniformBlockRecoverySet s N i) (J : Finset (Fin N))
    (hIJ : ∀ k : Fin (s * N), k ∈ I ↔
      (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm i).1 ∧ (finProdFinEquiv.symm k).2 ∈ J)
    (eSub : I ≃ J) (heSub : ∀ k : I, (eSub k).1 = (finProdFinEquiv.symm k.1).2)
    (M : Matrix (I → ZMod q) (I → ZMod q) ℂ) :
    let eCfg : (I → ZMod q) ≃ (J → ZMod q) := Equiv.arrowCongr eSub (Equiv.refl (ZMod q))
    subsetLift I M =
      (subsystemLift (finProdFinEquiv.symm i).1
        (subsetLift J (M.submatrix eCfg.symm eCfg.symm))).submatrix
          (blockCfgEquiv s N q).symm (blockCfgEquiv s N q).symm := by
  intro eCfg
  let ℓ := (finProdFinEquiv.symm i).1
  ext σ τ; simp only [subsetLift_apply, submatrix_apply, subsystemLift_apply]
  have hiff : (∀ j ∉ I, σ j = τ j) ↔
      (∀ j ≠ ℓ, (blockCfgEquiv s N q).symm σ j = (blockCfgEquiv s N q).symm τ j) ∧
      (∀ r ∉ J, (blockCfgEquiv s N q).symm σ ℓ r = (blockCfgEquiv s N q).symm τ ℓ r) := by
    refine ⟨fun h ↦ ⟨fun j hj ↦ funext fun r ↦ ?_, fun r hr ↦ ?_⟩, ?_⟩
    · rw [blockCfgEquiv_symm_apply, blockCfgEquiv_symm_apply]
      exact h _ fun hmem ↦ by
        have h1 := ((hIJ _).mp hmem).1; rw [Equiv.symm_apply_apply] at h1; exact hj h1
    · rw [blockCfgEquiv_symm_apply, blockCfgEquiv_symm_apply]
      exact h _ fun hmem ↦ by
        have h2 := ((hIJ _).mp hmem).2; rw [Equiv.symm_apply_apply] at h2; exact hr h2
    · rintro ⟨hout, hin⟩ j hj
      by_cases hblock : (finProdFinEquiv.symm j).1 = ℓ
      · have h := hin (finProdFinEquiv.symm j).2 fun hr ↦ hj ((hIJ j).mpr ⟨hblock, hr⟩)
        rwa [blockCfgEquiv_symm_apply, blockCfgEquiv_symm_apply, ← hblock,
          Equiv.apply_symm_apply finProdFinEquiv j] at h
      · have h := congrFun (hout (finProdFinEquiv.symm j).1 hblock) (finProdFinEquiv.symm j).2
        rwa [blockCfgEquiv_symm_apply, blockCfgEquiv_symm_apply,
          Equiv.apply_symm_apply finProdFinEquiv j] at h
  split_ifs with h1 h2 h3 h2 h3
  · congr 1 <;> funext k <;>
    · change _ = (blockCfgEquiv s N q).symm _ (finProdFinEquiv.symm i).1 (eSub k).1
      rw [blockCfgEquiv_symm_apply, heSub k, ← mem_uniformBlockRecoverySet_iff.mp (hI k.2),
        Equiv.apply_symm_apply finProdFinEquiv k.1]
  · exact (h3 (hiff.mp h1).2).elim
  · exact (h2 (hiff.mp h1).1).elim
  · exact (h1 (hiff.mpr ⟨h2, h3⟩)).elim
  · rfl
  · rfl

/-- **Exact Bridge: Definition 2 (`IsDisjointQuantumLRC`) ↔ `HasLocalDistanceAtLeast`**:
A code projector $P$ on $s$ uniform disjoint recovery blocks of size $N \le r + \delta - 1$
($\delta \ge 1$) defines a disjoint $(r, \delta)$-qLRC on `Fin (s * N)` with recovery sets
`uniformBlockRecoverySet s N` if and only if every recovery block $J_\ell$ has local minimum
distance at least $\delta$. -/
theorem isDisjointQuantumLRC_uniformBlock_iff_hasLocalDistanceAtLeast
    {s N r δ q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hPHerm : P.IsHermitian) (hPidem : P * P = P) (hP : P.PosSemidef)
    (hN : N ≤ r + δ - 1) (hδ : 1 ≤ δ) :
    IsDisjointQuantumLRC r δ (flattenProjector P) (uniformBlockRecoverySet s N) ↔
      HasLocalDistanceAtLeast hP δ := by
  classical
  by_cases hN0 : N = 0
  · subst hN0
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [hasLocalDistanceAtLeast_def]; intro ℓ
      rw [hasLocalBlockDistanceAtLeast_def]; intro uℓ _; rw [isDetectable_def]
      exact ⟨1, by rw [show uℓ = 0 from funext fun r ↦ Fin.elim0 r, blockBasisOp_zero,
        Matrix.mul_one, localProjector_mul_self, one_smul]⟩
    · rw [isDisjointQuantumLRC_def, isQuantumLRC_def]
      exact ⟨⟨fun i ↦ Fin.elim0 (Fin.cast (Nat.mul_zero s) i),
        fun i ↦ Fin.elim0 (Fin.cast (Nat.mul_zero s) i)⟩,
        uniformBlockRecoverySet_disjoint_or_eq s 0⟩
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
    let eFlat := blockCfgEquiv s N q
    refine ⟨?_, ?_⟩
    · intro hLRC
      rw [hasLocalDistanceAtLeast_def]; intro ℓ
      rw [hasLocalBlockDistanceAtLeast_def]; intro uℓ huℓ
      rw [isDisjointQuantumLRC_def, isQuantumLRC_def] at hLRC
      let i : Fin (s * N) := finProdFinEquiv (ℓ, ⟨0, hN_pos⟩)
      have hi_fst : (finProdFinEquiv.symm i).1 = ℓ := by simp [i]
      let J : Finset (Fin N) := blockOpSupport uℓ
      let fEmbed : Fin N ↪ Fin (s * N) :=
        ⟨fun r' ↦ finProdFinEquiv (ℓ, r'),
          fun r₁ r₂ h ↦ by simpa using congrArg Prod.snd (finProdFinEquiv.injective h)⟩
      let I : Finset (Fin (s * N)) := J.map fEmbed
      have hIJ (k : Fin (s * N)) :
          k ∈ I ↔ (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm i).1 ∧
            (finProdFinEquiv.symm k).2 ∈ J := by
        simp only [I, mem_map, hi_fst]
        refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨(finProdFinEquiv.symm k).2, h2, by
          change finProdFinEquiv (ℓ, (finProdFinEquiv.symm k).2) = k
          rw [← h1]; exact Equiv.apply_symm_apply finProdFinEquiv k⟩⟩
        rintro ⟨r', hr', rfl⟩
        change (finProdFinEquiv.symm (finProdFinEquiv (ℓ, r'))).1 = ℓ ∧
          (finProdFinEquiv.symm (finProdFinEquiv (ℓ, r'))).2 ∈ J
        rw [Equiv.symm_apply_apply]; exact ⟨rfl, hr'⟩
      have hIR : I ⊆ uniformBlockRecoverySet s N i := fun k hk ↦
        mem_uniformBlockRecoverySet_iff.mpr ((hIJ k).mp hk).1
      have hIcard : I.card ≤ δ - 1 := by
        rw [card_map, show J.card = blockOpWeight uℓ by rw [blockOpWeight_def]]; omega
      obtain ⟨m', Rec, hRec, hcorr⟩ := hLRC.1.2 i I hIR hIcard
      let eSub : I ≃ J :=
        { toFun := fun k ↦ ⟨(finProdFinEquiv.symm k.1).2, ((hIJ k.1).mp k.2).2⟩
          invFun := fun r' ↦ ⟨fEmbed r'.1, mem_map.mpr ⟨r'.1, r'.2, rfl⟩⟩
          left_inv := fun k ↦ Subtype.ext <| by
            change finProdFinEquiv (ℓ, (finProdFinEquiv.symm k.1).2) = k.1
            have h1 := ((hIJ k.1).mp k.2).1; rw [hi_fst] at h1
            rw [← h1]; exact Equiv.apply_symm_apply finProdFinEquiv k.1
          right_inv := fun r' ↦ Subtype.ext <| by
            change (finProdFinEquiv.symm (finProdFinEquiv (ℓ, r'.1))).2 = r'.1
            rw [Equiv.symm_apply_apply] }
      let eSubCfg := Equiv.arrowCongr eSub (Equiv.refl (ZMod q))
      let eRecCfg := Equiv.arrowCongr (blockRecEquiv s N i) (Equiv.refl (ZMod q))
      let UJ : Matrix (J → ZMod q) (J → ZMod q) ℂ :=
        piKronecker (fun r' : J ↦ quditBasisOp (uℓ r'.1))
      have hUJ_lift : subsetLift J UJ = blockBasisOp uℓ := by
        have hu_zero : ∀ r' ∉ J, uℓ r' = 0 := fun r' hr' ↦ by
          by_contra hne
          exact hr' (by rw [show J = blockOpSupport uℓ from rfl, blockOpSupport_def, mem_filter]
                        exact ⟨mem_univ r', hne⟩)
        rw [subsetLift_piKronecker_quditBasisOp J uℓ hu_zero, blockBasisOp_def]; rfl
      let KJ := twoKrausOfUnitary UJ
      have hKJ : IsKrausFamily KJ := isKrausFamily_twoKrausOfUnitary
        (by simp [UJ, piKronecker_conjTranspose, piKronecker_mul, piKronecker_one])
      let KI (a : Fin 2) := (KJ a).submatrix eSubCfg eSubCfg
      let RecBlock (a : Fin m') := (Rec a).submatrix eRecCfg.symm eRecCfg.symm
      have hfixBlock : ∀ ρ ∈ CodeDensityStates P,
          krausApply (fun a ↦ subsystemLift ℓ (RecBlock a))
            (krausApply (fun b ↦ subsystemLift ℓ (subsetLift J (KJ b))) ρ) = ρ := by
        intro ρ hρ
        have hflat := hcorr 2 KI ((isKrausFamily_submatrix_equiv eSubCfg.symm KJ).mpr hKJ)
          (ρ.submatrix eFlat.symm eFlat.symm)
          ((mem_codeDensityStates_flattenProjector_iff P ρ).mpr hρ)
        have hRec_eq (a : Fin m') :
            subsetLift (uniformBlockRecoverySet s N i) (Rec a) =
              (subsystemLift ℓ (RecBlock a)).submatrix eFlat.symm eFlat.symm := by
          have h := subsetLift_uniformBlockRecoverySet_eq i (Rec a)
          dsimp only at h; rwa [hi_fst] at h
        have hKI_eq (b : Fin 2) :
            subsetLift I (KI b) =
              (subsystemLift ℓ (subsetLift J (KJ b))).submatrix eFlat.symm eFlat.symm := by
          have h := subsetLift_subset_uniformBlockRecoverySet_eq hIR J hIJ eSub (fun _ ↦ rfl) (KI b)
          dsimp only at h
          have hsub : (KI b).submatrix eSubCfg.symm eSubCfg.symm = KJ b := by ext x y; simp [KI]
          rwa [hi_fst, hsub] at h
        simp_rw [hRec_eq, hKI_eq, ← submatrix_krausApply_equiv eFlat] at hflat
        simpa [submatrix_submatrix] using congrArg (fun M ↦ M.submatrix eFlat eFlat) hflat
      have hkl := (local_kl_condition hPHerm hPidem hP ℓ (fun b ↦ subsetLift J (KJ b))
        (isKrausFamily_subsetLift J hKJ)).mp
        ⟨m', RecBlock, (isKrausFamily_submatrix_equiv eRecCfg Rec).mpr hRec, hfixBlock⟩
      exact isDetectable_of_twoKraus_kl
        (by simp [KJ, twoKrausOfUnitary, subsetLift_smul])
        (by simp [KJ, twoKrausOfUnitary, subsetLift_smul, hUJ_lift]) hkl
    · intro hloc
      rw [hasLocalDistanceAtLeast_def] at hloc
      rw [isDisjointQuantumLRC_def, isQuantumLRC_def]
      refine ⟨⟨fun i ↦ ⟨mem_uniformBlockRecoverySet_self s N i,
          by rw [card_uniformBlockRecoverySet]; exact hN⟩, ?_⟩,
        uniformBlockRecoverySet_disjoint_or_eq s N⟩
      intro i I hIR hIcard
      let ℓ := (finProdFinEquiv.symm i).1
      let J : Finset (Fin N) := I.image (fun k ↦ (finProdFinEquiv.symm k).2)
      have hIJ (k : Fin (s * N)) :
          k ∈ I ↔ (finProdFinEquiv.symm k).1 = ℓ ∧ (finProdFinEquiv.symm k).2 ∈ J := by
        refine ⟨fun hk ↦ ⟨mem_uniformBlockRecoverySet_iff.mp (hIR hk), mem_image_of_mem _ hk⟩, ?_⟩
        rintro ⟨h1, h2⟩
        rcases mem_image.mp h2 with ⟨k', hk', h2'⟩
        have heq : k' = k := finProdFinEquiv.symm.injective
          (Prod.ext ((mem_uniformBlockRecoverySet_iff.mp (hIR hk')).trans h1.symm) h2')
        rwa [← heq]
      have hJcard : J.card ≤ I.card := card_image_le
      let eSub : I ≃ J :=
        { toFun := fun k ↦ ⟨(finProdFinEquiv.symm k.1).2, mem_image_of_mem _ k.2⟩
          invFun := fun r' ↦ ⟨finProdFinEquiv (ℓ, r'.1), (hIJ _).mpr ⟨by simp, by simp [r'.2]⟩⟩
          left_inv := fun k ↦ Subtype.ext <| by
            change finProdFinEquiv ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm k.1).2) = k.1
            rw [← mem_uniformBlockRecoverySet_iff.mp (hIR k.2)]
            exact Equiv.apply_symm_apply finProdFinEquiv k.1
          right_inv := fun r' ↦ Subtype.ext <| by simp }
      let eSubCfg := Equiv.arrowCongr eSub (Equiv.refl (ZMod q))
      let eRecCfg := Equiv.arrowCongr (blockRecEquiv s N i) (Equiv.refl (ZMod q))
      let x₀ : J → ZMod q := 0
      let DJ (x : J → ZMod q) := subsetLift J (replacementKraus x₀ x)
      have hDJ : IsKrausFamily DJ := isKrausFamily_subsetLift J (isKrausFamily_replacementKraus x₀)
      have hdetJ (uℓ : Fin N → ZMod q × ZMod q) (huℓ : blockOpSupport uℓ ⊆ J) :
          IsDetectable (localProjector hP ℓ) (blockBasisOp uℓ) := by
        have hw : blockOpWeight uℓ < δ := by
          rw [blockOpWeight_def]; have hle := card_le_card huℓ; omega
        have hlocℓ := hloc ℓ; rw [hasLocalBlockDistanceAtLeast_def] at hlocℓ; exact hlocℓ uℓ hw
      have hC_ex (x y : J → ZMod q) :
          ∃ c : ℂ, localProjector hP ℓ * (DJ x)ᴴ * DJ y * localProjector hP ℓ =
            c • localProjector hP ℓ := by
        have hmul : (DJ x)ᴴ * DJ y =
            subsetLift J ((replacementKraus x₀ x)ᴴ * replacementKraus x₀ y) := by simp [DJ]
        rw [Matrix.mul_assoc (localProjector hP ℓ) (DJ x)ᴴ (DJ y), hmul]
        exact (isDetectable_def _ _).mp
          (isDetectable_subsetLift_block_of_forall_detectable hP ℓ J hdetJ _)
      choose C hC using hC_ex
      obtain ⟨m', Rec', hRec', hfix'⟩ := (local_kl_condition hPHerm hPidem hP ℓ DJ hDJ).mpr ⟨C, hC⟩
      obtain ⟨m'', RecBlock, hRecBlock, hcompBlock⟩ :=
        exists_krausFamily_comp_hom hRec' hDJ
          (subsystemLift (α := fun _ : Fin s ↦ Fin N → ZMod q) ℓ)
          (subsystemLift_mul (α := fun _ : Fin s ↦ Fin N → ZMod q) ℓ)
      let Rec (a : Fin m'') := (RecBlock a).submatrix eRecCfg eRecCfg
      refine ⟨m'', Rec, (isKrausFamily_submatrix_equiv eRecCfg.symm RecBlock).mpr hRecBlock,
        fun m K hK ρ' hρ' ↦ ?_⟩
      let Rec'R (a : Fin m') := (Rec' a).submatrix eRecCfg eRecCfg
      have hliftRec (M : Matrix (Fin N → ZMod q) (Fin N → ZMod q) ℂ) :
          subsetLift (uniformBlockRecoverySet s N i) (M.submatrix eRecCfg eRecCfg) =
            (subsystemLift ℓ M).submatrix eFlat.symm eFlat.symm := by
        have h := subsetLift_uniformBlockRecoverySet_eq i (M.submatrix eRecCfg eRecCfg)
        dsimp only at h
        rwa [show (M.submatrix eRecCfg eRecCfg).submatrix eRecCfg.symm eRecCfg.symm = M by
          ext x y; simp] at h
      have hDI_lift (x : I → ZMod q) :
          subsetLift I (replacementKraus (eSubCfg.symm x₀) x) =
            (subsystemLift ℓ (DJ (eSubCfg x))).submatrix eFlat.symm eFlat.symm := by
        have h := subsetLift_subset_uniformBlockRecoverySet_eq hIR J hIJ eSub (fun _ ↦ rfl)
          (replacementKraus (eSubCfg.symm x₀) x)
        dsimp only at h
        have hsub : (replacementKraus (eSubCfg.symm x₀) x).submatrix eSubCfg.symm eSubCfg.symm =
            replacementKraus x₀ (eSubCfg x) := by
          ext a b
          simp only [submatrix_apply, replacementKraus_apply, Matrix.single_apply,
            eSubCfg.symm.injective.eq_iff,
            show x = eSubCfg.symm b ↔ eSubCfg x = b from
              ⟨fun hx ↦ by rw [hx]; simp, fun hx ↦ by rw [← hx]; simp⟩]
        rwa [hsub] at h
      have hflat_inv (X : Matrix (Fin (s * N) → ZMod q) (Fin (s * N) → ZMod q) ℂ) :
          X = (X.submatrix eFlat eFlat).submatrix eFlat.symm eFlat.symm := by ext σ τ; simp
      have hDI_sum (X : Matrix (Fin (s * N) → ZMod q) (Fin (s * N) → ZMod q) ℂ) :
          krausApply (fun x ↦ subsetLift I (replacementKraus (eSubCfg.symm x₀) x)) X =
            (krausApply (fun x ↦ subsystemLift ℓ (DJ x)) (X.submatrix eFlat eFlat)).submatrix
              eFlat.symm eFlat.symm := by
        conv_lhs => rw [hflat_inv X]
        simp_rw [hDI_lift, ← submatrix_krausApply_equiv eFlat]
        congr 1; rw [krausApply_def, krausApply_def]
        exact Equiv.sum_comp eSubCfg (fun x ↦
          subsystemLift ℓ (DJ x) * X.submatrix eFlat eFlat * (subsystemLift ℓ (DJ x))ᴴ)
      have hcomp_lift (X : Matrix (Fin (s * N) → ZMod q) (Fin (s * N) → ZMod q) ℂ) :
          krausApply (fun a ↦ subsetLift (uniformBlockRecoverySet s N i) (Rec a)) X =
            krausApply (fun a ↦ subsetLift (uniformBlockRecoverySet s N i) (Rec'R a))
              (krausApply (fun x ↦ subsetLift I (replacementKraus (eSubCfg.symm x₀) x)) X) := by
        rw [hDI_sum]; conv_lhs => rw [hflat_inv X]
        simp_rw [Rec, Rec'R, hliftRec, ← submatrix_krausApply_equiv eFlat]
        exact congrArg (fun M ↦ M.submatrix eFlat.symm eFlat.symm)
          (hcompBlock (X.submatrix eFlat eFlat))
      rw [hcomp_lift, krausApply_subsetLift_replacementKraus_comp I (eSubCfg.symm x₀) hK ρ',
        hDI_sum]
      let ρ₀ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ := ρ'.submatrix eFlat eFlat
      have hρ₀ : ρ₀ ∈ CodeDensityStates P := by
        rw [← mem_codeDensityStates_flattenProjector_iff P ρ₀, ← hflat_inv ρ']; exact hρ'
      simp_rw [Rec'R, hliftRec, ← submatrix_krausApply_equiv eFlat]
      rw [hfix' ρ₀ hρ₀, ← hflat_inv ρ']

/-! ### 4. Local-plus-Global KL Detectability on $\mathcal{T}_{d,\delta}$ -/

/-- **Local-plus-global KL detectability on $\mathcal{T}_{d,\delta}$**:
if a code projector $P$ has global distance at least $d$ and local distance at least $\delta$,
then every Weyl–Heisenberg basis operator $E_{\boldsymbol{u}}$ whose block weight profile
`errorBlockWeight u` lies in `correctablePatterns s N d δ` is detectable on $P$:
$$P E_{\boldsymbol{u}} P = \left(\prod_{\ell \notin V} C^{(\ell)}\right) C_{\mathrm{global}} P.$$ -/
theorem detectable_errorBasisOp_of_mem_correctablePatterns {s N q d δ : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hPidem : P * P = P) (hP : P.PosSemidef)
    (hglob : HasGlobalDistanceAtLeast P d)
    (hloc : HasLocalDistanceAtLeast hP δ)
    {u : Fin s → Fin N → ZMod q × ZMod q}
    (hu : errorBlockWeight u ∈ correctablePatterns s N d δ) :
    IsDetectable P (errorBasisOp u) := by
  rw [mem_correctablePatterns_def] at hu
  rcases hu with ⟨V, hVsum, hVcompl⟩
  rw [hasGlobalDistanceAtLeast_def] at hglob
  rw [hasLocalDistanceAtLeast_def] at hloc
  let uV : Fin s → Fin N → ZMod q × ZMod q := fun ℓ ↦ if ℓ ∈ V then u ℓ else 0
  have hfac_all (ℓ : Fin s) :
      ∃ c : ℂ,
        localProjector hP ℓ * blockBasisOp (u ℓ) * localProjector hP ℓ =
          c • (localProjector hP ℓ * blockBasisOp (uV ℓ) * localProjector hP ℓ) := by
    by_cases hℓ : ℓ ∈ V
    · exact ⟨1, by simp [uV, hℓ]⟩
    · have hw : blockOpWeight (u ℓ) ≤ δ - 1 := by
        simpa [errorBlockWeight_coe] using hVcompl ℓ hℓ
      have huV0 : blockBasisOp (uV ℓ) = 1 := by simp [uV, hℓ]
      rw [huV0, Matrix.mul_one, localProjector_mul_self]
      by_cases hδ0 : δ = 0
      · subst hδ0
        have hu0 : u ℓ = 0 := (blockOpWeight_eq_zero_iff (u ℓ)).mp (by omega)
        exact ⟨1, by rw [hu0, blockBasisOp_zero, Matrix.mul_one, localProjector_mul_self, one_smul]⟩
      · have hlocℓ := hloc ℓ; rw [hasLocalBlockDistanceAtLeast_def] at hlocℓ
        exact (isDetectable_def _ _).mp (hlocℓ (u ℓ) (by omega))
  choose c hc using hfac_all
  have hpi := piKronecker_localProjector_mul_self hP
  have hred : P * errorBasisOp u * P = (∏ ℓ : Fin s, c ℓ) • (P * errorBasisOp uV * P) := by
    have hwrap (v : Fin s → Fin N → ZMod q × ZMod q) :
        P * errorBasisOp v * P =
          P * piKronecker (fun ℓ ↦
            localProjector hP ℓ * blockBasisOp (v ℓ) * localProjector hP ℓ) * P := by
      rw [errorBasisOp_def, ← piKronecker_mul, ← piKronecker_mul]
      calc P * piKronecker (fun ℓ ↦ blockBasisOp (v ℓ)) * P
          = (P * piKronecker (localProjector hP)) *
              piKronecker (fun ℓ ↦ blockBasisOp (v ℓ)) *
              (piKronecker (localProjector hP) * P) := by rw [hpi.2, hpi.1]
        _ = P * (piKronecker (localProjector hP) *
              piKronecker (fun ℓ ↦ blockBasisOp (v ℓ)) *
              piKronecker (localProjector hP)) * P := by simp only [Matrix.mul_assoc]
    have hpull :
        piKronecker (fun ℓ ↦
            c ℓ • (localProjector hP ℓ * blockBasisOp (uV ℓ) * localProjector hP ℓ)) =
          (∏ ℓ : Fin s, c ℓ) •
            piKronecker (fun ℓ ↦
              localProjector hP ℓ * blockBasisOp (uV ℓ) * localProjector hP ℓ) := by
      ext σ τ; simp [piKronecker_apply, prod_mul_distrib]
    rw [hwrap u, hwrap uV]; simp_rw [hc]; rw [hpull, Matrix.mul_smul, Matrix.smul_mul]
  have hwV : errorTotalWeight uV ≤ d - 1 := by
    rw [errorTotalWeight_def]
    have hsplit : (∑ ℓ : Fin s, blockOpWeight (uV ℓ)) = ∑ ℓ ∈ V, blockOpWeight (u ℓ) := by
      rw [← sum_subset (subset_univ V)]
      · exact sum_congr rfl fun ℓ hℓ ↦ by simp [uV, hℓ]
      · intro ℓ _ hℓ; simp [uV, hℓ, (blockOpWeight_eq_zero_iff 0).mpr rfl]
    rw [hsplit]; simpa [errorBlockWeight_coe] using hVsum
  rw [isDetectable_def]
  by_cases hd0 : d = 0
  · subst hd0
    have huV0 : uV = 0 := funext fun ℓ ↦ (blockOpWeight_eq_zero_iff (uV ℓ)).mp <| by
      have hle := single_le_sum (f := fun j : Fin s ↦ blockOpWeight (uV j))
        (fun _ _ ↦ Nat.zero_le _) (mem_univ ℓ)
      rw [errorTotalWeight_def] at hwV; omega
    exact ⟨∏ ℓ : Fin s, c ℓ, by rw [hred, huV0, errorBasisOp_zero, Matrix.mul_one, hPidem]⟩
  · obtain ⟨cglob, hcglob⟩ := (isDetectable_def _ _).mp (hglob uV (by omega))
    exact ⟨(∏ ℓ : Fin s, c ℓ) * cglob, by rw [hred, hcglob, smul_smul]⟩

end Papers.arxiv_2608_10922
