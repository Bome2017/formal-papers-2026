module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabor Lippner, Yujia Shi, "Fast state
   transfer via loop weights", arXiv:2601.20237 (v1), https://arxiv.org/abs/2601.20237. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20237.Eigenvectors

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint Weight Bounds, Eigenbasis Extension, and State Transfer Criterion

Formalizes Claim 3.2 (the endpoint squared-amplitude lower bound for normalized symmetric and
alternating eigenvectors), the orthogonal extension of two orthonormal eigenvectors of a real
symmetric matrix to a full orthonormal eigenbasis, and Corollary 3.3 (state transfer from solutions
to the characteristic equations $S(\theta_1) = Q = A(\theta_2)$) from Lippner and Shi,
*Fast state transfer via loop weights* (`arXiv:2601.20237v1`).

## Main declarations

- `symEigVec_endpoint_weight_sq`, `altEigVec_endpoint_weight_sq`: Claim 3.2 (`cl:psi_bound`),
  showing $\psi_j(0)^2 \ge \frac{1}{2} - \frac{\varepsilon}{4}$ when $|\lambda_j|$ satisfies the
  smallness hypothesis.
- `symmetric_inner_alternating_eq_zero`: orthogonality of symmetric and alternating vectors in
  `EuclideanSpace ℝ (Fin n)`.
- `exists_orthonormal_eigenbasis_of_two`: extends any two orthonormal eigenvectors of a real
  symmetric matrix to an orthonormal eigenbasis of `EuclideanSpace ℝ (Fin n)`.
- `transfer_of_char_roots`: Corollary 3.3 (`cor:transfer`), establishing state transfer of fidelity
  at least $1 - \varepsilon$ at time $t_0 = \pi / (2|\cos\theta_1 - \cos\theta_2|)$.

## Source correspondence

- Section 3.1 (`cl:psi_bound`): `symEigVec_endpoint_weight_sq`, `altEigVec_endpoint_weight_sq`.
- Section 3.1 (`cor:transfer`): `symmetric_inner_alternating_eq_zero`,
  `exists_orthonormal_eigenbasis_of_two`, `transfer_of_char_roots`.
-/

public section

namespace Papers.arxiv_2601_20237

open Matrix

private lemma endpoint_weight_sq_bound {k : ℕ} {B S ε : ℝ} (hB : B ≠ 0) (hS0 : 0 ≤ S)
    (hSk : S ≤ (k : ℝ) + 1) (hε0 : 0 ≤ ε) (hkε : (k : ℝ) + 1 ≤ ε * B ^ 2) :
    1 / 2 - ε / 4 ≤ B ^ 2 / (2 * B ^ 2 + S) := by
  have hden : 0 < 2 * B ^ 2 + S := by positivity
  rw [le_div_iff₀ hden]
  by_cases hneg : 1 / 2 - ε / 4 ≤ 0
  · have hmul : (1 / 2 - ε / 4) * (2 * B ^ 2 + S) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg hden.le
    linarith [sq_nonneg B]
  · push Not at hneg
    have hstep1 : (1 / 2 - ε / 4) * (2 * B ^ 2 + S) ≤
        (1 / 2 - ε / 4) * (2 * B ^ 2 + ((k : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hneg.le
    have hstep2 : (1 / 2 - ε / 4) * (2 * B ^ 2 + ((k : ℝ) + 1)) ≤ B ^ 2 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      nlinarith
    linarith

private lemma sum_fin_add_three {α : Type*} [AddCommMonoid α] {k : ℕ} (f : Fin (k + 3) → α) :
    ∑ r : Fin (k + 3), f r =
      f ⟨0, Nat.zero_lt_succ _⟩ +
        (∑ j : Fin (k + 1), f ⟨j.val + 1, by omega⟩) +
        f ⟨k + 2, by omega⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hcongr : (∑ j : Fin (k + 1), f j.castSucc.succ) =
      ∑ j : Fin (k + 1), f ⟨j.val + 1, by omega⟩ :=
    Finset.sum_congr rfl fun j _ ↦ by congr 1
  have hlast : f (Fin.last (k + 1)).succ = f ⟨k + 2, by omega⟩ := by congr 1
  have h0 : f 0 = f ⟨0, Nat.zero_lt_succ _⟩ := rfl
  rw [h0, hcongr, hlast]
  abel

private lemma unit_vec_endpoint_sq_of_bound {k : ℕ} (v : Fin (k + 3) → ℝ)
    {ψ : EuclideanSpace ℝ (Fin (k + 3))} (hnorm : ‖ψ‖ = 1) (hvec : ∃ c : ℝ, ψ.ofLp = c • v)
    {B ε : ℝ} (hB : B ≠ 0) (hv0 : v ⟨0, Nat.zero_lt_succ _⟩ ^ 2 = B ^ 2)
    (hvn : v ⟨k + 2, by omega⟩ ^ 2 = B ^ 2)
    (hv_inner : ∀ j : Fin (k + 1), v ⟨j.val + 1, by omega⟩ ^ 2 ≤ 1)
    (hε0 : 0 ≤ ε) (hkε : (k : ℝ) + 1 ≤ ε * B ^ 2) :
    1 / 2 - ε / 4 ≤ ψ.ofLp ⟨0, Nat.zero_lt_succ _⟩ ^ 2 := by
  rcases hvec with ⟨c, hψc⟩
  have hsumψ : ∑ r : Fin (k + 3), ψ.ofLp r ^ 2 = 1 := by
    have hsq : ‖ψ‖ ^ 2 = ∑ r : Fin (k + 3), ψ.ofLp r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, one_pow] at hsq
    exact hsq.symm
  have hsum_v : ∑ r : Fin (k + 3), ψ.ofLp r ^ 2 = c ^ 2 * ∑ r : Fin (k + 3), v r ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr := congrFun hψc r
    simp only [Pi.smul_apply, smul_eq_mul] at hr
    rw [hr]
    ring
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_mul] at hsum_v
    linarith
  set S : ℝ := ∑ j : Fin (k + 1), v ⟨j.val + 1, by omega⟩ ^ 2
  have hsum_split : ∑ r : Fin (k + 3), v r ^ 2 = 2 * B ^ 2 + S := by
    rw [sum_fin_add_three (fun r ↦ v r ^ 2), hv0, hvn]
    dsimp [S]
    ring
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hSk : S ≤ (k : ℝ) + 1 := by
    calc
      S ≤ ∑ _j : Fin (k + 1), (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hv_inner j
      _ = (k : ℝ) + 1 := by simp
  have hden : 0 < 2 * B ^ 2 + S := by positivity
  have hc_sq : c ^ 2 = (2 * B ^ 2 + S)⁻¹ := by
    have hmul1 : c ^ 2 * (2 * B ^ 2 + S) = 1 := by
      rw [← hsum_split, ← hsum_v, hsumψ]
    exact eq_inv_of_mul_eq_one_left hmul1
  have hψ0_sq : ψ.ofLp ⟨0, Nat.zero_lt_succ _⟩ ^ 2 = B ^ 2 / (2 * B ^ 2 + S) := by
    have h0 := congrFun hψc ⟨0, Nat.zero_lt_succ _⟩
    simp only [Pi.smul_apply, smul_eq_mul] at h0
    rw [h0, mul_pow, hv0, hc_sq]
    ring
  rw [hψ0_sq]
  exact endpoint_weight_sq_bound hB hS0 hSk hε0 hkε

private lemma eps_and_denom_of_cos_bound {k : ℕ} {θ ε num : ℝ}
    (hcos : Real.cos θ ≠ 0)
    (hbd : 2 * |Real.cos θ| ≤ Real.sqrt ε / Real.sqrt ((k : ℝ) + 1) * |num|) :
    0 < ε ∧ num ≠ 0 ∧ (k : ℝ) + 1 ≤ ε * (num / (2 * Real.cos θ)) ^ 2 := by
  have hcos_pos : 0 < 2 * |Real.cos θ| := by positivity
  have hε_pos : 0 < ε := by
    by_contra hle
    push Not at hle
    have hs0 : Real.sqrt ε = 0 := Real.sqrt_eq_zero_of_nonpos hle
    rw [hs0, zero_div, zero_mul] at hbd
    linarith
  have hnum : num ≠ 0 := by
    intro h0
    rw [h0, abs_zero, mul_zero] at hbd
    linarith
  have hsq : (2 * |Real.cos θ|) ^ 2 ≤
      (Real.sqrt ε / Real.sqrt ((k : ℝ) + 1) * |num|) ^ 2 := by
    nlinarith [abs_nonneg (Real.cos θ)]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hε_pos.le, Real.sq_sqrt hk_pos.le,
    sq_abs, sq_abs] at hsq
  have hkε : (k : ℝ) + 1 ≤ ε * (num / (2 * Real.cos θ)) ^ 2 := by
    rw [div_pow, show (2 * Real.cos θ) ^ 2 = 4 * Real.cos θ ^ 2 by ring, ← mul_div_assoc]
    have h4c : 0 < 4 * Real.cos θ ^ 2 := by positivity
    rw [le_div_iff₀ h4c]
    have hsq' : 4 * Real.cos θ ^ 2 * ((k : ℝ) + 1) ≤ ε * num ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hsq hk_pos.le
      have hne : (k : ℝ) + 1 ≠ 0 := hk_pos.ne'
      field_simp [hne] at hmul
      linarith
    linarith
  exact ⟨hε_pos, hnum, hkε⟩

/-- **Claim 3.2 (`cl:psi_bound`, symmetric case)**: For a unit symmetric eigenvector `ψ`
proportional to `symEigVec k θ` with `Real.cos θ ≠ 0`, if
$2|\cos\theta| \le \frac{\sqrt{\varepsilon}}{\sqrt{k+1}}|\cos(k\theta/2)|$, then
$\psi(0)^2 \ge \frac{1}{2} - \frac{\varepsilon}{4}$. -/
theorem symEigVec_endpoint_weight_sq {k : ℕ} {θ ε : ℝ}
    {ψ : EuclideanSpace ℝ (Fin (k + 3))} (hnorm : ‖ψ‖ = 1)
    (hvec : ∃ c : ℝ, ψ.ofLp = c • symEigVec k θ) (hcos : Real.cos θ ≠ 0)
    (hbd : 2 * |Real.cos θ| ≤
      Real.sqrt ε / Real.sqrt ((k : ℝ) + 1) * |Real.cos ((k : ℝ) / 2 * θ)|) :
    1 / 2 - ε / 4 ≤ ψ.ofLp ⟨0, Nat.zero_lt_succ _⟩ ^ 2 := by
  obtain ⟨hε_pos, hnum, hkε⟩ := eps_and_denom_of_cos_bound hcos hbd
  set B : ℝ := Real.cos ((k : ℝ) / 2 * θ) / (2 * Real.cos θ)
  have hB : B ≠ 0 := div_ne_zero hnum (mul_ne_zero two_ne_zero hcos)
  have hv0 : symEigVec k θ ⟨0, Nat.zero_lt_succ _⟩ ^ 2 = B ^ 2 := by
    rw [symEigVec_apply_zero]
  have hvn : symEigVec k θ ⟨k + 2, by omega⟩ ^ 2 = B ^ 2 := by
    rw [symEigVec_apply_last]
  have hv_inner : ∀ j : Fin (k + 1), symEigVec k θ ⟨j.val + 1, by omega⟩ ^ 2 ≤ 1 := by
    intro j
    rw [symEigVec_apply_inner θ (Nat.le_of_lt_succ j.isLt)]
    exact Real.cos_sq_le_one _
  exact unit_vec_endpoint_sq_of_bound (symEigVec k θ) hnorm hvec hB hv0 hvn hv_inner
    hε_pos.le hkε

/-- **Claim 3.2 (`cl:psi_bound`, alternating case)**: For a unit alternating eigenvector `ψ`
proportional to `altEigVec k θ` with `Real.cos θ ≠ 0`, if
$2|\cos\theta| \le \frac{\sqrt{\varepsilon}}{\sqrt{k+1}}|\sin(k\theta/2)|$, then
$\psi(0)^2 \ge \frac{1}{2} - \frac{\varepsilon}{4}$. -/
theorem altEigVec_endpoint_weight_sq {k : ℕ} {θ ε : ℝ}
    {ψ : EuclideanSpace ℝ (Fin (k + 3))} (hnorm : ‖ψ‖ = 1)
    (hvec : ∃ c : ℝ, ψ.ofLp = c • altEigVec k θ) (hcos : Real.cos θ ≠ 0)
    (hbd : 2 * |Real.cos θ| ≤
      Real.sqrt ε / Real.sqrt ((k : ℝ) + 1) * |Real.sin ((k : ℝ) / 2 * θ)|) :
    1 / 2 - ε / 4 ≤ ψ.ofLp ⟨0, Nat.zero_lt_succ _⟩ ^ 2 := by
  obtain ⟨hε_pos, hnum, hkε⟩ := eps_and_denom_of_cos_bound hcos hbd
  set B : ℝ := Real.sin ((k : ℝ) / 2 * θ) / (2 * Real.cos θ)
  have hB : B ≠ 0 := div_ne_zero hnum (mul_ne_zero two_ne_zero hcos)
  have hv0 : altEigVec k θ ⟨0, Nat.zero_lt_succ _⟩ ^ 2 = B ^ 2 := by
    rw [altEigVec_apply_zero]
  have hvn : altEigVec k θ ⟨k + 2, by omega⟩ ^ 2 = B ^ 2 := by
    rw [altEigVec_apply_last, neg_div, neg_sq]
  have hv_inner : ∀ j : Fin (k + 1), altEigVec k θ ⟨j.val + 1, by omega⟩ ^ 2 ≤ 1 := by
    intro j
    rw [altEigVec_apply_inner θ (Nat.le_of_lt_succ j.isLt)]
    exact Real.sin_sq_le_one _
  exact unit_vec_endpoint_sq_of_bound (altEigVec k θ) hnorm hvec hB hv0 hvn hv_inner
    hε_pos.le hkε

/-- Any reflection-symmetric vector and reflection-alternating vector in
`EuclideanSpace ℝ (Fin n)` are orthogonal. -/
theorem symmetric_inner_alternating_eq_zero {n : ℕ}
    {φ ψ : EuclideanSpace ℝ (Fin n)} (hsym : IsSymmetricVec φ.ofLp)
    (halt : IsAlternatingVec ψ.ofLp) :
    inner ℝ φ ψ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  have hneg : (∑ i : Fin n, ψ.ofLp i * φ.ofLp i) =
      -(∑ i : Fin n, ψ.ofLp i * φ.ofLp i) := by
    calc
      ∑ i : Fin n, ψ.ofLp i * φ.ofLp i =
          ∑ i : Fin n, ψ.ofLp i.rev * φ.ofLp i.rev := by
        symm
        exact Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ _ fun _ ↦ rfl
      _ = ∑ i : Fin n, (-ψ.ofLp i) * φ.ofLp i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 := (isSymmetricVec_iff _).mp hsym i
        have h2 := (isAlternatingVec_iff _).mp halt i
        rw [← h1]
        have h2' : ψ.ofLp i.rev = -ψ.ofLp i := by linarith
        rw [h2']
      _ = -(∑ i : Fin n, ψ.ofLp i * φ.ofLp i) := by
        simp only [neg_mul, Finset.sum_neg_distrib]
  linarith

/-- Extends any two orthonormal eigenvectors `ψ₁, ψ₂` of a real symmetric matrix `H` on
`Fin n` (`2 ≤ n`) to a full orthonormal eigenbasis of `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_orthonormal_eigenbasis_of_two {n : ℕ} (hn2 : 2 ≤ n)
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsSymm)
    (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n)) (lam₁ lam₂ : ℝ)
    (h1 : ‖ψ₁‖ = 1) (h2 : ‖ψ₂‖ = 1) (h12 : inner ℝ ψ₁ ψ₂ = 0)
    (heig₁ : H *ᵥ ψ₁.ofLp = lam₁ • ψ₁.ofLp)
    (heig₂ : H *ᵥ ψ₂.ofLp = lam₂ • ψ₂.ofLp) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ)
      (i₁ i₂ : Fin n),
      i₁ ≠ i₂ ∧ b i₁ = ψ₁ ∧ b i₂ = ψ₂ ∧ lam i₁ = lam₁ ∧ lam i₂ = lam₂ ∧
        ∀ j : Fin n, H *ᵥ (b j).ofLp = lam j • (b j).ofLp := by
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := H.toEuclideanLin
  have hT_sym : T.IsSymmetric := by
    rw [Matrix.isSymmetric_toEuclideanLin_iff]
    exact hH
  have hT_apply : ∀ u : EuclideanSpace ℝ (Fin n), (T u).ofLp = H *ᵥ u.ofLp := fun u ↦ rfl
  have hT1 : T ψ₁ = lam₁ • ψ₁ := by
    ext r
    exact congrFun heig₁ r
  have hT2 : T ψ₂ = lam₂ • ψ₂ := by
    ext r
    exact congrFun heig₂ r
  let v₂ : Fin 2 → EuclideanSpace ℝ (Fin n) := ![ψ₁, ψ₂]
  have hv₂ : Orthonormal ℝ v₂ := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp only [↓reduceIte, real_inner_self_eq_norm_sq]
      change ‖v₂ 0‖ ^ 2 = 1
      simp [v₂, h1]
    · simp only [v₂]
      rw [ite_eq_right (by decide : (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2) ≠ ⟨1, Nat.one_lt_two⟩)]
      exact h12
    · simp only [v₂]
      rw [ite_eq_right (by decide : (⟨1, Nat.one_lt_two⟩ : Fin 2) ≠ ⟨0, Nat.zero_lt_succ 1⟩),
        real_inner_comm]
      exact h12
    · simp only [↓reduceIte, real_inner_self_eq_norm_sq]
      change ‖v₂ 1‖ ^ 2 = 1
      simp [v₂, h2]
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range v₂)
  have hW_finrank : Module.finrank ℝ W = 2 := by
    rw [finrank_span_eq_card hv₂.linearIndependent, Fintype.card_fin]
  have hWperp_finrank : Module.finrank ℝ Wᗮ = n - 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    rw [hW_finrank, finrank_euclideanSpace_fin] at hsum
    omega
  have hW_inv : ∀ w ∈ W, T w ∈ W := by
    intro w hw
    have hpair : Set.range v₂ = {ψ₁, ψ₂} := by
      ext x
      simp [v₂, eq_comm, or_comm]
    rw [show W = Submodule.span ℝ {ψ₁, ψ₂} by simp only [W, hpair]] at hw ⊢
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
    rw [map_add, map_smul, map_smul, hT1, hT2]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ a (Submodule.smul_mem _ lam₁
        (Submodule.subset_span (Set.mem_insert ψ₁ {ψ₂}))))
      (Submodule.smul_mem _ b (Submodule.smul_mem _ lam₂
        (Submodule.subset_span (Set.mem_insert_of_mem ψ₁ rfl))))
  have hWperp_inv : ∀ u ∈ Wᗮ, T u ∈ Wᗮ := by
    intro u hu
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [← hT_sym w u]
    exact Submodule.inner_right_of_mem_orthogonal (hW_inv w hw) hu
  let Tperp : Wᗮ →ₗ[ℝ] Wᗮ := T.restrict hWperp_inv
  have hTperp_sym : Tperp.IsSymmetric := hT_sym.restrict_invariant hWperp_inv
  set m : ℕ := n - 2
  have hm_eq : Module.finrank ℝ Wᗮ = m := hWperp_finrank
  let bperp : OrthonormalBasis (Fin m) ℝ Wᗮ := hTperp_sym.eigenvectorBasis hm_eq
  have hbperp_eig : ∀ j : Fin m,
      T (bperp j : EuclideanSpace ℝ (Fin n)) =
        hTperp_sym.eigenvalues hm_eq j • (bperp j : EuclideanSpace ℝ (Fin n)) := by
    intro j
    have he := (hTperp_sym.hasEigenvector_eigenvectorBasis hm_eq j).apply_eq_smul
    exact congrArg Wᗮ.subtype he
  have h2m : 2 + m = n := by omega
  let e : Fin 2 ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr h2m)
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
    match e.symm i with
    | Sum.inl a => v₂ a
    | Sum.inr j => (bperp j : EuclideanSpace ℝ (Fin n))
  let lam : Fin n → ℝ := fun i ↦
    match e.symm i with
    | Sum.inl 0 => lam₁
    | Sum.inl 1 => lam₂
    | Sum.inr j => hTperp_sym.eigenvalues hm_eq j
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rcases hi : e.symm i with a₁ | b₁ <;> rcases hj : e.symm j with a₂ | b₂
    · have hv1 : v i = v₂ a₁ := by dsimp [v]; rw [hi]
      have hv2 : v j = v₂ a₂ := by dsimp [v]; rw [hj]
      rw [hv1, hv2]
      by_cases hij : i = j
      · subst hij
        have ha : a₁ = a₂ := Sum.inl.inj (hi.symm.trans hj)
        subst ha
        simp only [↓reduceIte]
        exact (orthonormal_iff_ite.mp hv₂ a₁ a₁).trans (by simp)
      · have ha : a₁ ≠ a₂ := fun h ↦ hij (e.symm.injective (by rw [hi, hj, h]))
        simp only [hij, ↓reduceIte]
        have hres := orthonormal_iff_ite.mp hv₂ a₁ a₂
        simpa [ha] using hres
    · have hij : i ≠ j := fun h ↦ by subst h; rw [hi] at hj; cases hj
      have hv1 : v i = v₂ a₁ := by dsimp [v]; rw [hi]
      have hv2 : v j = (bperp b₂ : EuclideanSpace ℝ (Fin n)) := by dsimp [v]; rw [hj]
      rw [hv1, hv2, ite_eq_right (fun h ↦ absurd h hij)]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self a₁)) (bperp b₂).property
    · have hij : i ≠ j := fun h ↦ by subst h; rw [hi] at hj; cases hj
      have hv1 : v i = (bperp b₁ : EuclideanSpace ℝ (Fin n)) := by dsimp [v]; rw [hi]
      have hv2 : v j = v₂ a₂ := by dsimp [v]; rw [hj]
      rw [hv1, hv2, ite_eq_right (fun h ↦ absurd h hij)]
      exact Submodule.inner_left_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self a₂)) (bperp b₁).property
    · have hv1 : v i = (bperp b₁ : EuclideanSpace ℝ (Fin n)) := by dsimp [v]; rw [hi]
      have hv2 : v j = (bperp b₂ : EuclideanSpace ℝ (Fin n)) := by dsimp [v]; rw [hj]
      rw [hv1, hv2]
      change inner ℝ (bperp b₁) (bperp b₂) = if i = j then 1 else 0
      by_cases hij : i = j
      · subst hij
        have hb : b₁ = b₂ := Sum.inr.inj (hi.symm.trans hj)
        subst hb
        simp
      · have hb : b₁ ≠ b₂ := fun h ↦ hij (e.symm.injective (by rw [hi, hj, h]))
        simp [hij, hb]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let vBasis : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    basisOfLinearIndependentOfCardEqFinrank hv_orth.linearIndependent (by simp)
  have hvBasis_coe : ⇑vBasis = v :=
    coe_basisOfLinearIndependentOfCardEqFinrank hv_orth.linearIndependent (by simp)
  have hvBasis_orth : Orthonormal ℝ vBasis := by
    rw [hvBasis_coe]
    exact hv_orth
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    vBasis.toOrthonormalBasis hvBasis_orth
  have hb_apply : ∀ j : Fin n, b j = v j := fun j ↦ by
    change (vBasis.toOrthonormalBasis hvBasis_orth : Fin n → EuclideanSpace ℝ (Fin n)) j = v j
    rw [Module.Basis.coe_toOrthonormalBasis, hvBasis_coe]
  refine ⟨b, lam, e (Sum.inl 0), e (Sum.inl 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hinj := e.injective h
    exact absurd (Sum.inl.inj hinj) (by decide)
  · rw [hb_apply]
    simp [v, v₂]
  · rw [hb_apply]
    simp [v, v₂]
  · simp [lam]
  · simp [lam]
  · intro j
    rw [hb_apply]
    have hTv : T (v j) = lam j • v j := by
      dsimp [v, lam]
      rcases e.symm j with a | r
      · fin_cases a
        · exact hT1
        · exact hT2
      · exact hbperp_eig r
    ext r
    have hr := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp r) hTv
    simpa [hT_apply] using hr

private lemma cos_ne_cos_of_char_roots {k : ℕ} {Q θ₁ θ₂ : ℝ}
    (hsin₁ : Real.sin θ₁ ≠ 0) (hc₁ : Real.cos ((k : ℝ) / 2 * θ₁) ≠ 0)
    (hs₂ : Real.sin ((k : ℝ) / 2 * θ₂) ≠ 0)
    (hS : symCharFn k θ₁ = Q) (hA : altCharFn k θ₂ = Q) :
    Real.cos θ₁ ≠ Real.cos θ₂ := by
  intro hcos_eq
  obtain ⟨m, hm | hm⟩ := Real.cos_eq_cos_iff.mp hcos_eq
  · have hsin2 : Real.sin θ₂ = Real.sin θ₁ := by
      have hper := Real.sin_periodic.int_mul m θ₁
      rw [hm, show 2 * (m : ℝ) * Real.pi + θ₁ = θ₁ + (m : ℝ) * (2 * Real.pi) by ring, hper]
    have harg2 : (k : ℝ) / 2 * θ₂ = (k : ℝ) / 2 * θ₁ + ((k : ℤ) * m : ℤ) * Real.pi := by
      rw [hm]
      push_cast
      ring
    have hcot : Real.cos ((k : ℝ) / 2 * θ₂) / Real.sin ((k : ℝ) / 2 * θ₂) =
        Real.cos ((k : ℝ) / 2 * θ₁) / Real.sin ((k : ℝ) / 2 * θ₁) := by
      rw [harg2]
      simp only [Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
      have hpow : (-1 : ℝ) ^ ((k : ℤ) * m) ≠ 0 := zpow_ne_zero _ (by norm_num)
      field_simp [hpow]
    have hsin_k1 : Real.sin ((k : ℝ) / 2 * θ₁) ≠ 0 := by
      intro h0
      apply hs₂
      rw [harg2, Real.sin_add_int_mul_pi, h0]
      ring
    set s : ℝ := Real.sin ((k : ℝ) / 2 * θ₁)
    set c : ℝ := Real.cos ((k : ℝ) / 2 * θ₁)
    have heq := hS.trans hA.symm
    rw [symCharFn_def, altCharFn_def, hcos_eq, hcot, hsin2, Real.tan_eq_sin_div_cos] at heq
    have heq' : -(s / c * Real.sin θ₁) = (c / s) * Real.sin θ₁ := by
      change -1 / (2 * Real.cos θ₂) + Real.cos θ₂ - s / c * Real.sin θ₁ =
        -1 / (2 * Real.cos θ₂) + Real.cos θ₂ + c / s * Real.sin θ₁ at heq
      linarith
    field_simp [hc₁, hsin_k1] at heq'
    linarith [heq', Real.sin_sq_add_cos_sq ((k : ℝ) / 2 * θ₁)]
  · have hsin2 : Real.sin θ₂ = -Real.sin θ₁ := by
      have hper := Real.sin_periodic.int_mul m (-θ₁)
      rw [Real.sin_neg] at hper
      rw [hm, show 2 * (m : ℝ) * Real.pi - θ₁ = -θ₁ + (m : ℝ) * (2 * Real.pi) by ring, hper]
    have harg2 : (k : ℝ) / 2 * θ₂ = -((k : ℝ) / 2 * θ₁) + ((k : ℤ) * m : ℤ) * Real.pi := by
      rw [hm]
      push_cast
      ring
    have hcot : Real.cos ((k : ℝ) / 2 * θ₂) / Real.sin ((k : ℝ) / 2 * θ₂) =
        -(Real.cos ((k : ℝ) / 2 * θ₁) / Real.sin ((k : ℝ) / 2 * θ₁)) := by
      rw [harg2]
      simp only [Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi, Real.cos_neg, Real.sin_neg]
      have hpow : (-1 : ℝ) ^ ((k : ℤ) * m) ≠ 0 := zpow_ne_zero _ (by norm_num)
      field_simp [hpow]
    have hsin_k1 : Real.sin ((k : ℝ) / 2 * θ₁) ≠ 0 := by
      intro h0
      apply hs₂
      rw [harg2, Real.sin_add_int_mul_pi, Real.sin_neg, h0]
      ring
    set s : ℝ := Real.sin ((k : ℝ) / 2 * θ₁)
    set c : ℝ := Real.cos ((k : ℝ) / 2 * θ₁)
    have heq := hS.trans hA.symm
    rw [symCharFn_def, altCharFn_def, hcos_eq, hcot, hsin2, Real.tan_eq_sin_div_cos] at heq
    have heq' : -(s / c * Real.sin θ₁) = -(c / s) * (-Real.sin θ₁) := by
      change -1 / (2 * Real.cos θ₂) + Real.cos θ₂ - s / c * Real.sin θ₁ =
        -1 / (2 * Real.cos θ₂) + Real.cos θ₂ + -(c / s) * (-Real.sin θ₁) at heq
      linarith
    field_simp [hc₁, hsin_k1] at heq'
    linarith [heq', Real.sin_sq_add_cos_sq ((k : ℝ) / 2 * θ₁)]

/-- **Corollary 3.3 (`cor:transfer`)**: If $\theta_1, \theta_2$ satisfy
$S(\theta_1) = Q = A(\theta_2)$ with $\cos\theta_1 \ne 0$, $\cos\theta_2 \ne 0$, and the
endpoint-smallness inequalities
$2|\cos\theta_1| \le \frac{\sqrt{\varepsilon}}{\sqrt{k+1}}|\cos(k\theta_1/2)|$ and
$2|\cos\theta_2| \le \frac{\sqrt{\varepsilon}}{\sqrt{k+1}}|\sin(k\theta_2/2)|$, then
`chainHamiltonian (k + 3) Q` admits quantum state transfer between the endpoints at time
$t_0 = \frac{\pi}{2|\cos\theta_1 - \cos\theta_2|}$ with fidelity at least $1 - \varepsilon$. -/
theorem transfer_of_char_roots {k : ℕ} (hk : 1 ≤ k) (Q ε θ₁ θ₂ : ℝ)
    (hcos₁ : Real.cos θ₁ ≠ 0) (hcos₂ : Real.cos θ₂ ≠ 0)
    (hS : symCharFn k θ₁ = Q) (hA : altCharFn k θ₂ = Q)
    (hbd₁ : 2 * |Real.cos θ₁| ≤
      Real.sqrt ε / Real.sqrt ((k : ℝ) + 1) * |Real.cos ((k : ℝ) / 2 * θ₁)|)
    (hbd₂ : 2 * |Real.cos θ₂| ≤
      Real.sqrt ε / Real.sqrt ((k : ℝ) + 1) * |Real.sin ((k : ℝ) / 2 * θ₂)|) :
    HasStateTransfer (k + 3) Q (Real.pi / (2 * |Real.cos θ₁ - Real.cos θ₂|)) ε := by
  by_cases hε_ge : 1 ≤ ε
  · exact hasStateTransfer_of_one_le (by omega) Q _ hε_ge
  · push Not at hε_ge
    obtain ⟨hε_pos, hc₁_ne, _⟩ := eps_and_denom_of_cos_bound hcos₁ hbd₁
    obtain ⟨_, hs₂_ne, _⟩ := eps_and_denom_of_cos_bound hcos₂ hbd₂
    have hcos₁_lt : |Real.cos θ₁| < 1 := by
      have hsqrt_eps : Real.sqrt ε < 1 := by
        rw [Real.sqrt_lt' (by norm_num)]
        linarith
      have hsqrt_k : 1 < Real.sqrt ((k : ℝ) + 1) := by
        rw [Real.lt_sqrt (by norm_num)]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hc_le : |Real.cos ((k : ℝ) / 2 * θ₁)| ≤ 1 := Real.abs_cos_le_one _
      have hfrac : Real.sqrt ε / Real.sqrt ((k : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have hpos_div : 0 ≤ Real.sqrt ε / Real.sqrt ((k : ℝ) + 1) := by positivity
      have hprod : Real.sqrt ε / Real.sqrt ((k : ℝ) + 1) * |Real.cos ((k : ℝ) / 2 * θ₁)| ≤
          Real.sqrt ε / Real.sqrt ((k : ℝ) + 1) * 1 :=
        mul_le_mul_of_nonneg_left hc_le hpos_div
      linarith
    have hsin₁_ne : Real.sin θ₁ ≠ 0 := by
      intro h0
      have hsq := Real.sin_sq_add_cos_sq θ₁
      rw [h0, zero_pow two_ne_zero, zero_add] at hsq
      have habs : |Real.cos θ₁| = 1 := by
        rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_one]
      linarith
    have hcos_ne : Real.cos θ₁ ≠ Real.cos θ₂ :=
      cos_ne_cos_of_char_roots hsin₁_ne hc₁_ne hs₂_ne hS hA
    have heig₁_raw := symEigVec_isEigenvector hk hcos₁ hc₁_ne hS
    have heig₂_raw := altEigVec_isEigenvector hk hcos₂ hs₂_ne hA
    let v₁ : EuclideanSpace ℝ (Fin (k + 3)) :=
      (EuclideanSpace.equiv (Fin (k + 3)) ℝ).symm (symEigVec k θ₁)
    let v₂ : EuclideanSpace ℝ (Fin (k + 3)) :=
      (EuclideanSpace.equiv (Fin (k + 3)) ℝ).symm (altEigVec k θ₂)
    have hv₁_ne : v₁ ≠ 0 := fun h ↦ symEigVec_ne_zero hc₁_ne <| by
      ext r
      have hr := congrArg (fun u : EuclideanSpace ℝ (Fin (k + 3)) ↦ u.ofLp r) h
      simpa [v₁] using hr
    have hv₂_ne : v₂ ≠ 0 := fun h ↦ altEigVec_ne_zero hs₂_ne <| by
      ext r
      have hr := congrArg (fun u : EuclideanSpace ℝ (Fin (k + 3)) ↦ u.ofLp r) h
      simpa [v₂] using hr
    let ψ₁ : EuclideanSpace ℝ (Fin (k + 3)) := ‖v₁‖⁻¹ • v₁
    let ψ₂ : EuclideanSpace ℝ (Fin (k + 3)) := ‖v₂‖⁻¹ • v₂
    have hnorm₁ : ‖ψ₁‖ = 1 := norm_smul_inv_norm hv₁_ne
    have hnorm₂ : ‖ψ₂‖ = 1 := norm_smul_inv_norm hv₂_ne
    have hvec₁ : ∃ c : ℝ, ψ₁.ofLp = c • symEigVec k θ₁ :=
      ⟨‖v₁‖⁻¹, by ext r; simp [ψ₁, v₁]⟩
    have hvec₂ : ∃ c : ℝ, ψ₂.ofLp = c • altEigVec k θ₂ :=
      ⟨‖v₂‖⁻¹, by ext r; simp [ψ₂, v₂]⟩
    have hsym₁ : IsSymmetricVec ψ₁.ofLp := by
      rcases hvec₁ with ⟨c, hc⟩
      rw [isSymmetricVec_iff]
      intro j
      rw [hc]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [(isSymmetricVec_iff _).mp (symEigVec_isSymmetric k θ₁) j]
    have halt₂ : IsAlternatingVec ψ₂.ofLp := by
      rcases hvec₂ with ⟨c, hc⟩
      rw [isAlternatingVec_iff]
      intro j
      rw [hc]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [(isAlternatingVec_iff _).mp (altEigVec_isAlternating k θ₂) j]
      ring
    have h12 : inner ℝ ψ₁ ψ₂ = 0 := symmetric_inner_alternating_eq_zero hsym₁ halt₂
    have heig₁ : chainHamiltonian (k + 3) Q *ᵥ ψ₁.ofLp = (2 * Real.cos θ₁) • ψ₁.ofLp := by
      rcases hvec₁ with ⟨c, hc⟩
      rw [hc, Matrix.mulVec_smul, heig₁_raw, smul_comm]
    have heig₂ : chainHamiltonian (k + 3) Q *ᵥ ψ₂.ofLp = (2 * Real.cos θ₂) • ψ₂.ofLp := by
      rcases hvec₂ with ⟨c, hc⟩
      rw [hc, Matrix.mulVec_smul, heig₂_raw, smul_comm]
    have hw₁ := symEigVec_endpoint_weight_sq hnorm₁ hvec₁ hcos₁ hbd₁
    have hw₂ := altEigVec_endpoint_weight_sq hnorm₂ hvec₂ hcos₂ hbd₂
    obtain ⟨b, lam, i₁, i₂, hne_idx, hb₁, hb₂, hlam₁, hlam₂, heig_b⟩ :=
      exists_orthonormal_eigenbasis_of_two (by omega : 2 ≤ k + 3)
        (chainHamiltonian (k + 3) Q) (chainHamiltonian_isSymm (k + 3) Q)
        ψ₁ ψ₂ (2 * Real.cos θ₁) (2 * Real.cos θ₂) hnorm₁ hnorm₂ h12 heig₁ heig₂
    have hfid := transfer_fidelity_bound (Nat.zero_lt_succ _) Q ε b lam heig_b i₁ i₂ hne_idx
      (hb₁.symm ▸ hsym₁) (hb₂.symm ▸ halt₂)
      (by simpa [hb₁] using hw₁) (by simpa [hb₂] using hw₂)
    have htime : Real.pi / |lam i₁ - lam i₂| = Real.pi / (2 * |Real.cos θ₁ - Real.cos θ₂|) := by
      rw [hlam₁, hlam₂, show 2 * Real.cos θ₁ - 2 * Real.cos θ₂ = 2 * (Real.cos θ₁ - Real.cos θ₂)
        by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rwa [htime] at hfid

end Papers.arxiv_2601_20237
