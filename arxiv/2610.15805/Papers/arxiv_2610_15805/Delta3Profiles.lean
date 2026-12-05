module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingying Cai, Cole Jeznach, Xavier Tolsa,
   "Failure of dimension drop for harmonic measure on Ahlfors regular flat boundaries",
   arXiv:2610.15805, https://arxiv.org/abs/2610.15805. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15805.Delta12Profiles
public import Papers.arxiv_2610_15805.DiscretePotentials

/-!
# Cluster Profile Expansion for `Δ₃` and Combined Error Decomposition

Formalization of Section 5.3 (part 2) of Cai--Jeznach--Tolsa:
1. Lemma `lem:cluster-profiles-new` (`lemma_delta3_profile`): explicit triangular polynomial
   profile expansion `delta3ProfilePoly` ($C_{m,p}^{(3)}$) for the non-sibling child-displacement
   term `djjDelta3`, including constancy at order `m = 2`, degree bound `≤ m`, triangular
   dependence on `P z ν` for `1 ≤ ν` with `ν + 2 ≤ m`, non-circular per-order coefficient-norm
   bounds, and `O(N τ^M)` pointwise remainder estimates.
2. Lemma `lem:higher-basic-error` (`lemma_higher_basic_error`): combined polynomial profile
   `combinedProfilePoly` ($R_{m,p} = A_{m,p} + B_{m,p} + C_{m,p}^{(3)}$), non-circular per-order
   coefficient-norm bounds, triangular dependence on `P z ν` for `1 ≤ ν < m`, and the complete
   increment expansion for `djjDelta1 + djjDelta2 + djjDelta3`.

All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_15805

open Polynomial Real Set

/-! ### Auxiliary Order-Graded Evaluation, Geometric-Sum, and Reindexing Helpers -/

section AuxHelpers

/-- Pointwise evaluation bound on `[-1, 1]` for `polyDeformPowOrder P d k` using `B : ℕ → ℝ`. -/
theorem abs_eval_polyDeformPowOrder_le (d k : ℕ) (B : ℕ → ℝ) (hB : ∀ ν, 0 ≤ B ν) :
    ∃ C > 0, ∀ {τ : ℝ}, 0 ≤ τ → ∀ P : ℕ → ℝ[X],
      (∀ ν, 1 ≤ ν → ν ≤ k → polyC1IccNorm (P ν) ≤ B ν * τ ^ ν) →
      ∀ {t : ℝ}, t ∈ Set.Icc (-1 : ℝ) 1 →
        |(polyDeformPowOrder P d k).eval t| ≤ C * τ ^ k := by
  let B' : ℕ → ℝ := fun ν ↦ if ν = 0 then 1 else B ν
  have hB' : ∀ ν, 0 ≤ B' ν := fun ν ↦ by dsimp only [B']; split_ifs; exacts [zero_le_one, hB ν]
  let M_B : ℝ := ∑ α ∈ weakCompositions d k, ∏ i : Fin d, B' (α i)
  have hMB : 0 ≤ M_B := Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hB' _
  refine ⟨M_B + 1, by positivity, fun {τ} hτ P hP {t} ht ↦ ?_⟩
  rw [polyDeformPowOrder_def, Polynomial.eval_finsetSum]
  have hbound : |∑ α ∈ weakCompositions d k, (∏ i : Fin d, deformTerm P (α i)).eval t| ≤
      M_B * τ ^ k := by
    rw [show M_B * τ ^ k = ∑ α ∈ weakCompositions d k, (∏ i : Fin d, B' (α i)) * τ ^ k by
      rw [Finset.sum_mul]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα ↦ ?_)
    rw [Polynomial.eval_prod, Finset.abs_prod]
    have hprod : ∏ i : Fin d, |(deformTerm P (α i)).eval t| ≤
        ∏ i : Fin d, (B' (α i) * τ ^ α i) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
        cases hαi : α i with
        | zero => simpa [B'] using abs_le.mpr ht
        | succ ν =>
          have hle := weakCompositions_val_le hα i
          rw [deformTerm_succ, show B' (ν + 1) = B (ν + 1) by simp [B']]
          exact (abs_eval_le_polyC1IccNorm ht).trans (hP (ν + 1) (Nat.succ_pos ν) (by omega))
    exact hprod.trans_eq (by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mem_weakCompositions_iff.mp hα])
  nlinarith [pow_nonneg hτ k]

private lemma abs_neg_inv_nat_le_one {a : ℕ} (ha : 1 ≤ a) : |-(1 / (a : ℝ))| ≤ 1 := by
  rw [abs_neg, abs_div, abs_one, abs_of_pos (Nat.cast_pos.mpr ha)]
  exact div_le_one_of_le₀ (Nat.one_le_cast.mpr ha) (by positivity)

private lemma sum_Icc_C_P_tau_le' {M : ℕ} {C_P τ : ℝ} (hCP : 0 ≤ C_P) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) {f : ℕ → ℝ} (hf : ∀ ν ∈ Finset.Icc 1 (M - 1), f ν ≤ C_P * τ ^ ν) :
    ∑ ν ∈ Finset.Icc 1 (M - 1), f ν ≤ (M : ℝ) * C_P * τ := by
  calc ∑ ν ∈ Finset.Icc 1 (M - 1), f ν
      ≤ ∑ _ν ∈ Finset.Icc 1 (M - 1), C_P * τ := Finset.sum_le_sum fun ν hν ↦ (hf ν hν).trans
        (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hτ0 hτ1
          (Finset.mem_Icc.mp hν).1).trans_eq (pow_one _)) hCP)
    _ = ((M - 1 : ℕ) : ℝ) * (C_P * τ) := by simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    _ ≤ (M : ℝ) * C_P * τ := by
        have : ((M - 1 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr (Nat.sub_le M 1)
        nlinarith [mul_nonneg hCP hτ0]

private lemma sum_treeScale_pow_div_abs_sub_pow_le_any (d : ℕ) {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ C > 0, 2 ≤ d → ∀ {N : ℕ}, 2 ≤ N → ∀ {s r : ℝ}, 0 < s → s < 1 / 2 → 0 < r →
      (N : ℝ) * r ^ s = 1 → tauParam N r ≤ 1 →
      ∀ (n : ℕ) {a_sc : ∀ k, (Fin k → Fin N) → ℝ} {Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ},
        (∀ w : Fin 0 → Fin N, a_sc 0 w = 1) → (∀ k ≤ n, ∀ w : Fin k → Fin N, 1 ≤ a_sc k w) →
        (∀ k, k + 1 ≤ n → ∀ w : Fin (k + 1) → Fin N,
          a_sc (k + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last k)))) →
        (∀ k < n, ∀ w : Fin k → Fin N, ∀ j : Fin N, |Q k w (chebNode N j)| ≤ 2) →
        (∀ k < n, ∀ w : Fin k → Fin N, ∀ j l : Fin N,
          |chebNode N j - chebNode N l| / 2 ≤ |Q k w (chebNode N j) - Q k w (chebNode N l)| ∧
            |Q k w (chebNode N j) - Q k w (chebNode N l)| ≤
              2 * |chebNode N j - chebNode N l|) →
        48 * max C₁ 1 * (N : ℝ) ^ 2 * r ≤ chebGapConst → ∀ a_exp ≤ d, ∀ p : Fin n → Fin N,
          ∑ y ∈ Finset.univ.erase p,
            (treeScale r a_sc n p) ^ (d - a_exp) * (treeScale r a_sc n y) ^ a_exp /
              |treePt r a_sc Q n p - treePt r a_sc Q n y| ^ d ≤ C * (tauParam N r) ^ d := by
  by_cases hd : 2 ≤ d
  · obtain ⟨C, hC, h⟩ := sum_treeScale_pow_div_abs_sub_pow_le hd hC₁
    exact ⟨C, hC, fun _ ↦ h⟩
  · exact ⟨1, one_pos, fun h ↦ absurd h hd⟩

private lemma sum_range_range_swap (K : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range (K - i), g i j =
      ∑ s ∈ Finset.range K, ∑ i ∈ Finset.range (s + 1), g i (s - i) := by
  rw [Finset.sum_sigma' _ _ g, Finset.sum_sigma' _ _ (fun s i ↦ g i (s - i))]
  refine Finset.sum_nbij (fun x ↦ ⟨x.1 + x.2, x.1⟩)
    (fun ⟨i, j⟩ h ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega)
    (fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h ↦ by
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      obtain ⟨hsum, rfl⟩ := h; exact Sigma.ext rfl (heq_of_eq (show j₁ = j₂ by omega)))
    (fun ⟨s, i⟩ h ↦ by
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h
      exact ⟨⟨i, s - i⟩, by simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega,
        Sigma.ext (show i + (s - i) = s by omega) (heq_of_eq rfl)⟩)
    (fun ⟨i, j⟩ _ ↦ by simp)

private lemma sum_Icc2_range_swap (M : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ a ∈ Finset.Icc 2 (M - 1), ∑ t ∈ Finset.range (M - a), g a t =
      ∑ m ∈ Finset.Icc 2 (M - 1), ∑ a ∈ Finset.Icc 2 m, g a (m - a) := by
  rw [Finset.sum_sigma' _ _ g, Finset.sum_sigma' _ _ (fun m a ↦ g a (m - a))]
  refine Finset.sum_nbij (fun x ↦ ⟨x.1 + x.2, x.1⟩)
    (fun ⟨a, t⟩ h ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at h ⊢; omega)
    (fun ⟨a₁, t₁⟩ _ ⟨a₂, t₂⟩ _ h ↦ by
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      obtain ⟨hsum, rfl⟩ := h; exact Sigma.ext rfl (heq_of_eq (show t₁ = t₂ by omega)))
    (fun ⟨m, a⟩ h ↦ by
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at h
      exact ⟨⟨a, m - a⟩, by
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]; omega,
        Sigma.ext (show a + (m - a) = m by omega) (heq_of_eq rfl)⟩)
    (fun ⟨a, t⟩ _ ↦ by simp)

private lemma sum_quad_swap {M : ℕ} (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ Finset.Icc 2 (M - 1), ∑ b ∈ Finset.range (M - a),
      ∑ k₁ ∈ Finset.range (M - a - b), ∑ k₂ ∈ Finset.range (M - a - b - k₁), f a b k₁ k₂ =
    ∑ m ∈ Finset.Icc 2 (M - 1), ∑ a ∈ Finset.Icc 2 m,
      ∑ b ∈ Finset.range (m - a + 1), ∑ k₁ ∈ Finset.range (m - a - b + 1),
        f a b k₁ (m - a - b - k₁) := by
  calc
    _ = ∑ a ∈ Finset.Icc 2 (M - 1), ∑ b ∈ Finset.range (M - a),
          ∑ σ ∈ Finset.range (M - a - b), ∑ k₁ ∈ Finset.range (σ + 1), f a b k₁ (σ - k₁) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          sum_range_range_swap (M - a - b) (f a b)
    _ = ∑ a ∈ Finset.Icc 2 (M - 1), ∑ t ∈ Finset.range (M - a),
          ∑ b ∈ Finset.range (t + 1), ∑ k₁ ∈ Finset.range (t - b + 1), f a b k₁ (t - b - k₁) :=
        Finset.sum_congr rfl fun a _ ↦ sum_range_range_swap (M - a)
          (fun b σ ↦ ∑ k₁ ∈ Finset.range (σ + 1), f a b k₁ (σ - k₁))
    _ = _ := sum_Icc2_range_swap M
          (fun a t ↦ ∑ b ∈ Finset.range (t + 1), ∑ k₁ ∈ Finset.range (t - b + 1),
            f a b k₁ (t - b - k₁))

end AuxHelpers

/-! ### Expansion of Non-Sibling Child-Displacement Term `Δ₃` -/

section Delta3Expansion

/-- Explicit polynomial profile `C_{m,p}^{(3)}` of total order `m` in the expansion of `Δ₃`. -/
noncomputable def delta3ProfilePoly {N : ℕ} (r : ℝ)
    (a_sc : ∀ k, (Fin k → Fin N) → ℝ) (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ)
    {n : ℕ} (p : Fin n → Fin N) (P : (Fin n → Fin N) → ℕ → ℝ[X]) (m : ℕ) : ℝ[X] :=
  ∑ a ∈ Finset.Icc 2 m, ∑ b ∈ Finset.range (m - a + 1),
    ∑ k₁ ∈ Finset.range (m - a - b + 1),
      (-(1 / (a : ℝ)) * negBinomCoeff a b *
        ∑ y ∈ Finset.univ.erase p,
          ((treeScale r a_sc n y) ^ a * (treeScale r a_sc n p) ^ b /
            (treePt r a_sc Q n p - treePt r a_sc Q n y) ^ (a + b)) *
            ∑ ℓ : Fin N, (polyDeformPowOrder (P y) a k₁).eval (chebNode N ℓ)) •
        polyDeformPowOrder (P p) b (m - a - b - k₁)

/-- Definitional formula for `delta3ProfilePoly`. -/
theorem delta3ProfilePoly_def {N : ℕ} (r : ℝ)
    (a_sc : ∀ k, (Fin k → Fin N) → ℝ) (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ)
    {n : ℕ} (p : Fin n → Fin N) (P : (Fin n → Fin N) → ℕ → ℝ[X]) (m : ℕ) :
    delta3ProfilePoly r a_sc Q p P m =
      ∑ a ∈ Finset.Icc 2 m, ∑ b ∈ Finset.range (m - a + 1),
        ∑ k₁ ∈ Finset.range (m - a - b + 1),
          (-(1 / (a : ℝ)) * negBinomCoeff a b *
            ∑ y ∈ Finset.univ.erase p,
              ((treeScale r a_sc n y) ^ a * (treeScale r a_sc n p) ^ b /
                (treePt r a_sc Q n p - treePt r a_sc Q n y) ^ (a + b)) *
                ∑ ℓ : Fin N, (polyDeformPowOrder (P y) a k₁).eval (chebNode N ℓ)) •
            polyDeformPowOrder (P p) b (m - a - b - k₁) := by
  rfl

/-- At order `m = 0`, `delta3ProfilePoly` vanishes identically. -/
@[simp] theorem delta3ProfilePoly_zero {N : ℕ} (r : ℝ)
    (a_sc : ∀ k, (Fin k → Fin N) → ℝ) (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ)
    {n : ℕ} (p : Fin n → Fin N) (P : (Fin n → Fin N) → ℕ → ℝ[X]) :
    delta3ProfilePoly r a_sc Q p P 0 = 0 := by
  simp [delta3ProfilePoly_def]

/-- At order `m = 1`, `delta3ProfilePoly` vanishes identically. -/
@[simp] theorem delta3ProfilePoly_one {N : ℕ} (r : ℝ)
    (a_sc : ∀ k, (Fin k → Fin N) → ℝ) (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ)
    {n : ℕ} (p : Fin n → Fin N) (P : (Fin n → Fin N) → ℕ → ℝ[X]) :
    delta3ProfilePoly r a_sc Q p P 1 = 0 := by
  simp [delta3ProfilePoly_def]

/-- At order `m = 2`, `delta3ProfilePoly` is a constant polynomial (`natDegree = 0`). -/
theorem delta3ProfilePoly_two_natDegree {N : ℕ} (r : ℝ)
    (a_sc : ∀ k, (Fin k → Fin N) → ℝ) (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ)
    {n : ℕ} (p : Fin n → Fin N) (P : (Fin n → Fin N) → ℕ → ℝ[X]) :
    (delta3ProfilePoly r a_sc Q p P 2).natDegree = 0 := by
  rw [delta3ProfilePoly_def]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, zero_add, Finset.range_one,
    polyDeformPowOrder_zero, pow_zero]
  exact Nat.eq_zero_of_le_zero
    ((Polynomial.natDegree_smul_le _ _).trans_eq Polynomial.natDegree_one)

/-- Degree bound `(delta3ProfilePoly r a_sc Q p P m).natDegree ≤ m`. -/
theorem natDegree_delta3ProfilePoly_le {N : ℕ} (r : ℝ)
    (a_sc : ∀ k, (Fin k → Fin N) → ℝ) (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ)
    {n : ℕ} (p : Fin n → Fin N) {P : (Fin n → Fin N) → ℕ → ℝ[X]} {m : ℕ}
    (hdeg : ∀ ν, 1 ≤ ν → ν + 2 ≤ m → (P p ν).natDegree ≤ ν + 1) :
    (delta3ProfilePoly r a_sc Q p P m).natDegree ≤ m := by
  rw [delta3ProfilePoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha ↦
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun b hb ↦
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun k₁ hk₁ ↦ ?_
  obtain ⟨ha2, ham⟩ := Finset.mem_Icc.mp ha
  have hble : b ≤ m - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hk₁le : k₁ ≤ m - a - b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
  exact ((Polynomial.natDegree_smul_le _ _).trans
    (natDegree_polyDeformPowOrder_le fun ν h1 h2 ↦ hdeg ν h1 (by omega))).trans (by omega)

/-- Triangular congruence: `delta3ProfilePoly r a_sc Q p P m` depends only on `P z ν` for
`z : Fin n → Fin N` and `1 ≤ ν` with `ν + 2 ≤ m`. -/
theorem delta3ProfilePoly_congr {N : ℕ} (r : ℝ)
    (a_sc : ∀ k, (Fin k → Fin N) → ℝ) (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ)
    {n : ℕ} (p : Fin n → Fin N) {P P' : (Fin n → Fin N) → ℕ → ℝ[X]} {m : ℕ}
    (h : ∀ z : Fin n → Fin N, ∀ ν, 1 ≤ ν → ν + 2 ≤ m → P z ν = P' z ν) :
    delta3ProfilePoly r a_sc Q p P m = delta3ProfilePoly r a_sc Q p P' m := by
  rw [delta3ProfilePoly_def, delta3ProfilePoly_def]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦
    Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
  obtain ⟨ha2, ham⟩ := Finset.mem_Icc.mp ha
  have hble : b ≤ m - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hk₁le : k₁ ≤ m - a - b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun y _ ↦ congrArg _ (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
    rw [polyDeformPowOrder_congr fun ν h1 h2 ↦ h y ν h1 (by omega)]
  · exact polyDeformPowOrder_congr fun ν h1 h2 ↦ h p ν h1 (by omega)

/-- Non-circular per-order coefficient-norm bound for `delta3ProfilePoly r a_sc Q p P m`, depending
only on `P z ν` for `1 ≤ ν` with `ν + 2 ≤ m`. -/
theorem polyCoeffNorm_delta3ProfilePoly_le (m : ℕ) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (B : ℕ → ℝ) (hB : ∀ ν, 0 ≤ B ν) :
    ∃ C > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {s r : ℝ}, 0 < s → s < 1 / 2 → 0 < r →
      (N : ℝ) * r ^ s = 1 → tauParam N r ≤ 1 →
      ∀ {n : ℕ} {a_sc : ∀ k, (Fin k → Fin N) → ℝ} {Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ},
        (∀ w : Fin 0 → Fin N, a_sc 0 w = 1) →
        (∀ k ≤ n, ∀ w : Fin k → Fin N, 1 ≤ a_sc k w) →
        (∀ k, k + 1 ≤ n → ∀ w : Fin (k + 1) → Fin N,
          a_sc (k + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last k)))) →
        (∀ k < n, ∀ w : Fin k → Fin N, ∀ j : Fin N, |Q k w (chebNode N j)| ≤ 2) →
        (∀ k < n, ∀ w : Fin k → Fin N, ∀ j l : Fin N,
          |chebNode N j - chebNode N l| / 2 ≤ |Q k w (chebNode N j) - Q k w (chebNode N l)| ∧
            |Q k w (chebNode N j) - Q k w (chebNode N l)| ≤
              2 * |chebNode N j - chebNode N l|) →
        48 * max C₁ 1 * (N : ℝ) ^ 2 * r ≤ chebGapConst →
        ∀ (p : Fin n → Fin N) (P : (Fin n → Fin N) → ℕ → ℝ[X]),
          (∀ z : Fin n → Fin N, ∀ ν, 1 ≤ ν → ν + 2 ≤ m →
            (P z ν).natDegree ≤ ν + 1 ∧ polyC1IccNorm (P z ν) ≤ B ν * (tauParam N r) ^ ν) →
          polyCoeffNorm (delta3ProfilePoly r a_sc Q p P m) ≤
            C * (N : ℝ) * (tauParam N r) ^ m := by
  choose C_sum hCsum_pos hCsum using fun d : ℕ ↦ sum_treeScale_pow_div_abs_sub_pow_le_any d hC₁
  choose C_ev hCev_pos hCev using fun a k₁ : ℕ ↦ abs_eval_polyDeformPowOrder_le a k₁ B hB
  choose C_pw hCpw_pos hCpw using fun b k₂ : ℕ ↦ polyCoeffNorm_polyDeformPowOrder_le b k₂ B hB
  let C_tot : ℝ := (∑ a ∈ Finset.Icc 2 m, ∑ b ∈ Finset.range (m - a + 1),
    ∑ k₁ ∈ Finset.range (m - a - b + 1),
      |negBinomCoeff a b| * C_sum (a + b) * C_ev a k₁ * C_pw b (m - a - b - k₁)) + 1
  have hCtot_pos : 0 < C_tot := by
    have hnn : 0 ≤ ∑ a ∈ Finset.Icc 2 m, ∑ b ∈ Finset.range (m - a + 1),
        ∑ k₁ ∈ Finset.range (m - a - b + 1),
          |negBinomCoeff a b| * C_sum (a + b) * C_ev a k₁ * C_pw b (m - a - b - k₁) :=
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun k₁ _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (hCsum_pos (a + b)).le)
          (hCev_pos a k₁).le) (hCpw_pos b (m - a - b - k₁)).le
    dsimp only [C_tot]; linarith
  refine ⟨C_tot, hCtot_pos, fun {N} hN {s r} hs0 hs1 hr0 hr htau1 {n a_sc Q} ha0 ha_lo ha_hi
    hQ_bdd hQ_bilip hsmall p P hP ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have htau0 : 0 ≤ tauParam N r := tauParam_nonneg N hr0.le
  rw [delta3ProfilePoly_def]
  refine (polyCoeffNorm_sum_le _ _).trans ?_
  have hterm : ∑ a ∈ Finset.Icc 2 m, polyCoeffNorm (∑ b ∈ Finset.range (m - a + 1),
      ∑ k₁ ∈ Finset.range (m - a - b + 1),
        (-(1 / (a : ℝ)) * negBinomCoeff a b *
          ∑ y ∈ Finset.univ.erase p,
            ((treeScale r a_sc n y) ^ a * (treeScale r a_sc n p) ^ b /
              (treePt r a_sc Q n p - treePt r a_sc Q n y) ^ (a + b)) *
              ∑ ℓ : Fin N, (polyDeformPowOrder (P y) a k₁).eval (chebNode N ℓ)) •
          polyDeformPowOrder (P p) b (m - a - b - k₁)) ≤
      (∑ a ∈ Finset.Icc 2 m, ∑ b ∈ Finset.range (m - a + 1),
        ∑ k₁ ∈ Finset.range (m - a - b + 1),
          |negBinomCoeff a b| * C_sum (a + b) * C_ev a k₁ * C_pw b (m - a - b - k₁)) *
        (N : ℝ) * (tauParam N r) ^ m := by
    simp_rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha ↦ (polyCoeffNorm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun b hb ↦ (polyCoeffNorm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun k₁ hk₁ ↦ ?_
    obtain ⟨ha2, ham⟩ := Finset.mem_Icc.mp ha
    have hble : b ≤ m - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hk₁le : k₁ ≤ m - a - b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
    rw [polyCoeffNorm_smul, abs_mul, abs_mul]
    have ha_inv : |-(1 / (a : ℝ))| ≤ 1 := abs_neg_inv_nat_le_one (by omega)
    have hCev_nn : 0 ≤ C_ev a k₁ := (hCev_pos a k₁).le
    have hCsum_nn : 0 ≤ C_sum (a + b) := (hCsum_pos (a + b)).le
    have hsum_y : |∑ y ∈ Finset.univ.erase p,
        ((treeScale r a_sc n y) ^ a * (treeScale r a_sc n p) ^ b /
          (treePt r a_sc Q n p - treePt r a_sc Q n y) ^ (a + b)) *
          ∑ ℓ : Fin N, (polyDeformPowOrder (P y) a k₁).eval (chebNode N ℓ)| ≤
        C_sum (a + b) * C_ev a k₁ * (N : ℝ) * (tauParam N r) ^ (a + b + k₁) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hy_le : ∀ y ∈ Finset.univ.erase p,
          |((treeScale r a_sc n y) ^ a * (treeScale r a_sc n p) ^ b /
            (treePt r a_sc Q n p - treePt r a_sc Q n y) ^ (a + b)) *
            ∑ ℓ : Fin N, (polyDeformPowOrder (P y) a k₁).eval (chebNode N ℓ)| ≤
          (C_ev a k₁ * (N : ℝ) * (tauParam N r) ^ k₁) *
            ((treeScale r a_sc n p) ^ ((a + b) - a) * (treeScale r a_sc n y) ^ a /
              |treePt r a_sc Q n p - treePt r a_sc Q n y| ^ (a + b)) := fun y _ ↦ by
        have hρy := treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo n le_rfl y))
        have hρp := treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo n le_rfl p))
        rw [abs_mul, abs_div, abs_mul, abs_pow, abs_pow, abs_pow, abs_of_pos hρy, abs_of_pos hρp]
        have hℓ_sum : |∑ ℓ : Fin N, (polyDeformPowOrder (P y) a k₁).eval (chebNode N ℓ)| ≤
            C_ev a k₁ * (N : ℝ) * (tauParam N r) ^ k₁ :=
          (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
            (g := fun _ ↦ C_ev a k₁ * (tauParam N r) ^ k₁) fun ℓ _ ↦ hCev a k₁ htau0 (P y)
              (fun ν h1 h2 ↦ (hP y ν h1 (by omega)).2) (chebNode_mem_Icc ℓ)).trans_eq
                (by simp [Finset.sum_const, nsmul_eq_mul]; ring))
        rw [Nat.add_sub_cancel_left, mul_comm ((treeScale r a_sc n y) ^ a)]
        exact (mul_le_mul_of_nonneg_left hℓ_sum (by positivity)).trans_eq (by ring)
      have hgeo := hCsum (a + b) (by omega) hN hs0 hs1 hr0 hr htau1 n ha0 ha_lo ha_hi hQ_bdd
        hQ_bilip hsmall a (Nat.le_add_right a b) p
      exact ((Finset.sum_le_sum hy_le).trans_eq (Finset.mul_sum _ _ _).symm).trans
        ((mul_le_mul_of_nonneg_left hgeo (by positivity)).trans_eq (by rw [pow_add]; ring))
    have hcoeff_p := hCpw b (m - a - b - k₁) htau0 (P p) fun ν h1 h2 ↦ hP p ν h1 (by omega)
    have hscal : |-(1 / (a : ℝ))| * |negBinomCoeff a b| *
        |∑ y ∈ Finset.univ.erase p,
          ((treeScale r a_sc n y) ^ a * (treeScale r a_sc n p) ^ b /
            (treePt r a_sc Q n p - treePt r a_sc Q n y) ^ (a + b)) *
            ∑ ℓ : Fin N, (polyDeformPowOrder (P y) a k₁).eval (chebNode N ℓ)| ≤
        |negBinomCoeff a b| * C_sum (a + b) * C_ev a k₁ * (N : ℝ) *
          (tauParam N r) ^ (a + b + k₁) := by
      have h1 : |-(1 / (a : ℝ))| * |negBinomCoeff a b| ≤ |negBinomCoeff a b| := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ha_inv (abs_nonneg _)
      exact (mul_le_mul h1 hsum_y (abs_nonneg _) (abs_nonneg _)).trans_eq (by ring)
    exact (mul_le_mul hscal hcoeff_p (polyCoeffNorm_nonneg _) (by positivity)).trans_eq (by
      have hm_eq : a + b + k₁ + (m - a - b - k₁) = m := by omega
      rw [show |negBinomCoeff a b| * C_sum (a + b) * C_ev a k₁ * (N : ℝ) *
          (tauParam N r) ^ (a + b + k₁) *
          (C_pw b (m - a - b - k₁) * (tauParam N r) ^ (m - a - b - k₁)) =
        |negBinomCoeff a b| * C_sum (a + b) * C_ev a k₁ * C_pw b (m - a - b - k₁) * (N : ℝ) *
          ((tauParam N r) ^ (a + b + k₁) * (tauParam N r) ^ (m - a - b - k₁)) by ring,
        ← pow_add, hm_eq])
  exact hterm.trans (by
    dsimp only [C_tot]; nlinarith [mul_nonneg hNpos.le (pow_nonneg htau0 m)])

private lemma delta3_step1_log_bound {M N n : ℕ} (hM : 2 ≤ M)
    {r C_sum : ℝ} {a_sc : ∀ k, (Fin k → Fin N) → ℝ}
    {Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ} {p : Fin n → Fin N} {k : Fin N}
    (hr0 : 0 < r) (ha_lo : ∀ w : Fin n → Fin N, 1 ≤ a_sc n w)
    (hQ_le2 : ∀ z : Fin n → Fin N, ∀ j : Fin N, |Q n z (chebNode N j)| ≤ 2)
    (hQ_bary : ∀ z : Fin n → Fin N, ∑ ℓ : Fin N, Q n z (chebNode N ℓ) = 0)
    (hpy_ne : ∀ y ∈ Finset.univ.erase p, treePt r a_sc Q n p - treePt r a_sc Q n y ≠ 0)
    (hne : ∀ y ∈ Finset.univ.erase p,
      treePt r a_sc Q (n + 1) (Fin.snoc p k) - treePt r a_sc Q n y ≠ 0)
    (hsep : ∀ y ∈ Finset.univ.erase p,
      |treePt r a_sc Q n p - treePt r a_sc Q n y| / 2 ≤
        |treePt r a_sc Q (n + 1) (Fin.snoc p k) - treePt r a_sc Q n y|)
    (hv_half : ∀ y ∈ Finset.univ.erase p, ∀ ℓ : Fin N,
      |-(treeScale r a_sc n y * Q n y (chebNode N ℓ) /
        (treePt r a_sc Q (n + 1) (Fin.snoc p k) - treePt r a_sc Q n y))| ≤ 1 / 2)
    (hgeo : ∑ y ∈ Finset.univ.erase p,
      (treeScale r a_sc n y) ^ M / |treePt r a_sc Q n p - treePt r a_sc Q n y| ^ M ≤
        C_sum * (tauParam N r) ^ M) :
    |djjDelta3 r a_sc Q n p k -
      ∑ y ∈ Finset.univ.erase p, ∑ a ∈ Finset.Icc 2 (M - 1),
        -(1 / (a : ℝ)) *
          ((∑ ℓ : Fin N, (treeScale r a_sc n y * Q n y (chebNode N ℓ)) ^ a) /
            (treePt r a_sc Q (n + 1) (Fin.snoc p k) - treePt r a_sc Q n y) ^ a)| ≤
      2 * 4 ^ M * C_sum * (N : ℝ) * (tauParam N r) ^ M := by
  let xk := treePt r a_sc Q (n + 1) (Fin.snoc p k)
  let u : (Fin n → Fin N) → Fin N → ℝ := fun y ℓ ↦ treeScale r a_sc n y * Q n y (chebNode N ℓ)
  let v : (Fin n → Fin N) → Fin N → ℝ := fun y ℓ ↦ -(u y ℓ / (xk - treePt r a_sc Q n y))
  have hD3 : djjDelta3 r a_sc Q n p k =
      ∑ y ∈ Finset.univ.erase p, ∑ ℓ : Fin N, Real.log |1 + v y ℓ| := by
    rw [djjDelta3_def]
    refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hdiff := hne y hy
    have hv1 : 0 < 1 + v y ℓ := by linarith [neg_abs_le (v y ℓ), hv_half y hy ℓ]
    rw [show treePt r a_sc Q (n + 1) (Fin.snoc y ℓ) = treePt r a_sc Q n y + u y ℓ from
        treePt_snoc_eq_add_treeScale r a_sc Q n y ℓ,
      show xk - (treePt r a_sc Q n y + u y ℓ) = (xk - treePt r a_sc Q n y) * (1 + v y ℓ) by
        dsimp only [v, xk]; field_simp [hdiff]; ring,
      abs_mul, Real.log_mul (abs_ne_zero.mpr hdiff) (abs_ne_zero.mpr hv1.ne'), add_sub_cancel_left]
  have hsum_v : ∀ y ∈ Finset.univ.erase p,
      ∑ ℓ : Fin N, ∑ a ∈ Finset.Icc 1 (M - 1),
        ((-1 : ℝ) ^ (a + 1) / (a : ℝ)) * (v y ℓ) ^ a =
      ∑ a ∈ Finset.Icc 2 (M - 1),
        -(1 / (a : ℝ)) * ((∑ ℓ : Fin N, (u y ℓ) ^ a) / (xk - treePt r a_sc Q n y) ^ a) :=
    fun y _ ↦ by
      rw [Finset.sum_comm, show Finset.Icc 1 (M - 1) = insert 1 (Finset.Icc 2 (M - 1)) by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      have ha1 : ∑ ℓ : Fin N, ((-1 : ℝ) ^ (1 + 1) / ((1 : ℕ) : ℝ)) * (v y ℓ) ^ 1 = 0 := by
        have h1 : (-1 : ℝ) ^ (1 + 1) / ((1 : ℕ) : ℝ) = 1 := by norm_num
        simp only [h1, one_mul, pow_one, v, u]
        rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum, hQ_bary y, mul_zero,
          zero_div, neg_zero]
      rw [ha1, zero_add]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hterm : ∀ ℓ : Fin N, ((-1 : ℝ) ^ (a + 1) / (a : ℝ)) * (v y ℓ) ^ a =
          -(1 / (a : ℝ)) * ((u y ℓ) ^ a / (xk - treePt r a_sc Q n y) ^ a) := fun ℓ ↦ by
        have hsign : (-1 : ℝ) ^ (a + 1) * (-1 : ℝ) ^ a = -1 := by
          rw [← pow_add, show a + 1 + a = 2 * a + 1 by omega, pow_succ, pow_mul]; norm_num
        dsimp only [v]
        rw [neg_pow (u y ℓ / (xk - treePt r a_sc Q n y)) a, div_pow]
        calc ((-1 : ℝ) ^ (a + 1) / (a : ℝ)) * ((-1 : ℝ) ^ a * ((u y ℓ) ^ a /
                (xk - treePt r a_sc Q n y) ^ a))
            = ((-1 : ℝ) ^ (a + 1) * (-1 : ℝ) ^ a) *
                ((1 / (a : ℝ)) * ((u y ℓ) ^ a / (xk - treePt r a_sc Q n y) ^ a)) := by ring
          _ = -(1 / (a : ℝ)) * ((u y ℓ) ^ a / (xk - treePt r a_sc Q n y) ^ a) := by
                rw [hsign]; ring
      rw [Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ, ← Finset.mul_sum, ← Finset.sum_div]
  rw [hD3, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hy_bd : ∀ y ∈ Finset.univ.erase p,
      |(∑ ℓ : Fin N, Real.log |1 + v y ℓ|) - ∑ a ∈ Finset.Icc 2 (M - 1),
          -(1 / (a : ℝ)) * ((∑ ℓ : Fin N, (u y ℓ) ^ a) / (xk - treePt r a_sc Q n y) ^ a)| ≤
        (2 * 4 ^ M * (N : ℝ)) *
          ((treeScale r a_sc n y) ^ M / |treePt r a_sc Q n p - treePt r a_sc Q n y| ^ M) :=
    fun y hy ↦ by
      rw [← hsum_v y hy, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hρy : 0 < treeScale r a_sc n y :=
        treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo y))
      have hpy_pos : 0 < |treePt r a_sc Q n p - treePt r a_sc Q n y| := abs_pos.mpr (hpy_ne y hy)
      have hℓ_bd : ∀ ℓ : Fin N, |Real.log |1 + v y ℓ| - ∑ a ∈ Finset.Icc 1 (M - 1),
            ((-1 : ℝ) ^ (a + 1) / (a : ℝ)) * (v y ℓ) ^ a| ≤
          2 * 4 ^ M *
            ((treeScale r a_sc n y) ^ M / |treePt r a_sc Q n p - treePt r a_sc Q n y| ^ M) :=
        fun ℓ ↦ by
          have hlog := abs_log_abs_one_add_sub_sum_le (K := M - 1) (hv_half y hy ℓ)
          rw [show M - 1 + 1 = M by omega] at hlog
          refine hlog.trans ?_
          have hv_le : |v y ℓ| ≤
              4 * treeScale r a_sc n y / |treePt r a_sc Q n p - treePt r a_sc Q n y| := by
            have hu_le : |u y ℓ| ≤ 2 * treeScale r a_sc n y := by
              dsimp only [u]; rw [abs_mul, abs_of_pos hρy]; nlinarith [hQ_le2 y ℓ]
            calc |v y ℓ| = |u y ℓ| / |xk - treePt r a_sc Q n y| := by
                  dsimp only [v]; rw [abs_neg, abs_div]
              _ ≤ (2 * treeScale r a_sc n y) / (|treePt r a_sc Q n p - treePt r a_sc Q n y| / 2) :=
                  div_le_div₀ (by positivity) hu_le (by positivity) (hsep y hy)
              _ = 4 * treeScale r a_sc n y / |treePt r a_sc Q n p - treePt r a_sc Q n y| := by ring
          have hpow := pow_le_pow_left₀ (abs_nonneg _) hv_le M
          rw [div_pow, mul_pow] at hpow
          exact (mul_le_mul_of_nonneg_left hpow zero_le_two).trans_eq (by ring)
      exact (Finset.sum_le_sum fun ℓ _ ↦ hℓ_bd ℓ).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
  exact (((Finset.sum_le_sum hy_bd).trans_eq (Finset.mul_sum _ _ _).symm).trans
    (mul_le_mul_of_nonneg_left hgeo (by positivity))).trans_eq (by ring)

private lemma delta3_step2_negBinom_bound {M N n : ℕ}
    {r C_sum : ℝ} {C_nb : ℕ → ℕ → ℝ} {a_sc : ∀ k, (Fin k → Fin N) → ℝ}
    {Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ} {p : Fin n → Fin N} {k : Fin N}
    (hr0 : 0 < r) (ha_lo : ∀ w : Fin n → Fin N, 1 ≤ a_sc n w)
    (hQ_le2 : ∀ z : Fin n → Fin N, ∀ j : Fin N, |Q n z (chebNode N j)| ≤ 2)
    (hpy_ne : ∀ y ∈ Finset.univ.erase p, treePt r a_sc Q n p - treePt r a_sc Q n y ≠ 0)
    (hw_qtr : ∀ y ∈ Finset.univ.erase p,
      |treeScale r a_sc n p * Q n p (chebNode N k) /
        (treePt r a_sc Q n p - treePt r a_sc Q n y)| ≤ 1 / 4)
    (hnb : ∀ a ∈ Finset.Icc 2 (M - 1), ∀ {u : ℝ}, |u| ≤ 1 / 4 →
      |((1 + u) ^ a)⁻¹ - ∑ b ∈ Finset.range (M - a), negBinomCoeff a b * u ^ b| ≤
        C_nb a (M - 1 - a) * |u| ^ (M - a))
    (hCnb_nn : ∀ a, 0 ≤ C_nb a (M - 1 - a))
    (hgeo : ∀ a ∈ Finset.Icc 2 (M - 1), ∑ y ∈ Finset.univ.erase p,
      (treeScale r a_sc n p) ^ (M - a) * (treeScale r a_sc n y) ^ a /
        |treePt r a_sc Q n p - treePt r a_sc Q n y| ^ M ≤ C_sum * (tauParam N r) ^ M) :
    |(∑ y ∈ Finset.univ.erase p, ∑ a ∈ Finset.Icc 2 (M - 1),
        -(1 / (a : ℝ)) *
          ((∑ ℓ : Fin N, (treeScale r a_sc n y * Q n y (chebNode N ℓ)) ^ a) /
            (treePt r a_sc Q (n + 1) (Fin.snoc p k) - treePt r a_sc Q n y) ^ a)) -
      ∑ a ∈ Finset.Icc 2 (M - 1), ∑ b ∈ Finset.range (M - a),
        -(1 / (a : ℝ)) * negBinomCoeff a b *
          ∑ y ∈ Finset.univ.erase p,
            ((treeScale r a_sc n y) ^ a * (treeScale r a_sc n p) ^ b /
              (treePt r a_sc Q n p - treePt r a_sc Q n y) ^ (a + b)) *
              (∑ ℓ : Fin N, (Q n y (chebNode N ℓ)) ^ a) * (Q n p (chebNode N k)) ^ b| ≤
      (∑ a ∈ Finset.Icc 2 (M - 1), 2 ^ M * C_nb a (M - 1 - a) * C_sum) *
        (N : ℝ) * (tauParam N r) ^ M := by
  let xk := treePt r a_sc Q (n + 1) (Fin.snoc p k)
  let hk := treeScale r a_sc n p * Q n p (chebNode N k)
  let w : (Fin n → Fin N) → ℝ := fun y ↦ hk / (treePt r a_sc Q n p - treePt r a_sc Q n y)
  have hρp : 0 < treeScale r a_sc n p := treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo p))
  have hhk_le : |hk| ≤ 2 * treeScale r a_sc n p := by
    dsimp only [hk]; rw [abs_mul, abs_of_pos hρp]; nlinarith [hQ_le2 p k]
  rw [Finset.sum_comm (s := Finset.univ.erase p), ← Finset.sum_sub_distrib]
  simp_rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
  obtain ⟨ha2, haM⟩ := Finset.mem_Icc.mp ha
  have hreorg :
      (∑ y ∈ Finset.univ.erase p, -(1 / (a : ℝ)) *
          ((∑ ℓ : Fin N, (treeScale r a_sc n y * Q n y (chebNode N ℓ)) ^ a) /
            (xk - treePt r a_sc Q n y) ^ a)) -
        ∑ b ∈ Finset.range (M - a), -(1 / (a : ℝ)) * negBinomCoeff a b *
          ∑ y ∈ Finset.univ.erase p,
            ((treeScale r a_sc n y) ^ a * (treeScale r a_sc n p) ^ b /
              (treePt r a_sc Q n p - treePt r a_sc Q n y) ^ (a + b)) *
              (∑ ℓ : Fin N, (Q n y (chebNode N ℓ)) ^ a) * (Q n p (chebNode N k)) ^ b =
      ∑ y ∈ Finset.univ.erase p, -(1 / (a : ℝ)) *
        ((treeScale r a_sc n y) ^ a * (∑ ℓ : Fin N, (Q n y (chebNode N ℓ)) ^ a) /
          (treePt r a_sc Q n p - treePt r a_sc Q n y) ^ a) *
        (((1 + w y) ^ a)⁻¹ - ∑ b ∈ Finset.range (M - a), negBinomCoeff a b * (w y) ^ b) := by
    have h2 : ∑ b ∈ Finset.range (M - a), -(1 / (a : ℝ)) * negBinomCoeff a b *
          ∑ y ∈ Finset.univ.erase p,
            ((treeScale r a_sc n y) ^ a * (treeScale r a_sc n p) ^ b /
              (treePt r a_sc Q n p - treePt r a_sc Q n y) ^ (a + b)) *
              (∑ ℓ : Fin N, (Q n y (chebNode N ℓ)) ^ a) * (Q n p (chebNode N k)) ^ b =
        ∑ y ∈ Finset.univ.erase p, -(1 / (a : ℝ)) *
          ((treeScale r a_sc n y) ^ a * (∑ ℓ : Fin N, (Q n y (chebNode N ℓ)) ^ a) /
            (treePt r a_sc Q n p - treePt r a_sc Q n y) ^ a) *
          ∑ b ∈ Finset.range (M - a), negBinomCoeff a b * (w y) ^ b := by
      conv_lhs => arg 2; ext b; rw [Finset.mul_sum]
      conv_rhs => arg 2; ext y; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hdiff := hpy_ne y hy
      dsimp only [w, hk]; rw [div_pow, mul_pow, pow_add]; field_simp [hdiff]
    rw [h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hdiff := hpy_ne y hy
    have hxk : xk - treePt r a_sc Q n y =
        (treePt r a_sc Q n p - treePt r a_sc Q n y) * (1 + w y) := by
      dsimp only [xk, w, hk]; rw [treePt_snoc_eq_add_treeScale]; field_simp [hdiff]; ring
    have hu_sum : ∑ ℓ : Fin N, (treeScale r a_sc n y * Q n y (chebNode N ℓ)) ^ a =
        (treeScale r a_sc n y) ^ a * ∑ ℓ : Fin N, (Q n y (chebNode N ℓ)) ^ a := by
      simp_rw [mul_pow]; rw [← Finset.mul_sum]
    rw [hu_sum, hxk, mul_pow, mul_sub]
    have h1 : -(1 / (a : ℝ)) *
        ((treeScale r a_sc n y) ^ a * (∑ ℓ : Fin N, (Q n y (chebNode N ℓ)) ^ a) /
          ((treePt r a_sc Q n p - treePt r a_sc Q n y) ^ a * (1 + w y) ^ a)) =
        -(1 / (a : ℝ)) *
          ((treeScale r a_sc n y) ^ a * (∑ ℓ : Fin N, (Q n y (chebNode N ℓ)) ^ a) /
            (treePt r a_sc Q n p - treePt r a_sc Q n y) ^ a) * ((1 + w y) ^ a)⁻¹ := by
      field_simp [hdiff]
    rw [h1]
  rw [hreorg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hCnb_a : 0 ≤ C_nb a (M - 1 - a) := hCnb_nn a
  have hy_bd : ∀ y ∈ Finset.univ.erase p,
      |-(1 / (a : ℝ)) *
          ((treeScale r a_sc n y) ^ a * (∑ ℓ : Fin N, (Q n y (chebNode N ℓ)) ^ a) /
            (treePt r a_sc Q n p - treePt r a_sc Q n y) ^ a) *
          (((1 + w y) ^ a)⁻¹ - ∑ b ∈ Finset.range (M - a), negBinomCoeff a b * (w y) ^ b)| ≤
        (2 ^ M * C_nb a (M - 1 - a) * (N : ℝ)) *
          ((treeScale r a_sc n p) ^ (M - a) * (treeScale r a_sc n y) ^ a /
            |treePt r a_sc Q n p - treePt r a_sc Q n y| ^ M) := fun y hy ↦ by
    have hρy : 0 < treeScale r a_sc n y := treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo y))
    have hQsum : |∑ ℓ : Fin N, (Q n y (chebNode N ℓ)) ^ a| ≤ (N : ℝ) * 2 ^ a :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ) ^ a)
        fun ℓ _ ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hQ_le2 y ℓ) a).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]))
    have hw_pow : |w y| ^ (M - a) ≤
        2 ^ (M - a) * (treeScale r a_sc n p) ^ (M - a) /
          |treePt r a_sc Q n p - treePt r a_sc Q n y| ^ (M - a) := by
      have h1 : |w y| ≤ 2 * treeScale r a_sc n p / |treePt r a_sc Q n p - treePt r a_sc Q n y| := by
        dsimp only [w]; rw [abs_div]; exact div_le_div_of_nonneg_right hhk_le (abs_nonneg _)
      exact (pow_le_pow_left₀ (abs_nonneg _) h1 (M - a)).trans_eq (by rw [div_pow, mul_pow])
    have hnb_y := (hnb a ha (hw_qtr y hy)).trans (mul_le_mul_of_nonneg_left hw_pow hCnb_a)
    rw [abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos hρy]
    have hpref : |-(1 / (a : ℝ))| *
        ((treeScale r a_sc n y) ^ a * |∑ ℓ : Fin N, (Q n y (chebNode N ℓ)) ^ a| /
          |treePt r a_sc Q n p - treePt r a_sc Q n y| ^ a) ≤
        (treeScale r a_sc n y) ^ a * ((N : ℝ) * 2 ^ a) /
          |treePt r a_sc Q n p - treePt r a_sc Q n y| ^ a :=
      ((mul_le_mul_of_nonneg_right (abs_neg_inv_nat_le_one (by omega : 1 ≤ a))
        (by positivity)).trans_eq (one_mul _)).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hQsum (pow_nonneg hρy.le a)) (pow_nonneg (abs_nonneg _) a))
    refine (mul_le_mul hpref hnb_y (abs_nonneg _) (by positivity)).trans_eq ?_
    have h2pow : (2 : ℝ) ^ a * (2 : ℝ) ^ (M - a) = (2 : ℝ) ^ M := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hdenpow : |treePt r a_sc Q n p - treePt r a_sc Q n y| ^ a *
        |treePt r a_sc Q n p - treePt r a_sc Q n y| ^ (M - a) =
        |treePt r a_sc Q n p - treePt r a_sc Q n y| ^ M := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hpy_pos : 0 < |treePt r a_sc Q n p - treePt r a_sc Q n y| := abs_pos.mpr (hpy_ne y hy)
    rw [← h2pow, ← hdenpow]; field_simp [hpy_pos.ne']
  exact (((Finset.sum_le_sum hy_bd).trans_eq (Finset.mul_sum _ _ _).symm).trans
    (mul_le_mul_of_nonneg_left (hgeo a ha) (by positivity))).trans_eq (by ring)

private lemma delta3_step3_polyOrder_bound {M N n : ℕ}
    {r : ℝ} {C_sum : ℕ → ℝ} {C_tail C_ord : ℕ → ℕ → ℝ}
    {a_sc : ∀ k, (Fin k → Fin N) → ℝ} {Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ}
    {p : Fin n → Fin N} {P : (Fin n → Fin N) → ℕ → ℝ[X]} {k : Fin N}
    (hr0 : 0 < r) (ha_lo : ∀ w : Fin n → Fin N, 1 ≤ a_sc n w)
    (hQ : ∀ z : Fin n → Fin N, ∀ j : Fin N,
      Q n z (chebNode N j) = (polyDeform M (P z)).eval (chebNode N j))
    (hQ_le2 : ∀ z : Fin n → Fin N, ∀ j : Fin N, |Q n z (chebNode N j)| ≤ 2)
    (hCtail_nn : ∀ d K, 0 ≤ C_tail d K) (hCord_nn : ∀ d k₁, 0 ≤ C_ord d k₁)
    (htail : ∀ d K, K < M → ∀ z : Fin n → Fin N, ∀ j : Fin N,
      |((polyDeform M (P z)) ^ d -
        ∑ r_ord ∈ Finset.range (K + 1), polyDeformPowOrder (P z) d r_ord).eval (chebNode N j)| ≤
        C_tail d K * (tauParam N r) ^ (K + 1))
    (hord : ∀ d k₁, k₁ < M → ∀ z : Fin n → Fin N, ∀ j : Fin N,
      |(polyDeformPowOrder (P z) d k₁).eval (chebNode N j)| ≤ C_ord d k₁ * (tauParam N r) ^ k₁)
    (hgeo : ∀ a ∈ Finset.Icc 2 (M - 1), ∀ b ∈ Finset.range (M - a),
      ∑ y ∈ Finset.univ.erase p,
        (treeScale r a_sc n p) ^ b * (treeScale r a_sc n y) ^ a /
          |treePt r a_sc Q n p - treePt r a_sc Q n y| ^ (a + b) ≤
        C_sum (a + b) * (tauParam N r) ^ (a + b)) :
    |(∑ a ∈ Finset.Icc 2 (M - 1), ∑ b ∈ Finset.range (M - a),
        -(1 / (a : ℝ)) * negBinomCoeff a b *
          ∑ y ∈ Finset.univ.erase p,
            ((treeScale r a_sc n y) ^ a * (treeScale r a_sc n p) ^ b /
              (treePt r a_sc Q n p - treePt r a_sc Q n y) ^ (a + b)) *
              (∑ ℓ : Fin N, (Q n y (chebNode N ℓ)) ^ a) * (Q n p (chebNode N k)) ^ b) -
      ∑ m ∈ Finset.Icc 2 (M - 1), (delta3ProfilePoly r a_sc Q p P m).eval (chebNode N k)| ≤
      ((∑ a ∈ Finset.Icc 2 (M - 1), ∑ b ∈ Finset.range (M - a),
          |negBinomCoeff a b| * 2 ^ b * C_tail a (M - 1 - a - b) * C_sum (a + b)) +
        ∑ a ∈ Finset.Icc 2 (M - 1), ∑ b ∈ Finset.range (M - a),
          ∑ k₁ ∈ Finset.range (M - a - b),
            |negBinomCoeff a b| * C_ord a k₁ * C_tail b (M - 1 - a - b - k₁) * C_sum (a + b)) *
        (N : ℝ) * (tauParam N r) ^ M := by
  let W : ℕ → ℕ → (Fin n → Fin N) → ℝ := fun a b y ↦
    (treeScale r a_sc n y) ^ a * (treeScale r a_sc n p) ^ b /
      (treePt r a_sc Q n p - treePt r a_sc Q n y) ^ (a + b)
  have hmain_eq : ∑ m ∈ Finset.Icc 2 (M - 1),
        (delta3ProfilePoly r a_sc Q p P m).eval (chebNode N k) =
      ∑ a ∈ Finset.Icc 2 (M - 1), ∑ b ∈ Finset.range (M - a),
        -(1 / (a : ℝ)) * negBinomCoeff a b *
          ∑ y ∈ Finset.univ.erase p, W a b y *
            ∑ ℓ : Fin N, ∑ k₁ ∈ Finset.range (M - a - b),
              (polyDeformPowOrder (P y) a k₁).eval (chebNode N ℓ) *
                ∑ k₂ ∈ Finset.range (M - a - b - k₁),
                  (polyDeformPowOrder (P p) b k₂).eval (chebNode N k) := by
    let F : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b k₁ k₂ ↦ -(1 / (a : ℝ)) * negBinomCoeff a b *
      (∑ y ∈ Finset.univ.erase p,
        W a b y * ∑ ℓ : Fin N, (polyDeformPowOrder (P y) a k₁).eval (chebNode N ℓ)) *
      (polyDeformPowOrder (P p) b k₂).eval (chebNode N k)
    have hprof : ∀ m ∈ Finset.Icc 2 (M - 1),
        (delta3ProfilePoly r a_sc Q p P m).eval (chebNode N k) =
          ∑ a ∈ Finset.Icc 2 m, ∑ b ∈ Finset.range (m - a + 1),
            ∑ k₁ ∈ Finset.range (m - a - b + 1), F a b k₁ (m - a - b - k₁) := fun m _ ↦ by
      rw [delta3ProfilePoly_def]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]; rfl
    rw [Finset.sum_congr rfl hprof, ← sum_quad_swap F]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [F]
    conv_lhs => arg 2; ext k₁; rw [← Finset.mul_sum, mul_assoc]
    rw [← Finset.mul_sum]; refine congrArg _ ?_
    conv_lhs => arg 2; ext k₁; rw [Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    conv_lhs => arg 2; ext k₁; rw [mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hmain_eq, ← Finset.sum_sub_distrib, add_mul, add_mul]
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_)
  obtain ⟨ha2, haM⟩ := Finset.mem_Icc.mp ha
  have hblt : b < M - a := Finset.mem_range.mp hb
  have htau0 : 0 ≤ tauParam N r := tauParam_nonneg N hr0.le
  let E : (Fin n → Fin N) → Fin N → ℝ := fun y ℓ ↦
    ((polyDeform M (P y)) ^ a -
        ∑ k₁ ∈ Finset.range (M - a - b), polyDeformPowOrder (P y) a k₁).eval (chebNode N ℓ) *
        (Q n p (chebNode N k)) ^ b +
      ∑ k₁ ∈ Finset.range (M - a - b), (polyDeformPowOrder (P y) a k₁).eval (chebNode N ℓ) *
        ((polyDeform M (P p)) ^ b -
          ∑ k₂ ∈ Finset.range (M - a - b - k₁), polyDeformPowOrder (P p) b k₂).eval (chebNode N k)
  have hdiff_ab : (-(1 / (a : ℝ)) * negBinomCoeff a b *
        ∑ y ∈ Finset.univ.erase p,
          W a b y * (∑ ℓ : Fin N, (Q n y (chebNode N ℓ)) ^ a) * (Q n p (chebNode N k)) ^ b) -
      (-(1 / (a : ℝ)) * negBinomCoeff a b *
        ∑ y ∈ Finset.univ.erase p, W a b y *
          ∑ ℓ : Fin N, ∑ k₁ ∈ Finset.range (M - a - b),
            (polyDeformPowOrder (P y) a k₁).eval (chebNode N ℓ) *
              ∑ k₂ ∈ Finset.range (M - a - b - k₁),
                (polyDeformPowOrder (P p) b k₂).eval (chebNode N k)) =
      -(1 / (a : ℝ)) * negBinomCoeff a b *
        ∑ y ∈ Finset.univ.erase p, W a b y * ∑ ℓ : Fin N, E y ℓ := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun y _ ↦ ?_)
    rw [mul_assoc, ← mul_sub, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
    dsimp only [E]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_finsetSum, ← hQ y ℓ,
      ← hQ p k, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    ring
  change |(-(1 / (a : ℝ)) * negBinomCoeff a b *
      ∑ y ∈ Finset.univ.erase p, W a b y * (∑ ℓ : Fin N, (Q n y (chebNode N ℓ)) ^ a) *
        (Q n p (chebNode N k)) ^ b) - _| ≤ _
  rw [hdiff_ab, abs_mul, abs_mul]
  have hscal_le : |-(1 / (a : ℝ))| * |negBinomCoeff a b| ≤ |negBinomCoeff a b| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (abs_neg_inv_nat_le_one (by omega))
      (abs_nonneg _)
  set B_ab : ℝ := 2 ^ b * C_tail a (M - 1 - a - b) +
    ∑ k₁ ∈ Finset.range (M - a - b), C_ord a k₁ * C_tail b (M - 1 - a - b - k₁)
  have hBab_nn : 0 ≤ B_ab := add_nonneg (mul_nonneg (by positivity) (hCtail_nn _ _))
    (Finset.sum_nonneg fun k₁ _ ↦ mul_nonneg (hCord_nn _ _) (hCtail_nn _ _))
  have hinner_bd : ∀ y ∈ Finset.univ.erase p, ∀ ℓ : Fin N,
      |E y ℓ| ≤ B_ab * (tauParam N r) ^ (M - a - b) := fun y _ ℓ ↦ by
    dsimp only [E, B_ab]; refine (abs_add_le _ _).trans ?_
    rw [add_mul, Finset.sum_mul]
    refine add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k₁ hk₁ ↦ ?_))
    · have h1 := htail a (M - 1 - a - b) (by omega) y ℓ
      rw [show M - 1 - a - b + 1 = M - a - b by omega] at h1
      have hC1 : 0 ≤ C_tail a (M - 1 - a - b) := hCtail_nn _ _
      rw [abs_mul, abs_pow]
      exact (mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) (hQ_le2 p k) b)
        (by positivity) (by positivity)).trans_eq (by ring)
    · have hk₁lt : k₁ < M - a - b := Finset.mem_range.mp hk₁
      have h1 := hord a k₁ (by omega) y ℓ
      have h2 := htail b (M - 1 - a - b - k₁) (by omega) p k
      rw [show M - 1 - a - b - k₁ + 1 = M - a - b - k₁ by omega] at h2
      have hC1 : 0 ≤ C_ord a k₁ := hCord_nn _ _
      rw [abs_mul]
      refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq ?_
      have hexp : k₁ + (M - a - b - k₁) = M - a - b := by omega
      rw [show C_ord a k₁ * (tauParam N r) ^ k₁ *
          (C_tail b (M - 1 - a - b - k₁) * (tauParam N r) ^ (M - a - b - k₁)) =
        C_ord a k₁ * C_tail b (M - 1 - a - b - k₁) *
          ((tauParam N r) ^ k₁ * (tauParam N r) ^ (M - a - b - k₁)) by ring, ← pow_add, hexp]
  have hysum : |∑ y ∈ Finset.univ.erase p, W a b y * ∑ ℓ : Fin N, E y ℓ| ≤
      B_ab * C_sum (a + b) * (N : ℝ) * (tauParam N r) ^ M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hy_le : ∀ y ∈ Finset.univ.erase p, |W a b y * ∑ ℓ : Fin N, E y ℓ| ≤
        (B_ab * (N : ℝ) * (tauParam N r) ^ (M - a - b)) *
          ((treeScale r a_sc n p) ^ b * (treeScale r a_sc n y) ^ a /
            |treePt r a_sc Q n p - treePt r a_sc Q n y| ^ (a + b)) := fun y hy ↦ by
      have hρy := treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo y))
      have hρp := treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo p))
      dsimp only [W]
      rw [abs_mul, abs_div, abs_mul, abs_pow, abs_pow, abs_pow, abs_of_pos hρy, abs_of_pos hρp]
      have hℓ_sum : |∑ ℓ : Fin N, E y ℓ| ≤ B_ab * (N : ℝ) * (tauParam N r) ^ (M - a - b) :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
          (g := fun _ ↦ B_ab * (tauParam N r) ^ (M - a - b)) fun ℓ _ ↦
            hinner_bd y hy ℓ).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; ring))
      rw [mul_comm ((treeScale r a_sc n y) ^ a)]
      exact (mul_le_mul_of_nonneg_left hℓ_sum (by positivity)).trans_eq (by ring)
    exact ((Finset.sum_le_sum hy_le).trans_eq (Finset.mul_sum _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left (hgeo a ha b hb) (by positivity)).trans_eq (by
        have hexp : (M - a - b) + (a + b) = M := by omega
        rw [show B_ab * (N : ℝ) * (tauParam N r) ^ (M - a - b) *
            (C_sum (a + b) * (tauParam N r) ^ (a + b)) =
          B_ab * C_sum (a + b) * (N : ℝ) *
            ((tauParam N r) ^ (M - a - b) * (tauParam N r) ^ (a + b)) by ring,
          ← pow_add, hexp]))
  refine (mul_le_mul hscal_le hysum (abs_nonneg _) (abs_nonneg _)).trans_eq ?_
  dsimp only [B_ab]
  rw [add_mul, add_mul, add_mul, mul_add, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
    Finset.mul_sum]
  congr 1; · ring
  · exact Finset.sum_congr rfl fun k₁ _ ↦ by ring

/-- Lemma `lem:cluster-profiles-new` (Expansion of `Δ₃`): explicit polynomial profile expansion
of the non-sibling child-displacement term `djjDelta3` with degree, coefficient-norm, and
pointwise remainder bounds. -/
theorem lemma_delta3_profile {M : ℕ} (hM : 2 ≤ M) {s C₁ C_P : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1 / 2) (hC₁ : 0 < C₁) (hCP : 0 < C_P) :
    ∃ ε₀ > 0, ∃ C_3 > 0, ∃ C_E > 0,
      ∀ {N : ℕ}, 2 ≤ N → ∀ {r : ℝ}, 0 < r → (N : ℝ) * r ^ s = 1 → tauParam N r ≤ ε₀ →
        ∀ {n : ℕ} {a_sc : ∀ k, (Fin k → Fin N) → ℝ} {Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ}
          {p : Fin n → Fin N} {P : (Fin n → Fin N) → ℕ → ℝ[X]},
          (∀ w : Fin 0 → Fin N, a_sc 0 w = 1) →
          (∀ k ≤ n, ∀ w : Fin k → Fin N, 1 ≤ a_sc k w) →
          (∀ k, k + 1 ≤ n → ∀ w : Fin (k + 1) → Fin N,
            a_sc (k + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last k)))) →
          (∀ k < n, ∀ w : Fin k → Fin N, ∀ j : Fin N, |Q k w (chebNode N j)| ≤ 2) →
          (∀ k < n, ∀ w : Fin k → Fin N, ∀ j l : Fin N,
            |chebNode N j - chebNode N l| / 2 ≤ |Q k w (chebNode N j) - Q k w (chebNode N l)| ∧
              |Q k w (chebNode N j) - Q k w (chebNode N l)| ≤
                2 * |chebNode N j - chebNode N l|) →
          48 * max C₁ 1 * (N : ℝ) ^ 2 * r ≤ chebGapConst →
          (∀ z : Fin n → Fin N, ∀ k : Fin N,
            Q n z (chebNode N k) = (polyDeform M (P z)).eval (chebNode N k)) →
          (∀ z : Fin n → Fin N, ∑ ℓ : Fin N, Q n z (chebNode N ℓ) = 0) →
          (∀ z : Fin n → Fin N, ∀ ν ∈ Finset.Icc 1 (M - 1),
            (P z ν).natDegree ≤ ν + 1 ∧ polyC1IccNorm (P z ν) ≤ C_P * (tauParam N r) ^ ν) →
          (∀ m ∈ Finset.Icc 2 (M - 1),
            (delta3ProfilePoly r a_sc Q p P m).natDegree ≤ m ∧
              polyCoeffNorm (delta3ProfilePoly r a_sc Q p P m) ≤
                C_3 * (N : ℝ) * (tauParam N r) ^ m) ∧
          ∀ k : Fin N,
            |djjDelta3 r a_sc Q n p k -
              ∑ m ∈ Finset.Icc 2 (M - 1),
                (delta3ProfilePoly r a_sc Q p P m).eval (chebNode N k)| ≤
              C_E * (N : ℝ) * (tauParam N r) ^ M := by
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hcpos := chebGapConst_pos
  set C_rel : ℝ := 8 * C₁ / chebGapConst
  have hCrel : 0 < C_rel := by positivity
  choose C_sum hCsum_pos hCsum using fun d : ℕ ↦ sum_treeScale_pow_div_abs_sub_pow_le_any d hC₁
  choose C_3m hC3m_pos hC3m using fun m : ℕ ↦
    polyCoeffNorm_delta3ProfilePoly_le m hC₁ (fun _ ↦ C_P) (fun _ ↦ hCP.le)
  set C_3 : ℝ := (∑ m ∈ Finset.Icc 2 (M - 1), C_3m m) + 1
  have hC3_pos : 0 < C_3 := by
    linarith [Finset.sum_nonneg (s := Finset.Icc 2 (M - 1)) fun m _ ↦ (hC3m_pos m).le]
  have hnb_ex : ∀ a b : ℕ, ∃ C > 0, 1 ≤ a → ∀ {u : ℝ}, |u| ≤ 1 / 4 →
      |((1 + u) ^ a)⁻¹ - ∑ t ∈ Finset.range (b + 1), negBinomCoeff a t * u ^ t| ≤
        C * |u| ^ (b + 1) := by
    intro a b; by_cases ha : 1 ≤ a
    · obtain ⟨C, hC, h⟩ := abs_inv_one_add_pow_sub_sum_le ha b; exact ⟨C, hC, fun _ ↦ h⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h ha⟩
  choose C_nb hCnb_pos hCnb using hnb_ex
  have htail_ex : ∀ d K : ℕ, ∃ C > 0, K < M → ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ 1 → ∀ P₀ : ℕ → ℝ[X],
      (∀ ν ∈ Finset.Icc 1 (M - 1), polyC1IccNorm (P₀ ν) ≤ C_P * τ ^ ν) →
      ∀ {t : ℝ}, t ∈ Set.Icc (-1 : ℝ) 1 →
        |((polyDeform M P₀) ^ d -
          ∑ r_ord ∈ Finset.range (K + 1), polyDeformPowOrder P₀ d r_ord).eval t| ≤
          C * τ ^ (K + 1) := by
    intro d K; by_cases hK : K < M
    · obtain ⟨C, hC, h⟩ := abs_eval_polyDeform_pow_tail_le hM1 d K hK hCP.le
      exact ⟨C, hC, fun _ ↦ h⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hK⟩
  choose C_tail hCtail_pos hCtail using htail_ex
  choose C_ord hCord_pos hCord using fun d k₁ : ℕ ↦
    abs_eval_polyDeformPowOrder_le d k₁ (fun _ ↦ C_P) (fun _ ↦ hCP.le)
  set ε₀ : ℝ := min (min 1 (1 / ((M : ℝ) * C_P))) (1 / (8 * C_rel))
  set C_E : ℝ := 2 * 4 ^ M * C_sum M +
    (∑ a ∈ Finset.Icc 2 (M - 1), 2 ^ M * C_nb a (M - 1 - a) * C_sum M) +
    ((∑ a ∈ Finset.Icc 2 (M - 1), ∑ b ∈ Finset.range (M - a),
        |negBinomCoeff a b| * 2 ^ b * C_tail a (M - 1 - a - b) * C_sum (a + b)) +
      ∑ a ∈ Finset.Icc 2 (M - 1), ∑ b ∈ Finset.range (M - a),
        ∑ k₁ ∈ Finset.range (M - a - b),
          |negBinomCoeff a b| * C_ord a k₁ * C_tail b (M - 1 - a - b - k₁) * C_sum (a + b))
  have hCE : 0 < C_E := by
    have h1 : 0 < 2 * 4 ^ M * C_sum M := mul_pos (by positivity) (hCsum_pos M)
    have h2 : 0 ≤ ∑ a ∈ Finset.Icc 2 (M - 1), 2 ^ M * C_nb a (M - 1 - a) * C_sum M :=
      Finset.sum_nonneg fun a _ ↦
        mul_nonneg (mul_nonneg (by positivity) (hCnb_pos a (M - 1 - a)).le) (hCsum_pos M).le
    have h3 : 0 ≤ ∑ a ∈ Finset.Icc 2 (M - 1), ∑ b ∈ Finset.range (M - a),
        |negBinomCoeff a b| * 2 ^ b * C_tail a (M - 1 - a - b) * C_sum (a + b) :=
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity))
          (hCtail_pos a (M - 1 - a - b)).le) (hCsum_pos (a + b)).le
    have h4 : 0 ≤ ∑ a ∈ Finset.Icc 2 (M - 1), ∑ b ∈ Finset.range (M - a),
        ∑ k₁ ∈ Finset.range (M - a - b),
          |negBinomCoeff a b| * C_ord a k₁ * C_tail b (M - 1 - a - b - k₁) * C_sum (a + b) :=
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun k₁ _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (hCord_pos a k₁).le)
          (hCtail_pos b (M - 1 - a - b - k₁)).le) (hCsum_pos (a + b)).le
    dsimp only [C_E]; linarith
  refine ⟨ε₀, lt_min (lt_min one_pos (by positivity)) (by positivity), C_3, hC3_pos, C_E, hCE,
    fun {N} hN {r} hr0 hr htau {n a_sc Q p P} ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall
      hQ hQ_bary hP ↦ ?_⟩
  have htau0 : 0 ≤ tauParam N r := tauParam_nonneg N hr0.le
  have htau1 : tauParam N r ≤ 1 := htau.trans ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨fun m hm ↦ ⟨natDegree_delta3ProfilePoly_le r a_sc Q p fun ν h1 h2 ↦
      (hP p ν (Finset.mem_Icc.mpr ⟨h1, by have := (Finset.mem_Icc.mp hm).2; omega⟩)).1,
    (hC3m m hN hs0 hs1 hr0 hr htau1 ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall p P fun z ν h1 h2 ↦
      hP z ν (Finset.mem_Icc.mpr ⟨h1, by have := (Finset.mem_Icc.mp hm).2; omega⟩)).trans (by
        have hle : C_3m m ≤ C_3 := by
          have := Finset.single_le_sum (fun j _ ↦ (hC3m_pos j).le) hm; dsimp only [C_3]; linarith
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        gcongr)⟩, fun k ↦ ?_⟩
  have hQ_le2 : ∀ z : Fin n → Fin N, ∀ j : Fin N, |Q n z (chebNode N j)| ≤ 2 := fun z j ↦ by
    rw [hQ z j]
    have hsum_le : ∑ ν ∈ Finset.Icc 1 (M - 1), polyC1IccNorm (P z ν) ≤ 1 := calc
      _ ≤ (M : ℝ) * C_P * tauParam N r :=
            sum_Icc_C_P_tau_le' hCP.le htau0 htau1 fun ν hν ↦ (hP z ν hν).2
      _ ≤ (M : ℝ) * C_P * (1 / ((M : ℝ) * C_P)) := mul_le_mul_of_nonneg_left
            (htau.trans ((min_le_left _ _).trans (min_le_right _ _))) (by positivity)
      _ = 1 := by field_simp [hMpos.ne', hCP.ne']
    linarith [abs_eval_polyDeform_le M (P z) (chebNode_mem_Icc j)]
  have hpy_ne : ∀ y ∈ Finset.univ.erase p, treePt r a_sc Q n p - treePt r a_sc Q n y ≠ 0 :=
    fun y hy ↦ sub_ne_zero.mpr (fun heq ↦ (Finset.mem_erase.mp hy).1
      (treePt_inj_prefix hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall
        le_rfl heq).symm)
  have h8rel : 8 * C_rel * tauParam N r ≤ 1 :=
    (mul_le_mul_of_nonneg_left (htau.trans (min_le_right _ _)) (by positivity)).trans_eq
      (by field_simp [hCrel.ne'])
  have hw_qtr : ∀ y ∈ Finset.univ.erase p,
      |treeScale r a_sc n p * Q n p (chebNode N k) /
        (treePt r a_sc Q n p - treePt r a_sc Q n y)| ≤ 1 / 4 := fun y hy ↦ by
    have hρp := treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo n le_rfl p))
    have hρy := treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo n le_rfl y))
    have hρ_le : treeScale r a_sc n p / |treePt r a_sc Q n p - treePt r a_sc Q n y| ≤
        C_rel * tauParam N r := (div_le_div_of_nonneg_right (by linarith) (abs_nonneg _)).trans
      (treeScale_add_div_abs_sub_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall
        (Finset.mem_erase.mp hy).1)
    rw [abs_div, abs_mul, abs_of_pos hρp]
    calc _ ≤ (treeScale r a_sc n p * 2) / |treePt r a_sc Q n p - treePt r a_sc Q n y| := by
            gcongr; exact hQ_le2 p k
      _ = 2 * (treeScale r a_sc n p / |treePt r a_sc Q n p - treePt r a_sc Q n y|) := by ring
      _ ≤ 2 * (C_rel * tauParam N r) := by gcongr
      _ ≤ 1 / 4 := by linarith
  have hsep : ∀ y ∈ Finset.univ.erase p,
      |treePt r a_sc Q n p - treePt r a_sc Q n y| / 2 ≤
        |treePt r a_sc Q (n + 1) (Fin.snoc p k) - treePt r a_sc Q n y| := fun y hy ↦ by
    have hdiff := hpy_ne y hy
    let w := treeScale r a_sc n p * Q n p (chebNode N k) /
      (treePt r a_sc Q n p - treePt r a_sc Q n y)
    have h1w : (1 / 2 : ℝ) ≤ |1 + w| := by
      have hw := hw_qtr y hy; rw [abs_of_pos (by linarith [neg_abs_le w])]; linarith [neg_abs_le w]
    rw [treePt_snoc_eq_add_treeScale,
      show treePt r a_sc Q n p + treeScale r a_sc n p * Q n p (chebNode N k) -
          treePt r a_sc Q n y =
        (treePt r a_sc Q n p - treePt r a_sc Q n y) * (1 + w) by
          dsimp only [w]; field_simp [hdiff]; ring, abs_mul]
    calc |treePt r a_sc Q n p - treePt r a_sc Q n y| / 2
        = |treePt r a_sc Q n p - treePt r a_sc Q n y| * (1 / 2) := by ring
      _ ≤ |treePt r a_sc Q n p - treePt r a_sc Q n y| * |1 + w| :=
          mul_le_mul_of_nonneg_left h1w (abs_nonneg _)
  have hne : ∀ y ∈ Finset.univ.erase p,
      treePt r a_sc Q (n + 1) (Fin.snoc p k) - treePt r a_sc Q n y ≠ 0 := fun y hy ↦
    abs_pos.mp (lt_of_lt_of_le (half_pos (abs_pos.mpr (hpy_ne y hy))) (hsep y hy))
  have hv_half : ∀ y ∈ Finset.univ.erase p, ∀ ℓ : Fin N,
      |-(treeScale r a_sc n y * Q n y (chebNode N ℓ) /
        (treePt r a_sc Q (n + 1) (Fin.snoc p k) - treePt r a_sc Q n y))| ≤ 1 / 2 := fun y hy ℓ ↦ by
    have hρp := treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo n le_rfl p))
    have hρy := treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo n le_rfl y))
    have hρ_le : treeScale r a_sc n y / |treePt r a_sc Q n p - treePt r a_sc Q n y| ≤
        C_rel * tauParam N r := (div_le_div_of_nonneg_right (by linarith) (abs_nonneg _)).trans
      (treeScale_add_div_abs_sub_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall
        (Finset.mem_erase.mp hy).1)
    have hpy_pos : 0 < |treePt r a_sc Q n p - treePt r a_sc Q n y| := abs_pos.mpr (hpy_ne y hy)
    rw [abs_neg, abs_div, abs_mul, abs_of_pos hρy]
    calc _ ≤ (treeScale r a_sc n y * 2) / (|treePt r a_sc Q n p - treePt r a_sc Q n y| / 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (hQ_le2 y ℓ) hρy.le) (by positivity) (hsep y hy)
      _ = 4 * (treeScale r a_sc n y / |treePt r a_sc Q n p - treePt r a_sc Q n y|) := by ring
      _ ≤ 4 * (C_rel * tauParam N r) := by gcongr
      _ ≤ 1 / 2 := by linarith
  have hstep1 := delta3_step1_log_bound hM hr0 (ha_lo n le_rfl) hQ_le2 hQ_bary hpy_ne hne hsep
    hv_half (by
      have h := hCsum M hM hN hs0 hs1 hr0 hr htau1 n ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall
        M le_rfl p
      simpa only [Nat.sub_self, pow_zero, one_mul] using h)
  have hstep2 := delta3_step2_negBinom_bound (C_sum := C_sum M) (C_nb := C_nb) hr0
    (ha_lo n le_rfl) hQ_le2 hpy_ne hw_qtr
    (fun a ha {u} hu ↦ by
      have ha1 : 1 ≤ a := by have := (Finset.mem_Icc.mp ha).1; omega
      have h := hCnb a (M - 1 - a) ha1 hu
      rwa [show M - 1 - a + 1 = M - a by have := (Finset.mem_Icc.mp ha).2; omega] at h)
    (fun a ↦ (hCnb_pos a (M - 1 - a)).le)
    (fun a ha ↦ hCsum M hM hN hs0 hs1 hr0 hr htau1 n ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall
      a (by have := (Finset.mem_Icc.mp ha).2; omega) p)
  have hstep3 := delta3_step3_polyOrder_bound (C_sum := C_sum) (C_tail := C_tail) (C_ord := C_ord)
    (k := k) hr0 (ha_lo n le_rfl) hQ hQ_le2 (fun d K ↦ (hCtail_pos d K).le)
    (fun d k₁ ↦ (hCord_pos d k₁).le)
    (fun d K hK z j ↦ hCtail d K hK htau0 htau1 (P z) (fun ν hν ↦ (hP z ν hν).2)
      (chebNode_mem_Icc j))
    (fun d k₁ hk₁ z j ↦ hCord d k₁ htau0 (P z) (fun ν h1 h2 ↦
      (hP z ν (Finset.mem_Icc.mpr ⟨h1, by omega⟩)).2) (chebNode_mem_Icc j))
    (fun a ha b hb ↦ by
      have ha2 := (Finset.mem_Icc.mp ha).1
      have h := hCsum (a + b) (by omega) hN hs0 hs1 hr0 hr htau1 n ha0 ha_lo ha_hi hQ_bdd
        hQ_bilip hsmall a (Nat.le_add_right a b) p
      simpa only [Nat.add_sub_cancel_left] using h)
  set T₁ : ℝ := ∑ y ∈ Finset.univ.erase p, ∑ a ∈ Finset.Icc 2 (M - 1),
    -(1 / (a : ℝ)) * ((∑ ℓ : Fin N, (treeScale r a_sc n y * Q n y (chebNode N ℓ)) ^ a) /
      (treePt r a_sc Q (n + 1) (Fin.snoc p k) - treePt r a_sc Q n y) ^ a)
  set T₂ : ℝ := ∑ a ∈ Finset.Icc 2 (M - 1), ∑ b ∈ Finset.range (M - a),
    -(1 / (a : ℝ)) * negBinomCoeff a b *
      ∑ y ∈ Finset.univ.erase p,
        ((treeScale r a_sc n y) ^ a * (treeScale r a_sc n p) ^ b /
          (treePt r a_sc Q n p - treePt r a_sc Q n y) ^ (a + b)) *
          (∑ ℓ : Fin N, (Q n y (chebNode N ℓ)) ^ a) * (Q n p (chebNode N k)) ^ b
  set T₃ : ℝ := ∑ m ∈ Finset.Icc 2 (M - 1),
    (delta3ProfilePoly r a_sc Q p P m).eval (chebNode N k)
  rw [show djjDelta3 r a_sc Q n p k - T₃ = (djjDelta3 r a_sc Q n p k - T₁) + (T₁ - T₂) + (T₂ - T₃)
    by ring]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hstep1 hstep2))
    hstep3)).trans_eq (by dsimp only [C_E]; ring)

end Delta3Expansion

/-! ### Combined Profile Polynomial and Expansion of the Errors -/

section CombinedErrorExpansion

/-- Combined polynomial profile `R_{m,p} = A_{m,p} + B_{m,p} + C_{m,p}^{(3)}` of order `m`. -/
noncomputable def combinedProfilePoly {N : ℕ} (r : ℝ)
    (a_sc : ∀ k, (Fin k → Fin N) → ℝ) (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ)
    {n : ℕ} (p : Fin n → Fin N) (P : (Fin n → Fin N) → ℕ → ℝ[X]) (m : ℕ) : ℝ[X] :=
  delta1ProfilePoly N (P p) m +
    delta2ProfilePoly (fun d ↦ scaledDiscreteField r a_sc Q n d p) (P p) m +
    delta3ProfilePoly r a_sc Q p P m

/-- Definitional formula for `combinedProfilePoly`. -/
theorem combinedProfilePoly_def {N : ℕ} (r : ℝ)
    (a_sc : ∀ k, (Fin k → Fin N) → ℝ) (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ)
    {n : ℕ} (p : Fin n → Fin N) (P : (Fin n → Fin N) → ℕ → ℝ[X]) (m : ℕ) :
    combinedProfilePoly r a_sc Q p P m =
      delta1ProfilePoly N (P p) m +
        delta2ProfilePoly (fun d ↦ scaledDiscreteField r a_sc Q n d p) (P p) m +
        delta3ProfilePoly r a_sc Q p P m := by
  rfl

/-- Degree bound `(combinedProfilePoly r a_sc Q p P m).natDegree ≤ m`. -/
theorem natDegree_combinedProfilePoly_le {N : ℕ} (r : ℝ)
    (a_sc : ∀ k, (Fin k → Fin N) → ℝ) (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ)
    {n : ℕ} (p : Fin n → Fin N) {P : (Fin n → Fin N) → ℕ → ℝ[X]} {m : ℕ}
    (hdeg : ∀ ν, 1 ≤ ν → ν < m → (P p ν).natDegree ≤ ν + 1) :
    (combinedProfilePoly r a_sc Q p P m).natDegree ≤ m := by
  rw [combinedProfilePoly_def]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_add_le _ _).trans (max_le
      (natDegree_delta1ProfilePoly_le N hdeg)
      (natDegree_delta2ProfilePoly_le _ hdeg)))
    (natDegree_delta3ProfilePoly_le r a_sc Q p fun ν h1 h2 ↦ hdeg ν h1 (by omega)))

/-- Triangular congruence: `combinedProfilePoly r a_sc Q p P m` depends only on `P z ν` for
`z : Fin n → Fin N` and `1 ≤ ν < m` (in particular, it is independent of all `P z m`). -/
theorem combinedProfilePoly_congr {N : ℕ} (r : ℝ)
    (a_sc : ∀ k, (Fin k → Fin N) → ℝ) (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ)
    {n : ℕ} (p : Fin n → Fin N) {P P' : (Fin n → Fin N) → ℕ → ℝ[X]} {m : ℕ}
    (h : ∀ z : Fin n → Fin N, ∀ ν, 1 ≤ ν → ν < m → P z ν = P' z ν) :
    combinedProfilePoly r a_sc Q p P m = combinedProfilePoly r a_sc Q p P' m := by
  rw [combinedProfilePoly_def, combinedProfilePoly_def,
    delta1ProfilePoly_congr N fun ν h1 h2 ↦ h p ν h1 h2,
    delta2ProfilePoly_congr _ fun ν h1 h2 ↦ h p ν h1 h2,
    delta3ProfilePoly_congr r a_sc Q p fun z ν h1 h2 ↦ h z ν h1 (by omega)]

/-- Non-circular per-order coefficient-norm bound for `combinedProfilePoly r a_sc Q p P m`,
depending only on `P z ν` for `1 ≤ ν < m` and on `|Λ_{n,d}(p)|` for `1 ≤ d ≤ m`. -/
theorem polyCoeffNorm_combinedProfilePoly_le (m : ℕ) {C₁ C_Λ : ℝ}
    (hC₁ : 0 < C₁) (hCΛ : 0 ≤ C_Λ) (B : ℕ → ℝ) (hB : ∀ ν, 0 ≤ B ν) :
    ∃ C > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {s r : ℝ}, 0 < s → s < 1 / 2 → 0 < r →
      (N : ℝ) * r ^ s = 1 → tauParam N r ≤ 1 →
      ∀ {n : ℕ} {a_sc : ∀ k, (Fin k → Fin N) → ℝ} {Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ},
        (∀ w : Fin 0 → Fin N, a_sc 0 w = 1) →
        (∀ k ≤ n, ∀ w : Fin k → Fin N, 1 ≤ a_sc k w) →
        (∀ k, k + 1 ≤ n → ∀ w : Fin (k + 1) → Fin N,
          a_sc (k + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last k)))) →
        (∀ k < n, ∀ w : Fin k → Fin N, ∀ j : Fin N, |Q k w (chebNode N j)| ≤ 2) →
        (∀ k < n, ∀ w : Fin k → Fin N, ∀ j l : Fin N,
          |chebNode N j - chebNode N l| / 2 ≤ |Q k w (chebNode N j) - Q k w (chebNode N l)| ∧
            |Q k w (chebNode N j) - Q k w (chebNode N l)| ≤
              2 * |chebNode N j - chebNode N l|) →
        48 * max C₁ 1 * (N : ℝ) ^ 2 * r ≤ chebGapConst →
        ∀ (p : Fin n → Fin N) (P : (Fin n → Fin N) → ℕ → ℝ[X]),
          (∀ d ∈ Finset.Icc 1 m,
            |scaledDiscreteField r a_sc Q n d p| ≤ C_Λ * (N : ℝ) * (tauParam N r) ^ d) →
          (∀ z : Fin n → Fin N, ∀ ν, 1 ≤ ν → ν < m →
            (P z ν).natDegree ≤ ν + 1 ∧ polyC1IccNorm (P z ν) ≤ B ν * (tauParam N r) ^ ν) →
          polyCoeffNorm (combinedProfilePoly r a_sc Q p P m) ≤
            C * (N : ℝ) * (tauParam N r) ^ m := by
  obtain ⟨C_A, hCA, hA⟩ := polyCoeffNorm_delta1ProfilePoly_le m B hB
  obtain ⟨C_B, hCB, hBnd⟩ := polyCoeffNorm_delta2ProfilePoly_le m B hB hCΛ
  obtain ⟨C_3, hC3, h3⟩ := polyCoeffNorm_delta3ProfilePoly_le m hC₁ B hB
  refine ⟨C_A + C_B + C_3, by positivity, fun {N} hN {s r} hs0 hs1 hr0 hr htau1
    {n a_sc Q} ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall p P hΛ hP ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have htau0 : 0 ≤ tauParam N r := tauParam_nonneg N hr0.le
  rw [combinedProfilePoly_def]
  have h1 := hA hN1 htau0 (P p) fun ν h1 h2 ↦ hP p ν h1 h2
  have h2 := hBnd hN1 htau0 (fun d ↦ scaledDiscreteField r a_sc Q n d p) (P p) hΛ
    fun ν h1 h2 ↦ hP p ν h1 h2
  have h3' := h3 hN hs0 hs1 hr0 hr htau1 ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall p P
    fun z ν h1 h2 ↦ hP z ν h1 (by omega)
  exact ((polyCoeffNorm_add_le _ _).trans (add_le_add
    ((polyCoeffNorm_add_le _ _).trans (add_le_add h1 h2)) h3')).trans_eq (by ring)

/-- Lemma `lem:higher-basic-error` (Expansion of the errors): combined expansion of
`Δ₁ + Δ₂ + Δ₃` into `(N - 1) * log ρ_p + b_* + β_k + ∑_{m=1}^{M-1} (L(P_{m,p})(q_k) + R_{m,p}(q_k))`
with degree bounds, coefficient-norm bounds, pointwise `O(N τ^M)` remainder bound, and
triangular dependence of `R_{m,p}` on `P_{ν,z}` for `1 ≤ ν < m`. -/
theorem lemma_higher_basic_error {M : ℕ} (hM : 2 ≤ M) {s C₁ C_Λ C_P : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1 / 2) (hC₁ : 0 < C₁) (hCΛ : 0 < C_Λ) (hCP : 0 < C_P) :
    ∃ ε₀ > 0, ∃ C_R > 0, ∃ C_E > 0,
      ∀ {N : ℕ}, 2 ≤ N → ∀ {r : ℝ}, 0 < r → (N : ℝ) * r ^ s = 1 → tauParam N r ≤ ε₀ →
        ∀ {n : ℕ} {a_sc : ∀ k, (Fin k → Fin N) → ℝ} {Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ}
          {p : Fin n → Fin N} {P : (Fin n → Fin N) → ℕ → ℝ[X]},
          (∀ w : Fin 0 → Fin N, a_sc 0 w = 1) →
          (∀ k ≤ n, ∀ w : Fin k → Fin N, 1 ≤ a_sc k w) →
          (∀ k, k + 1 ≤ n → ∀ w : Fin (k + 1) → Fin N,
            a_sc (k + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last k)))) →
          (∀ k < n, ∀ w : Fin k → Fin N, ∀ j : Fin N, |Q k w (chebNode N j)| ≤ 2) →
          (∀ k < n, ∀ w : Fin k → Fin N, ∀ j l : Fin N,
            |chebNode N j - chebNode N l| / 2 ≤ |Q k w (chebNode N j) - Q k w (chebNode N l)| ∧
              |Q k w (chebNode N j) - Q k w (chebNode N l)| ≤
                2 * |chebNode N j - chebNode N l|) →
          48 * max C₁ 1 * (N : ℝ) ^ 2 * r ≤ chebGapConst →
          (∀ z : Fin n → Fin N, ∀ k : Fin N,
            Q n z (chebNode N k) = (polyDeform M (P z)).eval (chebNode N k)) →
          (∀ z : Fin n → Fin N, ∑ ℓ : Fin N, Q n z (chebNode N ℓ) = 0) →
          (∀ z : Fin n → Fin N, ∀ ν ∈ Finset.Icc 1 (M - 1),
            (P z ν).natDegree ≤ ν + 1 ∧ polyC1IccNorm (P z ν) ≤ C_P * (tauParam N r) ^ ν) →
          (∀ d ∈ Finset.Icc 1 M,
            |scaledDiscreteField r a_sc Q n d p| ≤ C_Λ * (N : ℝ) * (tauParam N r) ^ d) →
          (∀ m ∈ Finset.Icc 1 (M - 1),
            (combinedProfilePoly r a_sc Q p P m).natDegree ≤ m ∧
              polyCoeffNorm (combinedProfilePoly r a_sc Q p P m) ≤
                C_R * (N : ℝ) * (tauParam N r) ^ m) ∧
          (∀ k : Fin N,
            |(djjDelta1 r a_sc Q n p k + djjDelta2 r a_sc Q n p k + djjDelta3 r a_sc Q n p k) -
              (((N : ℝ) - 1) * Real.log (treeScale r a_sc n p) + chebInteractionMax N +
                chebProfile N k +
                ∑ m ∈ Finset.Icc 1 (M - 1),
                  ((chebCorrOp N (P p m)).eval (chebNode N k) +
                    (combinedProfilePoly r a_sc Q p P m).eval (chebNode N k)))| ≤
              C_E * (N : ℝ) * (tauParam N r) ^ M) ∧
          (∀ m ∈ Finset.Icc 1 (M - 1), ∀ P' : (Fin n → Fin N) → ℕ → ℝ[X],
            (∀ z : Fin n → Fin N, ∀ ν, 1 ≤ ν → ν < m → P z ν = P' z ν) →
              combinedProfilePoly r a_sc Q p P m = combinedProfilePoly r a_sc Q p P' m) := by
  obtain ⟨ε₁, hε₁, C_A, hCA, C_E1, hCE1, h1⟩ := lemma_delta1_profile hM hCP
  obtain ⟨ε₂, hε₂, C_B, hCB, C_E2, hCE2, h2⟩ := lemma_delta2_profile hM hs0 hs1 hC₁ hCΛ hCP
  obtain ⟨ε₃, hε₃, C_3, hC3, C_E3, hCE3, h3⟩ := lemma_delta3_profile hM hs0 hs1 hC₁ hCP
  refine ⟨min (min ε₁ ε₂) ε₃, lt_min (lt_min hε₁ hε₂) hε₃, C_A + C_B + C_3, by positivity,
    C_E1 + C_E2 + C_E3, by positivity,
    fun {N} hN {r} hr0 hr htau {n a_sc Q p P} ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall
      hQ hQ_bary hP hΛ ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have htau0 : 0 ≤ tauParam N r := tauParam_nonneg N hr0.le
  have hρp : 0 < treeScale r a_sc n p :=
    treeScale_pos hr0 (lt_of_lt_of_le one_pos (ha_lo n le_rfl p))
  obtain ⟨h1_poly, h1_rem⟩ := h1 hN hr0 (htau.trans ((min_le_left _ _).trans (min_le_left _ _)))
    hρp (hQ p) (hP p)
  obtain ⟨h2_poly, h2_rem⟩ := h2 hN hr0 hr (htau.trans ((min_le_left _ _).trans (min_le_right _ _)))
    ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall (hQ p) (hP p) hΛ
  obtain ⟨h3_poly, h3_rem⟩ := h3 hN hr0 hr (htau.trans (min_le_right _ _))
    ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall hQ hQ_bary hP
  refine ⟨fun m hm ↦ ?_, fun k ↦ ?_,
    fun m _ P' hcongr ↦ combinedProfilePoly_congr r a_sc Q p hcongr⟩
  · obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
    refine ⟨natDegree_combinedProfilePoly_le r a_sc Q p fun ν h1' h2' ↦
        (hP p ν (Finset.mem_Icc.mpr ⟨h1', by omega⟩)).1, ?_⟩
    rw [combinedProfilePoly_def]
    have h3_norm : polyCoeffNorm (delta3ProfilePoly r a_sc Q p P m) ≤
        C_3 * (N : ℝ) * (tauParam N r) ^ m := by
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · rw [delta3ProfilePoly_one, polyCoeffNorm_zero]; positivity
      · exact (h3_poly m (Finset.mem_Icc.mpr ⟨hm2, hmM⟩)).2
    exact ((polyCoeffNorm_add_le _ _).trans (add_le_add
      ((polyCoeffNorm_add_le _ _).trans (add_le_add (h1_poly m hm).2 (h2_poly m hm).2))
      h3_norm)).trans_eq (by ring)
  · have hsum3 : ∑ m ∈ Finset.Icc 1 (M - 1),
          (delta3ProfilePoly r a_sc Q p P m).eval (chebNode N k) =
        ∑ m ∈ Finset.Icc 2 (M - 1),
          (delta3ProfilePoly r a_sc Q p P m).eval (chebNode N k) := by
      rw [show Finset.Icc 1 (M - 1) = insert 1 (Finset.Icc 2 (M - 1)) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp),
        delta3ProfilePoly_one, Polynomial.eval_zero, zero_add]
    have hsum_comb : ∑ m ∈ Finset.Icc 1 (M - 1),
          ((chebCorrOp N (P p m)).eval (chebNode N k) +
            (combinedProfilePoly r a_sc Q p P m).eval (chebNode N k)) =
        (∑ m ∈ Finset.Icc 1 (M - 1), ((chebCorrOp N (P p m)).eval (chebNode N k) +
            (delta1ProfilePoly N (P p) m).eval (chebNode N k))) +
        (∑ m ∈ Finset.Icc 1 (M - 1),
            (delta2ProfilePoly (fun d ↦ scaledDiscreteField r a_sc Q n d p) (P p) m).eval
              (chebNode N k)) +
        (∑ m ∈ Finset.Icc 2 (M - 1),
            (delta3ProfilePoly r a_sc Q p P m).eval (chebNode N k)) := by
      rw [← hsum3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [combinedProfilePoly_def, Polynomial.eval_add, Polynomial.eval_add]; ring
    rw [hsum_comb]
    set S1 := ((N : ℝ) - 1) * Real.log (treeScale r a_sc n p) + chebInteractionMax N +
      chebProfile N k + ∑ m ∈ Finset.Icc 1 (M - 1), ((chebCorrOp N (P p m)).eval (chebNode N k) +
        (delta1ProfilePoly N (P p) m).eval (chebNode N k))
    set S2 := ∑ m ∈ Finset.Icc 1 (M - 1),
      (delta2ProfilePoly (fun d ↦ scaledDiscreteField r a_sc Q n d p) (P p) m).eval (chebNode N k)
    set S3 := ∑ m ∈ Finset.Icc 2 (M - 1),
      (delta3ProfilePoly r a_sc Q p P m).eval (chebNode N k)
    rw [show (djjDelta1 r a_sc Q n p k + djjDelta2 r a_sc Q n p k + djjDelta3 r a_sc Q n p k) -
          (((N : ℝ) - 1) * Real.log (treeScale r a_sc n p) + chebInteractionMax N +
            chebProfile N k +
            ((∑ m ∈ Finset.Icc 1 (M - 1), ((chebCorrOp N (P p m)).eval (chebNode N k) +
                (delta1ProfilePoly N (P p) m).eval (chebNode N k))) + S2 + S3)) =
        (djjDelta1 r a_sc Q n p k - S1) + (djjDelta2 r a_sc Q n p k - S2) +
          (djjDelta3 r a_sc Q n p k - S3) by dsimp only [S1]; ring]
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (h1_rem k) (h2_rem k))) (h3_rem k))).trans_eq (by ring)

end CombinedErrorExpansion

end Papers.arxiv_2610_15805
