module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid E. Kędzierski., Piotr Krasoń,
   "Duality for t- modules: The Difficult Cases", arXiv:2606.14399,
   https://arxiv.org/abs/2606.14399. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14399.Example10_1Algebra

/-!
# Example 10.1 (`(8,3,7)` Beyond-ALD Joint Congruence and Cartier--Nishi Duality)

This module formalizes Example 10.1 (`DDC.tex:1742-1784`) of `arXiv:2606.14399`:
1. `example_10_1_joint_congr`: for any monic $\psi_1, \psi_2$ with $\mathrm{rk}\,\psi_1 = 8$,
   $\mathrm{rk}\,\psi_2 = 3$, and $\delta = d\tau^7$, the joint congruence
   $(\Delta_{2,2} + \Delta_{3,0})^\vee \equiv -\xi_{2,2}^{(-1)} \sum_{j=1}^3
   \delta_{\psi_2,\theta}^{(b_j^{(1)}\tau^{j+1})} \pmod{\mathrm{Der}_{\mathrm{in}}(\psi_2,\psi_1)}$
   holds (correcting the printed `+` sign at `DDC.tex:1781` to `-`).
2. `example_10_1_not_isALD`: when $d \ne 0$, the `(8, 3, 7)` triangular $t$-module
   $\Upsilon(\psi_1, \psi_2, d\tau^7)$ does not allow for $\mathrm{ALD}$-biderivations
   (`DDC.tex:1752`).
3. `example_10_1_cartierNishi`: the resulting `(8, 3, 7)` beyond-ALD triangular $t$-module
   $\Upsilon(\psi_1, \psi_2, d\tau^7)$ satisfies full Cartier--Nishi duality over the base field
   $K$ without passing to a finite extension.

## Main declarations

* `Papers.arxiv_2606_14399.example_10_1_joint_congr`
* `Papers.arxiv_2606_14399.example_10_1_not_isALD`
* `Papers.arxiv_2606_14399.example_10_1_cartierNishi`

## Source correspondence

* `DDC.tex:1742-1784`: `example_10_1_joint_congr`, `example_10_1_not_isALD`,
  `example_10_1_cartierNishi`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14399

open Matrix DrinfeldModular TauCeti.OreExtension

universe u v w

section Example10_1

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma fsp_ext {R : Type w} [CommRing R] [Algebra F R] {p q : FrobeniusSkewPoly F R}
    (h : ∀ n, p.coeff n = q.coeff n) : p = q := TauCeti.OreExtension.ext h

private lemma algHom_frobPow (L : Type w) [Field L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] (k : ℕ) (a : K) :
    Algebra.algHom F K L (frobPow F K k a) = frobPow F L k (Algebra.algHom F K L a) := by
  rw [frobPow_apply, frobPow_apply, map_pow]

private lemma frobPow_frobPow_of_add {L : Type w} [Field L] [Algebra F L] {m n p : ℕ}
    (h : m + n = p) (x : L) : frobPow F L m (frobPow F L n x) = frobPow F L p x := by
  rw [← h, ← frobPow_add]

private lemma C_mul_X_pow_mul_C_mul_X_pow {L : Type w} [Field L] [Algebra F L] (a b : L)
    (k m : ℕ) : (C a * (X : FrobeniusSkewPoly F L) ^ k) * (C b * X ^ m) =
      C (a * frobPow F L k b) * X ^ (k + m) := by
  rw [mul_assoc, ← mul_assoc (X ^ k), tau_pow_mul_C, mul_assoc (C _), ← pow_add, ← mul_assoc,
    ← C_mul]

private lemma C_sub {L : Type w} [Field L] [Algebra F L] (a b : L) :
    (C (a - b) : FrobeniusSkewPoly F L) = C a - C b :=
  C.map_sub a b

private lemma C_add {L : Type w} [Field L] [Algebra F L] (a b : L) :
    (C (a + b) : FrobeniusSkewPoly F L) = C a + C b :=
  C.map_add a b

private lemma C_neg {L : Type w} [Field L] [Algebra F L] (a : L) :
    (C (-a) : FrobeniusSkewPoly F L) = -C a :=
  C.map_neg a

private lemma coeff_C_mul_X_pow {L : Type w} [Field L] [Algebra F L] (a : L) (k n : ℕ) :
    (C a * (X : FrobeniusSkewPoly F L) ^ k).coeff n = if n = k then a else 0 := by
  rw [C_mul_X_pow_eq_monomial, coeff_monomial]; simp only [eq_comm]

private lemma drinfeld_atT_sum_Icc {θ : K} (ψ : DrinfeldModule F K θ) :
    ψ.atT = C θ + ∑ i ∈ Finset.Icc 1 ψ.rank, C (ψ.atT.coeff i) * X ^ i := by
  refine fsp_ext fun n ↦ ?_
  rw [coeff_add, coeff_C, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow, eq_comm (a := n)]
  simp only [Finset.sum_ite_eq', Finset.mem_Icc]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [← diffConstAlgHom_eq_coeff_zero, ψ.diffConst_eq]; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hn0), zero_add]; split_ifs with hn
    · rfl
    · exact coeff_eq_zero_of_natDegree_lt (show ψ.atT.natDegree < n by rw [← ψ.rank_def]; omega)

private lemma coeff_rank_of_isMonic {θ : K} {ψ : DrinfeldModule F K θ} (hψ : ψ.IsMonic) :
    ψ.atT.coeff ψ.rank = 1 := by
  rw [DrinfeldModule.rank_def, ← leadingCoeff_def, (DrinfeldModule.isMonic_iff ψ).mp hψ]

private lemma leadCoeff_of_isMonic {θ : K} {ψ : DrinfeldModule F K θ} (hψ : ψ.IsMonic) :
    ψ.leadCoeff = 1 := by
  rw [DrinfeldModule.leadCoeff_def, (DrinfeldModule.isMonic_iff ψ).mp hψ]

private lemma inDerIn_add {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ} {δ₁ δ₂ : FrobeniusSkewPoly F K}
    (h₁ : InDerIn ψ₁ ψ₂ δ₁) (h₂ : InDerIn ψ₁ ψ₂ δ₂) : InDerIn ψ₁ ψ₂ (δ₁ + δ₂) := by
  rcases (inDerIn_iff ψ₁ ψ₂ δ₁).mp h₁ with ⟨u₁, hu₁⟩
  rcases (inDerIn_iff ψ₁ ψ₂ δ₂).mp h₂ with ⟨u₂, hu₂⟩
  exact (inDerIn_iff ψ₁ ψ₂ _).mpr ⟨u₁ + u₂, by rw [hu₁, hu₂, add_mul, mul_add]; abel⟩

private lemma inDerIn_congr_eq {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ}
    {a b c : FrobeniusSkewPoly F K} (h1 : InDerIn ψ₁ ψ₂ (a - b)) (h2 : b = c) :
    InDerIn ψ₁ ψ₂ (a - c) := h2 ▸ h1

private lemma example_10_1_joint_eq_gen {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hψ₁ : ψ₁.IsMonic) (hψ₂ : ψ₂.IsMonic) (hr₁ : 4 ≤ ψ₁.rank) (hr₂ : ψ₂.rank = 3) (d : K) :
    let ξ := xiCoeff ψ₂ d 7
    let ξr₂ : K := -d
    let V22 : FrobeniusSkewPoly F K :=
      C ξr₂ * ∑ j ∈ Finset.Icc 1 3, C (frobPow F K 1 (ψ₂.atT.coeff j)) * X ^ (j + 1)
    let T₁ : FrobeniusSkewPoly F K :=
      ∑ i ∈ Finset.Icc 1 ψ₁.rank, C (ψ₁.atT.coeff i * frobPow F K i ξr₂) * X ^ (i + 1)
    let T₂ : FrobeniusSkewPoly F K :=
      -∑ i ∈ Finset.Icc 2 ψ₁.rank,
        C (ψ₁.atT.coeff i * (frobPow F K (i - 1) θ - θ) * frobPow F K i ξr₂) * X ^ (i - 2)
    let T₃ : FrobeniusSkewPoly F K :=
      ∑ i ∈ Finset.Icc 1 ψ₁.rank, ∑ j ∈ Finset.Icc 1 ψ₁.rank,
        C (ψ₁.atT.coeff i * frobPow F K i (ψ₁.atT.coeff j) * frobPow F K (i + j) ξr₂) *
          X ^ (i + j - 2)
    let U : FrobeniusSkewPoly F K := V22 + T₁ + T₂ + T₃
    dblDualBideriv ψ₁ ψ₂ (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 2 2 (ξ 2 2) + deltaKL ψ₂ 3 0 (ξ 3 0))) -
        (-(V22 * ψ₂.atT - C θ * V22)) =
      U * ψ₂.atT - ψ₁.atT * U := by
  intro ξ ξr₂ V22 T₁ T₂ T₃ U
  have hlc₂ : ψ₂.leadCoeff = 1 := leadCoeff_of_isMonic hψ₂
  have hlc₁ : ψ₁.leadCoeff = 1 := leadCoeff_of_isMonic hψ₁
  have hr2_ge : 2 ≤ ψ₂.rank := by omega
  have hr1_ge : 2 ≤ ψ₁.rank := by omega
  have hM1 : explicitM ψ₂.rank 7 1 = 4 := by rw [hr₂, explicitM_def]
  have hM2 : explicitM ψ₂.rank 7 2 = 2 := by rw [hr₂, explicitM_def]
  have hM3 : explicitM ψ₂.rank 7 3 = 0 := by rw [hr₂, explicitM_def]
  have hxi22 : ξ 2 2 = frobPow F K 1 ξr₂ := by
    have h1 := xiCoeff_eq_top_succ ψ₂ d hr2_ge (by omega : ψ₂.rank ≤ 7) (k := 2) le_rfl
    rw [hM2, hM1] at h1
    rw [show ξ 2 2 = xiCoeff ψ₂ d 7 2 2 from rfl, h1, ← hM1,
      xiCoeff_eq_top_one ψ₂ d hr2_ge (by omega : ψ₂.rank ≤ 7)]
  have hxi30 : ξ 3 0 = frobPow F K 2 ξr₂ := by
    have h1 := xiCoeff_eq_top_succ ψ₂ d hr2_ge (by omega : ψ₂.rank ≤ 7) (k := 3) (by omega)
    rw [hM3, hM2] at h1
    change ξ 3 0 = frobPow F K 1 (ξ 2 2) at h1
    rw [h1, hxi22, frobPow_frobPow_of_add (rfl : 1 + 1 = 2)]
  let P : FrobeniusSkewPoly F K := -(V22 * ψ₂.atT - C θ * V22) + (U * ψ₂.atT - ψ₁.atT * U)
  have hdiffP : diffConstAlgHom F K P = 0 := by
    have hU' : diffConstAlgHom F K (U * ψ₂.atT - ψ₁.atT * U) = 0 := by
      simp [map_sub, map_mul, ψ₁.diffConst_eq, ψ₂.diffConst_eq, mul_comm]
    have hV' : diffConstAlgHom F K (V22 * ψ₂.atT - C θ * V22) = 0 := by
      simp [map_sub, map_mul, ψ₂.diffConst_eq, mul_comm]
    dsimp [P]; rw [map_add, map_neg, hV', hU', neg_zero, add_zero]
  let Δ := lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 2 2 (ξ 2 2) + deltaKL ψ₂ 3 0 (ξ 3 0))
  have hΔ : ∀ i j, diffConstAlgHom F K (Δ i j) = 0 := fun i j ↦
    diffConst_lastColMatrix ψ₁ ψ₂ _ (fun r ↦ by
      rw [Matrix.add_apply, map_add, diffConst_deltaKL ψ₂ (k := 2) (by omega) 2 _ r 0,
        diffConst_deltaKL ψ₂ (k := 3) (by omega) 0 _ r 0, add_zero]) i j
  symm
  rw [show U * ψ₂.atT - ψ₁.atT * U = P - (-(V22 * ψ₂.atT - C θ * V22)) from by dsimp [P]; abel]
  refine congrArg (· - _) ?_
  rw [dblDualBideriv_unique_of_inner ψ₁ ψ₂ hr1_ge hr2_ge Δ hΔ P]
  intro L _ _ _ _ c
  let f := Algebra.algHom F K L
  let M := ((dualDrinfeld ψ₁).baseChange f).atT
  let CL := (carlitzTModule F L (f θ)).toTModule.atT
  let b₁ := ψ₂.atT.coeff 1
  let b₂ := ψ₂.atT.coeff 2
  let μ₄ : L := -(frobPow F L 1 c * f (frobPow F K 3 ξr₂))
  let ν₄ : ℕ → L := fun k ↦ -(f (frobPow F K 2 θ - θ) * frobPow F L (k - 1) μ₄)
  let resU4 : ℕ → L := fun m ↦
    ∑ k ∈ Finset.Icc 1 m, f (frobPow F K 1 θ - θ) * frobPow F L (m - k) (ν₄ k)
  let B₀ : L := frobPow F L 1 c * f (frobPow F K 2 ξr₂ * b₁) +
    frobPow F L 2 c * f (frobPow F K 2 ξr₂ * b₂)
  let μ₃ : L := B₀ + ∑ j ∈ Finset.Icc 1 ψ₁.rank,
    f (frobPow F K 2 (ψ₁.atT.coeff j)) * frobPow F L (j - 1) μ₄
  let ν₃ : ℕ → L := fun l ↦ -(f (frobPow F K 1 θ - θ) * frobPow F L (l - 1) μ₃) - resU4 (l - 1)
  let μ₂ : L := frobPow F L 2 c * f (frobPow F K 1 ξr₂ * (frobPow F K 2 θ - θ)) +
    (∑ i ∈ Finset.Icc 1 ψ₁.rank, f (frobPow F K 1 (ψ₁.atT.coeff i)) *
      (frobPow F L (i - 1) B₀ -
        ∑ j ∈ Finset.Icc 1 ψ₁.rank,
          f (frobPow F K (i + 1) (ψ₁.atT.coeff j) * frobPow F K (i + j + 1) ξr₂) *
            frobPow F L (j + i - 1) c)) +
    ∑ i ∈ Finset.Icc 2 ψ₁.rank,
      f (frobPow F K 1 (ψ₁.atT.coeff i) * (frobPow F K i θ + frobPow F K (i - 1) θ -
        frobPow F K 1 θ - θ) * frobPow F K (i + 1) ξr₂) * frobPow F L (i - 1) c
  let U₄ : Matrix (Fin 1) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F L) :=
    rowW F ψ₁.rank 0 μ₄ 2 + ∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2), rowW F ψ₁.rank l (ν₄ l) 1
  let U₃ : Matrix (Fin 1) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F L) :=
    rowW F ψ₁.rank 0 μ₃ 1 + ∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2), rowW F ψ₁.rank l (ν₃ l) 0
  let U₂ : Matrix (Fin 1) (Fin (ψ₁.rank - 1)) (FrobeniusSkewPoly F L) := rowW F ψ₁.rank 0 μ₂ 0
  refine ⟨U₄ + U₃ + U₂, Matrix.ext fun i m ↦ ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hU_split : ((U₄ + U₃ + U₂) * M - CL * (U₄ + U₃ + U₂)) 0 m =
      (rowW F ψ₁.rank 0 μ₄ 2 * M - CL * rowW F ψ₁.rank 0 μ₄ 2) 0 m +
      (∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2),
        (rowW F ψ₁.rank l (ν₄ l) 1 * M - CL * rowW F ψ₁.rank l (ν₄ l) 1) 0 m) +
      (rowW F ψ₁.rank 0 μ₃ 1 * M - CL * rowW F ψ₁.rank 0 μ₃ 1) 0 m +
      (∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2),
        (rowW F ψ₁.rank l (ν₃ l) 0 * M - CL * rowW F ψ₁.rank l (ν₃ l) 0) 0 m) +
      (rowW F ψ₁.rank 0 μ₂ 0 * M - CL * rowW F ψ₁.rank 0 μ₂ 0) 0 m := by
    simp only [U₄, U₃, U₂, Matrix.add_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Finset.sum_sub_distrib]; abel
  have hneg_rowV : (-(rowV F ψ₂.rank (c ^ Nat.card F *
      f (frobPow F K 1 ψ₂.leadCoeff)) 0 * Δ.map (baseChangeAlgHom F K f))) 0 m =
      if m.1 + 1 < ψ₁.rank - 1 then 0 else
        -(C (frobPow F L 1 c * f (frobPow F K 3 ξr₂)) * X ^ 4) +
          C B₀ * X ^ 3 +
          C (frobPow F L 2 c * f (frobPow F K 1 ξr₂ * (frobPow F K 2 θ - θ))) * X ^ 2 := by
    rw [Matrix.neg_apply, Matrix.mul_apply]
    by_cases hm : m.1 + 1 < ψ₁.rank - 1
    · simp [hm, Δ, lastColMatrix_apply]
    · have hne01 : (⟨0, by omega⟩ : Fin (ψ₂.rank - 1)) ≠ ⟨1, by omega⟩ :=
        Fin.ext_iff.ne.mpr Nat.zero_ne_one
      rw [show (Finset.univ : Finset (Fin (ψ₂.rank - 1))) =
          {⟨0, by omega⟩, ⟨1, by omega⟩} from by
          ext ⟨i, hi⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            Fin.ext_iff, true_iff]; omega,
        Finset.sum_pair hne01]
      dsimp only [Δ]
      simp only [rowV_apply, Matrix.map_apply, lastColMatrix_apply, hm, ↓reduceIte, hlc₂,
        map_one, mul_one, frobPow_zero, pow_zero, Matrix.add_apply, deltaKL_apply, hxi22, hxi30]
      split_ifs <;> try contradiction
      simp only [map_add, map_sub, map_mul, map_neg, map_pow, baseChangeAlgHom_C,
        baseChangeAlgHom_X, zero_add]
      rw [frobPow_frobPow_of_add (rfl : 1 + 2 = 3) ξr₂,
        show (3 : ℕ) + 1 = 4 by rfl, show (1 : ℕ) + 1 - 0 = 2 by rfl]
      simp only [show ∀ y : L, y ^ Nat.card F = frobPow F L 1 y from
        fun y ↦ (frobPow_one F L y).symm]
      rw [frobPow_frobPow_of_add (rfl : 1 + 1 = 2) c]
      dsimp only [B₀, b₁, b₂]
      simp only [mul_add, mul_sub, mul_neg, neg_mul, ← mul_assoc, ← C_mul,
        map_mul, map_sub, C_add, add_mul, sub_mul]
      abel
  rw [hU_split, Matrix.sub_apply, hneg_rowV, Matrix.of_apply]
  by_cases hm : m.1 + 1 < ψ₁.rank - 1
  · have hW40 := baseChange_innerBideriv_rowW ψ₁ hr1_ge f (l := 0) (by omega) μ₄ 2 m
    have hW30 := baseChange_innerBideriv_rowW ψ₁ hr1_ge f (l := 0) (by omega) μ₃ 1 m
    have hW20 := baseChange_innerBideriv_rowW ψ₁ hr1_ge f (l := 0) (by omega) μ₂ 0 m
    have hW4l : ∀ l ∈ Finset.Icc 1 (ψ₁.rank - 2),
        (rowW F ψ₁.rank l (ν₄ l) 1 * M - CL * rowW F ψ₁.rank l (ν₄ l) 1) 0 m =
          (if m.1 + 1 = l then C (ν₄ l) * X ^ 2 else 0) +
          (if l < m.1 + 1 then
            C (f (frobPow F K 1 θ - θ) * frobPow F L (m.1 - l) (ν₄ l)) *
              (X : FrobeniusSkewPoly F L) else 0) := by
      intro l hl; have := Finset.mem_Icc.mp hl
      rw [baseChange_innerBideriv_rowW ψ₁ hr1_ge f (l := l) (by omega) (ν₄ l) 1 m]
      simp only [hm, pow_one, ↓reduceIte]; split_ifs <;> first | omega | simp
    have hW3l : ∀ l ∈ Finset.Icc 1 (ψ₁.rank - 2),
        (rowW F ψ₁.rank l (ν₃ l) 0 * M - CL * rowW F ψ₁.rank l (ν₃ l) 0) 0 m =
          if m.1 + 1 = l then C (ν₃ l) * (X : FrobeniusSkewPoly F L) else 0 := by
      intro l hl; have := Finset.mem_Icc.mp hl
      rw [baseChange_innerBideriv_rowW ψ₁ hr1_ge f (l := l) (by omega) (ν₃ l) 0 m]
      simp only [hm, frobPow_zero, sub_self, zero_mul, map_zero, C.map_zero, zero_mul,
        ↓reduceIte]
      split_ifs <;> first | omega | simp
    rw [hW40, hW30, hW20, Finset.sum_congr rfl hW4l, Finset.sum_congr rfl hW3l,
      Finset.sum_add_distrib]
    simp only [hm, ↓reduceIte, show ¬ m.1 + 1 < 0 by omega, show m.1 + 1 ≠ 0 by omega,
      frobPow_zero, sub_self, zero_mul, map_zero, C.map_zero, zero_mul, Nat.sub_zero, pow_one]
    rw [Finset.sum_eq_single (m.1 + 1)
        (fun l _ hl ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hl.symm)
        (fun hnot ↦ False.elim (hnot (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 m.1, by omega⟩))),
      Finset.sum_eq_single (m.1 + 1)
        (fun l _ hl ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hl.symm)
        (fun hnot ↦ False.elim (hnot (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 m.1, by omega⟩)))]
    simp only [↓reduceIte]
    have hsum_res : (∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2), if l < m.1 + 1 then
        C (f (frobPow F K 1 θ - θ) * frobPow F L (m.1 - l) (ν₄ l)) *
          (X : FrobeniusSkewPoly F L) else 0) = C (resU4 m.1) * X := by
      rw [← Finset.sum_filter, show (Finset.Icc 1 (ψ₁.rank - 2)).filter (· < m.1 + 1) =
          Finset.Icc 1 m.1 from by ext l; simp; omega, ← Finset.sum_mul, ← map_sum]
    rw [hsum_res]
    dsimp only [ν₄, ν₃]
    simp only [Nat.add_sub_cancel, C_sub, C_neg, sub_mul, neg_mul]; abel
  · simp only [hm, ↓reduceIte]
    have hW40 := baseChange_innerBideriv_rowW ψ₁ hr1_ge f (l := 0) (by omega) μ₄ 2 m
    have hW30 := baseChange_innerBideriv_rowW ψ₁ hr1_ge f (l := 0) (by omega) μ₃ 1 m
    have hW20 := baseChange_innerBideriv_rowW ψ₁ hr1_ge f (l := 0) (by omega) μ₂ 0 m
    simp only [hm, show ¬ m.1 + 1 < 0 by omega, show m.1 + 1 ≠ 0 by omega, ↓reduceIte,
      hlc₁, map_one, div_one, frobPow_zero, sub_self, zero_mul, map_zero, C.map_zero,
      Nat.sub_zero, Nat.zero_add, Nat.reduceAdd, pow_one] at hW40 hW30 hW20
    have hW4l : ∀ l ∈ Finset.Icc 1 (ψ₁.rank - 2),
        (rowW F ψ₁.rank l (ν₄ l) 1 * M - CL * rowW F ψ₁.rank l (ν₄ l) 1) 0 m =
          C (f (frobPow F K 1 θ - θ) * frobPow F L (ψ₁.rank - 2 - l) (ν₄ l)) * X -
          C (∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
            f (frobPow F K 1 (ψ₁.atT.coeff j)) * frobPow F L (j - l - 1) (ν₄ l)) * X ^ 2 := by
      intro l hl; have := Finset.mem_Icc.mp hl
      rw [baseChange_innerBideriv_rowW ψ₁ hr1_ge f (l := l) (by omega) (ν₄ l) 1 m]
      simp only [hm, show ¬ m.1 + 1 < l by omega, show m.1 + 1 ≠ l by omega, show l ≠ 0 by omega,
        ↓reduceIte, hlc₁, map_one, div_one, add_zero, pow_one]
    have hW3l : ∀ l ∈ Finset.Icc 1 (ψ₁.rank - 2),
        (rowW F ψ₁.rank l (ν₃ l) 0 * M - CL * rowW F ψ₁.rank l (ν₃ l) 0) 0 m =
          -(C (∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
            f (ψ₁.atT.coeff j) * frobPow F L (j - l - 1) (ν₃ l)) * X) := by
      intro l hl; have := Finset.mem_Icc.mp hl
      rw [baseChange_innerBideriv_rowW ψ₁ hr1_ge f (l := l) (by omega) (ν₃ l) 0 m]
      simp only [hm, show ¬ m.1 + 1 < l by omega, show m.1 + 1 ≠ l by omega, show l ≠ 0 by omega,
        ↓reduceIte, frobPow_zero, sub_self, zero_mul, map_zero, C.map_zero, zero_sub, add_zero,
        hlc₁, map_one, div_one, Nat.zero_add, pow_one]
    rw [hW40, hW30, hW20, Finset.sum_congr rfl hW4l, Finset.sum_congr rfl hW3l,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, ← map_sum]
    have hres_m : (∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2),
        f (frobPow F K 1 θ - θ) * frobPow F L (ψ₁.rank - 2 - l) (ν₄ l)) =
        resU4 (ψ₁.rank - 2) := rfl
    rw [hres_m]
    obtain ⟨hX2_eq, hX1_scalar⟩ := example_10_1_tail_coeffs ψ₁ ψ₂ hψ₁ hψ₂ hr₁ hr₂ d c
    rw [show -(C (frobPow F L 1 c * f (frobPow F K 3 ξr₂)) * (X : FrobeniusSkewPoly F L) ^ 4) +
          C B₀ * X ^ 3 +
          C (frobPow F L 2 c * f (frobPow F K 1 ξr₂ * (frobPow F K 2 θ - θ))) * X ^ 2 -
          C (evalLinearHom F K L P c) * X =
        C μ₄ * X ^ 4 +
        (-(C (∑ j ∈ Finset.Icc 1 ψ₁.rank,
          f (frobPow F K 2 (ψ₁.atT.coeff j)) * frobPow F L (j - 1) μ₄) * X ^ 3) + C μ₃ * X ^ 3) +
        (C (f (frobPow F K 2 θ - θ) * frobPow F L (ψ₁.rank - 2) μ₄) * X ^ 2 -
          ∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2),
            C (∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
              f (frobPow F K 1 (ψ₁.atT.coeff j)) * frobPow F L (j - l - 1) (ν₄ l)) * X ^ 2 -
          C (∑ j ∈ Finset.Icc 1 ψ₁.rank,
            f (frobPow F K 1 (ψ₁.atT.coeff j)) * frobPow F L (j - 1) μ₃) * X ^ 2 +
          C μ₂ * X ^ 2) +
        (C (f (frobPow F K 1 θ - θ) * frobPow F L (ψ₁.rank - 2) μ₃) * X +
          C (resU4 (ψ₁.rank - 2)) * X -
          (∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2),
            C (∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
              f (ψ₁.atT.coeff j) * frobPow F L (j - l - 1) (ν₃ l)) * X) -
          C (∑ j ∈ Finset.Icc 1 ψ₁.rank, f (ψ₁.atT.coeff j) * frobPow F L (j - 1) μ₂) * X) by
      have h3 : -(C (∑ j ∈ Finset.Icc 1 ψ₁.rank,
            f (frobPow F K 2 (ψ₁.atT.coeff j)) * frobPow F L (j - 1) μ₄) *
            (X : FrobeniusSkewPoly F L) ^ 3) + C μ₃ * X ^ 3 = C B₀ * X ^ 3 := by
        rw [← neg_mul, ← C_neg, ← add_mul, ← C_add]; congr 2; dsimp only [μ₃]; ring
      have h2 : C (f (frobPow F K 2 θ - θ) * frobPow F L (ψ₁.rank - 2) μ₄) *
            (X : FrobeniusSkewPoly F L) ^ 2 -
          ∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2),
            C (∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
              f (frobPow F K 1 (ψ₁.atT.coeff j)) * frobPow F L (j - l - 1) (ν₄ l)) * X ^ 2 -
          C (∑ j ∈ Finset.Icc 1 ψ₁.rank,
            f (frobPow F K 1 (ψ₁.atT.coeff j)) * frobPow F L (j - 1) μ₃) * X ^ 2 +
          C μ₂ * X ^ 2 =
          C (frobPow F L 2 c * f (frobPow F K 1 ξr₂ * (frobPow F K 2 θ - θ))) * X ^ 2 := by
        rw [← Finset.sum_mul, ← map_sum, ← sub_mul, ← C_sub, ← sub_mul, ← C_sub,
          ← add_mul, ← C_add, hX2_eq]
      have h1 : C (f (frobPow F K 1 θ - θ) * frobPow F L (ψ₁.rank - 2) μ₃) *
            (X : FrobeniusSkewPoly F L) +
          C (resU4 (ψ₁.rank - 2)) * X -
          (∑ l ∈ Finset.Icc 1 (ψ₁.rank - 2),
            C (∑ j ∈ Finset.Icc (l + 1) ψ₁.rank,
              f (ψ₁.atT.coeff j) * frobPow F L (j - l - 1) (ν₃ l)) * X) -
          C (∑ j ∈ Finset.Icc 1 ψ₁.rank, f (ψ₁.atT.coeff j) * frobPow F L (j - 1) μ₂) * X =
          -(C (evalLinearHom F K L P c) * X) := by
        rw [← Finset.sum_mul, ← map_sum, ← add_mul, ← C_add, ← sub_mul, ← C_sub,
          ← sub_mul, ← C_sub, hX1_scalar, C_neg, neg_mul, neg_neg]
      rw [h3, h2, h1]; dsimp only [μ₄]; rw [C_neg, neg_mul]; abel]
    abel

/-- Example 10.1 joint congruence (`DDC.tex:1781`, sign-corrected):
$(\Delta_{2,2} + \Delta_{3,0})^\vee \equiv -\xi_{2,2}^{(-1)} \sum_{j=1}^3
\delta_{\psi_2,\theta}^{(b_j^{(1)} \tau^{j+1})} \pmod{\mathrm{Der}_{\mathrm{in}}(\psi_2, \psi_1)}$.
Here the printed `+` sign in `DDC.tex:1781` is corrected to `-`. -/
theorem example_10_1_joint_congr {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hψ₁ : ψ₁.IsMonic) (hψ₂ : ψ₂.IsMonic) (hr₁ : ψ₁.rank = 8) (hr₂ : ψ₂.rank = 3) (d : K) :
    let ξ := xiCoeff ψ₂ d 7
    let ξr₂ : K := -d
    let V22 : FrobeniusSkewPoly F K :=
      C ξr₂ * ∑ j ∈ Finset.Icc 1 3, C (frobPow F K 1 (ψ₂.atT.coeff j)) * X ^ (j + 1)
    InDerIn ψ₁ ψ₂
      (dblDualBideriv ψ₁ ψ₂
        (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 2 2 (ξ 2 2) + deltaKL ψ₂ 3 0 (ξ 3 0))) -
        (-(V22 * ψ₂.atT - C θ * V22))) := by
  intro ξ ξr₂ V22
  exact (inDerIn_iff ψ₁ ψ₂ _).mpr
    ⟨_, example_10_1_joint_eq_gen ψ₁ ψ₂ hψ₁ hψ₂ (by omega) hr₂ d⟩

/-- Example 10.1 (`DDC.tex:1742-1784`): the `(8, 3, 7)` beyond-ALD triangular $t$-module
$\Upsilon(\psi_1, \psi_2, d\tau^7)$ satisfies full Cartier--Nishi duality over $K$. -/
theorem example_10_1_cartierNishi {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hψ₁ : ψ₁.IsMonic) (hψ₂ : ψ₂.IsMonic) (hr₁ : ψ₁.rank = 8) (hr₂ : ψ₂.rank = 3) (d : K) :
    CartierNishi F K (triangularTModule F K ψ₁ ψ₂ (C d * X ^ 7)) := by
  have hr2_ge : 2 ≤ ψ₂.rank := by omega
  have hrlt : ψ₂.rank < ψ₁.rank := by omega
  have hr1_ge : 2 ≤ ψ₁.rank := by omega
  refine cartierNishi_of_inDerIn ψ₁ ψ₂ (C d * X ^ 7) hr1_ge hr2_ge (by simp) ?_
  rw [leadCoeff_of_isMonic hψ₁, leadCoeff_of_isMonic hψ₂, inv_one, C_one, one_mul, mul_one]
  let ξ := xiCoeff ψ₂ d 7
  let b₁ := ψ₂.atT.coeff 1
  let b₂ := ψ₂.atT.coeff 2
  let ξr₀ := xiTwoRoot ψ₂ d 7 0
  let ξr₁ := xiTwoRoot ψ₂ d 7 1
  let ξr₂ : K := -d
  have hM1 : explicitM ψ₂.rank 7 1 = 4 := by rw [hr₂, explicitM_def]
  have hM2 : explicitM ψ₂.rank 7 2 = 2 := by rw [hr₂, explicitM_def]
  have hM3 : explicitM ψ₂.rank 7 3 = 0 := by rw [hr₂, explicitM_def]
  have hD : explicitDualDeg ψ₂.rank 7 = 4 := by rw [hr₂, explicitDualDeg_def]; decide
  have hcr₂ : ψ₂.atT.coeff 3 = 1 := hr₂ ▸ coeff_rank_of_isMonic hψ₂
  have hξ14 : ξ 1 4 = -d := by
    rw [← hM1]; exact xiCoeff_eq_top_one ψ₂ d hr2_ge (h := 7) (by omega)
  have hξ13 : ξ 1 3 = -(ξ 1 4 * frobPow F K 4 b₂) := by
    have h := xiCoeff_eq_mid ψ₂ d hr2_ge (h := 7) (by omega) (k := 1) (l := 3) le_rfl
      (by rw [hM1]; omega) (by rw [hM1]; omega)
    rw [hM1, show 4 - 3 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton] at h
    simpa [ξ, hr₂, b₂] using h
  have hξ12 : ξ 1 2 = -(ξ 1 4 * frobPow F K 4 b₁ + ξ 1 3 * frobPow F K 3 b₂) := by
    have h := xiCoeff_eq_mid ψ₂ d hr2_ge (h := 7) (by omega) (k := 1) (l := 2) le_rfl
      (by rw [hM1]; omega) (by rw [hM1]; omega)
    rw [hM1, show 4 - 2 = 2 by rfl, show Finset.Icc 1 2 = {1, 2} from by decide,
      Finset.sum_pair (by decide), hr₂] at h
    simp only [Nat.reduceAdd, Nat.reduceSub, ↓reduceIte, zero_sub] at h
    dsimp only [ξ, b₁, b₂]; rw [h]; ring
  have hξ11 : ξ 1 1 = -(ξ 1 4 * (frobPow F K 4 θ - θ) + ξ 1 3 * frobPow F K 3 b₁ +
      ξ 1 2 * frobPow F K 2 b₂) := by
    have h := xiCoeff_eq_low ψ₂ d hr2_ge (h := 7) (by omega) (k := 1) (l := 1) le_rfl
      (by rw [hM1]; omega)
    rw [hr₂, show Finset.Icc 1 (3 - 1) = {1, 2} from by decide, Finset.sum_pair (by decide)] at h
    simp only [Nat.reduceAdd, Nat.reduceSub, ↓reduceIte, zero_sub] at h
    dsimp only [ξ, b₁, b₂]; rw [h]; ring
  have hξ10 : ξ 1 0 = -(ξ 1 3 * (frobPow F K 3 θ - θ) + ξ 1 2 * frobPow F K 2 b₁ +
      ξ 1 1 * frobPow F K 1 b₂) := by
    have h := xiCoeff_eq_low ψ₂ d hr2_ge (h := 7) (by omega) (k := 1) (l := 0) le_rfl
      (by rw [hM1]; omega)
    rw [hr₂, show Finset.Icc 1 (3 - 1) = {1, 2} from by decide, Finset.sum_pair (by decide)] at h
    simp only [Nat.zero_add, Nat.reduceSub, ↓reduceIte, zero_sub] at h
    dsimp only [ξ, b₁, b₂]; rw [h]; ring
  have hξr₂ : frobPow F K 1 ξr₂ = ξ 2 2 := by
    have h := xiCoeff_eq_top_succ ψ₂ d hr2_ge (h := 7) (by omega) (k := 2) le_rfl
    rw [hM2, hM1] at h
    change ξ 2 2 = frobPow F K 1 (ξ 1 4) at h
    rw [h, hξ14]
  have hξr₁_val : ξr₁ = ξ 1 3 - ξr₂ * frobPow F K 1 b₂ := by
    have h := xiTwoRoot_eq_mid ψ₂ d hr2_ge (h := 7) (by omega) (l := 1) (by rw [hM2]; omega)
    rw [hM2, hr₂, show Finset.Icc 1 (2 - 1) = {1} from rfl, Finset.sum_singleton] at h
    rw [show ξr₁ = xiTwoRoot ψ₂ d 7 1 from rfl, h,
      show xiTwoRoot ψ₂ d 7 2 = ξr₂ by
        rw [← hM2, xiTwoRoot_eq_top ψ₂ d hr2_ge (h := 7) (by omega), hM1]; exact hξ14]
  have hξr₁ : frobPow F K 1 ξr₁ = ξ 2 1 := by
    have h := xiCoeff_eq_mid ψ₂ d hr2_ge (h := 7) (by omega) (k := 2) (l := 1) (by omega)
      (by rw [hM2]; omega) (by rw [hM2]; omega)
    rw [hM2, show 2 - 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton] at h
    rw [hξr₁_val, map_sub, map_mul, frobPow_frobPow_of_add (rfl : 1 + 1 = 2), hξr₂]
    simpa [ξ, hr₂, b₂] using h.symm
  have hξr₀_val : ξr₀ = ξ 1 2 - (ξr₁ * b₂ + ξr₂ * frobPow F K 1 b₁) := by
    have h := xiTwoRoot_eq_mid ψ₂ d hr2_ge (h := 7) (by omega) (l := 0) (by rw [hM2]; omega)
    rw [hM2, hr₂, show Finset.Icc 1 (2 - 0) = {1, 2} from by decide,
      Finset.sum_pair (by decide)] at h
    rw [show ξr₀ = xiTwoRoot ψ₂ d 7 0 from rfl, h,
      show xiTwoRoot ψ₂ d 7 2 = ξr₂ by
        rw [← hM2, xiTwoRoot_eq_top ψ₂ d hr2_ge (h := 7) (by omega), hM1]; exact hξ14]
    simp [ξr₁, b₁, b₂]; ring
  have hξr₀ : frobPow F K 1 ξr₀ = ξ 2 0 := by
    have h := xiCoeff_eq_mid ψ₂ d hr2_ge (h := 7) (by omega) (k := 2) (l := 0) (by omega)
      (by rw [hM2]; omega) (by rw [hM2]; omega)
    rw [hM2, show 2 - 0 = 2 by rfl, show Finset.Icc 1 2 = {1, 2} from by decide,
      Finset.sum_pair (by decide)] at h
    rw [hξr₀_val, map_sub, map_add, map_mul, map_mul, hξr₁, hξr₂,
      frobPow_frobPow_of_add (rfl : 1 + 1 = 2)]
    simpa [ξ, hr₂, b₁, b₂] using h.symm
  let Δvee := fun k l ↦ dblDualBideriv ψ₁ ψ₂ (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ k l (ξ k l)))
  let r₁₀ : FrobeniusSkewPoly F K := -(C (ξ 1 0) * X ^ 3)
  let r₁₁ : FrobeniusSkewPoly F K :=
    -(C (ξ 1 1) * X ^ 4 + C (ξ 1 1 * frobPow F K 1 b₂) * X ^ 3)
  let r₁₂ : FrobeniusSkewPoly F K := C (ξ 1 2 * (frobPow F K 2 θ - θ)) * X ^ 2
  let V₂₀ : FrobeniusSkewPoly F K := C ξr₀ * X ^ 2
  let V₂₁ : FrobeniusSkewPoly F K := C ξr₁ * (C b₂ * X ^ 2 + X ^ 3)
  let V₂₂ : FrobeniusSkewPoly F K :=
    C ξr₂ * ∑ j ∈ Finset.Icc 1 3, C (frobPow F K 1 (ψ₂.atT.coeff j)) * X ^ (j + 1)
  let r₂₀ : FrobeniusSkewPoly F K := -(V₂₀ * ψ₂.atT - C θ * V₂₀)
  let r₂₁ : FrobeniusSkewPoly F K := -(V₂₁ * ψ₂.atT - C θ * V₂₁)
  let r₂₂ : FrobeniusSkewPoly F K := -(V₂₂ * ψ₂.atT - C θ * V₂₂)
  have h10 : InDerIn ψ₁ ψ₂ (Δvee 1 0 - r₁₀) :=
    inDerIn_congr_eq (inDerIn_dblDualBideriv_deltaKL_one ψ₁ ψ₂ hψ₁ hψ₂ hr2_ge hrlt (l := 0)
      (by omega) (ξ 1 0)) (by simp [r₁₀, hr₂, hcr₂])
  have h11 : InDerIn ψ₁ ψ₂ (Δvee 1 1 - r₁₁) :=
    inDerIn_congr_eq (inDerIn_dblDualBideriv_deltaKL_one ψ₁ ψ₂ hψ₁ hψ₂ hr2_ge hrlt (l := 1)
      (by omega) (ξ 1 1)) (by
        simp only [r₁₁, hr₂, Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero,
          zero_add, Nat.add_zero, hcr₂, map_one, mul_one]; dsimp [b₂]; abel)
  have h12 : Δvee 1 2 = r₁₂ := by
    have h := dblDualBideriv_deltaKL_one_last ψ₁ ψ₂ hψ₁ hψ₂ hr2_ge hrlt (ξ 1 2); rwa [hr₂] at h
  have h20 : InDerIn ψ₁ ψ₂ (Δvee 2 0 - r₂₀) :=
    inDerIn_congr_eq (inDerIn_dblDualBideriv_deltaKL_two ψ₁ ψ₂ hψ₁ hψ₂ hr2_ge hrlt (l := 0)
      (by omega) (ξ 2 0) ξr₀ hξr₀) (by simp [r₂₀, V₂₀, hr₂])
  have h21 : InDerIn ψ₁ ψ₂ (Δvee 2 1 - r₂₁) :=
    inDerIn_congr_eq (inDerIn_dblDualBideriv_deltaKL_two ψ₁ ψ₂ hψ₁ hψ₂ hr2_ge hrlt (l := 1)
      (by omega) (ξ 2 1) ξr₁ hξr₁) (by
        dsimp [r₂₁, V₂₁]; rw [hr₂, show Finset.Icc (3 - 1) 3 = {2, 3} from by decide,
          Finset.sum_pair (by decide)]
        simp [b₂, C_one])
  have h22_30 : InDerIn ψ₁ ψ₂
      (dblDualBideriv ψ₁ ψ₂
        (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 2 2 (ξ 2 2) + deltaKL ψ₂ 3 0 (ξ 3 0))) - r₂₂) :=
    example_10_1_joint_congr ψ₁ ψ₂ hψ₁ hψ₂ hr₁ hr₂ d
  have hψ₂_exp : ψ₂.atT = C θ + C b₁ * X ^ 1 + C b₂ * X ^ 2 + X ^ 3 := by
    rw [drinfeld_atT_sum_Icc ψ₂, hr₂, show Finset.Icc 1 3 = {1, 2, 3} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hcr₂, C_one, one_mul]; dsimp [b₁, b₂]; abel
  have hC_comm (a : K) (p : FrobeniusSkewPoly F K) : C θ * (C a * p) = C a * (C θ * p) := by
    rw [← mul_assoc, ← C_mul, mul_comm θ a, C_mul, mul_assoc]
  have hV₂₀ : r₂₀ = -(C ξr₀ * (X ^ 5 + C (frobPow F K 2 b₂) * X ^ 4 +
      C (frobPow F K 2 b₁) * X ^ 3 + C (frobPow F K 2 θ - θ) * X ^ 2)) := by
    dsimp [r₂₀, V₂₀]; rw [hψ₂_exp, mul_assoc (C ξr₀), hC_comm ξr₀, ← mul_sub]; congr 1
    rw [mul_add, mul_add, mul_add, tau_pow_mul_C,
      show (X : FrobeniusSkewPoly F K) ^ 2 * (C b₁ * X ^ 1) = C (frobPow F K 2 b₁) * X ^ 3 by
        rw [← mul_assoc, tau_pow_mul_C, mul_assoc, ← pow_add],
      show (X : FrobeniusSkewPoly F K) ^ 2 * (C b₂ * X ^ 2) = C (frobPow F K 2 b₂) * X ^ 4 by
        rw [← mul_assoc, tau_pow_mul_C, mul_assoc, ← pow_add],
      ← pow_add, C_sub, sub_mul]; abel
  have hV₂₁ : r₂₁ = -(C ξr₁ * (X ^ 6 + C (b₂ + frobPow F K 3 b₂) * X ^ 5 +
      C (frobPow F K 3 b₁ + b₂ * frobPow F K 2 b₂) * X ^ 4 +
      C (b₂ * frobPow F K 2 b₁ + frobPow F K 3 θ - θ) * X ^ 3 +
      C (b₂ * (frobPow F K 2 θ - θ)) * X ^ 2)) := by
    dsimp [r₂₁, V₂₁]; rw [hψ₂_exp, mul_assoc (C ξr₁), hC_comm ξr₁, ← mul_sub]; congr 1
    rw [add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
      show (C b₂ * (X : FrobeniusSkewPoly F K) ^ 2) * C θ =
        C (b₂ * frobPow F K 2 θ) * X ^ 2 by rw [mul_assoc, tau_pow_mul_C, ← mul_assoc, ← C_mul],
      show (C b₂ * (X : FrobeniusSkewPoly F K) ^ 2) * (C b₁ * X ^ 1) =
        C (b₂ * frobPow F K 2 b₁) * X ^ 3 by
        rw [C_mul_X_pow_mul_C_mul_X_pow],
      show (C b₂ * (X : FrobeniusSkewPoly F K) ^ 2) * (C b₂ * X ^ 2) =
        C (b₂ * frobPow F K 2 b₂) * X ^ 4 by rw [C_mul_X_pow_mul_C_mul_X_pow],
      show (C b₂ * (X : FrobeniusSkewPoly F K) ^ 2) * X ^ 3 = C b₂ * X ^ 5 by
        rw [mul_assoc, ← pow_add],
      tau_pow_mul_C,
      show (X : FrobeniusSkewPoly F K) ^ 3 * (C b₁ * X ^ 1) = C (frobPow F K 3 b₁) * X ^ 4 by
        rw [← mul_assoc, tau_pow_mul_C, mul_assoc, ← pow_add],
      show (X : FrobeniusSkewPoly F K) ^ 3 * (C b₂ * X ^ 2) = C (frobPow F K 3 b₂) * X ^ 5 by
        rw [← mul_assoc, tau_pow_mul_C, mul_assoc, ← pow_add],
      ← pow_add, mul_add, ← mul_assoc (C θ), ← C_mul, show θ * b₂ = b₂ * θ from mul_comm _ _,
      show b₂ * frobPow F K 2 b₁ + frobPow F K 3 θ - θ =
        b₂ * frobPow F K 2 b₁ + (frobPow F K 3 θ - θ) by ring,
      mul_sub b₂, C_add, C_sub, C_add, C_add, C_sub,
      add_mul, sub_mul, add_mul, add_mul, sub_mul]
    simp only [Nat.reduceAdd]; abel
  have hV₂₂ : r₂₂ = -(C ξr₂ * (X ^ 7 + C (frobPow F K 1 b₂ + frobPow F K 4 b₂) * X ^ 6 +
      C (frobPow F K 4 b₁ + frobPow F K 1 b₂ * frobPow F K 3 b₂ + frobPow F K 1 b₁) * X ^ 5 +
      C (frobPow F K 1 b₂ * frobPow F K 3 b₁ + frobPow F K 1 b₁ * frobPow F K 2 b₂ +
        frobPow F K 4 θ - θ) * X ^ 4 +
      C (frobPow F K 1 b₂ * (frobPow F K 3 θ - θ) +
        frobPow F K 1 b₁ * frobPow F K 2 b₁) * X ^ 3 +
      C (frobPow F K 1 b₁ * (frobPow F K 2 θ - θ)) * X ^ 2)) := by
    dsimp [r₂₂, V₂₂]
    rw [show Finset.Icc 1 3 = {1, 2, 3} from by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hcr₂, map_one, C_one, one_mul]
    change -(C ξr₂ * (C (frobPow F K 1 b₁) * X ^ (1 + 1) +
      (C (frobPow F K 1 b₂) * X ^ (2 + 1) + X ^ (3 + 1))) * ψ₂.atT -
      C θ * (C ξr₂ * (C (frobPow F K 1 b₁) * X ^ (1 + 1) +
        (C (frobPow F K 1 b₂) * X ^ (2 + 1) + X ^ (3 + 1))))) = _
    rw [hψ₂_exp, mul_assoc (C ξr₂), hC_comm ξr₂, ← mul_sub]
    congr 1
    simp only [Nat.reduceAdd, add_mul, mul_add, mul_sub, C_mul_X_pow_mul_C_mul_X_pow,
      show ∀ (x : K) (k : ℕ), C x * (X : FrobeniusSkewPoly F K) ^ k * C θ =
        C (x * frobPow F K k θ) * X ^ k by
        intro x k; rw [mul_assoc, tau_pow_mul_C, ← mul_assoc, ← C_mul],
      show ∀ (x : K) (k m : ℕ), C x * (X : FrobeniusSkewPoly F K) ^ k * X ^ m =
        C x * X ^ (k + m) by intro x k m; rw [mul_assoc, ← pow_add],
      show (X : FrobeniusSkewPoly F K) ^ 4 * C θ = C (frobPow F K 4 θ) * X ^ 4 by
        rw [tau_pow_mul_C],
      show (X : FrobeniusSkewPoly F K) ^ 4 * (C b₁ * X ^ 1) =
        C (frobPow F K 4 b₁) * X ^ 5 by
        rw [← mul_assoc, tau_pow_mul_C, mul_assoc, ← pow_add],
      show (X : FrobeniusSkewPoly F K) ^ 4 * (C b₂ * X ^ 2) =
        C (frobPow F K 4 b₂) * X ^ 6 by
        rw [← mul_assoc, tau_pow_mul_C, mul_assoc, ← pow_add],
      show (X : FrobeniusSkewPoly F K) ^ 4 * X ^ 3 = X ^ 7 by rw [← pow_add],
      ← mul_assoc (C θ), ← C_mul,
      show θ * frobPow F K 1 b₁ = frobPow F K 1 b₁ * θ from mul_comm _ _,
      show θ * frobPow F K 1 b₂ = frobPow F K 1 b₂ * θ from mul_comm _ _,
      C_add, C_sub, add_mul, sub_mul]
    abel
  have hc7 : -ξr₂ = d := by dsimp [ξr₂]; ring
  have hc6 : ξr₁ + ξr₂ * (frobPow F K 1 b₂ + frobPow F K 4 b₂) = 0 := by
    rw [hξr₁_val, hξ13, hξ14]; ring
  have hc5 : ξr₀ + ξr₁ * (b₂ + frobPow F K 3 b₂) + ξr₂ * (frobPow F K 4 b₁ +
      frobPow F K 1 b₂ * frobPow F K 3 b₂ + frobPow F K 1 b₁) = 0 := by
    rw [hξr₀_val, hξr₁_val, hξ12, hξ13, hξ14]; ring
  have hc4 : ξ 1 1 + ξr₀ * frobPow F K 2 b₂ + ξr₁ * (frobPow F K 3 b₁ + b₂ * frobPow F K 2 b₂) +
      ξr₂ * (frobPow F K 1 b₂ * frobPow F K 3 b₁ + frobPow F K 1 b₁ * frobPow F K 2 b₂ +
        frobPow F K 4 θ - θ) = 0 := by
    rw [hξ11, hξr₀_val, hξr₁_val, hξ12, hξ13, hξ14]; ring
  have hc3 : ξ 1 0 + ξ 1 1 * frobPow F K 1 b₂ + ξr₀ * frobPow F K 2 b₁ +
      ξr₁ * (b₂ * frobPow F K 2 b₁ + frobPow F K 3 θ - θ) +
      ξr₂ * (frobPow F K 1 b₂ * (frobPow F K 3 θ - θ) +
        frobPow F K 1 b₁ * frobPow F K 2 b₁) = 0 := by
    rw [hξ10, hξ11, hξr₀_val, hξr₁_val, hξ12, hξ13, hξ14]; ring
  have hc2 : ξ 1 2 - ξr₀ - ξr₁ * b₂ - ξr₂ * frobPow F K 1 b₁ = 0 := by
    rw [hξr₀_val]; ring
  have hsum_reps : r₁₀ + r₁₁ + r₁₂ + r₂₀ + r₂₁ + r₂₂ = C d * X ^ 7 := by
    rw [hV₂₀, hV₂₁, hV₂₂]
    dsimp only [r₁₀, r₁₁, r₁₂]
    simp only [mul_add, ← mul_assoc, ← C_mul]
    refine fsp_ext fun n ↦ ?_
    simp only [coeff_add, coeff_neg, coeff_C_mul_X_pow]
    rcases eq_or_ne n 7 with rfl | hn7
    · simp only [↓reduceIte, show ¬ (7 : ℕ) = 3 by decide, show ¬ (7 : ℕ) = 4 by decide,
        show ¬ (7 : ℕ) = 2 by decide, show ¬ (7 : ℕ) = 5 by decide,
        show ¬ (7 : ℕ) = 6 by decide, neg_zero, add_zero, zero_add, hc7]
    · rcases eq_or_ne n 6 with rfl | hn6
      · simp only [hn7, ↓reduceIte, show ¬ (6 : ℕ) = 3 by decide, show ¬ (6 : ℕ) = 4 by decide,
          show ¬ (6 : ℕ) = 2 by decide, show ¬ (6 : ℕ) = 5 by decide,
          neg_zero, add_zero, zero_add]
        rw [← neg_zero, ← hc6]; ring
      · rcases eq_or_ne n 5 with rfl | hn5
        · simp only [hn7, hn6, ↓reduceIte, show ¬ (5 : ℕ) = 3 by decide,
            show ¬ (5 : ℕ) = 4 by decide, show ¬ (5 : ℕ) = 2 by decide,
            neg_zero, add_zero, zero_add]
          rw [← neg_zero, ← hc5]; ring
        · rcases eq_or_ne n 4 with rfl | hn4
          · simp only [hn7, hn6, hn5, ↓reduceIte, show ¬ (4 : ℕ) = 3 by decide,
              show ¬ (4 : ℕ) = 2 by decide, neg_zero, add_zero, zero_add]
            rw [← neg_zero, ← hc4]; ring
          · rcases eq_or_ne n 3 with rfl | hn3
            · simp only [hn7, hn6, hn5, hn4, ↓reduceIte, show ¬ (3 : ℕ) = 2 by decide,
                add_zero, zero_add]
              rw [← neg_zero, ← hc3]; ring
            · rcases eq_or_ne n 2 with rfl | hn2
              · simp only [hn7, hn6, hn5, hn4, hn3, ↓reduceIte, neg_zero, add_zero, zero_add]
                rw [← zero_mul (frobPow F K 2 θ - θ), ← hc2]; ring
              · simp only [hn7, hn6, hn5, hn4, hn3, hn2, ↓reduceIte, neg_zero, add_zero]
  rw [show dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ (C d * X ^ 7)) =
      Δvee 1 0 + Δvee 1 1 + Δvee 1 2 + Δvee 2 0 + Δvee 2 1 +
        dblDualBideriv ψ₁ ψ₂ (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 2 2 (ξ 2 2) +
          deltaKL ψ₂ 3 0 (ξ 3 0))) by
      rw [dualBideriv_eq_sum_deltaKL ψ₁ ψ₂ hψ₁ hψ₂ (by omega) (by omega) (by omega) d, hD, hM3,
        congrArg Finset.range hr₂]
      simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide)]
      simp only [lastColMatrix_add, dblDualBideriv_add, Δvee, ξ]; abel,
    ← hsum_reps, show (Δvee 1 0 + Δvee 1 1 + Δvee 1 2 + Δvee 2 0 + Δvee 2 1 +
        dblDualBideriv ψ₁ ψ₂ (lastColMatrix ψ₁ ψ₂ _)) -
        (r₁₀ + r₁₁ + r₁₂ + r₂₀ + r₂₁ + r₂₂) =
        (Δvee 1 0 - r₁₀) + (Δvee 1 1 - r₁₁) + (Δvee 1 2 - r₁₂) + (Δvee 2 0 - r₂₀) +
        (Δvee 2 1 - r₂₁) + (dblDualBideriv ψ₁ ψ₂ (lastColMatrix ψ₁ ψ₂ _) - r₂₂) by abel]
  refine inDerIn_add (inDerIn_add (inDerIn_add (inDerIn_add (inDerIn_add h10 h11) ?_) h20) h21)
    h22_30
  rw [h12, sub_self]; exact (inDerIn_iff _ _ _).mpr ⟨0, by simp⟩

/-- Example 10.1 (`DDC.tex:1752`): for any $\psi_1, \psi_2$ of ranks $8, 3$ and nonzero
$d \in K$, $\Upsilon(\psi_1, \psi_2, d\tau^7)$ does not allow for $\mathrm{ALD}$-biderivations. -/
theorem example_10_1_not_isALD {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hr₁ : ψ₁.rank = 8) (hr₂ : ψ₂.rank = 3) {d : K} (hd : d ≠ 0) :
    ¬ IsALD F K ψ₁ ψ₂ (C d * X ^ 7) := by
  rw [isALD_iff]
  rintro ⟨L, _, _, _, _, _, δred, hIn, hdeg_max, hdeg_le⟩
  have h₁ : 0 < (baseChangeAlgHom F K (Algebra.algHom F K L) ψ₁.atT).natDegree := by
    rw [natDegree_baseChangeAlgHom]; exact ψ₁.pos_rank
  have h₂ : 0 < (baseChangeAlgHom F K (Algebra.algHom F K L) ψ₂.atT).natDegree := by
    rw [natDegree_baseChangeAlgHom]; exact ψ₂.pos_rank
  let ψ₁L := ψ₁.baseChange (Algebra.algHom F K L) h₁
  let ψ₂L := ψ₂.baseChange (Algebra.algHom F K L) h₂
  have hr₁L : ψ₁L.rank = 8 := by
    rw [DrinfeldModule.rank_def, DrinfeldModule.baseChange_atT, natDegree_baseChangeAlgHom,
      ← DrinfeldModule.rank_def, hr₁]
  have hr₂L : ψ₂L.rank = 3 := by
    rw [DrinfeldModule.rank_def, DrinfeldModule.baseChange_atT, natDegree_baseChangeAlgHom,
      ← DrinfeldModule.rank_def, hr₂]
  let δL : FrobeniusSkewPoly F L :=
    baseChangeAlgHom F K (Algebra.algHom F K L) (C d * X ^ 7)
  have hdegL : δL.natDegree = 7 := by
    dsimp [δL]
    rw [natDegree_baseChangeAlgHom, C_mul_X_pow_eq_monomial, natDegree_monomial 7 hd]
  have heq : δL = δred :=
    reduced_eq_of_inDerIn (ψ₁ := ψ₁L) (ψ₂ := ψ₂L) (by rw [hr₁L, hr₂L]; decide)
      (by rw [hdegL, hr₁L]; decide)
      (by rw [hr₁L]; simpa [hr₁, hr₂] using hdeg_max) hIn
  rw [← heq, hdegL, hr₂] at hdeg_le
  omega

end Example10_1

end Papers.arxiv_2606_14399

end
