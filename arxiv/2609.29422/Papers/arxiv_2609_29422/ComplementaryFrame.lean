module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beata Deregowska, Barbara Lewandowska,
   "From Sidelnikov-Welch bounds to projection constants", arXiv:2609.29422,
   https://arxiv.org/abs/2609.29422. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29422.Defs
public import PaperLib.Analysis.BanachLocalTheory.WeightedSeidel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Complementary-Dimension Estimates and Attaining ETF/BTF Constructions

This module formalizes the complementary-dimension linear algebra, coefficient positivity bounds,
Welch-bound specializations at Gerzon's maximal equiangular tight frame (ETF) cardinalities, and
the attaining complementary ETF and biangular tight frame (BTF) constructions used in the proof
of the main theorem of Deregowska and Lewandowska (*From Sidelnikov-Welch bounds to projection
constants*, `arXiv:2609.29422`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_29422.exists_complementary_parseval`,
  `Papers.arxiv_2609_29422.exists_complementary_parseval_of_upper`: orthonormal row completion
  producing complementary Parseval frames `V, U` with `Vᴴ * V = 1 - Uᴴ * U`.
- `Papers.arxiv_2609_29422.complementary_gram_abs_sum_le`: weighted Gram absolute-sum upper
  bound relating complementary projections `Vᴴ * V` and `Uᴴ * U` via Cauchy–Schwarz.
- `Papers.arxiv_2609_29422.real_coeff_nonneg`,
  `Papers.arxiv_2609_29422.complex_coeff_nonneg`: nonnegativity of the quadratic coefficients
  arising in the real and complex complementary-dimension estimates outside the small sporadic
  cases.
- `Papers.arxiv_2609_29422.welchProjBound_maximalETFCountReal`,
  `Papers.arxiv_2609_29422.welchProjBound_maximalETFCountComplex`: explicit forms of
  `welchProjBound m M_𝕜` at the maximal real and complex ETF cardinalities.
- `Papers.arxiv_2609_29422.exists_complementary_etf_attaining`,
  `Papers.arxiv_2609_29422.exists_complementary_btf_attaining`: construction of complementary
  Parseval ETFs (`k = 1`) and biangular tight frames (`k ≥ 2`) attaining
  `welchProjBound m M - 2 * m / (k * M) + 1` at the uniform feasible weight.
-/

public section

namespace Papers.arxiv_2609_29422

open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Orthonormal row completion -/

section OrthonormalCompletion

/-- Any `d × N` matrix `V` over `𝕜` with orthonormal rows (`V * Vᴴ = 1`) extends to a unitary
completion: when `d + m = N`, there exists an `m × N` matrix `U` with `U * Uᴴ = 1` and
`Vᴴ * V = 1 - Uᴴ * U`. -/
theorem exists_complementary_parseval {𝕜 : Type*} [RCLike 𝕜] {d m N : ℕ} (hd : d + m = N)
    {V : Matrix (Fin d) (Fin N) 𝕜} (hV : V * Vᴴ = 1) :
    ∃ U : Matrix (Fin m) (Fin N) 𝕜, U * Uᴴ = 1 ∧ Vᴴ * V = 1 - Uᴴ * U := by
  classical
  let v : Fin d → EuclideanSpace 𝕜 (Fin N) := fun i ↦ WithLp.toLp 2 (fun j ↦ star (V i j))
  have hv_inner (i₁ i₂ : Fin d) : ⟪v i₁, v i₂⟫_𝕜 = (V * Vᴴ) i₁ i₂ := by
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, ← RCLike.star_def, star_star]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hv_orth : Orthonormal 𝕜 v := by
    rw [orthonormal_iff_ite]
    intro i₁ i₂
    rw [hv_inner, hV, Matrix.one_apply]
  let W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N)) := Submodule.span 𝕜 (Set.range v)
  have hfinW : Module.finrank 𝕜 W = d := by
    rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
  have hfinSum : Module.finrank 𝕜 W + Module.finrank 𝕜 Wᗮ = N := by
    rw [Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]
  have hfinWperp : Module.finrank 𝕜 Wᗮ = m := by omega
  let bW : OrthonormalBasis (Fin m) 𝕜 Wᗮ :=
    (stdOrthonormalBasis 𝕜 Wᗮ).reindex (finCongr hfinWperp)
  let u : Fin m → EuclideanSpace 𝕜 (Fin N) := fun k ↦ (bW k : EuclideanSpace 𝕜 (Fin N))
  let U : Matrix (Fin m) (Fin N) 𝕜 := Matrix.of fun k j ↦ star (u k j)
  have hU_mul : U * Uᴴ = 1 := by
    ext k₁ k₂
    have hinner : (U * Uᴴ) k₁ k₂ = ⟪u k₁, u k₂⟫_𝕜 := by
      simp only [U, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
        PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, star_star]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hinner, Matrix.one_apply]
    exact orthonormal_iff_ite.mp bW.orthonormal k₁ k₂
  have hVU : V * Uᴴ = 0 := by
    ext i k
    have hinner : (V * Uᴴ) i k = ⟪v i, u k⟫_𝕜 := by
      simp only [U, v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, star_star]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hinner, Matrix.zero_apply]
    have hmemW : v i ∈ W := Submodule.subset_span (Set.mem_range_self i)
    exact (bW k).property (v i) hmemW
  have hUV : U * Vᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose hVU
    simpa [Matrix.conjTranspose_mul] using h
  let M : Matrix (Fin d ⊕ Fin m) (Fin N) 𝕜 :=
    Matrix.of fun x j ↦ match x with | Sum.inl i => V i j | Sum.inr k => U k j
  have hM_right : M * Mᴴ = 1 := by
    ext x y
    rcases x with i₁ | k₁ <;> rcases y with i₂ | k₂
    · have : (M * Mᴴ) (Sum.inl i₁) (Sum.inl i₂) = (V * Vᴴ) i₁ i₂ := by
        simp [M, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [this, hV]
      simp [Matrix.one_apply]
    · have : (M * Mᴴ) (Sum.inl i₁) (Sum.inr k₂) = (V * Uᴴ) i₁ k₂ := by
        simp [M, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [this, hVU]
      simp
    · have : (M * Mᴴ) (Sum.inr k₁) (Sum.inl i₂) = (U * Vᴴ) k₁ i₂ := by
        simp [M, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [this, hUV]
      simp
    · have : (M * Mᴴ) (Sum.inr k₁) (Sum.inr k₂) = (U * Uᴴ) k₁ k₂ := by
        simp [M, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [this, hU_mul]
      simp [Matrix.one_apply]
  have hcard : Fintype.card (Fin d ⊕ Fin m) = Fintype.card (Fin N) := by
    simp [hd]
  have hM_left : Mᴴ * M = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).mp hM_right
  have hsum : Vᴴ * V + Uᴴ * U = 1 := by
    rw [← hM_left]
    ext j₁ j₂
    simp [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type]
  exact ⟨U, hU_mul, eq_sub_of_add_eq hsum⟩

/-- Dual form of orthonormal row completion: given an `m × N` matrix `U` with `U * Uᴴ = 1` and
`d + m = N`, there exists a `d × N` matrix `V` with `V * Vᴴ = 1` and `Vᴴ * V = 1 - Uᴴ * U`. -/
theorem exists_complementary_parseval_of_upper {𝕜 : Type*} [RCLike 𝕜] {d m N : ℕ}
    (hd : d + m = N) {U : Matrix (Fin m) (Fin N) 𝕜} (hU : U * Uᴴ = 1) :
    ∃ V : Matrix (Fin d) (Fin N) 𝕜, V * Vᴴ = 1 ∧ Vᴴ * V = 1 - Uᴴ * U := by
  obtain ⟨V, hV, hcomp⟩ := exists_complementary_parseval (by omega : m + d = N) hU
  refine ⟨V, hV, ?_⟩
  have hsum : Vᴴ * V + Uᴴ * U = 1 := by
    rw [hcomp, add_sub_cancel]
  exact eq_sub_of_add_eq hsum

end OrthonormalCompletion

/-! ### 2. Complementary Gram sum inequality -/

section ComplementaryGram

private lemma complementary_gram_norm_entry {𝕜 : Type*} [RCLike 𝕜] {d m N : ℕ}
    {V : Matrix (Fin d) (Fin N) 𝕜} {U : Matrix (Fin m) (Fin N) 𝕜}
    (hcomp : Vᴴ * V = 1 - Uᴴ * U) (i j : Fin N) :
    ‖(Vᴴ * V) i j‖ = ‖(Uᴴ * U) i j‖ +
      if i = j then 1 - 2 * ‖Matrix.frameCol U i‖ ^ 2 else 0 := by
  by_cases hij : i = j
  · subst hij
    have hVdiag : (Vᴴ * V) i i = ((‖Matrix.frameCol V i‖ ^ 2 : ℝ) : 𝕜) := by
      rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow]
    have hUdiag : (Uᴴ * U) i i = ((‖Matrix.frameCol U i‖ ^ 2 : ℝ) : 𝕜) := by
      rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow]
    have hent := congrFun (congrFun hcomp i) i
    simp only [Matrix.sub_apply, Matrix.one_apply_eq] at hent
    rw [hVdiag, hUdiag, ← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.ofReal_inj] at hent
    rw [hVdiag, hUdiag, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    simp only [↓reduceIte]
    linarith
  · have hent := congrFun (congrFun hcomp i) j
    simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, zero_sub] at hent
    simp [hij, hent]

/-- Weighted Gram absolute-sum upper bound for complementary orthogonal projections: whenever
`Vᴴ * V = 1 - Uᴴ * U` and `t` is a feasible weight vector on `Fin N` (`1 ≤ N`),
`∑ i, ∑ j, t i * t j * ‖(Vᴴ * V) i j‖` is bounded above by
`1 + (∑ i, ∑ j, t i * t j * ‖(Uᴴ * U) i j‖) - (2 / N) * (∑ i, t i * ‖frameCol U i‖) ^ 2`. -/
theorem complementary_gram_abs_sum_le {𝕜 : Type*} [RCLike 𝕜] {d m N : ℕ} (hN : 1 ≤ N)
    {V : Matrix (Fin d) (Fin N) 𝕜} {U : Matrix (Fin m) (Fin N) 𝕜}
    (hcomp : Vᴴ * V = 1 - Uᴴ * U) {t : Fin N → ℝ} (ht : Matrix.IsFeasibleWeight t) :
    ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖(Vᴴ * V) i j‖ ≤
      1 + (∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖(Uᴴ * U) i j‖) -
        (2 / (N : ℝ)) * (∑ i : Fin N, t i * ‖Matrix.frameCol U i‖) ^ 2 := by
  have hsplit : ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖(Vᴴ * V) i j‖ =
      1 + (∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖(Uᴴ * U) i j‖) -
        2 * ∑ i : Fin N, (t i * ‖Matrix.frameCol U i‖) ^ 2 := by
    have hstep : ∀ i : Fin N,
        ∑ j : Fin N, t i * t j * ‖(Vᴴ * V) i j‖ =
          (∑ j : Fin N, t i * t j * ‖(Uᴴ * U) i j‖) +
            (t i ^ 2 - 2 * (t i * ‖Matrix.frameCol U i‖) ^ 2) := by
      intro i
      have hterm : ∀ j : Fin N,
          t i * t j * ‖(Vᴴ * V) i j‖ =
            t i * t j * ‖(Uᴴ * U) i j‖ +
              if j = i then t i * t i * (1 - 2 * ‖Matrix.frameCol U i‖ ^ 2) else 0 := by
        intro j
        rw [complementary_gram_norm_entry hcomp i j]
        by_cases hij : j = i
        · subst hij; simp [mul_add]
        · have hij' : i ≠ j := Ne.symm hij
          simp [hij, hij']
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq' Finset.univ i]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [ht.sum_sq]
    ring
  rw [hsplit]
  have hcs : (∑ i : Fin N, t i * ‖Matrix.frameCol U i‖) ^ 2 ≤
      (N : ℝ) * ∑ i : Fin N, (t i * ‖Matrix.frameCol U i‖) ^ 2 := by
    let f : Fin N → ℝ := fun i ↦ t i * ‖Matrix.frameCol U i‖
    have hnn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (f i - f j) ^ 2 :=
      Finset.sum_nonneg fun _i _hi ↦ Finset.sum_nonneg fun _j _hj ↦ sq_nonneg _
    have hexp : ∑ i : Fin N, ∑ j : Fin N, (f i - f j) ^ 2 =
        2 * (N : ℝ) * (∑ i : Fin N, f i ^ 2) - 2 * (∑ i : Fin N, f i) ^ 2 := by
      have hterm (i j : Fin N) : (f i - f j) ^ 2 = f i ^ 2 - 2 * (f i * f j) + f j ^ 2 := by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      ring
    change (∑ i : Fin N, f i) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, f i ^ 2
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcs' : (2 / (N : ℝ)) * (∑ i : Fin N, t i * ‖Matrix.frameCol U i‖) ^ 2 ≤
      2 * ∑ i : Fin N, (t i * ‖Matrix.frameCol U i‖) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
    linarith
  linarith

end ComplementaryGram

/-! ### 3. Coefficient nonnegativity lemmas -/

section CoeffBounds

private lemma cast_maximalETFCountReal (m : ℕ) :
    ((maximalETFCountReal m : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  rw [maximalETFCountReal_apply]
  have hdvd : 2 ∣ m * (m + 1) := by
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (r + r + 1), by ring⟩
    · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
  have hmul : (m * (m + 1) / 2) * 2 = m * (m + 1) := Nat.div_mul_cancel hdvd
  have hmulR : ((m * (m + 1) / 2 : ℕ) : ℝ) * 2 = (m : ℝ) * ((m : ℝ) + 1) := by
    exact_mod_cast hmul
  linarith

/-- Nonnegativity of the real complementary-dimension quadratic coefficient for all `m ≥ 2` and
`k ≥ 1` outside the four small pairs `(2, 1)`, `(2, 2)`, `(3, 1)`, and `(4, 1)`. -/
theorem real_coeff_nonneg {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hnot : ¬ ((m = 2 ∧ k = 1) ∨ (m = 2 ∧ k = 2) ∨ (m = 3 ∧ k = 1) ∨ (m = 4 ∧ k = 1))) :
    0 ≤ (2 + ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 2)) / (2 * ((m : ℝ) + 1) ^ 2) -
      2 / ((k * maximalETFCountReal m : ℕ) : ℝ) := by
  rw [Nat.cast_mul, cast_maximalETFCountReal]
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt : (2 : ℝ) ≤ Real.sqrt ((m : ℝ) + 2) := by
    rw [Real.le_sqrt (by positivity) (by linarith)]
    linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hden1 : (0 : ℝ) < 2 * ((m : ℝ) + 1) ^ 2 := by positivity
  have hden2 : (0 : ℝ) < (k : ℝ) * ((m : ℝ) * ((m : ℝ) + 1) / 2) := by positivity
  rw [sub_nonneg, div_le_div_iff₀ hden2 hden1]
  have hlin : 8 * ((m : ℝ) + 1) ≤ (k : ℝ) * (m : ℝ) * (2 + ((m : ℝ) - 1) * 2) := by
    have hcase : (m = 2 ∧ 3 ≤ k) ∨ (m = 3 ∧ 2 ≤ k) ∨ (m = 4 ∧ 2 ≤ k) ∨ (5 ≤ m ∧ 1 ≤ k) := by
      omega
    rcases hcase with ⟨rfl, hk3⟩ | ⟨rfl, hk2⟩ | ⟨rfl, hk2⟩ | ⟨hm5, hk1⟩
    · have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      norm_num; linarith
    · have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      norm_num; linarith
    · have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      norm_num; linarith
    · have hm5R : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hquad : 8 * ((m : ℝ) + 1) ≤ (m : ℝ) * (2 + ((m : ℝ) - 1) * 2) := by nlinarith
      nlinarith
  have hmono : (k : ℝ) * (m : ℝ) * (2 + ((m : ℝ) - 1) * 2) ≤
      (k : ℝ) * (m : ℝ) * (2 + ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 2)) := by
    have h1 : 2 + ((m : ℝ) - 1) * 2 ≤ 2 + ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 2) := by
      nlinarith
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hmain : 8 * ((m : ℝ) + 1) ≤
      (k : ℝ) * (m : ℝ) * (2 + ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 2)) :=
    hlin.trans hmono
  have hmul : 8 * ((m : ℝ) + 1) ^ 2 ≤
      (k : ℝ) * (m : ℝ) * ((m : ℝ) + 1) * (2 + ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 2)) := by
    nlinarith
  linarith

/-- Nonnegativity of the complex complementary-dimension quadratic coefficient for all `m ≥ 2` and
`k ≥ 1` outside `(m, k) = (2, 1)`. -/
theorem complex_coeff_nonneg {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hnot : ¬ (m = 2 ∧ k = 1)) :
    0 ≤ (1 + ((m : ℝ) / 2 - 1) * Real.sqrt ((m : ℝ) + 1)) / (m : ℝ) ^ 2 -
      2 / ((k * maximalETFCountComplex m : ℕ) : ℝ) := by
  rw [Nat.cast_mul, maximalETFCountComplex_apply, Nat.cast_pow]
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm2pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hden : (0 : ℝ) < (k : ℝ) * (m : ℝ) ^ 2 := by positivity
  rw [sub_nonneg, div_le_div_iff₀ hden hm2pos]
  have hinner : (2 : ℝ) ≤ (k : ℝ) * (1 + ((m : ℝ) / 2 - 1) * Real.sqrt ((m : ℝ) + 1)) := by
    rcases eq_or_lt_of_le hm with rfl | hm3
    · have hk2 : 2 ≤ k := by omega
      have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      norm_num
      linarith
    · have hm3R : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      have hsqrt : (2 : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) := by
        rw [Real.le_sqrt (by positivity) (by linarith)]
        linarith
      have hhalf : (1 / 2 : ℝ) ≤ (m : ℝ) / 2 - 1 := by linarith
      have hprod : (1 : ℝ) ≤ ((m : ℝ) / 2 - 1) * Real.sqrt ((m : ℝ) + 1) := by nlinarith
      nlinarith
  nlinarith

end CoeffBounds

/-! ### 4. Welch bound identities at maximal ETF counts -/

section WelchAtMaximal

/-- Explicit evaluation of `welchProjBound` at the maximal real ETF cardinality
`M_ℝ = m(m + 1) / 2` for `m ≥ 2`. -/
theorem welchProjBound_maximalETFCountReal {m : ℕ} (hm : 2 ≤ m) :
    welchProjBound m (maximalETFCountReal m) =
      (2 / ((m : ℝ) + 1)) * (1 + (((m : ℝ) - 1) / 2) * Real.sqrt ((m : ℝ) + 2)) := by
  rw [welchProjBound_apply, cast_maximalETFCountReal]
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hfront : (m : ℝ) / ((m : ℝ) * ((m : ℝ) + 1) / 2) = 2 / ((m : ℝ) + 1) := by
    field_simp [hmpos.ne', hm1pos.ne']
  have hrad : ((m : ℝ) * ((m : ℝ) + 1) / 2 - 1) * ((m : ℝ) * ((m : ℝ) + 1) / 2 - (m : ℝ)) /
      (m : ℝ) = (((m : ℝ) - 1) / 2) ^ 2 * ((m : ℝ) + 2) := by
    field_simp [hmpos.ne']
    ring
  rw [hfront, hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

/-- Explicit evaluation of `welchProjBound` at the maximal complex ETF cardinality `M_ℂ = m^2`
for `m ≥ 2`. -/
theorem welchProjBound_maximalETFCountComplex {m : ℕ} (hm : 2 ≤ m) :
    welchProjBound m (maximalETFCountComplex m) =
      (1 / (m : ℝ)) * (1 + ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 1)) := by
  rw [welchProjBound_apply, maximalETFCountComplex_apply, Nat.cast_pow]
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hfront : (m : ℝ) / (m : ℝ) ^ 2 = 1 / (m : ℝ) := by
    field_simp [hmpos.ne']
  have hrad : ((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 - (m : ℝ)) / (m : ℝ) =
      ((m : ℝ) - 1) ^ 2 * ((m : ℝ) + 1) := by
    field_simp [hmpos.ne']
    ring
  rw [hfront, hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

end WelchAtMaximal

/-! ### 5. Attaining complementary ETF and BTF constructions -/

section AttainingConstructions

/-- The uniform weight `i ↦ (√N)⁻¹` on `Fin N` is a feasible weight whenever `1 ≤ N`. -/
theorem isFeasibleWeight_uniform {N : ℕ} (hN : 1 ≤ N) :
    Matrix.IsFeasibleWeight (fun _i : Fin N ↦ (Real.sqrt (N : ℝ))⁻¹) := by
  rw [Matrix.isFeasibleWeight_iff]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine ⟨fun _i ↦ inv_nonneg.mpr (Real.sqrt_nonneg _), ?_⟩
  simp only [dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_inv, Real.mul_self_sqrt hNpos.le, mul_inv_cancel₀ hNpos.ne']

/-- Rescaling an `(A, b, a)`-ETF by `(√b)⁻¹` yields a unit-norm ETF witnessing `HasETF`. -/
private lemma hasETF_of_isETF {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ} {Φ : Matrix (Fin m) (Fin N) 𝕜}
    {A b a : ℝ} (hΦ : Matrix.IsETF Φ A b a) : HasETF 𝕜 m N := by
  rw [hasETF_iff]
  have hb : 0 < b := hΦ.2.sq_norm_pos
  let c : ℝ := (Real.sqrt b)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hb)
  have hc_sq : c ^ 2 = b⁻¹ := by
    simp only [c, inv_pow, Real.sq_sqrt hb.le]
  let Ψ : Matrix (Fin m) (Fin N) 𝕜 := (c : 𝕜) • Φ
  have hcol (j : Fin N) : Matrix.frameCol Ψ j = (c : 𝕜) • Matrix.frameCol Φ j := by
    ext i; simp [Ψ]
  refine ⟨Ψ, b⁻¹ * A, b⁻¹ * a, ?_⟩
  rw [Matrix.isETF_iff, Matrix.isTightFrameMatrix_iff, Matrix.isEquiangular_iff]
  refine ⟨⟨mul_pos (inv_pos.mpr hb) hΦ.1.1, ?_⟩,
    ⟨zero_lt_one, mul_nonneg (inv_nonneg.mpr hb.le) hΦ.2.coherence_nonneg, ?_, ?_⟩⟩
  · have hcc : (c : 𝕜) * star (c : 𝕜) = ((b⁻¹ : ℝ) : 𝕜) := by
      rw [RCLike.star_def, RCLike.conj_ofReal, ← sq, ← RCLike.ofReal_pow, hc_sq]
    calc Ψ * Ψᴴ = ((c : 𝕜) • Φ) * (star (c : 𝕜) • Φᴴ) := by
            simp [Ψ, Matrix.conjTranspose_smul]
      _ = ((c : 𝕜) * star (c : 𝕜)) • (Φ * Φᴴ) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = ((b⁻¹ : ℝ) : 𝕜) • ((A : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜)) := by rw [hcc, hΦ.1.2]
      _ = ((b⁻¹ * A : ℝ) : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜) := by
            rw [smul_smul, RCLike.ofReal_mul]
  · intro j
    rw [hcol j, norm_smul, RCLike.norm_ofReal, abs_of_pos hc_pos, mul_pow, hc_sq,
      hΦ.2.norm_frameCol_sq j, inv_mul_cancel₀ hb.ne']
  · intro j k hjk
    rw [hcol j, hcol k, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc,
      norm_mul, ← sq, ← RCLike.ofReal_pow, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg c),
      hc_sq, hΦ.2.norm_inner_frameCol_of_ne hjk]

/-- Rescaling a unit-norm `ETF(m, M)` (`2 ≤ m < M`) by `√(m / M)` produces a Parseval matrix
`U : Matrix (Fin m) (Fin M) 𝕜` with `U * Uᴴ = 1`, explicit Gram entries, coherence `0 < a < 1`,
and Gram absolute sum `M * welchProjBound m M`. -/
private lemma exists_parseval_of_hasETF {𝕜 : Type*} [RCLike 𝕜] {m M : ℕ}
    (hm : 2 ≤ m) (hM : m < M) (hETF : HasETF 𝕜 m M) :
    ∃ (U : Matrix (Fin m) (Fin M) 𝕜) (a : ℝ),
      U * Uᴴ = 1 ∧
      0 < a ∧ a < 1 ∧
      (∀ i : Fin M, (Uᴴ * U) i i = (((m : ℝ) / (M : ℝ) : ℝ) : 𝕜)) ∧
      (∀ i j : Fin M, i ≠ j → ‖(Uᴴ * U) i j‖ = ((m : ℝ) / (M : ℝ)) * a) ∧
      (∑ i : Fin M, ∑ j : Fin M, ‖(Uᴴ * U) i j‖ = (M : ℝ) * welchProjBound m M) := by
  rw [hasETF_iff] at hETF
  obtain ⟨Φ, A, a, hΦ⟩ := hETF
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM1pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
    linarith
  have hMmpos : (0 : ℝ) < (M : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (M : ℝ) := by exact_mod_cast hM
    linarith
  have hA : A = (M : ℝ) / (m : ℝ) := by
    have htr := hΦ.card_mul_bound_eq_card_mul_sq_norm
    simp only [Fintype.card_fin, mul_one] at htr
    exact eq_div_of_mul_eq hmpos.ne' (by linarith)
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have ha_sq : a ^ 2 = ((M : ℝ) - (m : ℝ)) / ((m : ℝ) * ((M : ℝ) - 1)) := by
    have hsq := hΦ.coherence_sq_eq (by simp; omega)
    simpa [Fintype.card_fin] using hsq
  have ha_nonneg : 0 ≤ a := hΦ.2.coherence_nonneg
  have ha_pos : 0 < a := by
    have hsq_pos : 0 < a ^ 2 := by rw [ha_sq]; positivity
    exact lt_of_le_of_ne ha_nonneg (Ne.symm (sq_pos_iff.mp hsq_pos))
  have ha_lt_one : a < 1 := by
    have hsq_lt : a ^ 2 < 1 := by
      rw [ha_sq, div_lt_one (by positivity)]
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    nlinarith
  let s : ℝ := Real.sqrt ((m : ℝ) / (M : ℝ))
  have hs_sq : s ^ 2 = (m : ℝ) / (M : ℝ) := Real.sq_sqrt (div_nonneg hmpos.le hMpos.le)
  let U : Matrix (Fin m) (Fin M) 𝕜 := (s : 𝕜) • Φ
  have hU_mul : U * Uᴴ = 1 := by
    have hss : (s : 𝕜) * star (s : 𝕜) = (((m : ℝ) / (M : ℝ) : ℝ) : 𝕜) := by
      rw [RCLike.star_def, RCLike.conj_ofReal, ← sq, ← RCLike.ofReal_pow, hs_sq]
    have hcancel : (m : ℝ) / (M : ℝ) * A = 1 := by
      rw [hA]
      field_simp [hmpos.ne', hMpos.ne']
    calc U * Uᴴ = ((s : 𝕜) • Φ) * (star (s : 𝕜) • Φᴴ) := by
            simp [U, Matrix.conjTranspose_smul]
      _ = ((s : 𝕜) * star (s : 𝕜)) • (Φ * Φᴴ) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (((m : ℝ) / (M : ℝ) : ℝ) : 𝕜) • ((A : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜)) := by
            rw [hss, hΦ.1.2]
      _ = (((m : ℝ) / (M : ℝ) * A : ℝ) : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜) := by
            rw [smul_smul, RCLike.ofReal_mul]
      _ = 1 := by
            rw [hcancel, RCLike.ofReal_one, one_smul]
  have hU_gram : Uᴴ * U = (((m : ℝ) / (M : ℝ) : ℝ) : 𝕜) • (Φᴴ * Φ) := by
    have hss : star (s : 𝕜) * (s : 𝕜) = (((m : ℝ) / (M : ℝ) : ℝ) : 𝕜) := by
      rw [RCLike.star_def, RCLike.conj_ofReal, ← sq, ← RCLike.ofReal_pow, hs_sq]
    calc Uᴴ * U = (star (s : 𝕜) • Φᴴ) * ((s : 𝕜) • Φ) := by
            simp [U, Matrix.conjTranspose_smul]
      _ = (star (s : 𝕜) * (s : 𝕜)) • (Φᴴ * Φ) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (((m : ℝ) / (M : ℝ) : ℝ) : 𝕜) • (Φᴴ * Φ) := by rw [hss]
  have hU_diag (i : Fin M) : (Uᴴ * U) i i = (((m : ℝ) / (M : ℝ) : ℝ) : 𝕜) := by
    rw [hU_gram, Matrix.smul_apply, smul_eq_mul, ← Matrix.inner_frameCol_eq_conjTranspose_mul,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hΦ.2.norm_frameCol_sq i,
      RCLike.ofReal_one, mul_one]
  have hU_off (i j : Fin M) (hij : i ≠ j) :
      ‖(Uᴴ * U) i j‖ = ((m : ℝ) / (M : ℝ)) * a := by
    rw [hU_gram, Matrix.smul_apply, smul_eq_mul, ← Matrix.inner_frameCol_eq_conjTranspose_mul,
      norm_mul, RCLike.norm_ofReal, abs_of_pos (div_pos hmpos hMpos),
      hΦ.2.norm_inner_frameCol_of_ne hij]
  have hU_sum : ∑ i : Fin M, ∑ j : Fin M, ‖(Uᴴ * U) i j‖ = (M : ℝ) * welchProjBound m M := by
    have hrow (i : Fin M) :
        ∑ j : Fin M, ‖(Uᴴ * U) i j‖ =
          ((m : ℝ) / (M : ℝ)) * (1 + ((M : ℝ) - 1) * a) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hdiag_norm : ‖(Uᴴ * U) i i‖ = (m : ℝ) / (M : ℝ) := by
        rw [hU_diag i, RCLike.norm_ofReal, abs_of_pos (div_pos hmpos hMpos)]
      have hoff_sum : ∑ j ∈ Finset.univ.erase i, ‖(Uᴴ * U) i j‖ =
          ((M : ℝ) - 1) * (((m : ℝ) / (M : ℝ)) * a) := by
        rw [Finset.sum_congr rfl fun j hj ↦ hU_off i j (Finset.ne_of_mem_erase hj).symm,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      rw [hdiag_norm, hoff_sum]
      ring
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, welchProjBound_apply]
    have hsqrt_eq : ((M : ℝ) - 1) * a =
        Real.sqrt (((M : ℝ) - 1) * ((M : ℝ) - (m : ℝ)) / (m : ℝ)) := by
      have ha_eq : a = Real.sqrt (((M : ℝ) - (m : ℝ)) / ((m : ℝ) * ((M : ℝ) - 1))) := by
        rw [← ha_sq, Real.sqrt_sq ha_nonneg]
      calc ((M : ℝ) - 1) * a
          = Real.sqrt (((M : ℝ) - 1) ^ 2) *
              Real.sqrt (((M : ℝ) - (m : ℝ)) / ((m : ℝ) * ((M : ℝ) - 1))) := by
            rw [ha_eq, Real.sqrt_sq hM1pos.le]
        _ = Real.sqrt (((M : ℝ) - 1) ^ 2 *
              (((M : ℝ) - (m : ℝ)) / ((m : ℝ) * ((M : ℝ) - 1)))) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt (((M : ℝ) - 1) * ((M : ℝ) - (m : ℝ)) / (m : ℝ)) := by
            congr 1
            field_simp [hmpos.ne', hM1pos.ne']
    rw [hsqrt_eq]
  exact ⟨U, a, hU_mul, ha_pos, ha_lt_one, hU_diag, hU_off, hU_sum⟩

/-- Attaining complementary ETF construction (`k = 1`): given a unit-norm `ETF(m, M)` over `𝕜`
with `2 ≤ m < M`, the orthonormal completion `V : Matrix (Fin (M - m)) (Fin M) 𝕜` of its Parseval
rescaling is a Parseval `(1, (M - m) / M, a')`-ETF witnessing `HasETF 𝕜 (M - m) M` whose weighted
Gram absolute sum at the uniform feasible weight equals `welchProjBound m M - 2 * m / M + 1`. -/
theorem exists_complementary_etf_attaining {𝕜 : Type*} [RCLike 𝕜] {m M : ℕ}
    (hm : 2 ≤ m) (hM : m < M) (hETF : HasETF 𝕜 m M) :
    ∃ (V : Matrix (Fin (M - m)) (Fin M) 𝕜) (a' : ℝ),
      V * Vᴴ = 1 ∧
      Matrix.IsETF V 1 (((M - m : ℕ) : ℝ) / (M : ℝ)) a' ∧
      HasETF 𝕜 (M - m) M ∧
      Matrix.IsFeasibleWeight (fun _i : Fin M ↦ (Real.sqrt (M : ℝ))⁻¹) ∧
      ∑ i : Fin M, ∑ j : Fin M,
        (Real.sqrt (M : ℝ))⁻¹ * (Real.sqrt (M : ℝ))⁻¹ * ‖(Vᴴ * V) i j‖ =
        welchProjBound m M - 2 * (m : ℝ) / (M : ℝ) + 1 := by
  obtain ⟨U, a, hU_mul, ha_pos, _ha_lt, hU_diag, hU_off, hU_sum⟩ :=
    exists_parseval_of_hasETF hm hM hETF
  obtain ⟨V, hV_mul, hcomp⟩ :=
    exists_complementary_parseval_of_upper (by omega : M - m + m = M) hU_mul
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMm_cast : ((M - m : ℕ) : ℝ) = (M : ℝ) - (m : ℝ) := Nat.cast_sub hM.le
  have hb_pos : 0 < ((M - m : ℕ) : ℝ) / (M : ℝ) := by
    rw [hMm_cast]
    exact div_pos (by linarith [show (m : ℝ) < (M : ℝ) from by exact_mod_cast hM]) hMpos
  let a' : ℝ := ((m : ℝ) / (M : ℝ)) * a
  have ha'_nonneg : 0 ≤ a' := by positivity
  have hV_diag (i : Fin M) : ‖Matrix.frameCol V i‖ ^ 2 = ((M - m : ℕ) : ℝ) / (M : ℝ) := by
    have hent := congrFun (congrFun hcomp i) i
    simp only [Matrix.sub_apply, Matrix.one_apply_eq] at hent
    rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, hU_diag i, ← RCLike.ofReal_one, ← RCLike.ofReal_sub,
      RCLike.ofReal_inj] at hent
    rw [hent, hMm_cast]
    field_simp [hMpos.ne']
  have hV_off (i j : Fin M) (hij : i ≠ j) :
      ‖⟪Matrix.frameCol V i, Matrix.frameCol V j⟫_𝕜‖ = a' := by
    have hent := congrFun (congrFun hcomp i) j
    simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, zero_sub] at hent
    rw [Matrix.inner_frameCol_eq_conjTranspose_mul, hent, norm_neg]
    exact hU_off i j hij
  have hV_etf : Matrix.IsETF V 1 (((M - m : ℕ) : ℝ) / (M : ℝ)) a' := by
    rw [Matrix.isETF_iff, Matrix.isTightFrameMatrix_iff, Matrix.isEquiangular_iff]
    refine ⟨⟨zero_lt_one, by simp [hV_mul]⟩, ⟨hb_pos, ha'_nonneg, hV_diag, hV_off⟩⟩
  have hU_col_sq (i : Fin M) : ‖Matrix.frameCol U i‖ ^ 2 = (m : ℝ) / (M : ℝ) := by
    have h := hU_diag i
    rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, RCLike.ofReal_inj] at h
    exact h
  have hgram_sum : ∑ i : Fin M, ∑ j : Fin M,
      (Real.sqrt (M : ℝ))⁻¹ * (Real.sqrt (M : ℝ))⁻¹ * ‖(Vᴴ * V) i j‖ =
      welchProjBound m M - 2 * (m : ℝ) / (M : ℝ) + 1 := by
    have hfac : (Real.sqrt (M : ℝ))⁻¹ * (Real.sqrt (M : ℝ))⁻¹ = (M : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hMpos.le]
    simp_rw [hfac, ← Finset.mul_sum]
    have hinner : ∑ i : Fin M, ∑ j : Fin M, ‖(Vᴴ * V) i j‖ =
        (∑ i : Fin M, ∑ j : Fin M, ‖(Uᴴ * U) i j‖) +
          ∑ i : Fin M, (1 - 2 * ‖Matrix.frameCol U i‖ ^ 2) := by
      have hrow (i : Fin M) : ∑ j : Fin M, ‖(Vᴴ * V) i j‖ =
          (∑ j : Fin M, ‖(Uᴴ * U) i j‖) + (1 - 2 * ‖Matrix.frameCol U i‖ ^ 2) := by
        simp_rw [complementary_gram_norm_entry hcomp i, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_ite_eq Finset.univ i]
        simp
      simp_rw [hrow, Finset.sum_add_distrib]
    rw [hinner, hU_sum]
    simp_rw [hU_col_sq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hMpos.ne']
    ring
  exact ⟨V, a', hV_mul, hV_etf, hasETF_of_isETF hV_etf, isFeasibleWeight_uniform (by omega),
    hgram_sum⟩

/-- Attaining complementary biangular tight frame construction (`k ≥ 2`): given a unit-norm
`ETF(m, M)` over `𝕜` with `2 ≤ m < M` and `2 ≤ k`, replicating its Parseval rescaling `k` times
with factor `k⁻¹/²` and taking its orthonormal completion
`V : Matrix (Fin (k * M - m)) (Fin (k * M)) 𝕜` produces a Parseval biangular tight frame attaining
`welchProjBound m M - 2 * m / (k * M) + 1` at the uniform feasible weight. -/
theorem exists_complementary_btf_attaining {𝕜 : Type*} [RCLike 𝕜] {m M k : ℕ}
    (hm : 2 ≤ m) (hM : m < M) (hk : 2 ≤ k) (hETF : HasETF 𝕜 m M) :
    ∃ (V : Matrix (Fin (k * M - m)) (Fin (k * M)) 𝕜) (a₁ a₂ : ℝ),
      V * Vᴴ = 1 ∧
      IsBiangularTightFrame V 1 (((k * M - m : ℕ) : ℝ) / ((k * M : ℕ) : ℝ)) a₁ a₂ ∧
      Matrix.IsFeasibleWeight (fun _i : Fin (k * M) ↦ (Real.sqrt ((k * M : ℕ) : ℝ))⁻¹) ∧
      ∑ i : Fin (k * M), ∑ j : Fin (k * M),
        (Real.sqrt ((k * M : ℕ) : ℝ))⁻¹ * (Real.sqrt ((k * M : ℕ) : ℝ))⁻¹ * ‖(Vᴴ * V) i j‖ =
        welchProjBound m M - 2 * (m : ℝ) / ((k * M : ℕ) : ℝ) + 1 := by
  obtain ⟨U, a, hU_mul, _ha_pos, ha_lt, hU_diag, hU_off, hU_sum⟩ :=
    exists_parseval_of_hasETF hm hM hETF
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNge : m < k * M := lt_of_lt_of_le hM (Nat.le_mul_of_pos_left M (by omega))
  have hNpos_nat : 1 ≤ k * M := by omega
  have hNpos : (0 : ℝ) < ((k * M : ℕ) : ℝ) := by exact_mod_cast hNpos_nat
  let e : Fin (k * M) ≃ Fin k × Fin M := (finProdFinEquiv (m := k) (n := M)).symm
  let rk : ℝ := (Real.sqrt (k : ℝ))⁻¹
  have hrk_sq : rk ^ 2 = (k : ℝ)⁻¹ := by
    simp only [rk, inv_pow, Real.sq_sqrt hkpos.le]
  let Uk : Matrix (Fin m) (Fin (k * M)) 𝕜 := Matrix.of fun i x ↦ (rk : 𝕜) * U i (e x).2
  have hrk_mul_star : (rk : 𝕜) * star (rk : 𝕜) = (((k : ℝ)⁻¹ : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.conj_ofReal, ← sq, ← RCLike.ofReal_pow, hrk_sq]
  have hUk_mul : Uk * Ukᴴ = 1 := by
    ext i₁ i₂
    rw [Matrix.mul_apply]
    have hrew : ∑ x : Fin (k * M), Uk i₁ x * Ukᴴ x i₂ =
        ∑ p : Fin k × Fin M, (((k : ℝ)⁻¹ : ℝ) : 𝕜) * (U i₁ p.2 * star (U i₂ p.2)) := by
      refine Fintype.sum_equiv e _ _ fun x ↦ ?_
      simp only [Uk, Matrix.of_apply, Matrix.conjTranspose_apply, star_mul']
      calc (rk : 𝕜) * U i₁ (e x).2 * (star (rk : 𝕜) * star (U i₂ (e x).2))
          = ((rk : 𝕜) * star (rk : 𝕜)) * (U i₁ (e x).2 * star (U i₂ (e x).2)) := by ring
        _ = (((k : ℝ)⁻¹ : ℝ) : 𝕜) * (U i₁ (e x).2 * star (U i₂ (e x).2)) := by rw [hrk_mul_star]
    rw [hrew, Fintype.sum_prod_type]
    have hinner : ∑ _r : Fin k, ∑ j : Fin M,
        (((k : ℝ)⁻¹ : ℝ) : 𝕜) * (U i₁ j * star (U i₂ j)) =
        (k : 𝕜) * ((((k : ℝ)⁻¹ : ℝ) : 𝕜) * ∑ j : Fin M, U i₁ j * star (U i₂ j)) := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hkk : (k : 𝕜) * (((k : ℝ)⁻¹ : ℝ) : 𝕜) = 1 := by
      rw [← RCLike.ofReal_natCast (K := 𝕜) k, ← RCLike.ofReal_mul, mul_inv_cancel₀ hkpos.ne',
        RCLike.ofReal_one]
    rw [hinner, ← mul_assoc, hkk, one_mul]
    have hUent := congrFun (congrFun hU_mul i₁) i₂
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using hUent
  have hUk_gram (x y : Fin (k * M)) :
      (Ukᴴ * Uk) x y = (((k : ℝ)⁻¹ : ℝ) : 𝕜) * (Uᴴ * U) (e x).2 (e y).2 := by
    simp only [Uk, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc star (rk : 𝕜) * star (U i (e x).2) * ((rk : 𝕜) * U i (e y).2)
        = ((rk : 𝕜) * star (rk : 𝕜)) * (star (U i (e x).2) * U i (e y).2) := by ring
      _ = (((k : ℝ)⁻¹ : ℝ) : 𝕜) * (star (U i (e x).2) * U i (e y).2) := by rw [hrk_mul_star]
  obtain ⟨V, hV_mul, hcomp⟩ :=
    exists_complementary_parseval_of_upper (by omega : k * M - m + m = k * M) hUk_mul
  have hNm_cast : ((k * M - m : ℕ) : ℝ) = ((k * M : ℕ) : ℝ) - (m : ℝ) := Nat.cast_sub hNge.le
  have hb_pos : 0 < ((k * M - m : ℕ) : ℝ) / ((k * M : ℕ) : ℝ) := by
    rw [hNm_cast]
    exact div_pos
      (by linarith [show (m : ℝ) < ((k * M : ℕ) : ℝ) from by exact_mod_cast hNge]) hNpos
  let a₁ : ℝ := (m : ℝ) / ((k * M : ℕ) : ℝ)
  let a₂ : ℝ := ((m : ℝ) / ((k * M : ℕ) : ℝ)) * a
  have ha₁_pos : 0 < a₁ := div_pos hmpos hNpos
  have ha_ne : a₁ ≠ a₂ := by
    intro heq
    have : a₁ * 1 = a₁ * a := by simpa [a₁, a₂] using heq
    have : (1 : ℝ) = a := mul_left_cancel₀ ha₁_pos.ne' this
    linarith
  have hUk_diag (x : Fin (k * M)) :
      (Ukᴴ * Uk) x x = (((m : ℝ) / ((k * M : ℕ) : ℝ) : ℝ) : 𝕜) := by
    rw [hUk_gram x x, hU_diag (e x).2, ← RCLike.ofReal_mul, Nat.cast_mul]
    congr 1
    field_simp [hkpos.ne', hMpos.ne']
  have hUk_col_sq (x : Fin (k * M)) :
      ‖Matrix.frameCol Uk x‖ ^ 2 = (m : ℝ) / ((k * M : ℕ) : ℝ) := by
    have h := hUk_diag x
    rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, RCLike.ofReal_inj] at h
    exact h
  have hV_diag (x : Fin (k * M)) :
      ‖Matrix.frameCol V x‖ ^ 2 = ((k * M - m : ℕ) : ℝ) / ((k * M : ℕ) : ℝ) := by
    have hent := congrFun (congrFun hcomp x) x
    simp only [Matrix.sub_apply, Matrix.one_apply_eq] at hent
    rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, hUk_diag x, ← RCLike.ofReal_one, ← RCLike.ofReal_sub,
      RCLike.ofReal_inj] at hent
    rw [hent, hNm_cast]
    field_simp [hNpos.ne']
  have hV_off_eq (x y : Fin (k * M)) (hxy : x ≠ y) (hcol : (e x).2 = (e y).2) :
      ‖⟪Matrix.frameCol V x, Matrix.frameCol V y⟫_𝕜‖ = a₁ := by
    have hent := congrFun (congrFun hcomp x) y
    simp only [Matrix.sub_apply, Matrix.one_apply_ne hxy, zero_sub] at hent
    rw [Matrix.inner_frameCol_eq_conjTranspose_mul, hent, norm_neg, hUk_gram x y, ← hcol,
      hU_diag (e x).2, ← RCLike.ofReal_mul, RCLike.norm_ofReal,
      abs_of_pos (mul_pos (inv_pos.mpr hkpos) (div_pos hmpos hMpos))]
    simp only [a₁, Nat.cast_mul]
    field_simp [hkpos.ne', hMpos.ne']
  have hV_off_ne (x y : Fin (k * M)) (hxy : x ≠ y) (hcol : (e x).2 ≠ (e y).2) :
      ‖⟪Matrix.frameCol V x, Matrix.frameCol V y⟫_𝕜‖ = a₂ := by
    have hent := congrFun (congrFun hcomp x) y
    simp only [Matrix.sub_apply, Matrix.one_apply_ne hxy, zero_sub] at hent
    rw [Matrix.inner_frameCol_eq_conjTranspose_mul, hent, norm_neg, hUk_gram x y, norm_mul,
      RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hkpos), hU_off (e x).2 (e y).2 hcol]
    simp only [a₂, Nat.cast_mul]
    field_simp [hkpos.ne', hMpos.ne']
  have hV_btf : IsBiangularTightFrame V 1 (((k * M - m : ℕ) : ℝ) / ((k * M : ℕ) : ℝ)) a₁ a₂ := by
    rw [isBiangularTightFrame_iff, Matrix.isTightFrameMatrix_iff]
    refine ⟨⟨zero_lt_one, by simp [hV_mul]⟩, hb_pos, hV_diag, ha_ne, ?_, ?_, ?_⟩
    · intro x y hxy
      by_cases hcol : (e x).2 = (e y).2
      · exact Or.inl (hV_off_eq x y hxy hcol)
      · exact Or.inr (hV_off_ne x y hxy hcol)
    · let x₀ : Fin (k * M) := e.symm (⟨0, by omega⟩, ⟨0, by omega⟩)
      let y₀ : Fin (k * M) := e.symm (⟨1, by omega⟩, ⟨0, by omega⟩)
      have hne : x₀ ≠ y₀ := by
        intro h
        have h1 := congrArg (fun z ↦ (e z).1.val) h
        simp [x₀, y₀] at h1
      have hcol : (e x₀).2 = (e y₀).2 := by simp [x₀, y₀]
      exact ⟨x₀, y₀, hne, hV_off_eq x₀ y₀ hne hcol⟩
    · let x₀ : Fin (k * M) := e.symm (⟨0, by omega⟩, ⟨0, by omega⟩)
      let y₁ : Fin (k * M) := e.symm (⟨0, by omega⟩, ⟨1, by omega⟩)
      have hne : x₀ ≠ y₁ := by
        intro h
        have h1 := congrArg (fun z ↦ (e z).2.val) h
        simp [x₀, y₁] at h1
      have hcol : (e x₀).2 ≠ (e y₁).2 := by
        intro h
        have h1 := congrArg Fin.val h
        simp [x₀, y₁] at h1
      exact ⟨x₀, y₁, hne, hV_off_ne x₀ y₁ hne hcol⟩
  have hUk_sum : ∑ x : Fin (k * M), ∑ y : Fin (k * M), ‖(Ukᴴ * Uk) x y‖ =
      (k : ℝ) * ((M : ℝ) * welchProjBound m M) := by
    have hrew1 : ∑ x : Fin (k * M), ∑ y : Fin (k * M), ‖(Ukᴴ * Uk) x y‖ =
        ∑ p : Fin k × Fin M, ∑ q : Fin k × Fin M, (k : ℝ)⁻¹ * ‖(Uᴴ * U) p.2 q.2‖ := by
      refine Fintype.sum_equiv e _ _ fun x ↦ ?_
      refine Fintype.sum_equiv e _ _ fun y ↦ ?_
      rw [hUk_gram x y, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hkpos)]
    rw [hrew1]
    simp_rw [Fintype.sum_prod_type]
    have hinner (i : Fin M) :
        ∑ _s : Fin k, ∑ j : Fin M, (k : ℝ)⁻¹ * ‖(Uᴴ * U) i j‖ =
          ∑ j : Fin M, ‖(Uᴴ * U) i j‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hkpos.ne', one_mul]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hU_sum]
  have hgram_sum : ∑ i : Fin (k * M), ∑ j : Fin (k * M),
      (Real.sqrt ((k * M : ℕ) : ℝ))⁻¹ * (Real.sqrt ((k * M : ℕ) : ℝ))⁻¹ * ‖(Vᴴ * V) i j‖ =
      welchProjBound m M - 2 * (m : ℝ) / ((k * M : ℕ) : ℝ) + 1 := by
    have hfac : (Real.sqrt ((k * M : ℕ) : ℝ))⁻¹ * (Real.sqrt ((k * M : ℕ) : ℝ))⁻¹ =
        ((k * M : ℕ) : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hNpos.le]
    simp_rw [hfac, ← Finset.mul_sum]
    have hinner : ∑ x : Fin (k * M), ∑ y : Fin (k * M), ‖(Vᴴ * V) x y‖ =
        (∑ x : Fin (k * M), ∑ y : Fin (k * M), ‖(Ukᴴ * Uk) x y‖) +
          ∑ x : Fin (k * M), (1 - 2 * ‖Matrix.frameCol Uk x‖ ^ 2) := by
      have hrow (x : Fin (k * M)) : ∑ y : Fin (k * M), ‖(Vᴴ * V) x y‖ =
          (∑ y : Fin (k * M), ‖(Ukᴴ * Uk) x y‖) + (1 - 2 * ‖Matrix.frameCol Uk x‖ ^ 2) := by
        simp_rw [complementary_gram_norm_entry hcomp x, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_ite_eq Finset.univ x]
        simp
      simp_rw [hrow, Finset.sum_add_distrib]
    rw [hinner, hUk_sum]
    simp_rw [hUk_col_sq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    field_simp [hkpos.ne', hMpos.ne']
    ring
  exact ⟨V, a₁, a₂, hV_mul, hV_btf, isFeasibleWeight_uniform hNpos_nat, hgram_sum⟩

end AttainingConstructions

end Papers.arxiv_2609_29422
