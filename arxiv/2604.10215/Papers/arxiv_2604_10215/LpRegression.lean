module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Townsend, Christopher Wang, "Oblivious
   Subspace Injection Is Not Enough for Relative Error", arXiv:2604.10215 (v2),
   https://arxiv.org/abs/2604.10215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10215.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching

/-!
# $\ell_p$ Sketch-and-Solve Regression with $\ell_p$ Oblivious Subspace Injections

This module formalizes Section 5 of Townsend and Wang (`arXiv:2604.10215v2`), establishing:

1. **Uniform coordinate-sampling $p$-isotropy (`uniformSamplingSketch`,
   `uniformSamplingSketch_pIsotropic`)**: for $1 \le n$, $1 \le k$, and $1 \le p$, the rescaled
   uniform row-sampling sketch
   $\Omega = [(n/k)^{1/p} e_{i_1} \;\cdots\; (n/k)^{1/p} e_{i_k}] \in \mathbb{R}^{n \times k}$
   satisfies $\mathbb{E}[\|\Omega^\top z\|_p^p] = \|z\|_p^p$ for every $z \in \mathbb{R}^n$.
2. **Deterministic $\ell_p$ sketch-and-solve bound (`deterministic_lp_sketch_and_solve`)**:
   Theorem 5.2, showing that lower $\ell_p$ injectivity on $\mathrm{range}(A)$ with
   parameter $\alpha > 0$ and upper $\ell_p$ residual control
   $\|\Omega^\top r_\star\|_p^p \le \beta \|r_\star\|_p^p$ imply
   $\|A \widetilde{x} - b\|_p \le (1 + 2(\beta/\alpha)^{1/p}) \min_x \|A x - b\|_p$.
3. **Probabilistic $\ell_p$ sketch-and-solve bound (`probabilistic_lp_sketch_and_solve`,
   `probabilistic_lp_sketch_and_solve_delta`)**: Corollary 5.3, combining
   $(r, \alpha, \rho)$-OSI$_p$ with Markov's inequality to yield a constant-factor approximation
   with probability at least $1 - \rho - t^{-1}$ (and $1 - \delta$ when $\rho \le \delta / 2$
   and $t = 2 / \delta$).

## Main declarations

- `uniformSamplingSketch`, `uniformSamplingSketch_def`, `uniformSamplingSketch_pIsotropic`.
- `deterministic_lp_sketch_and_solve`.
- `probabilistic_lp_sketch_and_solve`, `probabilistic_lp_sketch_and_solve_delta`.

## Source correspondence

- `OSI.tex` (`arXiv:2604.10215v2`), Section 5 (`\label{sec:lp}`):
  - Uniform sampling $p$-isotropy example (lines 1339–1357): `uniformSamplingSketch`,
    `uniformSamplingSketch_def`, `uniformSamplingSketch_pIsotropic`.
  - Theorem 5.2 (`\label{thm:deterministic-lp}`): `deterministic_lp_sketch_and_solve`.
  - Corollary 5.3 (`\label{cor:probabilistic-lp}`): `probabilistic_lp_sketch_and_solve`,
    `probabilistic_lp_sketch_and_solve_delta`.
-/

public section

namespace Papers.arxiv_2604_10215

open MeasureTheory
open scoped ENNReal

/-! ### 1. Non-vacuity witness for $p$-isotropy via uniform coordinate sampling -/

section UniformSampling

/-- The rescaled uniform coordinate-sampling matrix
`[(n / k) ^ (1 / p) e_{ι 0}, ..., (n / k) ^ (1 / p) e_{ι (k - 1)}] : Matrix (Fin n) (Fin k) ℝ`. -/
noncomputable def uniformSamplingSketch (n k : ℕ) (p : ℝ) (ι : Fin k → Fin n) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i = ι j then ((n : ℝ) / (k : ℝ)) ^ (1 / p) else 0

/-- Definitional entry formula for `uniformSamplingSketch`. -/
theorem uniformSamplingSketch_def (n k : ℕ) (p : ℝ) (ι : Fin k → Fin n) :
    uniformSamplingSketch n k p ι =
      Matrix.of fun i j ↦ if i = ι j then ((n : ℝ) / (k : ℝ)) ^ (1 / p) else 0 := by
  rw [uniformSamplingSketch]

private lemma lpNormPow_mulVec_uniformSamplingSketch {n k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 ≤ p)
    (ι : Fin k → Fin n) (z : Fin n → ℝ) :
    lpNormPow p (Matrix.mulVec (uniformSamplingSketch n k p ι).transpose z) =
      ∑ j : Fin k, ((n : ℝ) / (k : ℝ)) * |z (ι j)| ^ p := by
  have hp0 : 0 < p := by linarith
  have hnk_nonneg : 0 ≤ (n : ℝ) / (k : ℝ) := by positivity
  rw [lpNormPow_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hentry : Matrix.mulVec (uniformSamplingSketch n k p ι).transpose z j =
      ((n : ℝ) / (k : ℝ)) ^ (1 / p) * z (ι j) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, uniformSamplingSketch_def,
      Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hentry, abs_mul, abs_of_nonneg (Real.rpow_nonneg hnk_nonneg _),
    Real.mul_rpow (Real.rpow_nonneg hnk_nonneg _) (abs_nonneg _),
    ← Real.rpow_mul hnk_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one]

private lemma card_filter_eval_eq {n k : ℕ} (j : Fin k) (l : Fin n) :
    (Finset.univ.filter (fun ι : Fin k → Fin n ↦ ι j = l)).card =
      (Finset.univ.filter (fun ι : Fin k → Fin n ↦ ι j = ⟨0, Fin.pos l⟩)).card := by
  let l₀ : Fin n := ⟨0, Fin.pos l⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap l l₀
  refine Finset.card_bij (fun ι _ i ↦ σ (ι i)) ?_ ?_ ?_
  · intro ι hι
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι ⊢
    simp [σ, l₀, hι]
  · intro ι₁ _ ι₂ _ h
    funext i
    exact σ.injective (congr_fun h i)
  · intro ι' hι'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι'
    refine ⟨fun i ↦ σ.symm (ι' i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hι']
      simp [σ, l₀]
    · funext i
      simp

private lemma sum_card_filter_eval {n k : ℕ} (hn : 1 ≤ n) (j : Fin k) :
    n * (Finset.univ.filter (fun ι : Fin k → Fin n ↦ ι j = ⟨0, by omega⟩)).card = n ^ k := by
  have hpart : (Finset.univ : Finset (Fin k → Fin n)).card =
      ∑ l : Fin n, (Finset.univ.filter (fun ι : Fin k → Fin n ↦ ι j = l)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ι
      simp
    · intro l₁ _ l₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
      intro ι h₁ h₂
      exact hne (h₁.symm.trans h₂)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hpart
  have hconst (l : Fin n) :
      (Finset.univ.filter (fun ι : Fin k → Fin n ↦ ι j = l)).card =
        (Finset.univ.filter (fun ι : Fin k → Fin n ↦ ι j = ⟨0, by omega⟩)).card :=
    card_filter_eval_eq j l
  simp_rw [hconst] at hpart
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hpart
  exact hpart.symm

/-- **Uniform sampling $p$-isotropy (Section 5).** For `1 ≤ n`, `1 ≤ k`, and `1 ≤ p`, under the
uniform probability measure on `Fin k → Fin n`, the rescaled coordinate-sampling matrix
`uniformSamplingSketch n k p` satisfies `p`-isotropy:
`∫ ι, lpNormPow p (Matrix.mulVec (uniformSamplingSketch n k p ι).transpose z) ∂P = lpNormPow p z`
for every `z : Fin n → ℝ`. -/
theorem uniformSamplingSketch_pIsotropic {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {p : ℝ} (hp : 1 ≤ p)
    (z : Fin n → ℝ) :
    let hnk_ne : ((n ^ k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast pow_ne_zero k (by omega : n ≠ 0)
    let D : PMF (Fin k → Fin n) := ⟨fun _ ↦ ENNReal.ofReal (((n ^ k : ℕ) : ℝ)⁻¹), by
      convert hasSum_fintype (fun _ : Fin k → Fin n ↦ ENNReal.ofReal (((n ^ k : ℕ) : ℝ)⁻¹))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hnk_ne, ENNReal.ofReal_one]⟩
    Integrable (fun ι ↦ lpNormPow p (Matrix.mulVec (uniformSamplingSketch n k p ι).transpose z))
        D.toMeasure ∧
      (∫ ι, lpNormPow p (Matrix.mulVec (uniformSamplingSketch n k p ι).transpose z)
        ∂D.toMeasure) = lpNormPow p z := by
  intro hnk_ne D
  have hfin : D.support.Finite := Set.toFinite _
  refine ⟨D.integrable_toMeasure_of_support_finite hfin _, ?_⟩
  rw [D.integral_toMeasure_eq_sum_of_support_finite hfin]
  have hsupp : hfin.toFinset = Finset.univ := by
    ext ι
    simp only [Set.Finite.mem_toFinset, PMF.mem_support_iff, Finset.mem_univ, iff_true]
    change ¬ ENNReal.ofReal (((n ^ k : ℕ) : ℝ)⁻¹) = 0
    rw [ENNReal.ofReal_eq_zero, not_le, inv_pos]
    exact lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hnk_ne)
  rw [hsupp]
  have hD_apply (ι : Fin k → Fin n) :
      (D ι).toReal = ((n ^ k : ℕ) : ℝ)⁻¹ :=
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _))
  simp_rw [hD_apply, smul_eq_mul, lpNormPow_mulVec_uniformSamplingSketch hk hp]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner (j : Fin k) :
      (∑ ι : Fin k → Fin n, ((n : ℝ) / (k : ℝ)) * |z (ι j)| ^ p) =
        ((n : ℝ) / (k : ℝ)) * (((n ^ k : ℕ) : ℝ) / (n : ℝ)) * lpNormPow p z := by
    rw [← Finset.mul_sum]
    have hfib : (∑ ι : Fin k → Fin n, |z (ι j)| ^ p) =
        ∑ l : Fin n,
          ∑ _ι ∈ Finset.univ.filter (fun ι : Fin k → Fin n ↦ ι j = l), |z l| ^ p := by
      have huniv : (Finset.univ : Finset (Fin k → Fin n)) =
          Finset.univ.biUnion (fun l : Fin n ↦
            Finset.univ.filter (fun ι : Fin k → Fin n ↦ ι j = l)) := by
        ext ι
        simp
      conv_lhs => rw [huniv]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun ι hι ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι
        rw [hι]
      · intro l₁ _ l₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ,
          true_and]
        intro ι h₁ h₂
        exact hne (h₁.symm.trans h₂)
    have hconst (l : Fin n) :
        (Finset.univ.filter (fun ι : Fin k → Fin n ↦ ι j = l)).card =
          (Finset.univ.filter (fun ι : Fin k → Fin n ↦ ι j = ⟨0, by omega⟩)).card :=
      card_filter_eval_eq j l
    simp_rw [Finset.sum_const, nsmul_eq_mul, hconst] at hfib
    rw [← Finset.mul_sum, ← lpNormPow_def] at hfib
    have hcard_real :
        ((Finset.univ.filter (fun ι : Fin k → Fin n ↦ ι j = ⟨0, by omega⟩)).card : ℝ) =
          ((n ^ k : ℕ) : ℝ) / (n : ℝ) := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnat : ((n * (Finset.univ.filter
          (fun ι : Fin k → Fin n ↦ ι j = ⟨0, by omega⟩)).card : ℕ) : ℝ) =
          ((n ^ k : ℕ) : ℝ) := by
        exact_mod_cast sum_card_filter_eval hn j
      push_cast at hnat
      rw [← Nat.cast_pow] at hnat
      exact eq_div_of_mul_eq hn_ne (by linarith)
    rw [hfib, hcard_real]
    ring
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne, hk_ne, hnk_ne]

end UniformSampling

/-! ### 2. Deterministic and probabilistic $\ell_p$ sketch-and-solve bounds -/

section LpRegression

private lemma lpNorm_neg {m : ℕ} (p : ℝ) (z : Fin m → ℝ) : lpNorm p (-z) = lpNorm p z := by
  simp [lpNorm_def, lpNormPow_def]

/-- **Theorem 5.2 (`thm:deterministic-lp`).** Fix `1 ≤ p`, `0 < α`, and `0 ≤ β`. Let
`A : Matrix (Fin n) (Fin d) ℝ`, `b : Fin n → ℝ`, and `Ω : Matrix (Fin n) (Fin k) ℝ`. Let
`xstar : Fin d → ℝ` minimize `lpNorm p (Matrix.mulVec A x - b)` over `x : Fin d → ℝ` with optimal
residual `rstar = Matrix.mulVec A xstar - b`, and let `xtilde : Fin d → ℝ` minimize
`lpNorm p (Matrix.mulVec Ω.transpose (Matrix.mulVec A x - b))` over `x : Fin d → ℝ`. Suppose:
1. `α * lpNormPow p v ≤ lpNormPow p (Matrix.mulVec Ω.transpose v)` for every
   `v ∈ LinearMap.range A.mulVecLin`, and
2. `lpNormPow p (Matrix.mulVec Ω.transpose rstar) ≤ β * lpNormPow p rstar`.

Then `lpNorm p (Matrix.mulVec A xtilde - b) ≤`
`(1 + 2 * (β / α) ^ (1 / p)) * lpNorm p (Matrix.mulVec A xstar - b)`. -/
theorem deterministic_lp_sketch_and_solve {n d k : ℕ} {p α β : ℝ} (hp : 1 ≤ p) (hα : 0 < α)
    (hβ : 0 ≤ β) (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ)
    (Ω : Matrix (Fin n) (Fin k) ℝ) {xstar xtilde : Fin d → ℝ}
    (hxtilde : ∀ x : Fin d → ℝ,
      lpNorm p (Matrix.mulVec Ω.transpose (Matrix.mulVec A xtilde - b)) ≤
        lpNorm p (Matrix.mulVec Ω.transpose (Matrix.mulVec A x - b)))
    (hinj : ∀ v ∈ LinearMap.range A.mulVecLin,
      α * lpNormPow p v ≤ lpNormPow p (Matrix.mulVec Ω.transpose v))
    (hres : lpNormPow p (Matrix.mulVec Ω.transpose (Matrix.mulVec A xstar - b)) ≤
      β * lpNormPow p (Matrix.mulVec A xstar - b)) :
    lpNorm p (Matrix.mulVec A xtilde - b) ≤
      (1 + 2 * (β / α) ^ (1 / p)) * lpNorm p (Matrix.mulVec A xstar - b) := by
  have hp0 : 0 < p := by linarith
  have hinv_p : 0 ≤ 1 / p := by positivity
  let rstar : Fin n → ℝ := Matrix.mulVec A xstar - b
  let u : Fin n → ℝ := Matrix.mulVec A (xtilde - xstar)
  have hu_mem : u ∈ LinearMap.range A.mulVecLin := ⟨xtilde - xstar, rfl⟩
  have hdecomp : Matrix.mulVec A xtilde - b = rstar + u := by
    dsimp only [rstar, u]
    rw [Matrix.mulVec_sub]
    abel
  have hsketch_min :
      lpNorm p (Matrix.mulVec Ω.transpose (rstar + u)) ≤
        lpNorm p (Matrix.mulVec Ω.transpose rstar) := by
    simpa only [hdecomp] using hxtilde xstar
  have hlow_rpow : α ^ (1 / p) * lpNorm p u ≤ lpNorm p (Matrix.mulVec Ω.transpose u) := by
    rw [lpNorm_def, lpNorm_def, ← Real.mul_rpow hα.le (lpNormPow_nonneg p u)]
    exact Real.rpow_le_rpow (mul_nonneg hα.le (lpNormPow_nonneg p u)) (hinj u hu_mem) hinv_p
  have hhigh_rpow :
      lpNorm p (Matrix.mulVec Ω.transpose rstar) ≤ β ^ (1 / p) * lpNorm p rstar := by
    rw [lpNorm_def, lpNorm_def, ← Real.mul_rpow hβ (lpNormPow_nonneg p rstar)]
    exact Real.rpow_le_rpow (lpNormPow_nonneg p _) hres hinv_p
  have hu_split : Matrix.mulVec Ω.transpose u =
      Matrix.mulVec Ω.transpose (rstar + u) + -(Matrix.mulVec Ω.transpose rstar) := by
    rw [Matrix.mulVec_add]
    abel
  have htri_u : lpNorm p (Matrix.mulVec Ω.transpose u) ≤ 2 * (β ^ (1 / p) * lpNorm p rstar) := by
    calc lpNorm p (Matrix.mulVec Ω.transpose u)
        = lpNorm p (Matrix.mulVec Ω.transpose (rstar + u) +
            -(Matrix.mulVec Ω.transpose rstar)) := by rw [hu_split]
      _ ≤ lpNorm p (Matrix.mulVec Ω.transpose (rstar + u)) +
            lpNorm p (-(Matrix.mulVec Ω.transpose rstar)) :=
          lpNorm_add_le hp _ _
      _ = lpNorm p (Matrix.mulVec Ω.transpose (rstar + u)) +
            lpNorm p (Matrix.mulVec Ω.transpose rstar) := by
          rw [lpNorm_neg]
      _ ≤ lpNorm p (Matrix.mulVec Ω.transpose rstar) +
            lpNorm p (Matrix.mulVec Ω.transpose rstar) :=
          add_le_add_left hsketch_min _
      _ ≤ 2 * (β ^ (1 / p) * lpNorm p rstar) := by linarith
  have hα_pos : 0 < α ^ (1 / p) := Real.rpow_pos_of_pos hα (1 / p)
  have hu_bound : lpNorm p u ≤ 2 * (β / α) ^ (1 / p) * lpNorm p rstar := by
    have hmul : α ^ (1 / p) * lpNorm p u ≤
        α ^ (1 / p) * (2 * (β / α) ^ (1 / p) * lpNorm p rstar) := by
      have hdiv : α ^ (1 / p) * (β / α) ^ (1 / p) = β ^ (1 / p) := by
        rw [Real.div_rpow hβ hα.le, mul_div_cancel₀ _ hα_pos.ne']
      calc α ^ (1 / p) * lpNorm p u
          ≤ 2 * (β ^ (1 / p) * lpNorm p rstar) := hlow_rpow.trans htri_u
        _ = α ^ (1 / p) * (2 * (β / α) ^ (1 / p) * lpNorm p rstar) := by
            rw [← hdiv]; ring
    exact le_of_mul_le_mul_left hmul hα_pos
  calc lpNorm p (Matrix.mulVec A xtilde - b)
      = lpNorm p (rstar + u) := by rw [hdecomp]
    _ ≤ lpNorm p rstar + lpNorm p u := lpNorm_add_le hp rstar u
    _ ≤ lpNorm p rstar + 2 * (β / α) ^ (1 / p) * lpNorm p rstar := add_le_add_right hu_bound _
    _ = (1 + 2 * (β / α) ^ (1 / p)) * lpNorm p rstar := by ring

/-- **Corollary 5.3 (`cor:probabilistic-lp`, general `t` bound).** Let `1 ≤ p`,
`A : Matrix (Fin n) (Fin d) ℝ` with `A.rank ≤ r`, `b : Fin n → ℝ`, and let
`Ω : X → Matrix (Fin n) (Fin k) ℝ` be an `(r, α, ρ)`-OSI$_p$ sketch on `(X, P)`. Let
`xstar : Fin d → ℝ` minimize `lpNorm p (Matrix.mulVec A x - b)` and let `xtilde : X → (Fin d → ℝ)`
satisfy `∀ ω x, lpNorm p (Matrix.mulVec (Ω ω).transpose (Matrix.mulVec A (xtilde ω) - b)) ≤`
`lpNorm p (Matrix.mulVec (Ω ω).transpose (Matrix.mulVec A x - b))`. Then for every `1 ≤ t`,
`1 - ρ - t⁻¹ ≤ P.real {ω | lpNorm p (Matrix.mulVec A (xtilde ω) - b) ≤`
`(1 + 2 * (t / α) ^ (1 / p)) * lpNorm p (Matrix.mulVec A xstar - b)}`. -/
theorem probabilistic_lp_sketch_and_solve {X : Type*} [MeasurableSpace X] {n d k r : ℕ}
    {P : Measure X} {Ω : X → Matrix (Fin n) (Fin k) ℝ} {p α ρ t : ℝ}
    (hOSIp : IsOSIp P Ω p r α ρ) (A : Matrix (Fin n) (Fin d) ℝ) (hrank : A.rank ≤ r)
    (b : Fin n → ℝ) (ht : 1 ≤ t) {xstar : Fin d → ℝ} {xtilde : X → (Fin d → ℝ)}
    (hxtilde : ∀ (ω : X) (x : Fin d → ℝ),
      lpNorm p (Matrix.mulVec (Ω ω).transpose (Matrix.mulVec A (xtilde ω) - b)) ≤
        lpNorm p (Matrix.mulVec (Ω ω).transpose (Matrix.mulVec A x - b))) :
    1 - ρ - t⁻¹ ≤ P.real {ω : X |
      lpNorm p (Matrix.mulVec A (xtilde ω) - b) ≤
        (1 + 2 * (t / α) ^ (1 / p)) * lpNorm p (Matrix.mulVec A xstar - b)} := by
  have hOSIp' := hOSIp
  rw [isOSIp_def] at hOSIp
  obtain ⟨hP, hp, hr1, hrn, hk1, hα0, hα1, hρ0, hρ1, hΩ, hiso, hsub⟩ := hOSIp
  have hfin_range : Module.finrank ℝ (LinearMap.range A.mulVecLin) ≤ r := by
    simpa only [Matrix.rank] using hrank
  let E_inj : Set X := {ω : X | ∀ v ∈ LinearMap.range A.mulVecLin,
    α * lpNormPow p v ≤ lpNormPow p (Matrix.mulVec (Ω ω).transpose v)}
  have hE_inj : 1 - ρ ≤ P.real E_inj :=
    hOSIp'.prob_subspace_ge_of_finrank_le hfin_range
  let rstar : Fin n → ℝ := Matrix.mulVec A xstar - b
  have ht0 : 0 < t := by linarith
  by_cases hrstar0 : lpNormPow p rstar = 0
  · have hlp0 : lpNorm p rstar = 0 := by
      rw [lpNorm_def, hrstar0, Real.zero_rpow (by positivity)]
    have hrstar_vec0 : rstar = 0 := by
      ext i
      have hterm0 : |rstar i| ^ p = 0 := by
        have hle := Finset.single_le_sum
          (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (rstar j)) p) (Finset.mem_univ i)
        rw [← lpNormPow_def, hrstar0] at hle
        exact le_antisymm hle (Real.rpow_nonneg (abs_nonneg _) p)
      have habs0 : |rstar i| = 0 := (Real.rpow_eq_zero (abs_nonneg _) (by linarith)).mp hterm0
      exact abs_eq_zero.mp habs0
    have hsub_good : E_inj ⊆ {ω : X |
        lpNorm p (Matrix.mulVec A (xtilde ω) - b) ≤
          (1 + 2 * (t / α) ^ (1 / p)) * lpNorm p rstar} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq]
      have hmin0 :
          lpNorm p (Matrix.mulVec (Ω ω).transpose (Matrix.mulVec A (xtilde ω) - b)) ≤ 0 := by
        have hle := hxtilde ω xstar
        change lpNorm p (Matrix.mulVec (Ω ω).transpose (Matrix.mulVec A (xtilde ω) - b)) ≤
          lpNorm p (Matrix.mulVec (Ω ω).transpose rstar) at hle
        rw [hrstar_vec0, Matrix.mulVec_zero] at hle
        exact hle.trans_eq (by
          rw [lpNorm_def, lpNormPow_def]
          simp [Real.zero_rpow (by linarith : p ≠ 0),
            Real.zero_rpow (inv_ne_zero (by linarith : p ≠ 0))])
      have hpow0 :
          lpNormPow p (Matrix.mulVec (Ω ω).transpose (Matrix.mulVec A (xtilde ω) - b)) ≤ 0 := by
        have hle := Real.rpow_le_rpow (lpNorm_nonneg p _) hmin0 (by linarith : 0 ≤ p)
        rwa [lpNorm_rpow_p hp, Real.zero_rpow (by linarith)] at hle
      have hres_mem : Matrix.mulVec A (xtilde ω) - b ∈ LinearMap.range A.mulVecLin := by
        have hb_mem : b ∈ LinearMap.range A.mulVecLin :=
          ⟨xstar, sub_eq_zero.mp hrstar_vec0⟩
        exact (LinearMap.range A.mulVecLin).sub_mem ⟨xtilde ω, rfl⟩ hb_mem
      have hlow := hω (Matrix.mulVec A (xtilde ω) - b) hres_mem
      have hpow_le : lpNormPow p (Matrix.mulVec A (xtilde ω) - b) ≤ 0 := by nlinarith
      have hnorm_le : lpNorm p (Matrix.mulVec A (xtilde ω) - b) ≤ 0 := by
        rw [lpNorm_def]
        exact (Real.rpow_le_rpow (lpNormPow_nonneg p _) hpow_le (by positivity)).trans_eq
          (Real.zero_rpow (by positivity))
      rw [hlp0, mul_zero]
      exact hnorm_le
    calc 1 - ρ - t⁻¹
        ≤ 1 - ρ := by linarith [inv_nonneg.mpr ht0.le]
      _ ≤ P.real E_inj := hE_inj
      _ ≤ P.real {ω : X | lpNorm p (Matrix.mulVec A (xtilde ω) - b) ≤
            (1 + 2 * (t / α) ^ (1 / p)) * lpNorm p rstar} :=
          measureReal_mono (μ := P) hsub_good
  · have hrstar_pos : 0 < lpNormPow p rstar :=
      lt_of_le_of_ne (lpNormPow_nonneg p rstar) (Ne.symm hrstar0)
    let f : X → ℝ := fun ω ↦ lpNormPow p (Matrix.mulVec (Ω ω).transpose rstar)
    have hf_int : Integrable f P := (hiso rstar).1
    have hf_eq : ∫ ω, f ω ∂P = lpNormPow p rstar := (hiso rstar).2
    let E_bad : Set X := {ω : X | t * lpNormPow p rstar ≤ f ω}
    have hmarkov : (t * lpNormPow p rstar) * P.real E_bad ≤ ∫ ω, f ω ∂P :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ lpNormPow_nonneg p _) hf_int _
    rw [hf_eq] at hmarkov
    have hbad_le : P.real E_bad ≤ t⁻¹ := by
      have hmul : (t * lpNormPow p rstar) * P.real E_bad ≤
          (t * lpNormPow p rstar) * t⁻¹ := by
        calc (t * lpNormPow p rstar) * P.real E_bad
            ≤ lpNormPow p rstar := hmarkov
          _ = (t * lpNormPow p rstar) * t⁻¹ := by field_simp [ht0.ne']
      exact le_of_mul_le_mul_left hmul (mul_pos ht0 hrstar_pos)
    have hsub_good : E_inj \ E_bad ⊆ {ω : X |
        lpNorm p (Matrix.mulVec A (xtilde ω) - b) ≤
          (1 + 2 * (t / α) ^ (1 / p)) * lpNorm p rstar} := by
      rintro ω ⟨hω_inj, hω_not_bad⟩
      simp only [E_bad, Set.mem_ofPred_eq, not_le] at hω_not_bad
      exact deterministic_lp_sketch_and_solve hp hα0 ht0.le A b (Ω ω)
        (hxtilde ω) hω_inj hω_not_bad.le
    have hdiff : P.real E_inj - P.real E_bad ≤ P.real (E_inj \ E_bad) := by
      have h1 : E_inj ⊆ (E_inj \ E_bad) ∪ E_bad := fun ω hω ↦ by
        by_cases hb : ω ∈ E_bad
        · exact Or.inr hb
        · exact Or.inl ⟨hω, hb⟩
      have h2 := (measureReal_mono (μ := P) h1).trans (measureReal_union_le (E_inj \ E_bad) E_bad)
      linarith
    linarith [measureReal_mono (μ := P) hsub_good]

/-- **Corollary 5.3 (`cor:probabilistic-lp`, `1 - δ` probability form).** Under the hypotheses of
`probabilistic_lp_sketch_and_solve`, if `0 < δ`, `δ < 1`, and `ρ ≤ δ / 2`, then setting
`t = 2 / δ` yields
`1 - δ ≤ P.real {ω | lpNorm p (Matrix.mulVec A (xtilde ω) - b) ≤`
`(1 + 2 * (2 / (α * δ)) ^ (1 / p)) * lpNorm p (Matrix.mulVec A xstar - b)}`. -/
theorem probabilistic_lp_sketch_and_solve_delta {X : Type*} [MeasurableSpace X] {n d k r : ℕ}
    {P : Measure X} {Ω : X → Matrix (Fin n) (Fin k) ℝ} {p α ρ δ : ℝ}
    (hOSIp : IsOSIp P Ω p r α ρ) (A : Matrix (Fin n) (Fin d) ℝ) (hrank : A.rank ≤ r)
    (b : Fin n → ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ : ρ ≤ δ / 2)
    {xstar : Fin d → ℝ} {xtilde : X → (Fin d → ℝ)}
    (hxtilde : ∀ (ω : X) (x : Fin d → ℝ),
      lpNorm p (Matrix.mulVec (Ω ω).transpose (Matrix.mulVec A (xtilde ω) - b)) ≤
        lpNorm p (Matrix.mulVec (Ω ω).transpose (Matrix.mulVec A x - b))) :
    1 - δ ≤ P.real {ω : X |
      lpNorm p (Matrix.mulVec A (xtilde ω) - b) ≤
        (1 + 2 * (2 / (α * δ)) ^ (1 / p)) * lpNorm p (Matrix.mulVec A xstar - b)} := by
  have ht : 1 ≤ 2 / δ := (one_le_div hδ0).mpr (by linarith)
  have hprob := probabilistic_lp_sketch_and_solve hOSIp A hrank b ht (xstar := xstar) hxtilde
  have hdiv : (2 / δ) / α = 2 / (α * δ) := by
    rw [div_div, mul_comm δ α]
  have hbound : 1 - δ ≤ 1 - ρ - (2 / δ)⁻¹ := by
    rw [inv_div]
    linarith
  rw [hdiv] at hprob
  exact hbound.trans hprob

end LpRegression

end Papers.arxiv_2604_10215
