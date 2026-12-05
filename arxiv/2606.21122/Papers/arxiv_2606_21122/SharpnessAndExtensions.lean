module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bassam Mourad, Issam Kaddoura, Hassan Issa,
   "Negative index, matchings, and nonnegative eigenvalues of tridiagonal stochastic matrices",
   arXiv:2606.21122, https://arxiv.org/abs/2606.21122. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_21122/README.md.
-/

public import Papers.arxiv_2606_21122.BipartiteInertia

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Sharpness Witnesses, Non-Bipartite Obstruction, and Odd-Cycle Transversal Extension

Formalizes Section 4 of Bassam Mourad, Issam Kaddoura, and Hassan Issa, *Negative index,
matchings, and nonnegative eigenvalues of tridiagonal stochastic matrices* (`arXiv:2606.21122`,
`MKI5.tex`, lines 1392--1855) under standard Lean axioms:

- **Subsection 4.1 (Examples 4.1--4.2, Remark 4.3)**: the reflecting simple random walk
  `reflectingWalkMatrix` on $P_n$ ($n \ge 2$) has eigenvalues $\cos(k\pi/(n-1))$ and
  $\nu_-(R_n) = \lfloor n/2 \rfloor = \mu(P_n)$ (`negEigenvalueCount_reflectingWalkMatrix`,
  `negEigenvalueCount_reflectingWalkMatrix_four`); the reducible block sum
  `reducibleSharpnessMatrix` also satisfies $\nu_-(A) = \lfloor n/2 \rfloor$
  (`negEigenvalueCount_reducibleSharpnessMatrix`); `starGraph` ($K_{1, n-1}$) satisfies
  $\mu(K_{1, n-1}) = 1$ and $\nu_-(P) \le 1$ (`reversible_starGraph_negEigenvalueCount_le_one`),
  while nonnegative diagonal matrices satisfy $\nu_-(D) = 0$
  (`negEigenvalueCount_diagonal_nonneg_eq_zero`).
- **Subsection 4.2**: the simple random walk `triangleWalkMatrix` on $K_3$ has
  $\det(XI - P) = (X - 1)(X + 1/2)^2$ and $\nu_-(P) = 2 > 1 = \mu(K_3)$
  (`negEigenvalueCount_triangleWalkMatrix`).
- **Subsection 4.3**: Cauchy interlacing yields
  $\nu_-(S) \le |U| + \mu(G - U)$ when $G - U$ is bipartite
  (`negEigenvalueCount_le_card_add_maxMatchingSize_of_induce_isBipartite`), with equality
  $\nu_-(S) = 3 = |\{0\}| + \mu(G - \{0\})$ on `bowtieAdjMatrix`
  (`negEigenvalueCount_bowtieAdjMatrix`).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2606_21122

/-! ### 1. Sharpness in Every Dimension (Subsection 4.1) -/

/-- Transition matrix $R_n$ of the reflecting simple random walk on $P_n$ (Example 4.1):
$(R_n)_{0, 1} = (R_n)_{n-1, n-2} = 1$, and $(R_n)_{i, i-1} = (R_n)_{i, i+1} = 1/2$ for
$1 \le i \le n - 2$. -/
@[expose] noncomputable def reflectingWalkMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 + 1 = n ∧ j.1 + 2 = n) then 1
    else if 0 < i.1 ∧ i.1 + 1 < n ∧ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) then 1 / 2
    else 0

theorem reflectingWalkMatrix_def (n : ℕ) : reflectingWalkMatrix n = Matrix.of fun i j : Fin n ↦
    if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 + 1 = n ∧ j.1 + 2 = n) then 1
    else if 0 < i.1 ∧ i.1 + 1 < n ∧ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) then 1 / 2 else 0 := rfl

@[simp, grind =]
theorem reflectingWalkMatrix_apply (n : ℕ) (i j : Fin n) :
    reflectingWalkMatrix n i j =
      if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 + 1 = n ∧ j.1 + 2 = n) then 1
      else if 0 < i.1 ∧ i.1 + 1 < n ∧ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) then 1 / 2
      else 0 := rfl

private lemma reflectingWalkMatrix_eq_zero {n : ℕ} {i j : Fin n}
    (h1 : ¬((i.1 = 0 ∧ j.1 = 1) ∨ (i.1 + 1 = n ∧ j.1 + 2 = n)))
    (h2 : ¬(0 < i.1 ∧ i.1 + 1 < n ∧ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1))) :
    reflectingWalkMatrix n i j = 0 := by
  rw [reflectingWalkMatrix_apply, ite_eq_right_iff.mpr fun hp ↦ (h1 hp).elim,
    ite_eq_right_iff.mpr fun hp ↦ (h2 hp).elim]

private lemma sum_reflectingWalk_mul {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (f : Fin n → ℝ) :
    ∑ j : Fin n, reflectingWalkMatrix n i j * f j =
      if hi0 : i.1 = 0 then f ⟨1, by omega⟩
      else if hin : i.1 + 1 = n then f ⟨n - 2, by omega⟩
      else (1 / 2) * f ⟨i.1 - 1, by omega⟩ + (1 / 2) * f ⟨i.1 + 1, by omega⟩ := by
  have hi := i.2
  split_ifs with hi0 hin
  · refine (Finset.sum_eq_single (⟨1, by omega⟩ : Fin n) (fun j _ hne ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
    · have hj := j.2; have : j.1 ≠ 1 := fun h ↦ hne (Fin.ext h)
      rw [reflectingWalkMatrix_eq_zero (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega) (by omega),
        zero_mul]
    · rw [reflectingWalkMatrix_apply,
        ite_eq_left_iff.mpr (fun h ↦ (h (Or.inl ⟨hi0, rfl⟩)).elim), one_mul]
  · refine (Finset.sum_eq_single (⟨n - 2, by omega⟩ : Fin n) (fun j _ hne ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
    · have hj := j.2; have : j.1 ≠ n - 2 := fun h ↦ hne (Fin.ext h)
      rw [reflectingWalkMatrix_eq_zero (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega) (by omega),
        zero_mul]
    · rw [reflectingWalkMatrix_apply,
        ite_eq_left_iff.mpr (fun h ↦ (h (Or.inr ⟨hin, by dsimp; omega⟩)).elim), one_mul]
  · let jl : Fin n := ⟨i.1 - 1, by omega⟩; let jr : Fin n := ⟨i.1 + 1, by omega⟩
    have hlr : jl ≠ jr := fun h ↦ by have := congrArg Fin.val h; dsimp [jl, jr] at this; omega
    rw [Finset.sum_eq_add jl jr hlr]
    · have hl : reflectingWalkMatrix n i jl = 1 / 2 := by
        rw [reflectingWalkMatrix_apply,
          ite_eq_right_iff.mpr (by dsimp [jl]; rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega),
          ite_eq_left_iff.mpr (fun h ↦ (h (by dsimp [jl]; omega)).elim)]
      have hr : reflectingWalkMatrix n i jr = 1 / 2 := by
        rw [reflectingWalkMatrix_apply,
          ite_eq_right_iff.mpr (by dsimp [jr]; rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega),
          ite_eq_left_iff.mpr (fun h ↦ (h (by dsimp [jr]; omega)).elim)]
      rw [hl, hr]
    · intro j _ hne; have hj := j.2
      have hne₁ : j.1 ≠ i.1 - 1 := fun h ↦ hne.1 (Fin.ext h)
      have hne₂ : j.1 ≠ i.1 + 1 := fun h ↦ hne.2 (Fin.ext h)
      rw [reflectingWalkMatrix_eq_zero (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega) (by omega),
        zero_mul]
    · exact fun h ↦ (h (Finset.mem_univ jl)).elim
    · exact fun h ↦ (h (Finset.mem_univ jr)).elim

/-- For `2 ≤ n`, `reflectingWalkMatrix n` is row-stochastic. -/
theorem reflectingWalkMatrix_mem_rowStochastic {n : ℕ} (hn : 2 ≤ n) :
    reflectingWalkMatrix n ∈ Matrix.rowStochastic ℝ (Fin n) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ by simp only [reflectingWalkMatrix_apply]; split_ifs <;> norm_num, fun i ↦ ?_⟩
  have h := sum_reflectingWalk_mul hn i (fun _ ↦ 1)
  simp only [mul_one] at h; rw [h]; split_ifs <;> norm_num

/-- `reflectingWalkMatrix n` is tridiagonal for every `n`. -/
theorem reflectingWalkMatrix_isTridiagonal (n : ℕ) : (reflectingWalkMatrix n).IsTridiagonal := by
  intro i j hfar; have hi := i.2; have hj := j.2
  exact reflectingWalkMatrix_eq_zero (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega) (by omega)

/-- Eigenvalue angle $\theta_k = \frac{k\pi}{n - 1}$ for the reflecting walk on $P_n$. -/
@[expose] noncomputable def reflectingWalkAngle (n : ℕ) (k : Fin n) : ℝ :=
  (k.1 : ℝ) * Real.pi / ((n : ℝ) - 1)

theorem reflectingWalkAngle_def (n : ℕ) (k : Fin n) :
    reflectingWalkAngle n k = (k.1 : ℝ) * Real.pi / ((n : ℝ) - 1) := rfl

/-- $k$-th eigenvalue $\lambda_k = \cos\bigl(\frac{k\pi}{n - 1}\bigr)$ of
`reflectingWalkMatrix n`. -/
@[expose] noncomputable def reflectingWalkEigval (n : ℕ) (k : Fin n) : ℝ :=
  Real.cos (reflectingWalkAngle n k)

theorem reflectingWalkEigval_def (n : ℕ) (k : Fin n) :
    reflectingWalkEigval n k = Real.cos (reflectingWalkAngle n k) := rfl

/-- $k$-th cosine eigenvector $f_k(i) = \cos(i \theta_k)$ of `reflectingWalkMatrix n`. -/
@[expose] noncomputable def reflectingWalkEigvec (n : ℕ) (k : Fin n) (i : Fin n) : ℝ :=
  Real.cos ((i.1 : ℝ) * reflectingWalkAngle n k)

theorem reflectingWalkEigvec_def (n : ℕ) (k : Fin n) (i : Fin n) :
    reflectingWalkEigvec n k i = Real.cos ((i.1 : ℝ) * reflectingWalkAngle n k) := rfl

/-- For `2 ≤ n`, `reflectingWalkEigvec n k` is a right eigenvector of `reflectingWalkMatrix n`
with eigenvalue `reflectingWalkEigval n k`. -/
theorem reflectingWalkMatrix_mulVec_eigvec {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    reflectingWalkMatrix n *ᵥ reflectingWalkEigvec n k =
      reflectingWalkEigval n k • reflectingWalkEigvec n k := by
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by have h2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  ext i; have hi := i.2
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    sum_reflectingWalk_mul hn i (reflectingWalkEigvec n k)]
  split_ifs with hi0 hin
  · simp [reflectingWalkEigvec_def, reflectingWalkEigval_def, hi0]
  · simp only [reflectingWalkEigvec_def, reflectingWalkEigval_def]
    have hi_eq : (i.1 : ℝ) = (n : ℝ) - 1 := by
      have : i.1 = n - 1 := by omega
      rw [this, Nat.cast_sub (by omega), Nat.cast_one]
    have harg_i : (i.1 : ℝ) * reflectingWalkAngle n k = (k.1 : ℝ) * Real.pi := by
      rw [hi_eq, reflectingWalkAngle_def, mul_div_cancel₀ _ hn1]
    have harg_j : ((n - 2 : ℕ) : ℝ) * reflectingWalkAngle n k =
        (k.1 : ℝ) * Real.pi - reflectingWalkAngle n k := by
      rw [Nat.cast_sub hn, reflectingWalkAngle_def]; field_simp [hn1]; ring
    rw [harg_i, harg_j, Real.cos_sub, Real.sin_nat_mul_pi, zero_mul, add_zero, mul_comm]
  · simp only [reflectingWalkEigvec_def, reflectingWalkEigval_def]
    have hjl : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hjr : ((i.1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    rw [hjl, hjr, sub_mul, add_mul, one_mul, Real.cos_sub, Real.cos_add]; ring

private lemma reflectingWalkAngle_mem_Icc {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    reflectingWalkAngle n k ∈ Set.Icc (0 : ℝ) Real.pi := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by have h2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) hn1_pos.le, ?_⟩
  rw [reflectingWalkAngle_def, div_le_iff₀ hn1_pos]
  have hk_le : (k.1 : ℝ) ≤ (n : ℝ) - 1 := by
    have hk1 : ((k.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr k.2; push_cast at hk1; linarith
  nlinarith [Real.pi_pos]

/-- For `2 ≤ n`, the eigenvalues `reflectingWalkEigval n k` are strictly decreasing in `k`. -/
theorem reflectingWalkEigval_strictAnti {n : ℕ} (hn : 2 ≤ n) :
    StrictAnti (reflectingWalkEigval n) := by
  intro k₁ k₂ hk
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by have h2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hlt_ang : reflectingWalkAngle n k₁ < reflectingWalkAngle n k₂ := by
    rw [reflectingWalkAngle_def, reflectingWalkAngle_def, div_lt_div_iff_of_pos_right hn1_pos]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hk) Real.pi_pos
  exact Real.strictAntiOn_cos (reflectingWalkAngle_mem_Icc hn k₁)
    (reflectingWalkAngle_mem_Icc hn k₂) hlt_ang

private lemma isRoot_charpoly_of_mulVec_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    {v : Fin n → ℝ} (hv : v ≠ 0) (heig : M *ᵥ v = μ • v) : M.charpoly.IsRoot μ := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, heig, sub_eq_zero]
  ext i; simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]

/-- For `2 ≤ n`, `charpoly (reflectingWalkMatrix n)` factors into distinct linear factors. -/
theorem charpoly_reflectingWalkMatrix {n : ℕ} (hn : 2 ≤ n) :
    (reflectingWalkMatrix n).charpoly =
      ∏ k : Fin n, (Polynomial.X - Polynomial.C (reflectingWalkEigval n k)) := by
  let p := (reflectingWalkMatrix n).charpoly
  let q := ∏ k : Fin n, (Polynomial.X - Polynomial.C (reflectingWalkEigval n k))
  have hinj := (reflectingWalkEigval_strictAnti hn).injective
  have hdvd : q ∣ p := Finset.prod_dvd_of_coprime
    (fun k₁ _ k₂ _ hne ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ (sub_ne_zero.mpr (hinj.ne hne))))
    (fun k _ ↦ Polynomial.dvd_iff_isRoot.mpr (isRoot_charpoly_of_mulVec_eq
      (fun hv0 ↦ by have h0 := congr_fun hv0 ⟨0, by omega⟩; simp [reflectingWalkEigvec_def] at h0)
      (reflectingWalkMatrix_mulVec_eigvec hn k)))
  have hdeg : p.natDegree = q.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _]; simp
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _)
    (Matrix.charpoly_monic _) hdvd hdeg.le

/-- **Sharpness in every dimension** (Example 4.1): for `2 ≤ n`,
`negEigenvalueCount (reflectingWalkMatrix n) = n / 2` and equals
`(SimpleGraph.pathGraph n).maxMatchingSize`. -/
theorem negEigenvalueCount_reflectingWalkMatrix {n : ℕ} (hn : 2 ≤ n) :
    negEigenvalueCount (reflectingWalkMatrix n) = n / 2 ∧
      negEigenvalueCount (reflectingWalkMatrix n) = (SimpleGraph.pathGraph n).maxMatchingSize := by
  have hroots : (reflectingWalkMatrix n).charpoly.roots =
      Finset.univ.val.map (reflectingWalkEigval n) := by
    rw [charpoly_reflectingWalkMatrix hn, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp [Polynomial.roots_X_sub_C]
  have hcount : negEigenvalueCount (reflectingWalkMatrix n) =
      (Finset.univ.filter fun k : Fin n ↦ reflectingWalkEigval n k < 0).card := by
    rw [negEigenvalueCount_def, hroots, Multiset.filter_map, Multiset.card_map]; rfl
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by have h2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hiff : ∀ k : Fin n, reflectingWalkEigval n k < 0 ↔ (n + 1) / 2 ≤ k.1 := by
    intro k
    have hcos_iff : reflectingWalkEigval n k < 0 ↔ Real.pi / 2 < reflectingWalkAngle n k := by
      rw [reflectingWalkEigval_def n k, ← Real.cos_pi_div_two]
      exact Real.strictAntiOn_cos.lt_iff_gt (reflectingWalkAngle_mem_Icc hn k)
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [hcos_iff, reflectingWalkAngle_def, div_lt_div_iff₀ two_pos hn1_pos,
      ← (by omega : n - 1 < 2 * k.1 ↔ (n + 1) / 2 ≤ k.1)]
    have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    refine ⟨fun hlt ↦ Nat.cast_lt.mp (show ((n - 1 : ℕ) : ℝ) < ((2 * k.1 : ℕ) : ℝ) by
      push_cast; nlinarith [Real.pi_pos]), fun hnat ↦ ?_⟩
    have hcast : ((n - 1 : ℕ) : ℝ) < ((2 * k.1 : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
    push_cast at hcast; nlinarith [Real.pi_pos]
  have hcard : (Finset.univ.filter fun k : Fin n ↦ reflectingWalkEigval n k < 0).card = n / 2 := by
    rw [show (Finset.univ.filter fun k : Fin n ↦ reflectingWalkEigval n k < 0) =
      Finset.univ.filter fun k : Fin n ↦ (n + 1) / 2 ≤ k.1 from by ext k; simp [hiff k]]
    let f : Fin (n / 2) → Fin n := fun j ↦ ⟨(n + 1) / 2 + j.1, by have := j.2; omega⟩
    have himg : Finset.univ.image f = Finset.univ.filter fun k : Fin n ↦ (n + 1) / 2 ≤ k.1 := by
      ext k; have hklt := k.2
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨by rintro ⟨j, rfl⟩; dsimp [f]; omega,
        fun hk ↦ ⟨⟨k.1 - (n + 1) / 2, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩⟩
    rw [← himg, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))), Finset.card_univ, Fintype.card_fin]
  rw [hcount, hcard, maxMatchingSize_pathGraph]; exact ⟨rfl, rfl⟩

/-- Explicit $n = 4$ spectrum and negative index $\nu_-(R_4) = 2 = \mu(P_4)$ (Example 4.1). -/
theorem negEigenvalueCount_reflectingWalkMatrix_four :
    reflectingWalkEigval 4 0 = 1 ∧ reflectingWalkEigval 4 1 = 1 / 2 ∧
      reflectingWalkEigval 4 2 = -1 / 2 ∧ reflectingWalkEigval 4 3 = -1 ∧
      negEigenvalueCount (reflectingWalkMatrix 4) = 2 := by
  have ha1 : reflectingWalkAngle 4 1 = Real.pi / 3 := by
    simp only [reflectingWalkAngle_def, Fin.val_one, Nat.cast_one, Nat.cast_ofNat]; ring
  have ha2 : reflectingWalkAngle 4 2 = Real.pi - Real.pi / 3 := by
    simp only [reflectingWalkAngle_def, Fin.val_two, Nat.cast_ofNat]; ring
  have ha3 : reflectingWalkAngle 4 3 = Real.pi := by simp only [reflectingWalkAngle_def]; norm_num
  refine ⟨by simp [reflectingWalkEigval_def, reflectingWalkAngle_def],
    by rw [reflectingWalkEigval_def, ha1, Real.cos_pi_div_three],
    by rw [reflectingWalkEigval_def, ha2, Real.cos_pi_sub, Real.cos_pi_div_three]; ring,
    by rw [reflectingWalkEigval_def, ha3, Real.cos_pi],
    (negEigenvalueCount_reflectingWalkMatrix (by decide)).1⟩

/-- Reducible block-diagonal sharpness witness (Example 4.2): direct sum of $\lfloor n/2 \rfloor$
copies of $R_2 = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$, plus a
$1 \times 1$ block $(1)$ when $n$ is odd. -/
@[expose] def reducibleSharpnessMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if (i.1 % 2 = 0 ∧ j.1 = i.1 + 1) ∨ (j.1 % 2 = 0 ∧ i.1 = j.1 + 1) ∨
        (n % 2 = 1 ∧ i.1 + 1 = n ∧ j.1 + 1 = n) then 1
    else 0

theorem reducibleSharpnessMatrix_def (n : ℕ) :
    reducibleSharpnessMatrix n = Matrix.of fun i j : Fin n ↦
      if (i.1 % 2 = 0 ∧ j.1 = i.1 + 1) ∨ (j.1 % 2 = 0 ∧ i.1 = j.1 + 1) ∨
          (n % 2 = 1 ∧ i.1 + 1 = n ∧ j.1 + 1 = n) then 1 else 0 := rfl

@[simp, grind =]
theorem reducibleSharpnessMatrix_apply (n : ℕ) (i j : Fin n) :
    reducibleSharpnessMatrix n i j =
      if (i.1 % 2 = 0 ∧ j.1 = i.1 + 1) ∨ (j.1 % 2 = 0 ∧ i.1 = j.1 + 1) ∨
          (n % 2 = 1 ∧ i.1 + 1 = n ∧ j.1 + 1 = n) then 1
      else 0 := rfl

private lemma reducibleSharpnessMatrix_eq_zero {n : ℕ} {i j : Fin n}
    (h : ¬((i.1 % 2 = 0 ∧ j.1 = i.1 + 1) ∨ (j.1 % 2 = 0 ∧ i.1 = j.1 + 1) ∨
      (n % 2 = 1 ∧ i.1 + 1 = n ∧ j.1 + 1 = n))) :
    reducibleSharpnessMatrix n i j = 0 := by
  rw [reducibleSharpnessMatrix_apply, ite_eq_right_iff]; exact fun hp ↦ (h hp).elim

/-- `reducibleSharpnessMatrix n` is row-stochastic for every `n : ℕ`. -/
theorem reducibleSharpnessMatrix_mem_rowStochastic (n : ℕ) :
    reducibleSharpnessMatrix n ∈ Matrix.rowStochastic ℝ (Fin n) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ by simp only [reducibleSharpnessMatrix_apply]; split_ifs <;> norm_num,
    fun i ↦ ?_⟩
  have hi := i.2
  by_cases hi_even : i.1 % 2 = 0
  · by_cases hi_next : i.1 + 1 < n
    · refine (Finset.sum_eq_single (⟨i.1 + 1, hi_next⟩ : Fin n) (fun j _ hne ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
      · have hj := j.2; have hne' : j.1 ≠ i.1 + 1 := fun h ↦ hne (Fin.ext h)
        exact reducibleSharpnessMatrix_eq_zero (by rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩) <;> omega)
      · rw [reducibleSharpnessMatrix_apply, ite_eq_left_iff]
        exact fun h ↦ (h (Or.inl ⟨hi_even, rfl⟩)).elim
    · refine (Finset.sum_eq_single i (fun j _ hne ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
      · have hj := j.2; have hne' : j.1 ≠ i.1 := fun h ↦ hne (Fin.ext h)
        exact reducibleSharpnessMatrix_eq_zero (by rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩) <;> omega)
      · rw [reducibleSharpnessMatrix_apply, ite_eq_left_iff]
        exact fun h ↦ (h (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))).elim
  · refine (Finset.sum_eq_single (⟨i.1 - 1, by omega⟩ : Fin n) (fun j _ hne ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
    · have hj := j.2; have hne' : j.1 ≠ i.1 - 1 := fun h ↦ hne (Fin.ext h)
      exact reducibleSharpnessMatrix_eq_zero (by rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩) <;> omega)
    · rw [reducibleSharpnessMatrix_apply, ite_eq_left_iff]
      exact fun h ↦ (h (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩))).elim

/-- `reducibleSharpnessMatrix n` is tridiagonal for every `n : ℕ`. -/
theorem reducibleSharpnessMatrix_isTridiagonal (n : ℕ) :
    (reducibleSharpnessMatrix n).IsTridiagonal := by
  intro i j hfar; have hi := i.2; have hj := j.2
  exact reducibleSharpnessMatrix_eq_zero (by rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩) <;> omega)

private lemma negEigenvalueCount_reducibleSharpnessMatrix_two :
    negEigenvalueCount (reducibleSharpnessMatrix 2) = 1 := by
  have hchar : (reducibleSharpnessMatrix 2).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) := by
    rw [Matrix.charpoly_fin_two]
    simp [Matrix.trace, Matrix.det_fin_two, reducibleSharpnessMatrix_apply]; ring
  rw [negEigenvalueCount_def, hchar,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp only [Multiset.filter_add, Multiset.filter_singleton, Multiset.card_add]
  split_ifs <;> simp_all; linarith

/-- **Reducible sharpness witness** (Example 4.2): for every `n : ℕ`,
`negEigenvalueCount (reducibleSharpnessMatrix n) = n / 2`. -/
theorem negEigenvalueCount_reducibleSharpnessMatrix (n : ℕ) :
    negEigenvalueCount (reducibleSharpnessMatrix n) = n / 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      have h0 : (reducibleSharpnessMatrix 0).charpoly = 1 := by
        rw [Matrix.charpoly, Matrix.det_isEmpty]
      rw [negEigenvalueCount_def, h0, Polynomial.roots_one]; rfl
    | 1 =>
      have hchar : (reducibleSharpnessMatrix 1).charpoly = Polynomial.X - Polynomial.C (1 : ℝ) := by
        rw [Matrix.charpoly, Matrix.det_fin_one]; simp [reducibleSharpnessMatrix_apply]
      rw [negEigenvalueCount_def, hchar, Polynomial.roots_X_sub_C]; norm_num
    | m + 2 =>
      let e : Fin 2 ⊕ Fin m ≃ Fin (m + 2) := finSumFinEquiv.trans (finCongr (Nat.add_comm 2 m))
      have hblock : (reducibleSharpnessMatrix (m + 2)).submatrix e e =
          Matrix.fromBlocks (reducibleSharpnessMatrix 2) 0 0 (reducibleSharpnessMatrix m) := by
        ext (a | a) (b | b)
        · fin_cases a <;> fin_cases b <;>
            simp [Matrix.submatrix_apply, reducibleSharpnessMatrix_apply, e]; omega
        · fin_cases a <;> simp [Matrix.submatrix_apply, reducibleSharpnessMatrix_apply, e]; omega
        · fin_cases b <;> simp [Matrix.submatrix_apply, reducibleSharpnessMatrix_apply, e]; omega
        · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
            reducibleSharpnessMatrix_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_right,
            finCongr_apply, Fin.val_cast, Fin.val_natAdd,
            show ((2 + a.1) % 2 = 0 ∧ 2 + b.1 = 2 + a.1 + 1 ∨
              (2 + b.1) % 2 = 0 ∧ 2 + a.1 = 2 + b.1 + 1 ∨
              (m + 2) % 2 = 1 ∧ 2 + a.1 + 1 = m + 2 ∧ 2 + b.1 + 1 = m + 2) ↔
            (a.1 % 2 = 0 ∧ b.1 = a.1 + 1 ∨ b.1 % 2 = 0 ∧ a.1 = b.1 + 1 ∨
              m % 2 = 1 ∧ a.1 + 1 = m ∧ b.1 + 1 = m) by omega]
      rw [← negEigenvalueCount_submatrix_equiv_self e (reducibleSharpnessMatrix (m + 2)), hblock,
        negEigenvalueCount_fromBlocks_zero₂₁, negEigenvalueCount_reducibleSharpnessMatrix_two,
        ih m (by omega)]; omega

private lemma one_le_maxMatchingSize_of_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) : 1 ≤ G.maxMatchingSize := by
  let M : Finset (Sym2 V) := {s(u, v)}
  have hM : G.IsMatchingSet (M : Set (Sym2 V)) := by
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · rw [Finset.coe_singleton, Set.mem_singleton_iff] at he; subst he
      exact G.mem_edgeSet.mpr huv
    · rw [Finset.coe_singleton, Set.mem_singleton_iff] at he₁ he₂
      exact (hne (he₁.trans he₂.symm)).elim
  simpa [M] using hM.card_le_maxMatchingSize

/-- The star graph $K_{1, n-1}$ on `Fin n` centered at vertex `0` (Remark 4.3). -/
@[expose] def starGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.1 = 0 ∧ j.1 ≠ 0) ∨ (j.1 = 0 ∧ i.1 ≠ 0)
  symm := ⟨fun _ _ hor ↦ hor.symm⟩
  loopless := ⟨fun _ hor ↦ by omega⟩

theorem starGraph_def (n : ℕ) (i j : Fin n) :
    (starGraph n).Adj i j ↔ (i.1 = 0 ∧ j.1 ≠ 0) ∨ (j.1 = 0 ∧ i.1 ≠ 0) := Iff.rfl

@[simp, grind =]
theorem starGraph_adj {n : ℕ} {i j : Fin n} :
    (starGraph n).Adj i j ↔ (i.1 = 0 ∧ j.1 ≠ 0) ∨ (j.1 = 0 ∧ i.1 ≠ 0) := Iff.rfl

/-- Every star graph `starGraph n` is bipartite. -/
theorem isBipartite_starGraph (n : ℕ) : (starGraph n).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun i ↦ if i.1 = 0 then (0 : Fin 2) else 1) fun {i j} hadj heq ↦ by
    simp only [starGraph_adj] at hadj; split_ifs at heq with hi hj hj <;> simp at heq <;> omega⟩

/-- For `2 ≤ n`, the matching number `(starGraph n).maxMatchingSize` equals `1` (Remark 4.3). -/
theorem maxMatchingSize_starGraph {n : ℕ} (hn : 2 ≤ n) : (starGraph n).maxMatchingSize = 1 := by
  refine le_antisymm ?_ (one_le_maxMatchingSize_of_adj
    (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩) (Or.inl ⟨rfl, Nat.one_ne_zero⟩))
  refine SimpleGraph.maxMatchingSize_le_iff.mpr fun M hM ↦ ?_
  by_contra! hgt
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hgt
  have h0_mem : ∀ e ∈ M, (⟨0, by omega⟩ : Fin n) ∈ e := by
    intro e he; induction e using Sym2.ind with | _ u v =>
    rcases starGraph_adj.mp ((starGraph n).mem_edgeSet.mp (hM.1 he)) with ⟨hu0, _⟩ | ⟨hv0, _⟩
    · exact Sym2.mem_iff.mpr (Or.inl (Fin.ext hu0.symm))
    · exact Sym2.mem_iff.mpr (Or.inr (Fin.ext hv0.symm))
  exact Set.disjoint_left.mp (hM.2 he₁ he₂ hne) (h0_mem e₁ he₁) (h0_mem e₂ he₂)

/-- **Reversible chains on the star graph** (Remark 4.3): for `2 ≤ n`, any reversible Markov
chain whose off-diagonal support is contained in `starGraph n` has `negEigenvalueCount P ≤ 1`
and at least `n - 1` nonnegative eigenvalues. -/
theorem reversible_starGraph_negEigenvalueCount_le_one {n : ℕ} (hn : 2 ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin n))
    (hπ : IsPosProbVec π) (hrev : IsReversibleWith P π)
    (hsupp : offDiagSupportGraph P ≤ starGraph n) :
    HasRealSpectrum P ∧ negEigenvalueCount P ≤ 1 ∧ n - 1 ≤ nonnegEigenvalueCount P := by
  have hmain := reversible_bipartite_negEigenvalueCount_le_fin hP hπ hrev hsupp
    (isBipartite_starGraph n)
  rwa [maxMatchingSize_starGraph hn] at hmain

/-- Every diagonal matrix with nonnegative entries has zero negative eigenvalues (Remark 4.3). -/
theorem negEigenvalueCount_diagonal_nonneg_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : ∀ i, 0 ≤ d i) : negEigenvalueCount (Matrix.diagonal d) = 0 := by
  have hroots : (Matrix.diagonal d).charpoly.roots = Finset.univ.val.map d := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp [Polynomial.roots_X_sub_C]
  have hfilt : (Finset.univ.val.map d).filter (· < 0) = 0 := by
    rw [Multiset.filter_map]
    exact Multiset.map_eq_zero.mpr (Multiset.filter_eq_nil.mpr fun i _ ↦ not_lt.mpr (hd i))
  rw [negEigenvalueCount_def, hroots, hfilt, Multiset.card_zero]

/-! ### 2. Necessity of Bipartiteness (Subsection 4.2) -/

/-- Transition matrix $P$ of the simple random walk on the triangle $K_3$ (Subsection 4.2):
$0$ on the diagonal and $1/2$ off the diagonal. -/
@[expose] noncomputable def triangleWalkMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1 / 2

theorem triangleWalkMatrix_def :
    triangleWalkMatrix = Matrix.of fun i j : Fin 3 ↦ if i = j then 0 else 1 / 2 := rfl

@[simp, grind =]
theorem triangleWalkMatrix_apply (i j : Fin 3) :
    triangleWalkMatrix i j = if i = j then 0 else 1 / 2 := rfl

/-- `triangleWalkMatrix` is symmetric. -/
theorem triangleWalkMatrix_isSymm : triangleWalkMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `triangleWalkMatrix` is row-stochastic. -/
theorem triangleWalkMatrix_mem_rowStochastic :
    triangleWalkMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [triangleWalkMatrix_apply]
  · fin_cases i <;> simp [Fin.sum_univ_three, triangleWalkMatrix_apply] <;> norm_num

/-- `triangleWalkMatrix` is supported on the complete graph `⊤ : SimpleGraph (Fin 3)` ($K_3$). -/
theorem isSupportedOnGraph_triangleWalkMatrix_top :
    IsSupportedOnGraph triangleWalkMatrix (⊤ : SimpleGraph (Fin 3)) := by
  rw [isSupportedOnGraph_iff]; exact fun _ _ hij hnadj ↦ (hnadj hij).elim

/-- The matching number $\mu(K_3)$ of the triangle equals `1`. -/
theorem maxMatchingSize_top_fin_three : (⊤ : SimpleGraph (Fin 3)).maxMatchingSize = 1 := by
  refine le_antisymm ?_ (one_le_maxMatchingSize_of_adj (u := (0 : Fin 3)) (v := 1) (by decide))
  have h2 := (⊤ : SimpleGraph (Fin 3)).two_mul_maxMatchingSize_le_card
  rw [Fintype.card_fin] at h2; omega

/-- Characteristic polynomial $\det(XI - P) = (X - 1)(X + 1/2)^2$ of `triangleWalkMatrix`. -/
theorem charpoly_triangleWalkMatrix :
    triangleWalkMatrix.charpoly =
      (Polynomial.X - 1) * (Polynomial.X + Polynomial.C (1 / 2)) ^ 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, triangleWalkMatrix_apply,
    ↓reduceIte, (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
    (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2),
    (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1),
    sub_zero, zero_sub, map_zero]
  have h2C : 2 * Polynomial.C (1 / 2 : ℝ) = 1 := by
    rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num
  linear_combination -(Polynomial.X + Polynomial.C (1 / 2)) ^ 2 * h2C

/-- **Necessity of bipartiteness** (Subsection 4.2): `negEigenvalueCount triangleWalkMatrix = 2`,
strictly exceeding `(⊤ : SimpleGraph (Fin 3)).maxMatchingSize = 1`. -/
theorem negEigenvalueCount_triangleWalkMatrix : negEigenvalueCount triangleWalkMatrix = 2 := by
  have hfac : triangleWalkMatrix.charpoly = (Polynomial.X - Polynomial.C (1 : ℝ)) *
      ((Polynomial.X - Polynomial.C (-1 / 2)) * (Polynomial.X - Polynomial.C (-1 / 2))) := by
    rw [charpoly_triangleWalkMatrix, sq, show (-1 : ℝ) / 2 = -(1 / 2) by norm_num,
      Polynomial.C_neg, Polynomial.C_1, sub_neg_eq_add]
  have hne := mul_ne_zero (Polynomial.X_sub_C_ne_zero (1 : ℝ))
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero (-1 / 2)) (Polynomial.X_sub_C_ne_zero (-1 / 2)))
  rw [negEigenvalueCount_def, hfac, Polynomial.roots_mul hne,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp [Multiset.filter_singleton, show ¬ ((1 : ℝ) < 0) by norm_num,
    show (-1 : ℝ) / 2 < 0 by norm_num]

/-! ### 3. Odd-Cycle Transversal Extension (Subsection 4.3) -/

/-- **Principal submatrix negative-index inequality** (Subsection 4.3, Cauchy interlacing):
deleting the rows and columns indexed by `U` removes at most `U.card` negative eigenvalues, so
$\nu_-(S) \le \nu_-(S[V \setminus U]) + |U|$. -/
theorem negEigenvalueCount_submatrix_compl_ge {V : Type*} [Fintype V] [DecidableEq V]
    {S : Matrix V V ℝ} (hS : S.IsSymm) (U : Finset V) :
    negEigenvalueCount S ≤
      negEigenvalueCount (S.submatrix (Subtype.val : {v : V // v ∉ U} → V) Subtype.val) +
        U.card := by
  let W := {v : V // v ∉ U}; let emb : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let SW : Matrix W W ℝ := S.submatrix emb emb
  have hH : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS
  have hHW : SW.IsHermitian := hH.submatrix emb
  let n := Fintype.card V; let m := Fintype.card W
  have hmn : m ≤ n := Fintype.card_le_of_embedding emb
  have hcard_sum : m + U.card = n := by
    have : m = n - U.card := by simp [m, n, W]
    have : U.card ≤ n := Finset.card_le_univ U; omega
  rw [negEigenvalueCount_eq_card_eigenvalues₀ hH]
  change (Finset.univ.filter fun j : Fin n ↦ hH.eigenvalues₀ j < 0).card ≤
    negEigenvalueCount SW + U.card
  rw [negEigenvalueCount_eq_card_eigenvalues₀ hHW]
  let negS : Finset (Fin n) := Finset.univ.filter fun j ↦ hH.eigenvalues₀ j < 0
  let negSW : Finset (Fin m) := Finset.univ.filter fun i ↦ hHW.eigenvalues₀ i < 0
  change negS.card ≤ negSW.card + U.card
  have hsub_union : negS ⊆
      (negS.filter fun j : Fin n ↦ j.1 < m) ∪ (Finset.univ.filter fun j : Fin n ↦ m ≤ j.1) := by
    intro j hj; by_cases hjm : j.1 < m
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hjm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_lt.mp hjm⟩)
  have hpart1 : (negS.filter fun j : Fin n ↦ j.1 < m).card ≤ negSW.card := by
    by_cases hm0 : m = 0
    · rw [show (negS.filter fun j : Fin n ↦ j.1 < m) = ∅ by ext j; simp [hm0], Finset.card_empty]
      exact Nat.zero_le _
    · refine Finset.card_le_card_of_injOn
        (fun j : Fin n ↦ (⟨min j.1 (m - 1), by omega⟩ : Fin m)) ?_ ?_
      · intro j hj; obtain ⟨hjS, hjm⟩ := Finset.mem_filter.mp hj
        have hmin : (⟨min j.1 (m - 1), by omega⟩ : Fin m) = ⟨j.1, hjm⟩ := Fin.ext (by dsimp; omega)
        dsimp only; rw [hmin]
        have hinter : hHW.eigenvalues₀ ⟨j.1, hjm⟩ ≤ hH.eigenvalues₀ j := by
          simpa [Fin.castLE] using hH.eigenvalues₀_submatrix_le emb ⟨j.1, hjm⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hinter.trans_lt (Finset.mem_filter.mp hjS).2⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have hjm₁ := (Finset.mem_filter.mp hj₁).2; have hjm₂ := (Finset.mem_filter.mp hj₂).2
        have hval := congrArg Fin.val heq; dsimp at hval; exact Fin.ext (by omega)
  have hpart2 : (Finset.univ.filter fun j : Fin n ↦ m ≤ j.1).card ≤ U.card := by
    by_cases hU0 : U.card = 0
    · rw [show (Finset.univ.filter fun j : Fin n ↦ m ≤ j.1) = ∅ by
        ext j; have := j.2; simp; omega, Finset.card_empty]; exact Nat.zero_le _
    · rw [← Fintype.card_fin U.card]
      refine Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin U.card)))
        (fun j : Fin n ↦ (⟨min (j.1 - m) (U.card - 1), by omega⟩ : Fin U.card))
        (fun _ _ ↦ Finset.mem_univ _) fun j₁ hj₁ j₂ hj₂ heq ↦ ?_
      have hjlt₁ := j₁.2; have hjlt₂ := j₂.2
      have hm₁ := (Finset.mem_filter.mp hj₁).2; have hm₂ := (Finset.mem_filter.mp hj₂).2
      have hval := congrArg Fin.val heq; dsimp at hval; exact Fin.ext (by omega)
  have hunion_le := (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _); omega

/-- **Odd-cycle transversal inertia bound** (Subsection 4.3):
if `S` is a real symmetric matrix supported on a finite graph `G` with nonnegative diagonal
entries and `G - U` is bipartite, then $\nu_-(S) \le |U| + \mu(G - U)$. -/
theorem negEigenvalueCount_le_card_add_maxMatchingSize_of_induce_isBipartite
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Matrix V V ℝ}
    (hS_symm : S.IsSymm) (hS_supp : IsSupportedOnGraph S G) (hS_diag : ∀ i, 0 ≤ S i i)
    (U : Finset V) (hGU : (G.induce {v : V | v ∉ U}).IsBipartite) :
    negEigenvalueCount S ≤ U.card + (G.induce {v : V | v ∉ U}).maxMatchingSize := by
  have hSW_supp : IsSupportedOnGraph (S.submatrix (Subtype.val : {v : V // v ∉ U} → V) Subtype.val)
      (G.induce {v : V | v ∉ U}) := by
    rw [isSupportedOnGraph_iff]
    exact fun x y hxy hnadj ↦ (isSupportedOnGraph_iff.mp hS_supp) x.1 y.1
      (Subtype.val_injective.ne hxy) hnadj
  have hsub := negEigenvalueCount_le_maxMatchingSize_of_isBipartite hGU (hS_symm.submatrix _)
    hSW_supp (fun x ↦ hS_diag x.1)
  have hinter := negEigenvalueCount_submatrix_compl_ge hS_symm U; omega

/-- The bowtie graph on `Fin 5` formed by two triangles `{0, 1, 2}` and `{0, 3, 4}` sharing the
central vertex `0` (Subsection 4.3). -/
@[expose] def bowtieGraph : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧
    ((i.1 ≤ 2 ∧ j.1 ≤ 2) ∨
      ((i.1 = 0 ∨ i.1 = 3 ∨ i.1 = 4) ∧ (j.1 = 0 ∨ j.1 = 3 ∨ j.1 = 4)))
  symm := ⟨fun _ _ ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

instance instDecidableRelBowtieGraphAdj : DecidableRel bowtieGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧
    ((i.1 ≤ 2 ∧ j.1 ≤ 2) ∨
      ((i.1 = 0 ∨ i.1 = 3 ∨ i.1 = 4) ∧ (j.1 = 0 ∨ j.1 = 3 ∨ j.1 = 4)))))

theorem bowtieGraph_def (i j : Fin 5) : bowtieGraph.Adj i j ↔ i ≠ j ∧
    ((i.1 ≤ 2 ∧ j.1 ≤ 2) ∨ ((i.1 = 0 ∨ i.1 = 3 ∨ i.1 = 4) ∧ (j.1 = 0 ∨ j.1 = 3 ∨ j.1 = 4))) :=
  Iff.rfl

@[simp, grind =]
theorem bowtieGraph_adj {i j : Fin 5} :
    bowtieGraph.Adj i j ↔ i ≠ j ∧
      ((i.1 ≤ 2 ∧ j.1 ≤ 2) ∨
        ((i.1 = 0 ∨ i.1 = 3 ∨ i.1 = 4) ∧ (j.1 = 0 ∨ j.1 = 3 ∨ j.1 = 4))) := Iff.rfl

/-- Adjacency matrix $S$ of the bowtie graph `bowtieGraph` over `ℝ` (Subsection 4.3). -/
@[expose] def bowtieAdjMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    if i ≠ j ∧ ((i.1 ≤ 2 ∧ j.1 ≤ 2) ∨
      ((i.1 = 0 ∨ i.1 = 3 ∨ i.1 = 4) ∧ (j.1 = 0 ∨ j.1 = 3 ∨ j.1 = 4))) then 1 else 0

theorem bowtieAdjMatrix_def : bowtieAdjMatrix = bowtieGraph.adjMatrix ℝ := by
  ext i j; by_cases h : bowtieGraph.Adj i j <;> simp [bowtieAdjMatrix, SimpleGraph.adjMatrix_apply]

@[simp, grind =]
theorem bowtieAdjMatrix_apply (i j : Fin 5) :
    bowtieAdjMatrix i j =
      if i ≠ j ∧ ((i.1 ≤ 2 ∧ j.1 ≤ 2) ∨
        ((i.1 = 0 ∨ i.1 = 3 ∨ i.1 = 4) ∧ (j.1 = 0 ∨ j.1 = 3 ∨ j.1 = 4))) then 1 else 0 := rfl

/-- `bowtieAdjMatrix` is symmetric. -/
theorem bowtieAdjMatrix_isSymm : bowtieAdjMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `bowtieAdjMatrix` is supported on `bowtieGraph`. -/
theorem isSupportedOnGraph_bowtieAdjMatrix : IsSupportedOnGraph bowtieAdjMatrix bowtieGraph := by
  rw [isSupportedOnGraph_iff]; intro i j _ hnadj
  rw [bowtieAdjMatrix_apply, ite_eq_right_iff]; exact fun h ↦ (hnadj h).elim

/-- `bowtieAdjMatrix` has nonnegative diagonal entries. -/
theorem bowtieAdjMatrix_diag_nonneg (i : Fin 5) : 0 ≤ bowtieAdjMatrix i i := by
  simp [bowtieAdjMatrix_apply]

/-- Deleting the central vertex `0` from `bowtieGraph` leaves a bipartite graph (two disjoint
edges `{1, 2}` and `{3, 4}`). -/
theorem isBipartite_bowtieGraph_delete_zero :
    (bowtieGraph.induce {v : Fin 5 | v ∉ ({0} : Finset (Fin 5))}).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun v ↦ ⟨v.1.1 % 2, Nat.mod_lt _ (by decide)⟩) fun {u v} hadj heq ↦ ?_⟩
  rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
  have hmod : u.1 % 2 = v.1 % 2 := congrArg Fin.val heq
  simp only [Finset.mem_singleton, Set.mem_ofPred_eq] at hu hv
  simp only [SimpleGraph.comap_adj, bowtieGraph_adj] at hadj
  fin_cases u <;> fin_cases v <;> simp at hu hv hadj hmod

/-- The matching number of `bowtieGraph - {0}` equals `2`. -/
theorem maxMatchingSize_bowtieGraph_delete_zero :
    (bowtieGraph.induce {v : Fin 5 | v ∉ ({0} : Finset (Fin 5))}).maxMatchingSize = 2 := by
  let V' := {v : Fin 5 | v ∉ ({0} : Finset (Fin 5))}
  let H := bowtieGraph.induce V'
  change H.maxMatchingSize = 2
  refine le_antisymm ?_ ?_
  · have h2 := H.two_mul_maxMatchingSize_le_card
    have hcard : Fintype.card V' = 4 := by decide
    rw [hcard] at h2; omega
  · let v₁ : V' := ⟨1, by decide⟩; let v₂ : V' := ⟨2, by decide⟩
    let v₃ : V' := ⟨3, by decide⟩; let v₄ : V' := ⟨4, by decide⟩
    let M : Finset (Sym2 V') := {s(v₁, v₂), s(v₃, v₄)}
    have hdisj : Disjoint (s(v₁, v₂) : Set V') (s(v₃, v₄) : Set V') := by
      rw [Sym2.coe_mk, Sym2.coe_mk, Set.disjoint_insert_left, Set.disjoint_singleton_left]
      refine ⟨?_, ?_⟩ <;> simp [v₁, v₂, v₃, v₄]
    have hM : H.IsMatchingSet (M : Set (Sym2 V')) := by
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      · simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he
        rcases he with rfl | rfl <;>
          exact H.mem_edgeSet.mpr (by simp [H, bowtieGraph_adj, v₁, v₂, v₃, v₄])
      · simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he₁ he₂
        rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
        · exact (hne rfl).elim
        · exact hdisj
        · exact hdisj.symm
        · exact (hne rfl).elim
    have hcardM : M.card = 2 := Finset.card_pair fun heq ↦
      Set.disjoint_left.mp hdisj (Sym2.mem_mk_left v₁ v₂) (heq ▸ Sym2.mem_mk_left v₁ v₂)
    simpa [hcardM] using hM.card_le_maxMatchingSize

private def bowtieAdjMatrixInt : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦ if i ≠ j ∧ ((i.1 ≤ 2 ∧ j.1 ≤ 2) ∨
    ((i.1 = 0 ∨ i.1 = 3 ∨ i.1 = 4) ∧ (j.1 = 0 ∨ j.1 = 3 ∨ j.1 = 4))) then 1 else 0

private lemma det_sub_bowtieAdjMatrixInt (k : ℤ) :
    (Matrix.scalar (Fin 5) k - bowtieAdjMatrixInt).det =
      (k + 1) ^ 2 * (k - 1) * (k ^ 2 - k - 4) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_five, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Fin.sum_univ_one, Matrix.det_isEmpty, Matrix.submatrix_apply,
    Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, bowtieAdjMatrixInt,
    Matrix.of_apply]
  norm_num [Fin.succAbove]; ring

private lemma bowtieAdjMatrix_eval_int (k : ℤ) :
    bowtieAdjMatrix.charpoly.eval (k : ℝ) =
      (((k + 1) ^ 2 * (k - 1) * (k ^ 2 - k - 4) : ℤ) : ℝ) := by
  have hmap : Matrix.scalar (Fin 5) (k : ℝ) - bowtieAdjMatrix =
      (Matrix.scalar (Fin 5) k - bowtieAdjMatrixInt).map Int.cast := by
    ext i j; simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, bowtieAdjMatrix_apply, bowtieAdjMatrixInt, Matrix.of_apply]
    split_ifs <;> simp
  rw [Matrix.eval_charpoly, hmap, ← Int.cast_det, det_sub_bowtieAdjMatrixInt]

/-- Characteristic polynomial $\det(XI - S) = (X + 1)^2 (X - 1) (X^2 - X - 4)$ of
`bowtieAdjMatrix` (Subsection 4.3). -/
theorem charpoly_bowtieAdjMatrix :
    bowtieAdjMatrix.charpoly =
      (Polynomial.X + 1) ^ 2 * (Polynomial.X - 1) *
        (Polynomial.X ^ 2 - Polynomial.X - Polynomial.C 4) := by
  let p := bowtieAdjMatrix.charpoly
  let q : ℝ[X] := (Polynomial.X + 1) ^ 2 * (Polynomial.X - 1) *
    (Polynomial.X ^ 2 - Polynomial.X - Polynomial.C 4)
  change p = q; by_contra hne; have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℤ := {-2, -1, 0, 1, 2}
  have hdvd : (∏ k ∈ S, (Polynomial.X - Polynomial.C (k : ℝ))) ∣ (p - q) :=
    Finset.prod_dvd_of_coprime
      (fun k₁ _ k₂ _ hne' ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (IsUnit.mk0 _ (sub_ne_zero.mpr (Int.cast_injective.ne hne'))))
      (fun k hk ↦ Polynomial.dvd_iff_isRoot.mpr (by
        rw [Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero, bowtieAdjMatrix_eval_int]
        fin_cases hk <;> norm_num [q]))
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hsub_ne
  have hdeg_prod : (∏ k ∈ S, (Polynomial.X - Polynomial.C (k : ℝ))).natDegree = 5 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]; decide
  have hp_deg : p.natDegree = 5 := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hq_deg : q.natDegree = 5 := by dsimp [q]; compute_degree!
  have hq_monic : q.Monic :=
    (((Polynomial.monic_X_add_C 1).pow 2).mul (Polynomial.monic_X_sub_C 1)).mul (by monicity!)
  have hcoeff5 : (p - q).coeff 5 = 0 := by
    rw [Polynomial.coeff_sub, show (5 : ℕ) = p.natDegree from hp_deg.symm,
      (Matrix.charpoly_monic _).coeff_natDegree,
      show p.natDegree = q.natDegree from hp_deg.trans hq_deg.symm, hq_monic.coeff_natDegree,
      sub_self]
  have hdeg_lt : (p - q).natDegree < 5 := by
    refine lt_of_le_of_ne ((Polynomial.natDegree_sub_le p q).trans (max_le hp_deg.le hq_deg.le)) ?_
    intro h5
    have hnz : (p - q).coeff 5 ≠ 0 := by
      simpa [Polynomial.leadingCoeff, h5] using Polynomial.leadingCoeff_ne_zero.mpr hsub_ne
    exact hnz hcoeff5
  omega

/-- **Sharpness of the odd-cycle transversal inertia bound** (Subsection 4.3):
`negEigenvalueCount bowtieAdjMatrix = 3`, attaining `({0} : Finset (Fin 5)).card +
(bowtieGraph - {0}).maxMatchingSize`. -/
theorem negEigenvalueCount_bowtieAdjMatrix : negEigenvalueCount bowtieAdjMatrix = 3 := by
  refine le_antisymm ?_ ?_
  · have hbound := negEigenvalueCount_le_card_add_maxMatchingSize_of_induce_isBipartite
      bowtieAdjMatrix_isSymm isSupportedOnGraph_bowtieAdjMatrix bowtieAdjMatrix_diag_nonneg
      ({0} : Finset (Fin 5)) isBipartite_bowtieGraph_delete_zero
    rw [Finset.card_singleton, maxMatchingSize_bowtieGraph_delete_zero] at hbound; omega
  · let r₁ : ℝ := (1 + Real.sqrt 17) / 2; let r₂ : ℝ := (1 - Real.sqrt 17) / 2
    have hsq17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    have hquad : Polynomial.X ^ 2 - Polynomial.X - Polynomial.C (4 : ℝ) =
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
      have hsum : Polynomial.C r₁ + Polynomial.C r₂ = (1 : ℝ[X]) := by
        rw [← Polynomial.C_add]; dsimp [r₁, r₂]; ring_nf; exact Polynomial.C_1
      have hprod : Polynomial.C r₁ * Polynomial.C r₂ = -Polynomial.C (4 : ℝ) := by
        rw [← Polynomial.C_mul, ← Polynomial.C_neg]; congr 1; dsimp [r₁, r₂]
        linear_combination -(1 / 4 : ℝ) * hsq17
      linear_combination Polynomial.X * hsum - hprod
    have hfac : bowtieAdjMatrix.charpoly =
        ((Polynomial.X - Polynomial.C (-1)) * (Polynomial.X - Polynomial.C (-1))) *
          ((Polynomial.X - Polynomial.C 1) *
            ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂))) := by
      rw [charpoly_bowtieAdjMatrix, hquad, sq]
      simp only [Polynomial.C_neg, Polynomial.C_1, sub_neg_eq_add]; ring
    have hne₁ := mul_ne_zero (Polynomial.X_sub_C_ne_zero (-1 : ℝ)) (Polynomial.X_sub_C_ne_zero (-1))
    have hne₂ := mul_ne_zero (Polynomial.X_sub_C_ne_zero (1 : ℝ))
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero r₁) (Polynomial.X_sub_C_ne_zero r₂))
    have hroots : bowtieAdjMatrix.charpoly.roots =
        ({-1} : Multiset ℝ) + {-1} + ({1} + ({r₁} + {r₂})) := by
      rw [hfac, Polynomial.roots_mul (mul_ne_zero hne₁ hne₂), Polynomial.roots_mul hne₁,
        Polynomial.roots_mul hne₂, Polynomial.roots_mul (mul_ne_zero
          (Polynomial.X_sub_C_ne_zero r₁) (Polynomial.X_sub_C_ne_zero r₂))]
      simp only [Polynomial.roots_X_sub_C]
    have hr₁ : ¬ r₁ < 0 := not_lt.mpr (by dsimp [r₁]; positivity)
    have hr₂ : r₂ < 0 := by dsimp [r₂]; nlinarith [hsq17, Real.sqrt_nonneg 17]
    rw [negEigenvalueCount_def, hroots]; simp [hr₁, Multiset.filter_singleton, hr₂]

end Papers.arxiv_2606_21122
