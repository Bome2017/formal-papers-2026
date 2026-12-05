module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj,
   "Distributional Quantum Query Complexity", arXiv:2610.06835,
   https://arxiv.org/abs/2610.06835. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06835.DistAdversary
public import Papers.arxiv_2610_06835.QuantumChannels

/-!
# Direct Sum for the Distributional Adversary Measure (Section 5.3)

This file formalizes Section 5.3 of *Distributional Quantum Query Complexity*
(Ben-David & Ebtehaj, arXiv:2610.06835):

- Product distributions (`prodProbDist`), product search problems (`prodSearchProblem`), and
  product query encodings (`prodInp`).
- `direct_sum_lower_bound` (`prop:direct-sum-lower-bound`):
  `k * Adv_ε^μ(f) ≤ Adv_ε^{μ^{⊗ k}}(f^{⊗ k})`.
- `direct_sum_upper_bound` (`prop:direct-sum-upper-bound`):
  `Adv_ε^{μ^{⊗ k}}(f^{⊗ k}) ≤ k * Adv_{1 - (1 - ε)^{1/k}}^μ(f)`.
- `direct_sum_distributional_adversary` (`thm:direct-sum-distributional-adversary`):
  combined two-sided direct-sum theorem for `distAdv`.
-/

open scoped Matrix MatrixOrder ComplexOrder BigOperators Kronecker
open Matrix Cslib.Quantum

namespace Papers.arxiv_2610_06835

public section

/-! ### Product instances: distributions, search problems, and query encodings -/

section ProductInstances

/-- The `k`-fold product distribution `μ^{\otimes k}` on `Fin k → Dom`. -/
@[expose] def prodProbDist {Dom : Type*} (k : ℕ) (μ : Dom → ℝ) : (Fin k → Dom) → ℝ :=
  fun x => ∏ i : Fin k, μ (x i)

/-- The `k`-fold direct-sum search problem `f^{\otimes k}` on `Fin k → Dom`. -/
@[expose] def prodSearchProblem {Dom Ω : Type*} (k : ℕ) (f : Dom → Set Ω) :
    (Fin k → Dom) → Set (Fin k → Ω) :=
  fun x => {s | ∀ i : Fin k, s i ∈ f (x i)}

lemma prodSearchProblem_apply {Dom Ω : Type*} (k : ℕ) (f : Dom → Set Ω)
    (x : Fin k → Dom) (s : Fin k → Ω) :
    s ∈ prodSearchProblem k f x ↔ ∀ i : Fin k, s i ∈ f (x i) := Iff.rfl

/-- The `k`-fold product input encoding `inp^{\otimes k}` with query indices `Fin k × ι`. -/
@[expose] def prodInp {Dom ι : Type*} (k : ℕ) (inp : Dom → ι → Bool) :
    (Fin k → Dom) → (Fin k × ι) → Bool :=
  fun x p => inp (x p.1) p.2

lemma prodInp_apply {Dom ι : Type*} (k : ℕ) (inp : Dom → ι → Bool)
    (x : Fin k → Dom) (p : Fin k × ι) :
    prodInp k inp x p = inp (x p.1) p.2 := rfl

lemma prodProbDist_isProbDist {Dom : Type*} [Fintype Dom] {μ : Dom → ℝ} (hμ : IsProbDist μ)
    (k : ℕ) : IsProbDist (prodProbDist k μ) := by
  refine ⟨fun x => Finset.prod_nonneg fun i _ => hμ.1 (x i), ?_⟩
  calc ∑ x : Fin k → Dom, ∏ i : Fin k, μ (x i)
      = ∏ _ : Fin k, ∑ d : Dom, μ d := (Fintype.prod_sum fun (_ : Fin k) d => μ d).symm
    _ = ∏ _ : Fin k, (1 : ℝ) := by simp [hμ.2]
    _ = 1 := by simp

private lemma sqrt_prod_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  rw [Real.sqrt_eq_iff_mul_self_eq (Finset.prod_nonneg hf)
    (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => (Real.mul_self_sqrt (hf i hi)).symm

lemma distProj_prodProbDist {Dom : Type*} {μ : Dom → ℝ} (hμ : ∀ x, 0 ≤ μ x) (k : ℕ) :
    distProj (prodProbDist k μ) = matTensorPow k (distProj μ) := by
  ext x y
  simp only [distProj_apply, prodProbDist, matTensorPow_apply]
  rw [sqrt_prod_nonneg Finset.univ (fun i _ => hμ (x i)),
    sqrt_prod_nonneg Finset.univ (fun i _ => hμ (y i)),
    Complex.ofReal_prod, Complex.ofReal_prod, ← Finset.prod_mul_distrib]

lemma prodInp_injective {Dom ι : Type*} {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    (k : ℕ) : Function.Injective (prodInp k inp) := by
  intro x y hxy
  ext i
  apply hinj
  ext j
  exact congr_fun hxy (i, j)

lemma disagreeMat_prodInp {Dom ι : Type*} (inp : Dom → ι → Bool) (k : ℕ) (ℓ : Fin k) (j : ι) :
    disagreeMat (prodInp k inp) (ℓ, j) =
      matTensor (fun i : Fin k => if i = ℓ then disagreeMat inp j else allOnes Dom) := by
  ext x y
  simp only [matTensor_apply]
  rw [Finset.prod_eq_single ℓ]
  · simp only [↓reduceIte, disagreeMat_apply, prodInp]
    split_ifs <;> simp_all
  · intro i _ hi; simp [hi, allOnes_apply]
  · intro h; exact (h (Finset.mem_univ ℓ)).elim

end ProductInstances

/-! ### Direct sum lower bound (`prop:direct-sum-lower-bound`) -/

section DirectSumLower

/-- The uniform single-coordinate lifting map
`E^↑(X) := (1 / k) * ∑ ℓ, I^{⊗(k-1)} ⊗_ℓ X`. -/
@[expose] noncomputable def directSumLift {Dom : Type*} [DecidableEq Dom] (k : ℕ)
    (X : Matrix Dom Dom ℂ) : Matrix (Fin k → Dom) (Fin k → Dom) ℂ :=
  (((1 / (k : ℝ) : ℝ) : ℂ)) •
    ∑ ℓ : Fin k, matTensor (fun i : Fin k => if i = ℓ then X else 1)

/-- Claim 1 (`claim:direct-sum-lower-filters`): filtering `directSumLift k X` by
`disagreeMat (prodInp k inp) (ℓ, j)` isolates block `ℓ`. -/
lemma directSumLift_hadamard_disagreeMat {Dom ι : Type*} [DecidableEq Dom]
    (inp : Dom → ι → Bool) (k : ℕ) (X : Matrix Dom Dom ℂ) (ℓ : Fin k) (j : ι) :
    directSumLift k X ⊙ disagreeMat (prodInp k inp) (ℓ, j) =
      (((1 / (k : ℝ) : ℝ) : ℂ)) •
        matTensor (fun i : Fin k => if i = ℓ then X ⊙ disagreeMat inp j else 1) := by
  ext x y
  simp only [directSumLift, Matrix.hadamard_apply, Matrix.smul_apply, Matrix.sum_apply,
    disagreeMat_prodInp, matTensor_apply, smul_eq_mul]
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  rw [Finset.sum_eq_single ℓ]
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = ℓ
    · subst hi; simp [Matrix.hadamard_apply]
    · simp [hi, allOnes_apply]
  · intro r _ hr
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_zero (Finset.mem_univ ℓ) ?_
    simp only [Ne.symm hr, ↓reduceIte, Matrix.one_apply, disagreeMat_apply]
    by_cases hxy : x ℓ = y ℓ <;> simp [hxy]
  · intro h; exact (h (Finset.mem_univ ℓ)).elim

/-- Kraus family implementing the averaged partial-trace channel
`E^↓(Y) = (1 / (m + 1)) * ∑ ℓ, Tr_{\bar ℓ}[Y]`. -/
@[expose] noncomputable def directSumReduceKraus {Dom : Type*} [DecidableEq Dom] (m : ℕ)
    (r : Fin (m + 1) × (Fin m → Dom)) : Matrix Dom (Fin (m + 1) → Dom) ℂ :=
  Matrix.of fun x y =>
    (((1 / Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)) * (if y = Fin.insertNth r.1 x r.2 then 1 else 0)

private lemma insertNth_eq_iff {Dom : Type*} {m : ℕ} (ℓ : Fin (m + 1)) (x : Dom)
    (z : Fin m → Dom) (y : Fin (m + 1) → Dom) :
    y = Fin.insertNth ℓ x z ↔ y ℓ = x ∧ Fin.removeNth ℓ y = z := by
  constructor
  · rintro rfl
    exact ⟨by simp, by simp⟩
  · rintro ⟨rfl, rfl⟩
    exact (Fin.insertNth_self_removeNth ℓ y).symm

private lemma inv_sqrt_nat_succ_mul_self (m : ℕ) :
    (((1 / Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)) * (((1 / Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)) =
      (((1 / (m + 1 : ℝ) : ℝ) : ℂ)) := by
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  rw [← Complex.ofReal_mul]
  congr 1
  rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hm_pos)]

lemma directSumReduceKraus_isTP {Dom : Type*} [Fintype Dom] [DecidableEq Dom] (m : ℕ) :
    IsKrausTP (directSumReduceKraus (Dom := Dom) m) := by
  have hsq := inv_sqrt_nat_succ_mul_self m
  ext y₁ y₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    directSumReduceKraus, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hterm : ∀ ℓ : Fin (m + 1),
      ∑ z : Fin m → Dom, ∑ x : Dom,
        star ((((1 / Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)) *
          (if y₁ = Fin.insertNth ℓ x z then (1 : ℂ) else 0)) *
        ((((1 / Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)) *
          (if y₂ = Fin.insertNth ℓ x z then (1 : ℂ) else 0)) =
      if y₁ = y₂ then (((1 / (m + 1 : ℝ) : ℝ) : ℂ)) else 0 := fun ℓ => by
    rw [Finset.sum_eq_single (Fin.removeNth ℓ y₁)]
    · rw [Finset.sum_eq_single (y₁ ℓ)]
      · have h1 : Fin.insertNth ℓ (y₁ ℓ) (Fin.removeNth ℓ y₁) = y₁ :=
          Fin.insertNth_self_removeNth ℓ y₁
        rw [h1]
        by_cases hy : y₁ = y₂
        · subst hy
          simp only [↓reduceIte, mul_one, Complex.star_def, Complex.conj_ofReal, hsq]
        · have hy' : y₂ ≠ y₁ := Ne.symm hy
          simp [hy, hy']
      · intro x _ hx
        have hne : y₁ ≠ Fin.insertNth ℓ x (Fin.removeNth ℓ y₁) := fun h =>
          hx ((insertNth_eq_iff ℓ x _ y₁).mp h).1.symm
        simp only [hne, ↓reduceIte, mul_zero, star_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hz
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : y₁ ≠ Fin.insertNth ℓ x z := fun h =>
        hz ((insertNth_eq_iff ℓ x z y₁).mp h).2.symm
      simp only [hne, ↓reduceIte, mul_zero, star_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hterm]
  by_cases hy : y₁ = y₂
  · subst hy
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    have h1 : ((m + 1 : ℕ) : ℝ) * (1 / (m + 1 : ℝ)) = 1 := by
      push_cast; field_simp
    rw [h1, Complex.ofReal_one]
  · simp [hy]

lemma krausAdjoint_directSumReduceKraus {Dom : Type*} [Fintype Dom] [DecidableEq Dom]
    (m : ℕ) (X : Matrix Dom Dom ℂ) :
    krausAdjoint (directSumReduceKraus (Dom := Dom) m) X = directSumLift (m + 1) X := by
  have hsq := inv_sqrt_nat_succ_mul_self m
  ext y₁ y₂
  simp only [krausAdjoint_def, directSumLift, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, directSumReduceKraus, Matrix.of_apply, Matrix.smul_apply,
    matTensor_apply, smul_eq_mul, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hprod : (∏ i : Fin (m + 1), (if i = ℓ then X else (1 : Matrix Dom Dom ℂ)) (y₁ i) (y₂ i)) =
      if Fin.removeNth ℓ y₁ = Fin.removeNth ℓ y₂ then X (y₁ ℓ) (y₂ ℓ) else 0 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ)]
    simp only [↓reduceIte]
    have hrest : (∏ i ∈ Finset.univ.erase ℓ,
        (if i = ℓ then X else (1 : Matrix Dom Dom ℂ)) (y₁ i) (y₂ i)) =
        if Fin.removeNth ℓ y₁ = Fin.removeNth ℓ y₂ then 1 else 0 := by
      by_cases hrm : Fin.removeNth ℓ y₁ = Fin.removeNth ℓ y₂
      · simp only [hrm, ↓reduceIte]
        refine Finset.prod_eq_one fun i hi => ?_
        have hne : i ≠ ℓ := (Finset.mem_erase.mp hi).1
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        have heq : y₁ (ℓ.succAbove j) = y₂ (ℓ.succAbove j) := congr_fun hrm j
        simp [hne, Matrix.one_apply, heq]
      · simp only [hrm, ↓reduceIte]
        have hex : ∃ j : Fin m, y₁ (ℓ.succAbove j) ≠ y₂ (ℓ.succAbove j) := by
          by_contra hall; push Not at hall
          exact hrm (funext hall)
        obtain ⟨j, hj⟩ := hex
        have hmem : ℓ.succAbove j ∈ Finset.univ.erase ℓ :=
          Finset.mem_erase.mpr ⟨Fin.succAbove_ne ℓ j, Finset.mem_univ _⟩
        exact Finset.prod_eq_zero hmem (by simp [Fin.succAbove_ne ℓ j, hj])
    rw [hrest]; split_ifs <;> simp
  rw [hprod]
  rw [Finset.sum_eq_single (Fin.removeNth ℓ y₂)]
  · rw [Finset.sum_eq_single (y₂ ℓ)]
    · rw [Finset.sum_eq_single (y₁ ℓ)]
      · have h2 : Fin.insertNth ℓ (y₂ ℓ) (Fin.removeNth ℓ y₂) = y₂ :=
          Fin.insertNth_self_removeNth ℓ y₂
        by_cases hrm : Fin.removeNth ℓ y₁ = Fin.removeNth ℓ y₂
        · have h1 : Fin.insertNth ℓ (y₁ ℓ) (Fin.removeNth ℓ y₂) = y₁ := by
            rw [← hrm]; exact Fin.insertNth_self_removeNth ℓ y₁
          rw [h1, h2]
          simp only [hrm, ↓reduceIte, mul_one, Complex.star_def, Complex.conj_ofReal]
          have hc : ((m + 1 : ℕ) : ℝ) = (m + 1 : ℝ) := by push_cast; rfl
          rw [hc, ← hsq]; ring
        · have h1 : y₁ ≠ Fin.insertNth ℓ (y₁ ℓ) (Fin.removeNth ℓ y₂) := fun h =>
            hrm ((insertNth_eq_iff ℓ _ _ y₁).mp h).2
          rw [h2]
          simp only [h1, hrm, ↓reduceIte, mul_zero, star_zero, zero_mul]
      · intro x₁ _ hx₁
        have h1 : y₁ ≠ Fin.insertNth ℓ x₁ (Fin.removeNth ℓ y₂) := fun h =>
          hx₁ ((insertNth_eq_iff ℓ _ _ y₁).mp h).1.symm
        simp only [h1, ↓reduceIte, mul_zero, star_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x₂ _ hx₂
      have h2 : y₂ ≠ Fin.insertNth ℓ x₂ (Fin.removeNth ℓ y₂) := fun h =>
        hx₂ ((insertNth_eq_iff ℓ _ _ y₂).mp h).1.symm
      simp only [h2, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz
    refine Finset.sum_eq_zero fun x₂ _ => ?_
    have h2 : y₂ ≠ Fin.insertNth ℓ x₂ z := fun h =>
      hz ((insertNth_eq_iff ℓ x₂ z y₂).mp h).2.symm
    simp only [h2, ↓reduceIte, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Averaged coordinate compression
`Ψ_Λ(x, y) := (1 / (m + 1)) * ∑ ℓ, ∑ z, μ^{⊗ m}(z) * Λ(insertNth ℓ x z, insertNth ℓ y z)`. -/
@[expose] noncomputable def directSumCompress {Dom : Type*} [Fintype Dom] (m : ℕ) (μ : Dom → ℝ)
    (X : Matrix (Fin (m + 1) → Dom) (Fin (m + 1) → Dom) ℂ) : Matrix Dom Dom ℂ :=
  Matrix.of fun x y =>
    (((1 / (m + 1 : ℝ) : ℝ) : ℂ)) *
      ∑ ℓ : Fin (m + 1), ∑ z : Fin m → Dom,
        (prodProbDist m μ z : ℂ) * X (Fin.insertNth ℓ x z) (Fin.insertNth ℓ y z)

lemma directSumCompress_posSemidef {Dom : Type*} [Fintype Dom] (m : ℕ)
    {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {X : Matrix (Fin (m + 1) → Dom) (Fin (m + 1) → Dom) ℂ} (hX : X.PosSemidef) :
    (directSumCompress m μ X).PosSemidef := by
  have heq : directSumCompress m μ X =
      (((1 / (m + 1 : ℝ) : ℝ) : ℂ)) •
        ∑ ℓ : Fin (m + 1), ∑ z : Fin m → Dom,
          (prodProbDist m μ z : ℂ) •
            X.submatrix (fun x => Fin.insertNth ℓ x z) (fun x => Fin.insertNth ℓ x z) := by
    ext x y
    simp [directSumCompress, Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [heq]
  have hc0 : (0 : ℂ) ≤ (((1 / (m + 1 : ℝ) : ℝ) : ℂ)) :=
    Complex.nonneg_iff.mpr ⟨div_nonneg zero_le_one (by positivity), rfl⟩
  refine Matrix.PosSemidef.smul ?_ hc0
  have hsum : ∀ (ℓ : Fin (m + 1)),
      (∑ z : Fin m → Dom, (prodProbDist m μ z : ℂ) •
        X.submatrix (fun x => Fin.insertNth ℓ x z) (fun x => Fin.insertNth ℓ x z)).PosSemidef := by
    intro ℓ
    classical
    refine Finset.induction_on (Finset.univ : Finset (Fin m → Dom))
      (by simpa using Matrix.PosSemidef.zero) ?_
    intro z s hzs ih
    rw [Finset.sum_insert hzs]
    have hz0 : (0 : ℂ) ≤ (prodProbDist m μ z : ℂ) :=
      Complex.nonneg_iff.mpr ⟨(prodProbDist_isProbDist hμ m).1 z, rfl⟩
    exact ((hX.submatrix _).smul hz0).add ih
  classical
  refine Finset.induction_on (Finset.univ : Finset (Fin (m + 1)))
    (by simpa using Matrix.PosSemidef.zero) ?_
  intro ℓ s hℓs ih
  rw [Finset.sum_insert hℓs]
  exact (hsum ℓ).add ih

lemma directSumCompress_allOnes {Dom : Type*} [Fintype Dom] (m : ℕ)
    {μ : Dom → ℝ} (hμ : IsProbDist μ) :
    directSumCompress m μ (allOnes (Fin (m + 1) → Dom)) = allOnes Dom := by
  ext x y
  simp only [directSumCompress, Matrix.of_apply, allOnes_apply, mul_one, ← Complex.ofReal_sum,
    (prodProbDist_isProbDist hμ m).2, Complex.ofReal_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  have h1 : (1 / (m + 1 : ℝ)) * ((m + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
  rw [h1, Complex.ofReal_one]

lemma krausMap_directSumReduceKraus_weighted {Dom : Type*} [Fintype Dom] [DecidableEq Dom]
    (m : ℕ) {μ : Dom → ℝ} (hμ : IsProbDist μ)
    (X : Matrix (Fin (m + 1) → Dom) (Fin (m + 1) → Dom) ℂ) :
    krausMap (directSumReduceKraus m) (X ⊙ distProj (prodProbDist (m + 1) μ)) =
      directSumCompress m μ X ⊙ distProj μ := by
  have hsq := inv_sqrt_nat_succ_mul_self m
  have hprod_ins : ∀ (ℓ : Fin (m + 1)) (x : Dom) (z : Fin m → Dom),
      prodProbDist (m + 1) μ (Fin.insertNth ℓ x z) = μ x * prodProbDist m μ z := fun ℓ x z => by
    simp only [prodProbDist]
    rw [Fin.prod_univ_succAbove _ ℓ]
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ext x₁ x₂
  simp only [krausMap_def, directSumCompress, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, directSumReduceKraus, Matrix.of_apply, Matrix.hadamard_apply,
    Fintype.sum_prod_type]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single (Fin.insertNth ℓ x₂ z)]
  · rw [Finset.sum_eq_single (Fin.insertNth ℓ x₁ z)]
    · simp only [↓reduceIte, mul_one, Complex.star_def, Complex.conj_ofReal, distProj_apply,
        hprod_ins]
      rw [Real.sqrt_mul (hμ.1 x₁), Real.sqrt_mul (hμ.1 x₂), Complex.ofReal_mul,
        Complex.ofReal_mul]
      have hz_sq : ((Real.sqrt (prodProbDist m μ z) : ℝ) : ℂ) *
          ((Real.sqrt (prodProbDist m μ z) : ℝ) : ℂ) = (prodProbDist m μ z : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt ((prodProbDist_isProbDist hμ m).1 z)]
      calc (((1 / Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)) *
              (X (Fin.insertNth ℓ x₁ z) (Fin.insertNth ℓ x₂ z) *
                ((Real.sqrt (μ x₁) : ℂ) * (Real.sqrt (prodProbDist m μ z) : ℂ) *
                  ((Real.sqrt (μ x₂) : ℂ) * (Real.sqrt (prodProbDist m μ z) : ℂ)))) *
              (((1 / Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ))
          = ((((1 / Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)) *
              (((1 / Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ))) *
            (((Real.sqrt (prodProbDist m μ z) : ℂ) * (Real.sqrt (prodProbDist m μ z) : ℂ)) *
              X (Fin.insertNth ℓ x₁ z) (Fin.insertNth ℓ x₂ z) *
              ((Real.sqrt (μ x₁) : ℂ) * (Real.sqrt (μ x₂) : ℂ))) := by ring
        _ = (((1 / (m + 1 : ℝ) : ℝ) : ℂ)) *
              ((prodProbDist m μ z : ℂ) * X (Fin.insertNth ℓ x₁ z) (Fin.insertNth ℓ x₂ z)) *
              ((Real.sqrt (μ x₁) : ℂ) * (Real.sqrt (μ x₂) : ℂ)) := by rw [hsq, hz_sq]; ring
    · intro y₁ _ hy₁; simp [hy₁]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro y₂ _ hy₂; simp [hy₂]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `directSumCompress` maps valid `k`-copy targets into valid `1`-copy targets. -/
lemma directSumCompress_mem_validGramSet {Dom Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Fintype Ω] (m : ℕ) {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ) {ε : ℝ}
    {Λ : Matrix (Fin (m + 1) → Dom) (Fin (m + 1) → Dom) ℂ}
    (hΛ : Λ ∈ validGramSet (prodSearchProblem (m + 1) f) (prodProbDist (m + 1) μ) ε) :
    directSumCompress m μ Λ ∈ validGramSet f μ ε := by
  classical
  rcases hΛ with ⟨hΛ_gram, W, hW, hF⟩
  have hΨ_gram : IsGramMatrix (directSumCompress m μ Λ) := by
    refine ⟨directSumCompress_posSemidef m hμ hΛ_gram.1, fun x => ?_⟩
    simp only [directSumCompress, Matrix.of_apply, hΛ_gram.2, mul_one, ← Complex.ofReal_sum,
      (prodProbDist_isProbDist hμ m).2, Complex.ofReal_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    have h1 : (1 / (m + 1 : ℝ)) * ((m + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
    rw [h1, Complex.ofReal_one]
  rcases hW with ⟨Ws, hWs_psd, hWs_zero, hWs_sum, hW_tr⟩
  let U : Matrix Dom Dom ℂ := directSumCompress m μ W
  let Ua : Ω → Matrix Dom Dom ℂ := fun a =>
    Matrix.of fun x y =>
      (((1 / (m + 1 : ℝ) : ℝ) : ℂ)) *
        ∑ ℓ : Fin (m + 1), ∑ z : Fin m → Dom,
          (prodProbDist m μ z : ℂ) *
            ∑ s ∈ Finset.univ.filter (fun s : Fin (m + 1) → Ω => s ℓ = a),
              Ws s (Fin.insertNth ℓ x z) (Fin.insertNth ℓ y z)
  have hU_mem : U ∈ witnessSet f μ := by
    refine ⟨Ua, ?_, ?_, ?_, ?_⟩
    · intro a
      have heq : Ua a = (((1 / (m + 1 : ℝ) : ℝ) : ℂ)) •
          ∑ ℓ : Fin (m + 1), ∑ z : Fin m → Dom,
            (prodProbDist m μ z : ℂ) •
              ∑ s ∈ Finset.univ.filter (fun s : Fin (m + 1) → Ω => s ℓ = a),
                (Ws s).submatrix (fun x => Fin.insertNth ℓ x z) (fun x => Fin.insertNth ℓ x z) := by
        ext x y
        simp [Ua, Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply]
      rw [heq]
      have hc0 : (0 : ℂ) ≤ (((1 / (m + 1 : ℝ) : ℝ) : ℂ)) :=
        Complex.nonneg_iff.mpr ⟨div_nonneg zero_le_one (by positivity), rfl⟩
      refine Matrix.PosSemidef.smul ?_ hc0
      have h1 : ∀ (ℓ : Fin (m + 1)) (z : Fin m → Dom),
          (∑ s ∈ Finset.univ.filter (fun s : Fin (m + 1) → Ω => s ℓ = a),
            (Ws s).submatrix (fun x => Fin.insertNth ℓ x z)
              (fun x => Fin.insertNth ℓ x z)).PosSemidef := fun ℓ z => by
        refine Finset.induction_on (Finset.univ.filter (fun s : Fin (m + 1) → Ω => s ℓ = a))
          (by simpa using Matrix.PosSemidef.zero) ?_
        intro s t hst ih
        rw [Finset.sum_insert hst]
        exact ((hWs_psd s).submatrix _).add ih
      have h2 : ∀ ℓ : Fin (m + 1),
          (∑ z : Fin m → Dom, (prodProbDist m μ z : ℂ) •
            ∑ s ∈ Finset.univ.filter (fun s : Fin (m + 1) → Ω => s ℓ = a),
              (Ws s).submatrix (fun x => Fin.insertNth ℓ x z)
                (fun x => Fin.insertNth ℓ x z)).PosSemidef := fun ℓ => by
        refine Finset.induction_on (Finset.univ : Finset (Fin m → Dom))
          (by simpa using Matrix.PosSemidef.zero) ?_
        intro z t hzt ih
        rw [Finset.sum_insert hzt]
        have hz0 : (0 : ℂ) ≤ (prodProbDist m μ z : ℂ) :=
          Complex.nonneg_iff.mpr ⟨(prodProbDist_isProbDist hμ m).1 z, rfl⟩
        exact ((h1 ℓ z).smul hz0).add ih
      refine Finset.induction_on (Finset.univ : Finset (Fin (m + 1)))
        (by simpa using Matrix.PosSemidef.zero) ?_
      intro ℓ t hℓt ih
      rw [Finset.sum_insert hℓt]
      exact (h2 ℓ).add ih
    · intro x a ha
      simp only [Ua, Matrix.of_apply]
      have hzero : ∀ (ℓ : Fin (m + 1)) (z : Fin m → Dom),
          ∑ s ∈ Finset.univ.filter (fun s : Fin (m + 1) → Ω => s ℓ = a),
            Ws s (Fin.insertNth ℓ x z) (Fin.insertNth ℓ x z) = 0 := fun ℓ z => by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hsℓ : s ℓ = a := (Finset.mem_filter.mp hs).2
        have hnot : s ∉ prodSearchProblem (m + 1) f (Fin.insertNth ℓ x z) := by
          intro hmem
          have := hmem ℓ
          rw [hsℓ, Fin.insertNth_apply_same] at this
          exact ha this
        exact hWs_zero (Fin.insertNth ℓ x z) s hnot
      simp [hzero]
    · ext x y
      simp only [Matrix.sum_apply, Ua, U, directSumCompress, Matrix.of_apply, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      have hpart : ∑ a : Ω, ∑ s ∈ Finset.univ.filter (fun s : Fin (m + 1) → Ω => s ℓ = a),
            Ws s (Fin.insertNth ℓ x z) (Fin.insertNth ℓ y z) =
          ∑ s : Fin (m + 1) → Ω, Ws s (Fin.insertNth ℓ x z) (Fin.insertNth ℓ y z) := by
        simpa using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := fun s : Fin (m + 1) → Ω => s ℓ) (fun _ _ => Finset.mem_univ _)
          (fun s => Ws s (Fin.insertNth ℓ x z) (Fin.insertNth ℓ y z)))
      rw [hpart, ← Matrix.sum_apply, hWs_sum]
    · have htr_eq : (U ⊙ distProj μ).trace = (W ⊙ distProj (prodProbDist (m + 1) μ)).trace := by
        rw [← krausMap_directSumReduceKraus_weighted m hμ W,
          krausMap_trace (directSumReduceKraus_isTP m)]
      rw [htr_eq, hW_tr]
  have hW_psd : W.PosSemidef := by
    rw [← hWs_sum]
    refine Finset.induction_on (Finset.univ : Finset (Fin (m + 1) → Ω))
      (by simpa using Matrix.PosSemidef.zero) ?_
    intro s t hst ih
    rw [Finset.sum_insert hst]
    exact (hWs_psd s).add ih
  refine ⟨hΨ_gram, U, hU_mem, ?_⟩
  have hdp := rootFidelity_krausMap_ge (directSumReduceKraus_isTP m)
    (hW_psd.hadamard (distProj_posSemidef (prodProbDist (m + 1) μ)))
    (hΛ_gram.1.hadamard (distProj_posSemidef (prodProbDist (m + 1) μ)))
  rw [krausMap_directSumReduceKraus_weighted m hμ W,
    krausMap_directSumReduceKraus_weighted m hμ Λ] at hdp
  exact hF.trans hdp

/-- Proposition 5.7 (`prop:direct-sum-lower-bound`): for `k ≥ 1`,
`k * Adv_ε^μ(f) ≤ Adv_ε^{μ^{⊗ k}}(f^{⊗ k})`. -/
theorem direct_sum_lower_bound {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ) {ε : ℝ}
    {k : ℕ} (hk : 0 < k)
    (hne : (validGramSet (prodSearchProblem k f) (prodProbDist k μ) ε).Nonempty) :
    (k : ℝ) * distAdv inp f μ ε ≤
      distAdv (prodInp k inp) (prodSearchProblem k f) (prodProbDist k μ) ε := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hne_one : (validGramSet f μ ε).Nonempty := by
    obtain ⟨Λ₀, hΛ₀⟩ := hne
    exact ⟨directSumCompress m μ Λ₀, directSumCompress_mem_validGramSet m hμ hΛ₀⟩
  have hDom_ne : Nonempty Dom := by
    by_contra h
    have h0 : ∑ x : Dom, μ x = 0 := Finset.sum_eq_zero fun x _ => (h ⟨x⟩).elim
    linarith [hμ.2]
  obtain ⟨_, _, ⟨Γ, hΓ_mem, hΓ_eq⟩, _⟩ := adv_universal_hardness_cert hinj hμ hne_one
  obtain ⟨hcert_k, _, _, _⟩ :=
    adv_universal_hardness_cert (prodInp_injective hinj (m + 1))
      (prodProbDist_isProbDist hμ (m + 1)) hne
  -- Lift Γ to Θ = (m + 1) • directSumLift (m + 1) Γ ∈ queryAdvSet (prodInp (m + 1) inp)
  let Θ : Matrix (Fin (m + 1) → Dom) (Fin (m + 1) → Dom) ℂ :=
    (((m + 1 : ℕ) : ℝ) : ℂ) • directSumLift (m + 1) Γ
  have hΘ_eq_sum : Θ = ∑ ℓ : Fin (m + 1),
      matTensor (fun i : Fin (m + 1) => if i = ℓ then Γ else 1) := by
    simp only [Θ, directSumLift, smul_smul, ← Complex.ofReal_mul]
    have h1 : ((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) = 1 := by
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      field_simp
    rw [h1, Complex.ofReal_one, one_smul]
  have hΘ_mem : Θ ∈ queryAdvSet (prodInp (m + 1) inp) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hΘ_eq_sum, Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      exact (matTensor_isHermitian fun i => by
        split_ifs
        · exact hΓ_mem.1
        · exact Matrix.isHermitian_one).eq
    · intro x
      rw [hΘ_eq_sum, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun ℓ _ => ?_
      rw [matTensor_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [hΓ_mem.2.1 (x ℓ)])
    · rintro ⟨ℓ, j⟩
      have hhad : Θ ⊙ disagreeMat (prodInp (m + 1) inp) (ℓ, j) =
          matTensor (fun i : Fin (m + 1) => if i = ℓ then Γ ⊙ disagreeMat inp j else 1) := by
        have h1 := directSumLift_hadamard_disagreeMat inp (m + 1) Γ ℓ j
        have h2 : (((m + 1 : ℕ) : ℝ) : ℂ) * (((1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) = 1 := by
          rw [← Complex.ofReal_mul]
          have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have : ((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) = 1 := by field_simp
          rw [this, Complex.ofReal_one]
        ext x y
        have hxy := congr_fun (congr_fun h1 x) y
        simp only [Θ, Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul] at hxy ⊢
        calc (((m + 1 : ℕ) : ℝ) : ℂ) * directSumLift (m + 1) Γ x y *
              disagreeMat (prodInp (m + 1) inp) (ℓ, j) x y
            = (((m + 1 : ℕ) : ℝ) : ℂ) *
                (directSumLift (m + 1) Γ x y *
                  disagreeMat (prodInp (m + 1) inp) (ℓ, j) x y) := by ring
          _ = (((m + 1 : ℕ) : ℝ) : ℂ) *
                ((((1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
                  matTensor (fun i : Fin (m + 1) =>
                    if i = ℓ then Γ ⊙ disagreeMat inp j else 1) x y) := by rw [hxy]
          _ = ((((m + 1 : ℕ) : ℝ) : ℂ) * (((1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ))) *
                matTensor (fun i : Fin (m + 1) =>
                  if i = ℓ then Γ ⊙ disagreeMat inp j else 1) x y := by ring
          _ = matTensor (fun i : Fin (m + 1) =>
                if i = ℓ then Γ ⊙ disagreeMat inp j else 1) x y := by rw [h2, one_mul]
      rw [hhad, opNorm_matTensor_single]
      exact hΓ_mem.2.2 j
  -- Relate inner products via adjoint of directSumReduceKraus
  have hinner : ∀ Λ ∈ validGramSet (prodSearchProblem (m + 1) f) (prodProbDist (m + 1) μ) ε,
      hsInnerRe Θ ((allOnes (Fin (m + 1) → Dom) - Λ) ⊙ distProj (prodProbDist (m + 1) μ)) =
        ((m + 1 : ℕ) : ℝ) *
          hsInnerRe Γ ((allOnes Dom - directSumCompress m μ Λ) ⊙ distProj μ) := by
    intro Λ _
    have hsub : ((allOnes (Fin (m + 1) → Dom) - Λ) ⊙ distProj (prodProbDist (m + 1) μ)) =
        allOnes (Fin (m + 1) → Dom) ⊙ distProj (prodProbDist (m + 1) μ) -
        Λ ⊙ distProj (prodProbDist (m + 1) μ) := by
      ext x y; simp [Matrix.hadamard_apply]; ring
    have hsub1 : (allOnes Dom - directSumCompress m μ Λ) ⊙ distProj μ =
        allOnes Dom ⊙ distProj μ - directSumCompress m μ Λ ⊙ distProj μ := by
      ext x y; simp [Matrix.hadamard_apply]; ring
    have hkm : krausMap (directSumReduceKraus m)
        ((allOnes (Fin (m + 1) → Dom) - Λ) ⊙ distProj (prodProbDist (m + 1) μ)) =
        (allOnes Dom - directSumCompress m μ Λ) ⊙ distProj μ := by
      rw [hsub, hsub1]
      have hlin : ∀ A B : Matrix (Fin (m + 1) → Dom) (Fin (m + 1) → Dom) ℂ,
          krausMap (directSumReduceKraus m) (A - B) =
            krausMap (directSumReduceKraus m) A - krausMap (directSumReduceKraus m) B :=
              fun A B => by
        simp [krausMap_def, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
      rw [hlin, krausMap_directSumReduceKraus_weighted m hμ _,
        krausMap_directSumReduceKraus_weighted m hμ _, directSumCompress_allOnes m hμ]
    calc hsInnerRe Θ ((allOnes (Fin (m + 1) → Dom) - Λ) ⊙ distProj (prodProbDist (m + 1) μ))
        = ((m + 1 : ℕ) : ℝ) *
            hsInnerRe (directSumLift (m + 1) Γ)
              ((allOnes (Fin (m + 1) → Dom) - Λ) ⊙ distProj (prodProbDist (m + 1) μ)) := by
          simp only [Θ, hsInnerRe_def, hsInner_smul_left, Complex.star_def,
            Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
      _ = ((m + 1 : ℕ) : ℝ) *
            hsInnerRe (krausAdjoint (directSumReduceKraus m) Γ)
              ((allOnes (Fin (m + 1) → Dom) - Λ) ⊙ distProj (prodProbDist (m + 1) μ)) := by
          rw [krausAdjoint_directSumReduceKraus]
      _ = ((m + 1 : ℕ) : ℝ) *
            hsInnerRe Γ (krausMap (directSumReduceKraus m)
              ((allOnes (Fin (m + 1) → Dom) - Λ) ⊙ distProj (prodProbDist (m + 1) μ))) := by
          rw [hsInnerRe_krausMap]
      _ = ((m + 1 : ℕ) : ℝ) *
            hsInnerRe Γ ((allOnes Dom - directSumCompress m μ Λ) ⊙ distProj μ) := by
          rw [hkm]
  -- Lower bound the infimum over Λ and then the supremum over queryAdvSet
  let hval_k : Matrix (Fin (m + 1) → Dom) (Fin (m + 1) → Dom) ℂ → ℝ := fun Θ' =>
    sInf {w : ℝ | ∃ Λ ∈ validGramSet (prodSearchProblem (m + 1) f) (prodProbDist (m + 1) μ) ε,
      w = hsInnerRe Θ' ((allOnes (Fin (m + 1) → Dom) - Λ) ⊙ distProj (prodProbDist (m + 1) μ))}
  have hΘ_ge : ((m + 1 : ℕ) : ℝ) * distAdv inp f μ ε ≤ hval_k Θ := by
    refine le_csInf ?_ ?_
    · obtain ⟨Λ₀, hΛ₀⟩ := hne
      exact ⟨_, Λ₀, hΛ₀, rfl⟩
    · rintro _ ⟨Λ, hΛ, rfl⟩
      rw [hinner Λ hΛ, ← hΓ_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hbdd : BddBelow {w : ℝ | ∃ Ψ ∈ validGramSet f μ ε,
          w = hsInnerRe Γ ((allOnes Dom - Ψ) ⊙ distProj μ)} := by
        obtain ⟨_, _, _, hatt⟩ := adv_universal_hardness_cert hinj hμ hne_one
        obtain ⟨Ψ₀, _, hΨ₀⟩ := hatt Γ
        refine ⟨hsInnerRe Γ ((allOnes Dom - Ψ₀) ⊙ distProj μ), ?_⟩
        rintro _ ⟨Ψ, hΨ, rfl⟩
        -- Use compactness attainment directly
        have hcomp := validGramSet_isCompact f hμ ε
        have hcont : Continuous (fun Ψ' : Matrix Dom Dom ℂ =>
            hsInnerRe Γ ((allOnes Dom - Ψ') ⊙ distProj μ)) := by
          have hEq : (fun Ψ' : Matrix Dom Dom ℂ =>
              hsInnerRe Γ ((allOnes Dom - Ψ') ⊙ distProj μ)) = fun Ψ' =>
              (∑ x : Dom, ∑ y : Dom,
                star (Γ x y) * ((allOnes Dom x y - Ψ' x y) * distProj μ x y)).re := by
            ext Ψ'; simp [hsInnerRe_def, hsInner_eq_sum, Matrix.hadamard_apply]
          rw [hEq]; fun_prop
        obtain ⟨Ψ₁, hΨ₁_mem, hΨ₁_min⟩ := hcomp.exists_isMinOn hne_one hcont.continuousOn
        have h1 : sInf {w : ℝ | ∃ Ψ' ∈ validGramSet f μ ε,
            w = hsInnerRe Γ ((allOnes Dom - Ψ') ⊙ distProj μ)} ≤
            hsInnerRe Γ ((allOnes Dom - Ψ) ⊙ distProj μ) :=
          csInf_le ⟨hsInnerRe Γ ((allOnes Dom - Ψ₁) ⊙ distProj μ), by
            rintro _ ⟨Ψ', hΨ', rfl⟩; exact hΨ₁_min hΨ'⟩ ⟨Ψ, hΨ, rfl⟩
        linarith
      exact csInf_le hbdd ⟨directSumCompress m μ Λ, directSumCompress_mem_validGramSet m hμ hΛ, rfl⟩
  have hbdd_k : BddAbove {v : ℝ | ∃ Θ' ∈ queryAdvSet (prodInp (m + 1) inp), v = hval_k Θ'} := by
    obtain ⟨Λ₀, hΛ₀⟩ := hne
    refine ⟨distGamma2 (prodProbDist (m + 1) μ) (allOnes (Fin (m + 1) → Dom) - Λ₀)
      (disagreeMat (prodInp (m + 1) inp)), ?_⟩
    rintro _ ⟨Θ', hΘ', rfl⟩
    have hle1 : hval_k Θ' ≤
        hsInnerRe Θ' ((allOnes (Fin (m + 1) → Dom) - Λ₀) ⊙ distProj (prodProbDist (m + 1) μ)) := by
      have hcomp := validGramSet_isCompact (prodSearchProblem (m + 1) f)
        (prodProbDist_isProbDist hμ (m + 1)) ε
      have hcont : Continuous (fun Λ' : Matrix (Fin (m + 1) → Dom) (Fin (m + 1) → Dom) ℂ =>
          hsInnerRe Θ' ((allOnes (Fin (m + 1) →
            Dom) - Λ') ⊙ distProj (prodProbDist (m + 1) μ))) := by
        have hEq : (fun Λ' : Matrix (Fin (m + 1) → Dom) (Fin (m + 1) → Dom) ℂ =>
            hsInnerRe Θ' ((allOnes (Fin (m + 1) → Dom) - Λ') ⊙
              distProj (prodProbDist (m + 1) μ))) = fun Λ' =>
            (∑ x, ∑ y, star (Θ' x y) *
              ((allOnes _ x y - Λ' x y) * distProj (prodProbDist (m + 1) μ) x y)).re := by
          ext Λ'; simp [hsInnerRe_def, hsInner_eq_sum, Matrix.hadamard_apply]
        rw [hEq]; fun_prop
      obtain ⟨Λ₁, _, hΛ₁_min⟩ := hcomp.exists_isMinOn ⟨Λ₀, hΛ₀⟩ hcont.continuousOn
      exact csInf_le ⟨hsInnerRe Θ' ((allOnes _ - Λ₁) ⊙ distProj _), by
        rintro _ ⟨Λ', hΛ', rfl⟩; exact hΛ₁_min hΛ'⟩ ⟨Λ₀, hΛ₀, rfl⟩
    obtain ⟨_, _, hL_eq, _⟩ := equiv_avg_gamma2_query (prodInp_injective hinj (m + 1))
    have hB_herm : (allOnes (Fin (m + 1) → Dom) - Λ₀).IsHermitian :=
      allOnes_isHermitian.sub hΛ₀.1.1.isHermitian
    have hB_diag : ∀ x, (allOnes (Fin (m + 1) → Dom) - Λ₀) x x = 0 := fun x => by
      simp [allOnes_apply, hΛ₀.1.2 x]
    have hsup := (hL_eq (prodProbDist (m + 1) μ) (prodProbDist_isProbDist hμ (m + 1))
      (allOnes _ - Λ₀) hB_herm hB_diag).1
    have hle2 : hsInnerRe Θ' ((allOnes _ - Λ₀) ⊙ distProj (prodProbDist (m + 1) μ)) ≤
        distGamma2 (prodProbDist (m + 1) μ) (allOnes _ - Λ₀)
          (disagreeMat (prodInp (m + 1) inp)) := by
      rw [hsup]
      obtain ⟨hL_comp, _, _, _⟩ := equiv_avg_gamma2_query (prodInp_injective hinj (m + 1))
      have hcont : Continuous (fun Γ' : Matrix (Fin (m + 1) → Dom) (Fin (m + 1) → Dom) ℂ =>
          hsInnerRe Γ' ((allOnes _ - Λ₀) ⊙ distProj (prodProbDist (m + 1) μ))) := by
        have hEq : (fun Γ' : Matrix (Fin (m + 1) → Dom) (Fin (m + 1) → Dom) ℂ =>
            hsInnerRe Γ' ((allOnes _ - Λ₀) ⊙ distProj (prodProbDist (m + 1) μ))) = fun Γ' =>
            (∑ x, ∑ y, star (Γ' x y) *
              ((allOnes _ - Λ₀) ⊙ distProj (prodProbDist (m + 1) μ)) x y).re := by
          ext Γ'; simp [hsInnerRe_def, hsInner_eq_sum]
        rw [hEq]; fun_prop
      obtain ⟨Γ₁, _, hΓ₁_max⟩ :=
        hL_comp.exists_isMaxOn ⟨0, zero_mem_queryAdvSet _⟩ hcont.continuousOn
      exact le_csSup ⟨hsInnerRe Γ₁ _, by rintro _ ⟨Γ', hΓ', rfl⟩; exact hΓ₁_max hΓ'⟩
        ⟨Θ', hΘ', rfl⟩
    exact hle1.trans hle2
  calc ((m + 1 : ℕ) : ℝ) * distAdv inp f μ ε
      ≤ hval_k Θ := hΘ_ge
    _ ≤ sSup {v : ℝ | ∃ Θ' ∈ queryAdvSet (prodInp (m + 1) inp), v = hval_k Θ'} :=
        le_csSup hbdd_k ⟨Θ, hΘ_mem, rfl⟩
    _ = distAdv (prodInp (m + 1) inp) (prodSearchProblem (m + 1) f)
          (prodProbDist (m + 1) μ) ε := hcert_k.symm

end DirectSumLower

/-! ### Direct sum upper bound (`prop:direct-sum-upper-bound`) -/

section DirectSumUpper

/-- Claim 1 (`claim:direct-sum-upper-target`): if `Ψ ∈ G_δ^μ(f)` with
`δ = 1 - (1 - ε)^{1/k}`, then `Ψ^{⊗ k} ∈ G_ε^{μ^{⊗ k}}(f^{⊗ k})`. -/
lemma matTensorPow_mem_validGramSet {Dom Ω : Type*} [Fintype Dom] [DecidableEq Dom] [Fintype Ω]
    {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ) {ε : ℝ} (hε1 : ε < 1)
    {k : ℕ} (hk : 0 < k)
    {Ψ : Matrix Dom Dom ℂ}
    (hΨ : Ψ ∈ validGramSet f μ (1 - (1 - ε) ^ (1 / (k : ℝ)))) :
    matTensorPow k Ψ ∈ validGramSet (prodSearchProblem k f) (prodProbDist k μ) ε := by
  classical
  rcases hΨ with ⟨hΨ_gram, W, hW, hF⟩
  rcases hW with ⟨Ws, hWs_psd, hWs_zero, hWs_sum, hW_tr⟩
  have hW_psd : W.PosSemidef := by
    rw [← hWs_sum]
    refine Finset.induction_on (Finset.univ : Finset Ω)
      (by simpa using Matrix.PosSemidef.zero) ?_
    intro s t hst ih
    rw [Finset.sum_insert hst]
    exact (hWs_psd s).add ih
  have hWhat_mem : matTensorPow k W ∈ witnessSet (prodSearchProblem k f) (prodProbDist k μ) := by
    refine ⟨fun s : Fin k → Ω => matTensor (fun i : Fin k => Ws (s i)), ?_, ?_, ?_, ?_⟩
    · intro s; exact matTensor_posSemidef fun i => hWs_psd (s i)
    · intro x s hs
      simp only [prodSearchProblem, Set.mem_ofPred_eq, not_forall] at hs
      obtain ⟨i, hi⟩ := hs
      simp only [matTensor_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hWs_zero (x i) (s i) hi)
    · ext x y
      simp only [Matrix.sum_apply, matTensor_apply, matTensorPow_apply]
      rw [← Fintype.prod_sum (fun (i : Fin k) (s : Ω) => Ws s (x i) (y i))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Matrix.sum_apply, hWs_sum]
    · rw [distProj_prodProbDist hμ.1 k]
      change (matTensor (fun _ : Fin k => W) ⊙ matTensor (fun _ : Fin k => distProj μ)).trace = 1
      rw [matTensor_hadamard, matTensor_trace]
      simp [hW_tr]
  refine ⟨matTensorPow_isGramMatrix k hΨ_gram, matTensorPow k W, hWhat_mem, ?_⟩
  rw [distProj_prodProbDist hμ.1 k]
  have h1 : matTensorPow k Ψ ⊙ matTensorPow k (distProj μ) =
      matTensorPow k (Ψ ⊙ distProj μ) := matTensor_hadamard _ _
  have h2 : matTensorPow k W ⊙ matTensorPow k (distProj μ) =
      matTensorPow k (W ⊙ distProj μ) := matTensor_hadamard _ _
  rw [h1, h2, matTensorPow_rootFidelity k (hW_psd.hadamard (distProj_posSemidef μ))
    (hΨ_gram.1.hadamard (distProj_posSemidef μ))]
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hpow : (Real.sqrt (1 - (1 - (1 - ε) ^ (1 / (k : ℝ))))) ^ k = Real.sqrt (1 - ε) := by
    have hsimp : 1 - (1 - (1 - ε) ^ (1 / (k : ℝ))) = (1 - ε) ^ (1 / (k : ℝ)) := by ring
    rw [hsimp, ← Real.rpow_natCast, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (le_of_lt h1ε_pos), ← Real.rpow_mul (le_of_lt h1ε_pos)]
    congr 1
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    field_simp
  rw [← hpow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hF k

private lemma opNorm_sum_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (g : κ → Matrix ι ι ℂ) :
    opNorm (∑ i ∈ s, g i) ≤ ∑ i ∈ s, opNorm (g i) := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a t hat ih
  rw [Finset.sum_insert hat, Finset.sum_insert hat]
  exact (opNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma kronecker_one_mul_hadamard {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (R : Matrix α α ℂ) (Y : Matrix (α × β) (α × β) ℂ) (D : Matrix β β ℂ) :
    ((R ⊗ₖ (1 : Matrix β β ℂ)) * Y) ⊙ (allOnes α ⊗ₖ D) =
      (R ⊗ₖ (1 : Matrix β β ℂ)) * (Y ⊙ (allOnes α ⊗ₖ D)) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.hadamard_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    allOnes_apply, one_mul, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b₁, Finset.sum_eq_single b₁]
  · simp; ring
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Proposition 5.8 (`prop:direct-sum-upper-bound`): for `ε ∈ [0, 1)` and `k ≥ 1`,
`Adv_ε^{μ^{⊗ k}}(f^{⊗ k}) ≤ k * Adv_{1 - (1 - ε)^{1/k}}^μ(f)`. -/
theorem direct_sum_upper_bound {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ) {ε : ℝ} (hε1 : ε < 1)
    {k : ℕ} (hk : 0 < k)
    (hne : (validGramSet f μ (1 - (1 - ε) ^ (1 / (k : ℝ)))).Nonempty) :
    distAdv (prodInp k inp) (prodSearchProblem k f) (prodProbDist k μ) ε ≤
      (k : ℝ) * distAdv inp f μ (1 - (1 - ε) ^ (1 / (k : ℝ))) := by
  classical
  set δ : ℝ := 1 - (1 - ε) ^ (1 / (k : ℝ))
  obtain ⟨Ψ, hΨ_mem, hΨ_eq⟩ := distAdv_attained hinj hμ hne
  have hΨk_mem : matTensorPow k Ψ ∈ validGramSet (prodSearchProblem k f) (prodProbDist k μ) ε :=
    matTensorPow_mem_validGramSet hμ hε1 hk hΨ_mem
  have hadv_le : distAdv (prodInp k inp) (prodSearchProblem k f) (prodProbDist k μ) ε ≤
      distGamma2 (prodProbDist k μ) (allOnes (Fin k → Dom) - matTensorPow k Ψ)
        (disagreeMat (prodInp k inp)) :=
    distAdv_le_of_mem (prodInp_injective hinj k) (prodProbDist_isProbDist hμ k) hΨk_mem
  -- Upper bound distGamma2 for matTensorPow k Ψ via telescoping + stateInsertKraus adjoint
  let ρA : Matrix Dom Dom ℂ := Ψ ⊙ distProj μ
  let ρB : Matrix Dom Dom ℂ := distProj μ
  have hρA_psd : ρA.PosSemidef := hΨ_mem.1.1.hadamard (distProj_posSemidef μ)
  have hρB_psd : ρB.PosSemidef := distProj_posSemidef μ
  have hρA_tr : ρA.trace = 1 := by
    simp only [ρA, Matrix.trace, Matrix.diag, Matrix.hadamard_apply, hΨ_mem.1.2, one_mul,
      distProj_apply, ← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 _),
      ← Complex.ofReal_sum, hμ.2, Complex.ofReal_one]
  have hρB_tr : ρB.trace = 1 := distProj_trace hμ
  -- For each ℓ : Fin k, define the complementary density matrix ρ_ℓ on `{j // j ≠ ℓ} → Dom`
  let ρ_compl : ∀ ℓ : Fin k,
      Matrix ({j : Fin k // j ≠ ℓ} → Dom) ({j : Fin k // j ≠ ℓ} → Dom) ℂ := fun ℓ =>
    Matrix.of fun z₁ z₂ =>
      ∏ j : {j : Fin k // j ≠ ℓ}, (if j.1 < ℓ then ρA else ρB) (z₁ j) (z₂ j)
  have hρ_compl_psd : ∀ ℓ : Fin k, (ρ_compl ℓ).PosSemidef := fun ℓ => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    let e_idx : {j : Fin (m + 1) // j ≠ ℓ} ≃ Fin m :=
      { toFun := fun j => (Fin.exists_succAbove_eq j.2).choose
        invFun := fun i => ⟨ℓ.succAbove i, Fin.succAbove_ne ℓ i⟩
        left_inv := fun j => Subtype.ext (Fin.exists_succAbove_eq j.2).choose_spec
        right_inv := fun i =>
          Fin.succAbove_right_injective
            (Fin.exists_succAbove_eq (Fin.succAbove_ne ℓ i)).choose_spec }
    let e : ({j : Fin (m + 1) // j ≠ ℓ} → Dom) ≃ (Fin m → Dom) :=
      Equiv.arrowCongr e_idx (Equiv.refl Dom)
    let A : Fin m → Matrix Dom Dom ℂ := fun i => if ℓ.succAbove i < ℓ then ρA else ρB
    have hA_psd : ∀ i, (A i).PosSemidef := fun i => by
      dsimp only [A]; split_ifs
      · exact hρA_psd
      · exact hρB_psd
    have hsub : ρ_compl ℓ = (matTensor A).submatrix e e := by
      ext z₁ z₂
      simp only [ρ_compl, Matrix.of_apply, Matrix.submatrix_apply, matTensor_apply, A, e,
        Equiv.arrowCongr_apply]
      refine Fintype.prod_equiv e_idx _ _ fun j => ?_
      have hspec : ℓ.succAbove (e_idx j) = j.1 :=
        (Fin.exists_succAbove_eq j.2).choose_spec
      simp [hspec]
    rw [hsub]
    exact (matTensor_posSemidef hA_psd).submatrix e
  have hρ_compl_tr : ∀ ℓ : Fin k, (ρ_compl ℓ).trace = 1 := fun ℓ => by
    simp only [Matrix.trace, Matrix.diag, ρ_compl, Matrix.of_apply]
    rw [← Fintype.prod_sum (fun (j : {j : Fin k // j ≠ ℓ}) (d : Dom) =>
      (if j.1 < ℓ then ρA else ρB) d d)]
    refine Finset.prod_eq_one fun j _ => ?_
    split_ifs
    · exact hρA_tr
    · exact hρB_tr
  -- Define E_down(Γ) = ∑ ℓ, Tr_{\bar ℓ}[(ρ_ℓ ⊗ I) Γ_ℓ]
  let E_down : Matrix (Fin k → Dom) (Fin k → Dom) ℂ → Matrix Dom Dom ℂ := fun Γ =>
    ∑ ℓ : Fin k,
      partialTraceLeft ((ρ_compl ℓ ⊗ₖ (1 : Matrix Dom Dom ℂ)) *
        Γ.submatrix (splitCoordEquiv ℓ).symm (splitCoordEquiv ℓ).symm)
  have hE_herm : ∀ Γ, Γ.IsHermitian → (E_down Γ).IsHermitian := fun Γ hΓ => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← krausAdjoint_stateInsertKraus (hρ_compl_psd ℓ)]
    exact (krausAdjoint_isHermitian _ (submatrix_equiv_isHermitian _ hΓ)).eq
  have hE_inner : ∀ Γ : Matrix (Fin k → Dom) (Fin k → Dom) ℂ,
      hsInnerRe Γ ((allOnes (Fin k → Dom) - matTensorPow k Ψ) ⊙ distProj (prodProbDist k μ)) =
        hsInnerRe (E_down Γ) ((allOnes Dom - Ψ) ⊙ distProj μ) := fun Γ => by
    have htele : ((allOnes (Fin k → Dom) - matTensorPow k Ψ) ⊙ distProj (prodProbDist k μ)) =
        ∑ ℓ : Fin k, matTensor (fun j : Fin k =>
          if j < ℓ then ρA else if j = ℓ then (allOnes Dom - Ψ) ⊙ distProj μ else ρB) := by
      have hsub_had : (allOnes (Fin k → Dom) - matTensorPow k Ψ) ⊙ distProj (prodProbDist k μ) =
          matTensorPow k ρB - matTensorPow k ρA := by
        rw [distProj_prodProbDist hμ.1 k]
        ext x y
        simp only [Matrix.hadamard_apply, Matrix.sub_apply, matTensorPow_apply, allOnes_apply,
          ρA, ρB, Finset.prod_mul_distrib]
        ring
      rw [hsub_had, matTensorPow_sub_eq_sum k ρA ρB]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      congr 1; funext j
      split_ifs
      · rfl
      · ext x y; simp [ρA, ρB, Matrix.hadamard_apply, allOnes_apply]; ring
      · rfl
    rw [htele, hsInnerRe_def, hsInner_def, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    simp only [E_down, hsInnerRe_def, hsInner_def, Matrix.conjTranspose_sum, Finset.sum_mul,
      Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    change hsInnerRe Γ _ = hsInnerRe _ ((allOnes Dom - Ψ) ⊙ distProj μ)
    rw [hsInnerRe_def, ← submatrix_equiv_hsInner (splitCoordEquiv ℓ).symm,
      matTensor_submatrix_splitCoord ℓ]
    have hcompl_eq : (Matrix.of fun (z₁ z₂ : {j : Fin k // j ≠ ℓ} → Dom) =>
        ∏ j : {j : Fin k // j ≠ ℓ},
          (if j.1 < ℓ then ρA else if j.1 = ℓ then (allOnes Dom - Ψ) ⊙ distProj μ else ρB)
            (z₁ j) (z₂ j)) = ρ_compl ℓ := by
      ext z₁ z₂; simp only [ρ_compl, Matrix.of_apply]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [j.2]
    rw [hcompl_eq]
    simp only [lt_self_iff_false, ↓reduceIte]
    change hsInnerRe _ _ = _
    rw [← krausMap_stateInsertKraus (hρ_compl_psd ℓ), hsInnerRe_krausMap,
      krausAdjoint_stateInsertKraus (hρ_compl_psd ℓ)]
  have hE_norm : ∀ Γ ∈ queryAdvSet (prodInp k inp), ∀ j : ι,
      opNorm (E_down Γ ⊙ disagreeMat inp j) ≤ (k : ℝ) := fun Γ hΓ j => by
    have hhad_sum : E_down Γ ⊙ disagreeMat inp j =
        ∑ ℓ : Fin k,
          partialTraceLeft ((ρ_compl ℓ ⊗ₖ (1 : Matrix Dom Dom ℂ)) *
            (Γ ⊙ disagreeMat (prodInp k inp) (ℓ, j)).submatrix
              (splitCoordEquiv ℓ).symm (splitCoordEquiv ℓ).symm) := by
      have hdist : (∑ ℓ : Fin k,
          partialTraceLeft ((ρ_compl ℓ ⊗ₖ (1 : Matrix Dom Dom ℂ)) *
            Γ.submatrix (splitCoordEquiv ℓ).symm (splitCoordEquiv ℓ).symm)) ⊙ disagreeMat inp j =
          ∑ ℓ : Fin k,
            partialTraceLeft ((ρ_compl ℓ ⊗ₖ (1 : Matrix Dom Dom ℂ)) *
              Γ.submatrix (splitCoordEquiv ℓ).symm (splitCoordEquiv ℓ).symm) ⊙
              disagreeMat inp j := by
        ext x y; simp [Matrix.hadamard_apply, Matrix.sum_apply, Finset.sum_mul]
      rw [hdist]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [partialTraceLeft_hadamard_kronecker, kronecker_one_mul_hadamard]
      congr 2
      rw [submatrix_equiv_hadamard]
      congr 1
      rw [disagreeMat_prodInp, matTensor_submatrix_splitCoord]
      have hall : (Matrix.of fun (z₁ z₂ : {j : Fin k // j ≠ ℓ} → Dom) =>
          ∏ i : {j : Fin k // j ≠ ℓ},
            (if i.1 = ℓ then disagreeMat inp j else allOnes Dom) (z₁ i) (z₂ i)) =
          allOnes ({j : Fin k // j ≠ ℓ} → Dom) := by
        ext z₁ z₂
        simp only [Matrix.of_apply, allOnes_apply]
        exact Finset.prod_eq_one fun i _ => by simp [i.2, allOnes_apply]
      rw [hall]; simp
    rw [hhad_sum]
    calc opNorm (∑ ℓ : Fin k,
            partialTraceLeft ((ρ_compl ℓ ⊗ₖ (1 : Matrix Dom Dom ℂ)) *
              (Γ ⊙ disagreeMat (prodInp k inp) (ℓ, j)).submatrix
                (splitCoordEquiv ℓ).symm (splitCoordEquiv ℓ).symm))
        ≤ ∑ ℓ : Fin k,
            opNorm (partialTraceLeft ((ρ_compl ℓ ⊗ₖ (1 : Matrix Dom Dom ℂ)) *
              (Γ ⊙ disagreeMat (prodInp k inp) (ℓ, j)).submatrix
                (splitCoordEquiv ℓ).symm (splitCoordEquiv ℓ).symm)) := opNorm_sum_le _ _
      _ ≤ ∑ ℓ : Fin k,
            opNorm ((Γ ⊙ disagreeMat (prodInp k inp) (ℓ, j)).submatrix
              (splitCoordEquiv ℓ).symm (splitCoordEquiv ℓ).symm) :=
          Finset.sum_le_sum fun ℓ _ =>
            opNorm_partialTraceLeft_state_le (hρ_compl_psd ℓ) (hρ_compl_tr ℓ) _
      _ = ∑ ℓ : Fin k, opNorm (Γ ⊙ disagreeMat (prodInp k inp) (ℓ, j)) := by
          refine Finset.sum_congr rfl fun ℓ _ => submatrix_equiv_opNorm _ _
      _ ≤ ∑ _ℓ : Fin k, (1 : ℝ) := Finset.sum_le_sum fun ℓ _ => hΓ.2.2 (ℓ, j)
      _ = (k : ℝ) := by simp
  -- Bound distGamma2 (prodProbDist k μ) (allOnes - matTensorPow k Ψ) using dual sup
  obtain ⟨hLk_comp, _, hLk_eq, _⟩ := equiv_avg_gamma2_query (prodInp_injective hinj k)
  obtain ⟨_, _, hL1_eq, _⟩ := equiv_avg_gamma2_query hinj
  have hBk_herm : (allOnes (Fin k → Dom) - matTensorPow k Ψ).IsHermitian :=
    allOnes_isHermitian.sub hΨk_mem.1.1.isHermitian
  have hBk_diag : ∀ x, (allOnes (Fin k → Dom) - matTensorPow k Ψ) x x = 0 := fun x => by
    simp [allOnes_apply, Matrix.sub_apply, hΨ_mem.1.2]
  have hB1_herm : (allOnes Dom - Ψ).IsHermitian :=
    allOnes_isHermitian.sub hΨ_mem.1.1.isHermitian
  have hB1_diag : ∀ x, (allOnes Dom - Ψ) x x = 0 := fun x => by
    simp [allOnes_apply, hΨ_mem.1.2 x]
  have hdist_le : distGamma2 (prodProbDist k μ) (allOnes (Fin k → Dom) - matTensorPow k Ψ)
      (disagreeMat (prodInp k inp)) ≤ (k : ℝ) * distAdv inp f μ δ := by
    rw [(hLk_eq (prodProbDist k μ) (prodProbDist_isProbDist hμ k) _ hBk_herm hBk_diag).1]
    refine csSup_le ⟨0, 0, zero_mem_queryAdvSet _, by simp [hsInnerRe_def, hsInner_def]⟩ ?_
    rintro _ ⟨Γ, hΓ, rfl⟩
    rw [hE_inner Γ]
    -- Zero out the diagonal of (1/k) • E_down Γ without changing inner product with zero-diag B1
    let Θ₀ : Matrix Dom Dom ℂ :=
      Matrix.of fun x y => if x = y then 0 else (((1 / (k : ℝ) : ℝ) : ℂ)) * E_down Γ x y
    have hΘ₀_mem : Θ₀ ∈ queryAdvSet inp := by
      refine ⟨?_, fun x => by simp [Θ₀], fun j => ?_⟩
      · ext x y
        simp only [Matrix.conjTranspose_apply, Θ₀, Matrix.of_apply]
        by_cases hxy : x = y
        · subst hxy; simp
        · have hyx : y ≠ x := Ne.symm hxy
          have hEh : star (E_down Γ y x) = E_down Γ x y := by
            simpa [Matrix.conjTranspose_apply] using
              congr_fun (congr_fun (hE_herm Γ hΓ.1).eq x) y
          simp only [hxy, hyx, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
          rw [← Complex.star_def, hEh, mul_comm]
      · have hhad : Θ₀ ⊙ disagreeMat inp j =
            (((1 / (k : ℝ) : ℝ) : ℂ)) • (E_down Γ ⊙ disagreeMat inp j) := by
          ext x y
          simp only [Θ₀, Matrix.hadamard_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
            disagreeMat_apply]
          by_cases hxy : x = y
          · subst hxy; simp
          · simp [hxy]
        rw [hhad, opNorm_smul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))]
        calc (1 / (k : ℝ)) * opNorm (E_down Γ ⊙ disagreeMat inp j)
            ≤ (1 / (k : ℝ)) * (k : ℝ) :=
              mul_le_mul_of_nonneg_left (hE_norm Γ hΓ j) (by positivity)
          _ = 1 := by
              have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
              field_simp
    have hinner_eq : hsInnerRe (E_down Γ) ((allOnes Dom - Ψ) ⊙ distProj μ) =
        (k : ℝ) * hsInnerRe Θ₀ ((allOnes Dom - Ψ) ⊙ distProj μ) := by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
      have hmul : ((k : ℝ) : ℂ) * (((1 / (k : ℝ) : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_mul]
        have h1 : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
        rw [h1, Complex.ofReal_one]
      simp only [hsInnerRe_def, hsInner_eq_sum]
      rw [← Complex.ofReal_re (k : ℝ)]
      have hsum_eq : ∑ x : Dom, ∑ y : Dom,
            star (E_down Γ x y) * ((allOnes Dom - Ψ) ⊙ distProj μ) x y =
          ((k : ℝ) : ℂ) * ∑ x : Dom, ∑ y : Dom,
            star (Θ₀ x y) * ((allOnes Dom - Ψ) ⊙ distProj μ) x y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hxy : x = y
        · subst hxy
          simp [Matrix.hadamard_apply, hB1_diag x]
        · simp only [Θ₀, Matrix.of_apply, hxy, ↓reduceIte, star_mul', Complex.star_def,
            Complex.conj_ofReal]
          calc star (E_down Γ x y) * ((allOnes Dom - Ψ) ⊙ distProj μ) x y
              = 1 * (star (E_down Γ x y) * ((allOnes Dom - Ψ) ⊙ distProj μ) x y) := by ring
            _ = (((k : ℝ) : ℂ) * (((1 / (k : ℝ) : ℝ) : ℂ))) *
                  (star (E_down Γ x y) * ((allOnes Dom - Ψ) ⊙ distProj μ) x y) := by rw [hmul]
            _ = ((k : ℝ) : ℂ) *
                  ((((1 / (k : ℝ) : ℝ) : ℂ)) * (starRingEnd ℂ) (E_down Γ x y) *
                    ((allOnes Dom - Ψ) ⊙ distProj μ) x y) := by
                rw [Complex.star_def]; ring
      rw [hsum_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hinner_eq, ← hΨ_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [(hL1_eq μ hμ (allOnes Dom - Ψ) hB1_herm hB1_diag).1]
    obtain ⟨hL1_comp, _, _, _⟩ := equiv_avg_gamma2_query hinj
    have hcont : Continuous (fun Γ' : Matrix Dom Dom ℂ =>
        hsInnerRe Γ' ((allOnes Dom - Ψ) ⊙ distProj μ)) := by
      have hEq : (fun Γ' : Matrix Dom Dom ℂ =>
          hsInnerRe Γ' ((allOnes Dom - Ψ) ⊙ distProj μ)) = fun Γ' =>
          (∑ x, ∑ y, star (Γ' x y) * ((allOnes Dom - Ψ) ⊙ distProj μ) x y).re := by
        ext Γ'; simp [hsInnerRe_def, hsInner_eq_sum]
      rw [hEq]; fun_prop
    obtain ⟨Γ₁, _, hΓ₁_max⟩ :=
      hL1_comp.exists_isMaxOn ⟨0, zero_mem_queryAdvSet inp⟩ hcont.continuousOn
    exact le_csSup ⟨hsInnerRe Γ₁ _, by rintro _ ⟨Γ', hΓ', rfl⟩; exact hΓ₁_max hΓ'⟩
      ⟨Θ₀, hΘ₀_mem, rfl⟩
  exact hadv_le.trans hdist_le

/-- Theorem 5.6 (`thm:direct-sum-distributional-adversary`): two-sided direct-sum theorem for the
distributional adversary measure:
`k * Adv_ε^μ(f) ≤ Adv_ε^{μ^{⊗ k}}(f^{⊗ k}) ≤ k * Adv_{1 - (1 - ε)^{1/k}}^μ(f)`. -/
theorem direct_sum_distributional_adversary {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]
    [Fintype Ω] {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ) {ε : ℝ} (hε1 : ε < 1)
    {k : ℕ} (hk : 0 < k)
    (hne : (validGramSet f μ (1 - (1 - ε) ^ (1 / (k : ℝ)))).Nonempty) :
    (k : ℝ) * distAdv inp f μ ε ≤
      distAdv (prodInp k inp) (prodSearchProblem k f) (prodProbDist k μ) ε ∧
    distAdv (prodInp k inp) (prodSearchProblem k f) (prodProbDist k μ) ε ≤
      (k : ℝ) * distAdv inp f μ (1 - (1 - ε) ^ (1 / (k : ℝ))) := by
  have hne_k : (validGramSet (prodSearchProblem k f) (prodProbDist k μ) ε).Nonempty := by
    obtain ⟨Ψ, hΨ⟩ := hne
    exact ⟨matTensorPow k Ψ, matTensorPow_mem_validGramSet hμ hε1 hk hΨ⟩
  exact ⟨direct_sum_lower_bound hinj hμ hk hne_k, direct_sum_upper_bound hinj hμ hε1 hk hne⟩

end DirectSumUpper

end

end Papers.arxiv_2610_06835
