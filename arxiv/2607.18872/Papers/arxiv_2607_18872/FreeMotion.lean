module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Kumar Singh, Abhishek Dhar, Sanjay
   Moudgalya, "Absence of hidden analytic conserved quantities in harmonically confined rods",
   arXiv:2607.18872 (v2), https://arxiv.org/abs/2607.18872v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18872.Defs
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# Exhaustive Analytic Conserved Quantities for Free Harmonic Motion

Formalizes Section 3 (`\label{th:freemotion}`, `main2_copy_.tex:496-602`) of Singh, Dhar, and
Moudgalya (`arXiv:2607.18872v2`):
1. Bridge between the free-motion time derivative `freeTimeDeriv` and the complex rotation
   generator `complexRotGen` (`\mathcal{L}`).
2. Eigenvalue action of `complexRotGen` on monomials and equivalence with balanced degrees.
3. Generation of balanced polynomials by `{z_i \bar{z}_j}` and by `{C_{ij}^+, C_{ij}^-}`.
4. Characterization of `U(1)` phase-rotation invariance.
5. Main Theorem 3.1 (`theorem_free_motion`) and full equivalences.
6. Formal power series extension (`PhasePowerSeries`, `freeTimeDerivPS`, `complexRotGenPS`).
-/

namespace Papers.arxiv_2607_18872

open scoped BigOperators

public section

/-! ## 1. Complex coordinate differential operator bridge -/

theorem freeTimeDeriv_C {N : ℕ} (c : ℂ) :
    freeTimeDeriv (N := N) (MvPolynomial.C c) = 0 := by
  simp [freeTimeDeriv_def]

theorem freeTimeDeriv_add {N : ℕ} (P Q : PhasePoly N) :
    freeTimeDeriv (P + Q) = freeTimeDeriv P + freeTimeDeriv Q := by
  simp only [freeTimeDeriv_def, map_add, mul_add, add_sub_add_comm, Finset.sum_add_distrib]

theorem freeTimeDeriv_smul {N : ℕ} (c : ℂ) (P : PhasePoly N) :
    freeTimeDeriv (c • P) = c • freeTimeDeriv P := by
  rw [freeTimeDeriv_def, freeTimeDeriv_def]
  simp_rw [(MvPolynomial.pderiv _).map_smul, mul_smul_comm, ← smul_sub, ← Finset.smul_sum]

theorem freeTimeDeriv_mul {N : ℕ} (P Q : PhasePoly N) :
    freeTimeDeriv (P * Q) = freeTimeDeriv P * Q + P * freeTimeDeriv Q := by
  simp only [freeTimeDeriv_def, MvPolynomial.pderiv_mul]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem freeTimeDeriv_xVar {N : ℕ} (i : Fin N) :
    freeTimeDeriv (xVar i) = pVar i := by
  rw [freeTimeDeriv_def, xVar_def]
  have h1 : ∀ j : Fin N,
      MvPolynomial.pderiv (Sum.inl j) (MvPolynomial.X (Sum.inl i) : PhasePoly N) =
        if j = i then 1 else 0 := by
    intro j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have h2 : ∀ j : Fin N,
      MvPolynomial.pderiv (Sum.inr j) (MvPolynomial.X (Sum.inl i) : PhasePoly N) = 0 := by
    intro j
    exact MvPolynomial.pderiv_X_of_ne (by simp)
  simp only [h1, h2, mul_zero, sub_zero, mul_ite, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

theorem freeTimeDeriv_pVar {N : ℕ} (i : Fin N) :
    freeTimeDeriv (pVar i) = -xVar i := by
  rw [freeTimeDeriv_def, pVar_def]
  have h1 : ∀ j : Fin N,
      MvPolynomial.pderiv (Sum.inl j) (MvPolynomial.X (Sum.inr i) : PhasePoly N) = 0 := by
    intro j
    exact MvPolynomial.pderiv_X_of_ne (by simp)
  have h2 : ∀ j : Fin N,
      MvPolynomial.pderiv (Sum.inr j) (MvPolynomial.X (Sum.inr i) : PhasePoly N) =
        if j = i then 1 else 0 := by
    intro j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  simp only [h1, h2, mul_zero, zero_sub, mul_ite, mul_one, Finset.sum_neg_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem complexRotGen_C {N : ℕ} (c : ℂ) :
    complexRotGen (N := N) (MvPolynomial.C c) = 0 := by
  simp [complexRotGen_def]

theorem complexRotGen_add {N : ℕ} (P Q : ComplexPhasePoly N) :
    complexRotGen (P + Q) = complexRotGen P + complexRotGen Q := by
  simp only [complexRotGen_def, map_add, mul_add, add_sub_add_comm, Finset.sum_add_distrib]

theorem complexRotGen_smul {N : ℕ} (c : ℂ) (P : ComplexPhasePoly N) :
    complexRotGen (c • P) = c • complexRotGen P := by
  rw [complexRotGen_def, complexRotGen_def]
  simp_rw [(MvPolynomial.pderiv _).map_smul, mul_smul_comm, ← smul_sub, ← Finset.smul_sum]

theorem complexRotGen_sub {N : ℕ} (P Q : ComplexPhasePoly N) :
    complexRotGen (P - Q) = complexRotGen P - complexRotGen Q := by
  rw [sub_eq_add_neg, complexRotGen_add, ← neg_one_smul ℂ Q, complexRotGen_smul, neg_one_smul,
    ← sub_eq_add_neg]

theorem complexRotGen_mul {N : ℕ} (P Q : ComplexPhasePoly N) :
    complexRotGen (P * Q) = complexRotGen P * Q + P * complexRotGen Q := by
  simp only [complexRotGen_def, MvPolynomial.pderiv_mul]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem complexRotGen_zCoord {N : ℕ} (i : Fin N) :
    complexRotGen (zCoord i) = zCoord i := by
  rw [complexRotGen_def, zCoord_def]
  have h1 : ∀ j : Fin N,
      MvPolynomial.pderiv (Sum.inl j) (MvPolynomial.X (Sum.inl i) : ComplexPhasePoly N) =
        if j = i then 1 else 0 := by
    intro j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have h2 : ∀ j : Fin N,
      MvPolynomial.pderiv (Sum.inr j) (MvPolynomial.X (Sum.inl i) : ComplexPhasePoly N) = 0 := by
    intro j
    exact MvPolynomial.pderiv_X_of_ne (by simp)
  simp only [h1, h2, mul_zero, sub_zero, mul_ite, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, zCoord_def]

theorem complexRotGen_zBarCoord {N : ℕ} (i : Fin N) :
    complexRotGen (zBarCoord i) = -zBarCoord i := by
  rw [complexRotGen_def, zBarCoord_def]
  have h1 : ∀ j : Fin N,
      MvPolynomial.pderiv (Sum.inl j) (MvPolynomial.X (Sum.inr i) : ComplexPhasePoly N) = 0 := by
    intro j
    exact MvPolynomial.pderiv_X_of_ne (by simp)
  have h2 : ∀ j : Fin N,
      MvPolynomial.pderiv (Sum.inr j) (MvPolynomial.X (Sum.inr i) : ComplexPhasePoly N) =
        if j = i then 1 else 0 := by
    intro j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  simp only [h1, h2, mul_zero, zero_sub, mul_ite, mul_one, Finset.sum_neg_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zBarCoord_def]

/-- Complex coordinate bridge for the free-motion time derivative (`main2_copy_.tex:563-565`):
`\tilde{Q} \mapsto -i \mathcal{L}[\tilde{Q}]`. -/
theorem toComplexAlgEquiv_freeTimeDeriv {N : ℕ} (Q : PhasePoly N) :
    toComplexAlgEquiv N (freeTimeDeriv Q) =
      (-Complex.I) • complexRotGen (toComplexAlgEquiv N Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [freeTimeDeriv_C, map_zero, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq, complexRotGen_C, smul_zero]
  | add P Q hP hQ =>
    rw [freeTimeDeriv_add, map_add, hP, hQ, map_add, complexRotGen_add, smul_add]
  | mul_X P v hP =>
    have hvar : toComplexAlgEquiv N (freeTimeDeriv (MvPolynomial.X v)) =
        (-Complex.I) • complexRotGen (toComplexAlgEquiv N (MvPolynomial.X v)) := by
      cases v with
      | inl i =>
        rw [← xVar_def, freeTimeDeriv_xVar, toComplexAlgEquiv_pVar, toComplexAlgEquiv_xVar,
          complexRotGen_smul, complexRotGen_add, complexRotGen_zCoord, complexRotGen_zBarCoord,
          smul_smul, ← sub_eq_add_neg]
        congr 1
        ring
      | inr i =>
        rw [← pVar_def, freeTimeDeriv_pVar, map_neg, toComplexAlgEquiv_xVar,
          toComplexAlgEquiv_pVar, complexRotGen_smul, complexRotGen_sub, complexRotGen_zCoord,
          complexRotGen_zBarCoord, smul_smul, sub_neg_eq_add]
        have hI : (-Complex.I) * (-Complex.I / 2 : ℂ) = (-1 / 2 : ℂ) := by
          linear_combination (1 / 2 : ℂ) * Complex.I_sq
        rw [hI, neg_div, neg_smul]
    rw [freeTimeDeriv_mul, map_add, map_mul, map_mul, map_mul, hP, hvar, complexRotGen_mul,
      smul_add, smul_mul_assoc, mul_smul_comm]

/-- A polynomial `Q` is conserved under free motion iff `\mathcal{L}[\tilde{Q}] = 0`
(`main2_copy_.tex:569`). -/
theorem isFreeConserved_iff_complexRotGen_eq_zero {N : ℕ} (Q : PhasePoly N) :
    IsFreeConserved Q ↔ complexRotGen (toComplexAlgEquiv N Q) = 0 := by
  rw [isFreeConserved_iff, ← (toComplexAlgEquiv N).injective.eq_iff, map_zero,
    toComplexAlgEquiv_freeTimeDeriv, smul_eq_zero]
  simp [Complex.I_ne_zero]

/-! ## 2. Eigenvalue action of `\mathcal{L}` on monomials -/

/-- Total holomorphic `z`-degree `|\mathbf{r}| = \sum_{i=1}^N r_i` (`main2_copy_.tex:575`). -/
def zDeg {N : ℕ} (d : PhaseVar N →₀ ℕ) : ℕ :=
  ∑ i : Fin N, d (Sum.inl i)

/-- Total antiholomorphic `\bar{z}`-degree `|\mathbf{s}| = \sum_{i=1}^N s_i`
(`main2_copy_.tex:575`). -/
def zBarDeg {N : ℕ} (d : PhaseVar N →₀ ℕ) : ℕ :=
  ∑ i : Fin N, d (Sum.inr i)

/-- Degree imbalance `|\mathbf{r}| - |\mathbf{s}|` (`main2_copy_.tex:575`). -/
def deltaDeg {N : ℕ} (d : PhaseVar N →₀ ℕ) : ℤ :=
  (zDeg d : ℤ) - (zBarDeg d : ℤ)

/-- Balancedness of a complex-coordinate polynomial: every monomial has equal `z`- and
`\bar{z}`-degree (`main2_copy_.tex:578`). -/
def IsBalanced {N : ℕ} (P : ComplexPhasePoly N) : Prop :=
  ∀ d ∈ P.support, zDeg d = zBarDeg d

theorem zDeg_def {N : ℕ} (d : PhaseVar N →₀ ℕ) :
    zDeg d = ∑ i : Fin N, d (Sum.inl i) := by rfl

theorem zBarDeg_def {N : ℕ} (d : PhaseVar N →₀ ℕ) :
    zBarDeg d = ∑ i : Fin N, d (Sum.inr i) := by rfl

theorem deltaDeg_def {N : ℕ} (d : PhaseVar N →₀ ℕ) :
    deltaDeg d = (zDeg d : ℤ) - (zBarDeg d : ℤ) := by rfl

@[simp]
theorem isBalanced_iff {N : ℕ} (P : ComplexPhasePoly N) :
    IsBalanced P ↔ ∀ d ∈ P.support, zDeg d = zBarDeg d := by rfl

private lemma zDeg_add {N : ℕ} (d₁ d₂ : PhaseVar N →₀ ℕ) :
    zDeg (d₁ + d₂) = zDeg d₁ + zDeg d₂ := by
  simp [zDeg_def, Finset.sum_add_distrib]

private lemma zBarDeg_add {N : ℕ} (d₁ d₂ : PhaseVar N →₀ ℕ) :
    zBarDeg (d₁ + d₂) = zBarDeg d₁ + zBarDeg d₂ := by
  simp [zBarDeg_def, Finset.sum_add_distrib]

private lemma degree_eq_zDeg_add_zBarDeg {N : ℕ} (d : PhaseVar N →₀ ℕ) :
    d.degree = zDeg d + zBarDeg d := by
  classical
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [zDeg_def, zBarDeg_def, Fintype.sum_sum_type]

/-- Monomials are eigenfunctions of `\mathcal{L}` with eigenvalue `|\mathbf{r}| - |\mathbf{s}|`
(`main2_copy_.tex:574-575`). -/
theorem complexRotGen_monomial {N : ℕ} (d : PhaseVar N →₀ ℕ) (c : ℂ) :
    complexRotGen (MvPolynomial.monomial d c) =
      ((deltaDeg d : ℂ) * c) • MvPolynomial.monomial d 1 := by
  rw [complexRotGen_def]
  have hterm : ∀ i : Fin N,
      zCoord i * MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.monomial d c) -
        zBarCoord i * MvPolynomial.pderiv (Sum.inr i) (MvPolynomial.monomial d c) =
      ((d (Sum.inl i) : ℂ) - (d (Sum.inr i) : ℂ)) • MvPolynomial.monomial d c := by
    intro i
    rw [zCoord_def, zBarCoord_def, MvPolynomial.X_mul_pderiv_monomial,
      MvPolynomial.X_mul_pderiv_monomial, ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ,
      ← sub_smul]
  simp_rw [hterm, ← Finset.sum_smul, Finset.sum_sub_distrib, ← Nat.cast_sum, ← zDeg_def,
    ← zBarDeg_def, deltaDeg_def]
  rw [MvPolynomial.smul_monomial, MvPolynomial.smul_monomial, smul_eq_mul, smul_eq_mul, mul_one]
  push_cast
  rfl

/-- Coefficient formula for `\mathcal{L}[P]` (`main2_copy_.tex:575`). -/
theorem coeff_complexRotGen {N : ℕ} (P : ComplexPhasePoly N) (d : PhaseVar N →₀ ℕ) :
    (complexRotGen P).coeff d = (deltaDeg d : ℂ) * P.coeff d := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    rw [complexRotGen_add]
    simp [hP, hQ, mul_add]
  | monomial e c =>
    rw [complexRotGen_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : e = d
    · subst h; simp
    · simp [h]

/-- `\mathcal{L}[P] = 0` iff `P` is a sum of balanced monomials (`main2_copy_.tex:578`). -/
theorem complexRotGen_eq_zero_iff_isBalanced {N : ℕ} (P : ComplexPhasePoly N) :
    complexRotGen P = 0 ↔ IsBalanced P := by
  classical
  rw [MvPolynomial.ext_iff, isBalanced_iff]
  constructor
  · intro h d hd
    have hc : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have h0 := h d
    rw [coeff_complexRotGen, show (0 : ComplexPhasePoly N).coeff d = 0 from rfl, mul_eq_zero]
      at h0
    rcases h0 with hdeg | hzero
    · have hdz : deltaDeg d = 0 := Int.cast_eq_zero.mp hdeg
      rw [deltaDeg_def, sub_eq_zero] at hdz
      exact Int.natCast_inj.mp hdz
    · exact absurd hzero hc
  · intro h d
    rw [coeff_complexRotGen, show (0 : ComplexPhasePoly N).coeff d = 0 from rfl]
    by_cases hd : d ∈ P.support
    · have heq := h d hd
      simp [deltaDeg_def, heq]
    · simp [MvPolynomial.notMem_support_iff.mp hd]

/-! ## 3. Generation of balanced and free-conserved subalgebras -/

private lemma monomial_one_mem_balancedComplexSubalgebra {N : ℕ} :
    ∀ (k : ℕ) (d : PhaseVar N →₀ ℕ), zDeg d = k → zBarDeg d = k →
      MvPolynomial.monomial d (1 : ℂ) ∈ balancedComplexSubalgebra N
  | 0, d, hz, hzb => by
    have hd : d = 0 := by
      ext v
      cases v with
      | inl i =>
        have hi : d (Sum.inl i) ≤ zDeg d := by
          rw [zDeg_def]
          exact Finset.single_le_sum (f := fun j => d (Sum.inl j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      | inr i =>
        have hi : d (Sum.inr i) ≤ zBarDeg d := by
          rw [zBarDeg_def]
          exact Finset.single_le_sum (f := fun j => d (Sum.inr j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
    subst hd
    simp [MvPolynomial.monomial_zero', (balancedComplexSubalgebra N).one_mem]
  | k + 1, d, hz, hzb => by
    have hne1 : ∑ i : Fin N, d (Sum.inl i) ≠ 0 := by rw [← zDeg_def, hz]; omega
    have hne2 : ∑ j : Fin N, d (Sum.inr j) ≠ 0 := by rw [← zBarDeg_def, hzb]; omega
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
    let e : PhaseVar N →₀ ℕ := Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1
    have he : e ≤ d := by
      intro v
      rcases v with a | b
      · by_cases ha : a = i
        · subst ha; simp [e, Nat.one_le_iff_ne_zero.mpr hi]
        · simp [e, ha]
      · by_cases hb : b = j
        · subst hb; simp [e, Nat.one_le_iff_ne_zero.mpr hj]
        · simp [e, hb]
    let d' : PhaseVar N →₀ ℕ := d - e
    have hd : d = e + d' := (add_tsub_cancel_of_le he).symm
    have hez : zDeg e = 1 := by simp [e, zDeg_def, Finsupp.single_apply]
    have hezb : zBarDeg e = 1 := by simp [e, zBarDeg_def, Finsupp.single_apply]
    have hd'z : zDeg d' = k := by
      have := congrArg zDeg hd
      rw [zDeg_add, hez, hz] at this
      omega
    have hd'zb : zBarDeg d' = k := by
      have := congrArg zBarDeg hd
      rw [zBarDeg_add, hezb, hzb] at this
      omega
    have hmul : MvPolynomial.monomial d (1 : ℂ) =
        (zCoord i * zBarCoord j) * MvPolynomial.monomial d' (1 : ℂ) := by
      rw [zCoord_def, zBarCoord_def, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
        ← hd]
    rw [hmul]
    refine Subalgebra.mul_mem _ ?_ (monomial_one_mem_balancedComplexSubalgebra k d' hd'z hd'zb)
    rw [balancedComplexSubalgebra_def]
    exact Algebra.subset_adjoin ⟨(i, j), rfl⟩

/-- A complex-coordinate polynomial is balanced iff it lies in `\mathbb{C}[\{z_i \bar{z}_j\}]`
(`main2_copy_.tex:578-583`). -/
theorem isBalanced_iff_mem_balancedComplexSubalgebra {N : ℕ} (P : ComplexPhasePoly N) :
    IsBalanced P ↔ P ∈ balancedComplexSubalgebra N := by
  constructor
  · intro hP
    rw [P.as_sum]
    refine Subalgebra.sum_mem _ fun d hd => ?_
    have hdeg := hP d hd
    have hmon := monomial_one_mem_balancedComplexSubalgebra (zDeg d) d rfl hdeg.symm
    rw [← mul_one (P.coeff d), ← smul_eq_mul, ← MvPolynomial.smul_monomial]
    exact Subalgebra.smul_mem _ hmon (P.coeff d)
  · intro hP
    rw [← complexRotGen_eq_zero_iff_isBalanced]
    rw [balancedComplexSubalgebra_def] at hP
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      rw [complexRotGen_mul, complexRotGen_zCoord, complexRotGen_zBarCoord]
      ring
    · intro c
      rw [MvPolynomial.algebraMap_eq, complexRotGen_C]
    · intro x y _ _ hx hy
      rw [complexRotGen_add, hx, hy, add_zero]
    · intro x y _ _ hx hy
      rw [complexRotGen_mul, hx, hy, zero_mul, mul_zero, add_zero]

/-- Product `z_i \bar{z}_j` in phase-space variables
(`main2_copy_.tex:594-595`). -/
theorem zVar_mul_zBarVar {N : ℕ} (i j : Fin N) :
    zVar i * zBarVar j = quadPlus i j - Complex.I • quadMinus i j := by
  rw [zVar_def, zBarVar_def, quadPlus_def, quadMinus_def]
  simp only [smul_sub, smul_add, mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← sq, Complex.I_sq, neg_one_smul]
  abel

/-- `quadPlus i j` expressed in complex coordinates (`main2_copy_.tex:595`). -/
theorem toComplexAlgEquiv_quadPlus {N : ℕ} (i j : Fin N) :
    toComplexAlgEquiv N (quadPlus i j) =
      (1 / 2 : ℂ) • (zCoord i * zBarCoord j + zCoord j * zBarCoord i) := by
  simp only [quadPlus_def, map_add, map_mul, toComplexAlgEquiv_xVar, toComplexAlgEquiv_pVar]
  have h1 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
  have h2 : (-Complex.I / 2 : ℂ) * (-Complex.I / 2 : ℂ) = (-1 / 4 : ℂ) := by
    linear_combination (1 / 4 : ℂ) * Complex.I_sq
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, h1, h2, add_mul, mul_add, sub_mul,
    mul_sub, smul_add, smul_sub]
  rw [mul_comm (zBarCoord i) (zCoord j)]
  module

/-- `quadMinus i j` expressed in complex coordinates (`main2_copy_.tex:595`). -/
theorem toComplexAlgEquiv_quadMinus {N : ℕ} (i j : Fin N) :
    toComplexAlgEquiv N (quadMinus i j) =
      (Complex.I / 2 : ℂ) • (zCoord i * zBarCoord j - zCoord j * zBarCoord i) := by
  simp only [quadMinus_def, map_sub, map_mul, toComplexAlgEquiv_xVar, toComplexAlgEquiv_pVar]
  have h1 : (1 / 2 : ℂ) * (-Complex.I / 2 : ℂ) = (-Complex.I / 4 : ℂ) := by ring
  have h2 : (-Complex.I / 2 : ℂ) * (1 / 2 : ℂ) = (-Complex.I / 4 : ℂ) := by ring
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, h1, h2, add_mul, mul_add, sub_mul,
    mul_sub, smul_add, smul_sub]
  rw [mul_comm (zBarCoord i) (zCoord j)]
  module

/-- Change of variables identifies `\mathbb{C}[\{C_{ij}^+, C_{ij}^-\}]` with
`\mathbb{C}[\{z_i \bar{z}_j\}]` (`main2_copy_.tex:594-595`). -/
theorem freeConservedSubalgebra_map_eq_balanced {N : ℕ} (Q : PhasePoly N) :
    Q ∈ freeConservedSubalgebra N ↔ toComplexAlgEquiv N Q ∈ balancedComplexSubalgebra N := by
  constructor
  · intro hQ
    rw [freeConservedSubalgebra_def] at hQ
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hQ
    · rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
      · rw [toComplexAlgEquiv_quadPlus]
        refine Subalgebra.smul_mem _ (Subalgebra.add_mem _ ?_ ?_) _
        · rw [balancedComplexSubalgebra_def]; exact Algebra.subset_adjoin ⟨(i, j), rfl⟩
        · rw [balancedComplexSubalgebra_def]; exact Algebra.subset_adjoin ⟨(j, i), rfl⟩
      · rw [toComplexAlgEquiv_quadMinus]
        refine Subalgebra.smul_mem _ (Subalgebra.sub_mem _ ?_ ?_) _
        · rw [balancedComplexSubalgebra_def]; exact Algebra.subset_adjoin ⟨(i, j), rfl⟩
        · rw [balancedComplexSubalgebra_def]; exact Algebra.subset_adjoin ⟨(j, i), rfl⟩
    · intro c
      rw [AlgEquiv.commutes]
      exact Subalgebra.algebraMap_mem _ c
    · intro x y _ _ hx hy
      rw [map_add]
      exact Subalgebra.add_mem _ hx hy
    · intro x y _ _ hx hy
      rw [map_mul]
      exact Subalgebra.mul_mem _ hx hy
  · intro hP
    have hsymm : ∀ P ∈ balancedComplexSubalgebra N,
        (toComplexAlgEquiv N).symm P ∈ freeConservedSubalgebra N := by
      intro P hPm
      rw [balancedComplexSubalgebra_def] at hPm
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hPm
      · rintro _ ⟨⟨i, j⟩, rfl⟩
        rw [map_mul, toComplexAlgEquiv_symm_zCoord, toComplexAlgEquiv_symm_zBarCoord,
          zVar_mul_zBarVar]
        refine Subalgebra.sub_mem _ ?_ (Subalgebra.smul_mem _ ?_ _)
        · rw [freeConservedSubalgebra_def]
          exact Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)
        · rw [freeConservedSubalgebra_def]
          exact Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩)
      · intro c
        rw [AlgEquiv.commutes]
        exact Subalgebra.algebraMap_mem _ c
      · intro x y _ _ hx hy
        rw [map_add]
        exact Subalgebra.add_mem _ hx hy
      · intro x y _ _ hx hy
        rw [map_mul]
        exact Subalgebra.mul_mem _ hx hy
    simpa using hsymm (toComplexAlgEquiv N Q) hP

/-! ## 4. U(1) action characterization -/

/-- Phase-space `U(1)` rotation action in complex coordinates:
`(z_i, \bar{z}_i) \mapsto (e^{-i\theta} z_i, e^{i\theta} \bar{z}_i)`
(`main2_copy_.tex:534`). -/
noncomputable def complexU1Action {N : ℕ} (θ : ℝ) :
    ComplexPhasePoly N →ₐ[ℂ] ComplexPhasePoly N :=
  MvPolynomial.aeval fun v => match v with
    | Sum.inl i => Complex.exp (-Complex.I * θ) • zCoord i
    | Sum.inr i => Complex.exp (Complex.I * θ) • zBarCoord i

theorem complexU1Action_def {N : ℕ} (θ : ℝ) :
    complexU1Action (N := N) θ =
      MvPolynomial.aeval fun v => match v with
        | Sum.inl i => Complex.exp (-Complex.I * θ) • zCoord i
        | Sum.inr i => Complex.exp (Complex.I * θ) • zBarCoord i := by rfl

@[simp]
theorem complexU1Action_zCoord {N : ℕ} (θ : ℝ) (i : Fin N) :
    complexU1Action θ (zCoord i) = Complex.exp (-Complex.I * θ) • zCoord i := by
  simp [complexU1Action_def, zCoord_def]

@[simp]
theorem complexU1Action_zBarCoord {N : ℕ} (θ : ℝ) (i : Fin N) :
    complexU1Action θ (zBarCoord i) = Complex.exp (Complex.I * θ) • zBarCoord i := by
  simp [complexU1Action_def, zBarCoord_def]

/-- Conjugation of `u1Action` to `complexU1Action` (`main2_copy_.tex:551-558`). -/
theorem toComplexAlgEquiv_u1Action {N : ℕ} (θ : ℝ) (Q : PhasePoly N) :
    toComplexAlgEquiv N (u1Action θ Q) = complexU1Action θ (toComplexAlgEquiv N Q) := by
  have hcomp :
      ((toComplexAlgEquiv N).toAlgHom.comp (u1Action θ)) =
        (complexU1Action θ).comp (toComplexAlgEquiv N).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro v
    have hexp1 : Complex.exp (-Complex.I * θ) =
        (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
      have h := Complex.exp_mul_I (-θ)
      simpa [mul_comm, Real.cos_neg, Real.sin_neg, sub_eq_add_neg, mul_neg] using h
    have hexp2 : Complex.exp (Complex.I * θ) =
        (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
      have h := Complex.exp_mul_I θ
      simpa [mul_comm] using h
    change toComplexAlgEquiv N (u1Action θ (MvPolynomial.X v)) =
      complexU1Action θ (toComplexAlgEquiv N (MvPolynomial.X v))
    cases v with
    | inl i =>
      rw [← xVar_def, u1Action_xVar, map_add, map_smul, map_smul, toComplexAlgEquiv_xVar,
        toComplexAlgEquiv_pVar]
      simp only [map_add, map_smul, complexU1Action_zCoord, complexU1Action_zBarCoord,
        smul_add, smul_sub, smul_smul, hexp1, hexp2]
      have hI1 : (Real.sin θ : ℂ) * (-Complex.I / 2 : ℂ) =
          -(Complex.I * (Real.sin θ : ℂ)) / 2 := by ring
      have hI2 : (1 / 2 : ℂ) * ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) =
          (Real.cos θ : ℂ) * (1 / 2 : ℂ) - (Complex.I * (Real.sin θ : ℂ)) / 2 := by ring
      have hI3 : (1 / 2 : ℂ) * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) =
          (Real.cos θ : ℂ) * (1 / 2 : ℂ) + (Complex.I * (Real.sin θ : ℂ)) / 2 := by ring
      rw [hI1, hI2, hI3]
      module
    | inr i =>
      rw [← pVar_def, u1Action_pVar, map_add, map_smul, map_smul, toComplexAlgEquiv_xVar,
        toComplexAlgEquiv_pVar]
      simp only [map_sub, map_smul, complexU1Action_zCoord, complexU1Action_zBarCoord,
        smul_add, smul_sub, smul_smul, hexp1, hexp2]
      have h1 : (-Complex.I / 2 : ℂ) * ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) =
          (-(Real.sin θ : ℂ)) * (1 / 2 : ℂ) + (Real.cos θ : ℂ) * (-Complex.I / 2 : ℂ) := by
        linear_combination ((Real.sin θ : ℂ) / 2 : ℂ) * Complex.I_sq
      have h2 : (-Complex.I / 2 : ℂ) * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) =
          (Real.sin θ : ℂ) * (1 / 2 : ℂ) + (Real.cos θ : ℂ) * (-Complex.I / 2 : ℂ) := by
        linear_combination (-(Real.sin θ : ℂ) / 2 : ℂ) * Complex.I_sq
      have h3 : (-(Real.sin θ : ℂ)) * (1 / 2 : ℂ) = -(Real.sin θ : ℂ) * (1 / 2 : ℂ) := by ring
      rw [h1, h2, h3]
      module
  exact DFunLike.congr_fun hcomp Q

private lemma complexU1Action_monomial {N : ℕ} (θ : ℝ) (d : PhaseVar N →₀ ℕ) (c : ℂ) :
    complexU1Action θ (MvPolynomial.monomial d c) =
      MvPolynomial.monomial d (Complex.exp (-Complex.I * (deltaDeg d : ℂ) * θ) * c) := by
  classical
  let w : PhaseVar N → ℂ := fun v => match v with
    | Sum.inl _ => Complex.exp (-Complex.I * θ)
    | Sum.inr _ => Complex.exp (Complex.I * θ)
  have haeval : complexU1Action (N := N) θ =
      MvPolynomial.aeval fun v => w v • MvPolynomial.X v := by
    rw [complexU1Action_def]
    congr 1
    funext v
    cases v <;> simp [w, zCoord_def, zBarCoord_def]
  rw [haeval, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod :
      (d.prod fun v k => (w v • MvPolynomial.X v : ComplexPhasePoly N) ^ k) =
        MvPolynomial.C (d.prod fun v k => w v ^ k) * d.prod fun v k => MvPolynomial.X v ^ k := by
    have hpow : ∀ v k, (w v • MvPolynomial.X v : ComplexPhasePoly N) ^ k =
        MvPolynomial.C (w v ^ k) * MvPolynomial.X v ^ k := by
      intro v k
      rw [MvPolynomial.smul_eq_C_mul, mul_pow, ← map_pow]
    simp_rw [hpow]
    rw [Finsupp.prod_mul, map_finsuppProd]
  rw [hprod, ← mul_assoc, mul_comm (MvPolynomial.C c), mul_assoc, ← MvPolynomial.monomial_eq,
    MvPolynomial.C_mul_monomial]
  have hw : (d.prod fun v k => w v ^ k) = Complex.exp (-Complex.I * (deltaDeg d : ℂ) * θ) := by
    rw [Finsupp.prod_fintype _ _ (by intro; simp), Fintype.prod_sum_type]
    simp only [w]
    have hl : (∏ i : Fin N, Complex.exp (-Complex.I * θ) ^ d (Sum.inl i)) =
        Complex.exp (∑ i : Fin N, (d (Sum.inl i) : ℂ) * (-Complex.I * θ)) := by
      simp_rw [← Complex.exp_nat_mul]
      rw [Complex.exp_sum]
    have hr : (∏ i : Fin N, Complex.exp (Complex.I * θ) ^ d (Sum.inr i)) =
        Complex.exp (∑ i : Fin N, (d (Sum.inr i) : ℂ) * (Complex.I * θ)) := by
      simp_rw [← Complex.exp_nat_mul]
      rw [Complex.exp_sum]
    rw [hl, hr, ← Complex.exp_add, ← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum,
      ← Nat.cast_sum, ← zDeg_def, ← zBarDeg_def, deltaDeg_def]
    congr 1
    push_cast
    ring
  rw [hw]

/-- Coefficient formula for `complexU1Action` (`main2_copy_.tex:534`). -/
theorem coeff_complexU1Action {N : ℕ} (θ : ℝ) (P : ComplexPhasePoly N) (d : PhaseVar N →₀ ℕ) :
    (complexU1Action θ P).coeff d =
      Complex.exp (-Complex.I * (deltaDeg d : ℂ) * θ) * P.coeff d := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add]
    simp [hP, hQ, mul_add]
  | monomial e c =>
    rw [complexU1Action_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : e = d
    · subst h; simp
    · simp [h]

/-- `Q` is `U(1)`-invariant iff `\tilde{Q}` is balanced (`main2_copy_.tex:590`). -/
theorem isU1Invariant_iff_isBalanced {N : ℕ} (Q : PhasePoly N) :
    IsU1Invariant Q ↔ IsBalanced (toComplexAlgEquiv N Q) := by
  rw [isU1Invariant_iff, isBalanced_iff]
  constructor
  · intro hQ d hd
    by_contra hne
    have hdz : (deltaDeg d : ℂ) ≠ 0 := by
      rw [Ne, Int.cast_eq_zero, deltaDeg_def, sub_eq_zero, Int.natCast_inj]
      exact hne
    let θ : ℝ := Real.pi / (deltaDeg d : ℝ)
    have hθ := congrArg (fun X => (toComplexAlgEquiv N X).coeff d) (hQ θ)
    rw [toComplexAlgEquiv_u1Action, coeff_complexU1Action] at hθ
    have harg : -Complex.I * (deltaDeg d : ℂ) * (θ : ℂ) = -(Real.pi * Complex.I) := by
      simp only [θ, Complex.ofReal_div, Complex.ofReal_intCast]
      field_simp [hdz]
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one] at hθ
    have hc0 : (toComplexAlgEquiv N Q).coeff d = 0 := by
      have : (-1 : ℂ) * (toComplexAlgEquiv N Q).coeff d =
          (toComplexAlgEquiv N Q).coeff d := by simpa using hθ
      linear_combination -(1 / 2 : ℂ) * this
    exact (MvPolynomial.mem_support_iff.mp hd) hc0
  · intro hB θ
    apply (toComplexAlgEquiv N).injective
    rw [toComplexAlgEquiv_u1Action]
    ext d
    rw [coeff_complexU1Action]
    by_cases hd : d ∈ (toComplexAlgEquiv N Q).support
    · have heq := hB d hd
      simp [deltaDeg_def, heq]
    · simp [MvPolynomial.notMem_support_iff.mp hd]

/-! ## 5. Main Theorem 3.1 and free-motion equivalences -/

/-- Any polynomial conserved during free motion is `U(1)`-invariant, lies in
`\mathbb{C}[\{C_{ij}^+, C_{ij}^-\}]`, and in complex coordinates lies in
`\mathbb{C}[\{z_i \bar{z}_j\}]` (`main2_copy_.tex:529-537`). -/
theorem theorem_free_motion {N : ℕ} (Q : PhasePoly N) (hQ : IsFreeConserved Q) :
    IsU1Invariant Q ∧
      Q ∈ freeConservedSubalgebra N ∧
      toComplexAlgEquiv N Q ∈ balancedComplexSubalgebra N := by
  have hL : complexRotGen (toComplexAlgEquiv N Q) = 0 :=
    (isFreeConserved_iff_complexRotGen_eq_zero Q).mp hQ
  have hB : IsBalanced (toComplexAlgEquiv N Q) :=
    (complexRotGen_eq_zero_iff_isBalanced _).mp hL
  exact ⟨(isU1Invariant_iff_isBalanced Q).mpr hB,
    (freeConservedSubalgebra_map_eq_balanced Q).mpr
      ((isBalanced_iff_mem_balancedComplexSubalgebra _).mp hB),
    (isBalanced_iff_mem_balancedComplexSubalgebra _).mp hB⟩

/-- A polynomial `Q` is conserved under free motion iff its complex-coordinate image `\tilde{Q}`
is invariant under `(z_i, \bar{z}_i) \mapsto (e^{-i\theta} z_i, e^{i\theta} \bar{z}_i)`
(`main2_copy_.tex:534`). -/
theorem isFreeConserved_iff_complexU1Invariant {N : ℕ} (Q : PhasePoly N) :
    IsFreeConserved Q ↔
      ∀ θ : ℝ, complexU1Action θ (toComplexAlgEquiv N Q) = toComplexAlgEquiv N Q := by
  rw [isFreeConserved_iff_complexRotGen_eq_zero, complexRotGen_eq_zero_iff_isBalanced,
    ← isU1Invariant_iff_isBalanced, isU1Invariant_iff]
  refine forall_congr' fun θ => ?_
  rw [← (toComplexAlgEquiv N).injective.eq_iff, toComplexAlgEquiv_u1Action]

theorem isFreeConserved_iff_toComplex_mem_balanced {N : ℕ} (Q : PhasePoly N) :
    IsFreeConserved Q ↔ toComplexAlgEquiv N Q ∈ balancedComplexSubalgebra N := by
  rw [isFreeConserved_iff_complexRotGen_eq_zero, complexRotGen_eq_zero_iff_isBalanced,
    isBalanced_iff_mem_balancedComplexSubalgebra]

theorem isFreeConserved_iff_mem_freeConservedSubalgebra {N : ℕ} (Q : PhasePoly N) :
    IsFreeConserved Q ↔ Q ∈ freeConservedSubalgebra N := by
  rw [isFreeConserved_iff_toComplex_mem_balanced, freeConservedSubalgebra_map_eq_balanced]

theorem isFreeConserved_iff_isU1Invariant {N : ℕ} (Q : PhasePoly N) :
    IsFreeConserved Q ↔ IsU1Invariant Q := by
  rw [isFreeConserved_iff_complexRotGen_eq_zero, complexRotGen_eq_zero_iff_isBalanced,
    isU1Invariant_iff_isBalanced]

theorem isU1Invariant_iff_mem_freeConservedSubalgebra {N : ℕ} (Q : PhasePoly N) :
    IsU1Invariant Q ↔ Q ∈ freeConservedSubalgebra N := by
  rw [← isFreeConserved_iff_isU1Invariant, isFreeConserved_iff_mem_freeConservedSubalgebra]

theorem mem_freeConservedSubalgebra_iff_isBalanced {N : ℕ} (Q : PhasePoly N) :
    Q ∈ freeConservedSubalgebra N ↔ IsBalanced (toComplexAlgEquiv N Q) := by
  rw [freeConservedSubalgebra_map_eq_balanced, isBalanced_iff_mem_balancedComplexSubalgebra]

/-- Each quadratic generator `C_{ij}^+` is conserved under free motion (`main2_copy_.tex:512`). -/
theorem freeConserved_of_quadPlus {N : ℕ} (i j : Fin N) :
    IsFreeConserved (quadPlus i j) := by
  rw [isFreeConserved_iff_mem_freeConservedSubalgebra, freeConservedSubalgebra_def]
  exact Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)

/-- Each quadratic generator `C_{ij}^-` is conserved under free motion (`main2_copy_.tex:512`). -/
theorem freeConserved_of_quadMinus {N : ℕ} (i j : Fin N) :
    IsFreeConserved (quadMinus i j) := by
  rw [isFreeConserved_iff_mem_freeConservedSubalgebra, freeConservedSubalgebra_def]
  exact Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩)

/-- Total energy `E` belongs to `\mathbb{C}[\{C_{ij}^+, C_{ij}^-\}]`
(`main2_copy_.tex:421`). -/
theorem totalEnergy_mem_freeConserved {N : ℕ} :
    totalEnergy N ∈ freeConservedSubalgebra N := by
  have hE : totalEnergy N = ∑ i : Fin N, quadPlus i i := by
    rw [totalEnergy_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [quadPlus_def, sq, sq]
  rw [hE]
  exact Subalgebra.sum_mem _ fun i _ =>
    (isFreeConserved_iff_mem_freeConservedSubalgebra _).mp (freeConserved_of_quadPlus i i)

/-- Center-of-mass energy `E_{\mathrm{cm}}` belongs to
`\mathbb{C}[\{C_{ij}^+, C_{ij}^-\}]` (`main2_copy_.tex:421`). -/
theorem comEnergy_mem_freeConserved {N : ℕ} :
    comEnergy N ∈ freeConservedSubalgebra N := by
  have hcm : comEnergy N = ∑ i : Fin N, ∑ j : Fin N, quadPlus i j := by
    rw [comEnergy_def, sq, sq, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, quadPlus_def]
  rw [hcm]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ => ?_
  exact (isFreeConserved_iff_mem_freeConservedSubalgebra _).mp (freeConserved_of_quadPlus i j)

/-- Total energy `E` is conserved under free motion (`main2_copy_.tex:421`). -/
theorem isFreeConserved_totalEnergy {N : ℕ} :
    IsFreeConserved (totalEnergy N) :=
  (isFreeConserved_iff_mem_freeConservedSubalgebra _).mpr totalEnergy_mem_freeConserved

/-- Center-of-mass energy `E_{\mathrm{cm}}` is conserved under free motion
(`main2_copy_.tex:421`). -/
theorem isFreeConserved_comEnergy {N : ℕ} :
    IsFreeConserved (comEnergy N) :=
  (isFreeConserved_iff_mem_freeConservedSubalgebra _).mpr comEnergy_mem_freeConserved

/-- Unconditional `N = 2` non-vacuity witness showing `C_{0,1}^-` is nonzero and conserved under
free motion (and `U(1)`-invariant), whereas `x_0` is not free-conserved
(`main2_copy_.tex:512`, `529-537`). -/
theorem free_motion_nonvacuity_witness :
    IsFreeConserved (quadMinus (N := 2) 0 1) ∧
      IsU1Invariant (quadMinus (N := 2) 0 1) ∧
      quadMinus (N := 2) 0 1 ≠ 0 ∧
      ¬ IsFreeConserved (xVar (N := 2) 0) := by
  have hcons : IsFreeConserved (quadMinus (N := 2) 0 1) := freeConserved_of_quadMinus 0 1
  have hu1 : IsU1Invariant (quadMinus (N := 2) 0 1) :=
    (isFreeConserved_iff_isU1Invariant _).mp hcons
  have hnz : quadMinus (N := 2) 0 1 ≠ 0 := by
    intro h0
    let f : PhaseVar 2 → ℂ := fun v => if v = Sum.inl 0 ∨ v = Sum.inr 1 then 1 else 0
    have heval := congrArg (MvPolynomial.eval f) h0
    simp [quadMinus_def, xVar_def, pVar_def, f] at heval
  have hnot : ¬ IsFreeConserved (xVar (N := 2) 0) := by
    intro hx
    rw [isFreeConserved_iff, freeTimeDeriv_xVar] at hx
    have heval := congrArg (MvPolynomial.eval (fun _ : PhaseVar 2 => (1 : ℂ))) hx
    simp [pVar_def] at heval
  exact ⟨hcons, hu1, hnz, hnot⟩

/-! ## 6. Formal power series extension (`main2_copy_.tex:496-502`) -/

/-- Formal power series ring `\mathbb{C}[[\{x_i\}, \{p_i\}]]` on `2N` phase-space variables. -/
abbrev PhasePowerSeries (N : ℕ) : Type := MvPowerSeries (PhaseVar N) ℂ

/-- Free-motion time-derivative operator on formal power series. -/
noncomputable def freeTimeDerivPS {N : ℕ} (F : PhasePowerSeries N) : PhasePowerSeries N :=
  ∑ i : Fin N,
    (MvPowerSeries.X (Sum.inr i) * MvPowerSeries.pderiv (Sum.inl i) F -
      MvPowerSeries.X (Sum.inl i) * MvPowerSeries.pderiv (Sum.inr i) F)

/-- Free-motion conservation for formal power series. -/
def IsFreeConservedPS {N : ℕ} (F : PhasePowerSeries N) : Prop :=
  freeTimeDerivPS F = 0

/-- Infinitesimal `U(1)` rotation generator `\mathcal{L}` on formal power series in complex
coordinates. -/
noncomputable def complexRotGenPS {N : ℕ} (G : PhasePowerSeries N) : PhasePowerSeries N :=
  ∑ i : Fin N,
    (MvPowerSeries.X (Sum.inl i) * MvPowerSeries.pderiv (Sum.inl i) G -
      MvPowerSeries.X (Sum.inr i) * MvPowerSeries.pderiv (Sum.inr i) G)

theorem freeTimeDerivPS_def {N : ℕ} (F : PhasePowerSeries N) :
    freeTimeDerivPS F =
      ∑ i : Fin N,
        (MvPowerSeries.X (Sum.inr i) * MvPowerSeries.pderiv (Sum.inl i) F -
          MvPowerSeries.X (Sum.inl i) * MvPowerSeries.pderiv (Sum.inr i) F) := by rfl

@[simp]
theorem isFreeConservedPS_iff {N : ℕ} (F : PhasePowerSeries N) :
    IsFreeConservedPS F ↔ freeTimeDerivPS F = 0 := by rfl

theorem complexRotGenPS_def {N : ℕ} (G : PhasePowerSeries N) :
    complexRotGenPS G =
      ∑ i : Fin N,
        (MvPowerSeries.X (Sum.inl i) * MvPowerSeries.pderiv (Sum.inl i) G -
          MvPowerSeries.X (Sum.inr i) * MvPowerSeries.pderiv (Sum.inr i) G) := by rfl

private noncomputable def toComplexSubstMap (N : ℕ) : PhaseVar N → PhasePowerSeries N
  | Sum.inl i => ((1 / 2 : ℂ)) • (MvPowerSeries.X (Sum.inl i) + MvPowerSeries.X (Sum.inr i))
  | Sum.inr i =>
    ((-Complex.I / 2 : ℂ)) • (MvPowerSeries.X (Sum.inl i) - MvPowerSeries.X (Sum.inr i))

private noncomputable def fromComplexSubstMap (N : ℕ) : PhaseVar N → PhasePowerSeries N
  | Sum.inl i => MvPowerSeries.X (Sum.inl i) + Complex.I • MvPowerSeries.X (Sum.inr i)
  | Sum.inr i => MvPowerSeries.X (Sum.inl i) - Complex.I • MvPowerSeries.X (Sum.inr i)

private lemma hasSubst_toComplexSubstMap (N : ℕ) :
    MvPowerSeries.HasSubst (toComplexSubstMap N) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun v => ?_
  cases v <;> simp [toComplexSubstMap, MvPowerSeries.smul_eq_C_mul]

private lemma hasSubst_fromComplexSubstMap (N : ℕ) :
    MvPowerSeries.HasSubst (fromComplexSubstMap N) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun v => ?_
  cases v <;> simp [fromComplexSubstMap, MvPowerSeries.smul_eq_C_mul]

/-- Linear change-of-variables `ℂ`-algebra isomorphism on formal power series implementing
`(z_i, \bar{z}_i) = (x_i + i p_i, x_i - i p_i)` (`main2_copy_.tex:496-502`). -/
noncomputable def toComplexPowerSeriesEquiv (N : ℕ) :
    PhasePowerSeries N ≃ₐ[ℂ] PhasePowerSeries N :=
  AlgEquiv.ofAlgHom
    (MvPowerSeries.substAlgHom (hasSubst_toComplexSubstMap N))
    (MvPowerSeries.substAlgHom (hasSubst_fromComplexSubstMap N))
    (by
      have hvar : (fun v => MvPowerSeries.substAlgHom (hasSubst_toComplexSubstMap N)
          (fromComplexSubstMap N v)) = MvPowerSeries.X := by
        funext v
        cases v with
        | inl i =>
          simp only [fromComplexSubstMap, map_add, map_smul, MvPowerSeries.substAlgHom_X,
            toComplexSubstMap, smul_smul]
          have hI : Complex.I * (-Complex.I / 2 : ℂ) = 1 / 2 := by
            linear_combination (-1 / 2 : ℂ) * Complex.I_sq
          rw [hI]
          module
        | inr i =>
          simp only [fromComplexSubstMap, map_sub, map_smul, MvPowerSeries.substAlgHom_X,
            toComplexSubstMap, smul_smul]
          have hI : Complex.I * (-Complex.I / 2 : ℂ) = 1 / 2 := by
            linear_combination (-1 / 2 : ℂ) * Complex.I_sq
          rw [hI]
          module
      apply AlgHom.ext
      intro F
      rw [AlgHom.comp_apply, MvPowerSeries.substAlgHom_comp_substAlgHom_apply,
        MvPowerSeries.substAlgHom_apply, hvar, MvPowerSeries.subst_self, id_eq, AlgHom.id_apply])
    (by
      have hvar : (fun v => MvPowerSeries.substAlgHom (hasSubst_fromComplexSubstMap N)
          (toComplexSubstMap N v)) = MvPowerSeries.X := by
        funext v
        cases v with
        | inl i =>
          simp only [toComplexSubstMap, map_add, map_smul, MvPowerSeries.substAlgHom_X,
            fromComplexSubstMap]
          module
        | inr i =>
          simp only [toComplexSubstMap, map_sub, map_smul, MvPowerSeries.substAlgHom_X,
            fromComplexSubstMap, smul_add, smul_sub, smul_smul]
          have hI : (-Complex.I / 2 : ℂ) * Complex.I = 1 / 2 := by
            linear_combination (-1 / 2 : ℂ) * Complex.I_sq
          rw [hI]
          module
      apply AlgHom.ext
      intro F
      rw [AlgHom.comp_apply, MvPowerSeries.substAlgHom_comp_substAlgHom_apply,
        MvPowerSeries.substAlgHom_apply, hvar, MvPowerSeries.subst_self, id_eq, AlgHom.id_apply])

private lemma toComplexPowerSeriesEquiv_apply_subst {N : ℕ} (F : PhasePowerSeries N) :
    toComplexPowerSeriesEquiv N F = MvPowerSeries.subst (toComplexSubstMap N) F := by
  change MvPowerSeries.substAlgHom (hasSubst_toComplexSubstMap N) F = _
  rw [MvPowerSeries.substAlgHom_apply]

private lemma coeff_X_mul_pderiv_self {σ : Type*} (w : σ)
    (G : MvPowerSeries σ ℂ) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X w * MvPowerSeries.pderiv w G) =
      (d w : ℂ) * MvPowerSeries.coeff d G := by
  classical
  have hX : (MvPowerSeries.X w : MvPowerSeries σ ℂ) =
      MvPowerSeries.monomial (Finsupp.single w 1) 1 := rfl
  rw [hX, MvPowerSeries.coeff_monomial_mul]
  by_cases hw : d w = 0
  · have hle : ¬ Finsupp.single w 1 ≤ d := fun h => by
      have := h w
      simp [hw] at this
    simp [hle, hw]
  · have hle : Finsupp.single w 1 ≤ d :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hw)
    rw [ite_eq_left hle, one_mul, MvPowerSeries.coeff_pderiv,
      Finsupp.sub_add_single_one_cancel hw, Finsupp.coe_tsub, Pi.sub_apply,
      Finsupp.single_eq_same, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hw), Nat.cast_one,
      sub_add_cancel, mul_comm]

private lemma coeff_X_mul_pderiv {σ : Type*} (v w : σ)
    (G : MvPowerSeries σ ℂ) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X v * MvPowerSeries.pderiv w G) =
      if Finsupp.single v 1 ≤ d then
        MvPowerSeries.coeff (d - Finsupp.single v 1 + Finsupp.single w 1) G *
          (((d - Finsupp.single v 1 : σ →₀ ℕ) w : ℂ) + 1)
      else 0 := by
  classical
  have hX : (MvPowerSeries.X v : MvPowerSeries σ ℂ) =
      MvPowerSeries.monomial (Finsupp.single v 1) 1 := rfl
  rw [hX, MvPowerSeries.coeff_monomial_mul]
  by_cases hle : Finsupp.single v 1 ≤ d
  · rw [ite_eq_left hle, ite_eq_left hle, one_mul, MvPowerSeries.coeff_pderiv]
  · rw [ite_eq_right hle, ite_eq_right hle]

/-- Coefficient formula for `complexRotGenPS`. -/
theorem coeff_complexRotGenPS {N : ℕ} (G : PhasePowerSeries N) (d : PhaseVar N →₀ ℕ) :
    MvPowerSeries.coeff d (complexRotGenPS G) =
      (deltaDeg d : ℂ) * MvPowerSeries.coeff d G := by
  classical
  rw [complexRotGenPS_def, map_sum]
  simp only [map_sub, coeff_X_mul_pderiv_self, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Nat.cast_sum, ← zDeg_def, ← zBarDeg_def, deltaDeg_def]
  push_cast
  ring

/-- `freeTimeDerivPS` restricts to `freeTimeDeriv` on polynomials. -/
theorem freeTimeDerivPS_coe {N : ℕ} (P : PhasePoly N) :
    freeTimeDerivPS (P : PhasePowerSeries N) = (freeTimeDeriv P : PhasePowerSeries N) := by
  rw [freeTimeDerivPS_def, freeTimeDeriv_def]
  conv_rhs => rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, map_mul, map_mul]
  simp_rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, pVar_def, xVar_def, MvPolynomial.coe_X,
    MvPowerSeries.pderiv_coe]

/-- `complexRotGenPS` restricts to `complexRotGen` on polynomials. -/
theorem complexRotGenPS_coe {N : ℕ} (P : ComplexPhasePoly N) :
    complexRotGenPS (P : PhasePowerSeries N) = (complexRotGen P : PhasePowerSeries N) := by
  rw [complexRotGenPS_def, complexRotGen_def]
  conv_rhs => rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, map_mul, map_mul]
  simp_rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, zCoord_def, zBarCoord_def,
    MvPolynomial.coe_X, MvPowerSeries.pderiv_coe]

/-- `complexRotGenPS` commutes with homogeneous components. -/
theorem complexRotGenPS_homogeneousComponent {N : ℕ} (k : ℕ) (G : PhasePowerSeries N) :
    complexRotGenPS (MvPowerSeries.homogeneousComponent k G) =
      MvPowerSeries.homogeneousComponent k (complexRotGenPS G) := by
  ext d
  rw [coeff_complexRotGenPS, MvPowerSeries.coeff_homogeneousComponent,
    MvPowerSeries.coeff_homogeneousComponent, coeff_complexRotGenPS]
  split_ifs <;> simp

/-- `freeTimeDerivPS` commutes with homogeneous components. -/
theorem freeTimeDerivPS_homogeneousComponent {N : ℕ} (k : ℕ) (F : PhasePowerSeries N) :
    freeTimeDerivPS (MvPowerSeries.homogeneousComponent k F) =
      MvPowerSeries.homogeneousComponent k (freeTimeDerivPS F) := by
  classical
  ext d
  rw [freeTimeDerivPS_def, map_sum, MvPowerSeries.coeff_homogeneousComponent, freeTimeDerivPS_def,
    map_sum]
  simp only [map_sub, coeff_X_mul_pderiv, MvPowerSeries.coeff_homogeneousComponent]
  have hdeg : ∀ (v w : PhaseVar N), Finsupp.single v 1 ≤ d →
      (d - Finsupp.single v 1 + Finsupp.single w 1).degree = d.degree := by
    intro v w hle
    have hv : 1 ≤ d v := Finsupp.single_le_iff.mp hle
    rw [map_add Finsupp.degree, Finsupp.degree_single]
    have hsub : (d - Finsupp.single v 1).degree + 1 = d.degree := by
      have := congrArg Finsupp.degree (Finsupp.sub_add_single_one_cancel (by omega : d v ≠ 0))
      rwa [map_add Finsupp.degree, Finsupp.degree_single] at this
    exact hsub
  have hterm : ∀ (v w : PhaseVar N),
      (if Finsupp.single v 1 ≤ d then
        (if (d - Finsupp.single v 1 + Finsupp.single w 1).degree = k then
          MvPowerSeries.coeff (d - Finsupp.single v 1 + Finsupp.single w 1) F else 0) *
          (((d - Finsupp.single v 1 : PhaseVar N →₀ ℕ) w : ℂ) + 1)
      else 0) =
      if d.degree = k then
        if Finsupp.single v 1 ≤ d then
          MvPowerSeries.coeff (d - Finsupp.single v 1 + Finsupp.single w 1) F *
            (((d - Finsupp.single v 1 : PhaseVar N →₀ ℕ) w : ℂ) + 1)
        else 0
      else 0 := by
    intro v w
    by_cases hle : Finsupp.single v 1 ≤ d
    · rw [ite_eq_left hle, ite_eq_left hle, hdeg v w hle]
      split_ifs <;> simp
    · simp [hle]
  simp_rw [hterm]
  by_cases hd : d.degree = k
  · simp [hd]
  · simp [hd]

/-- `toComplexPowerSeriesEquiv` restricts to `toComplexAlgEquiv` on polynomials. -/
theorem toComplexPowerSeriesEquiv_coe {N : ℕ} (P : PhasePoly N) :
    toComplexPowerSeriesEquiv N (P : PhasePowerSeries N) =
      (toComplexAlgEquiv N P : PhasePowerSeries N) := by
  rw [toComplexPowerSeriesEquiv_apply_subst, MvPowerSeries.subst_coe]
  have hhom :
      (MvPolynomial.aeval (toComplexSubstMap N) :
        PhasePoly N →ₐ[ℂ] PhasePowerSeries N) =
      (MvPolynomial.coeToMvPowerSeries.algHom ℂ).comp (toComplexAlgEquiv N).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro v
    change MvPolynomial.aeval (toComplexSubstMap N) (MvPolynomial.X v) =
      MvPolynomial.coeToMvPowerSeries.algHom ℂ (toComplexAlgEquiv N (MvPolynomial.X v))
    rw [MvPolynomial.coeToMvPowerSeries.algHom_apply, Algebra.algebraMap_self,
      MvPowerSeries.map_id, RingHom.id_apply]
    cases v with
    | inl i =>
      rw [MvPolynomial.aeval_X, toComplexSubstMap, ← xVar_def, toComplexAlgEquiv_xVar,
        zCoord_def, zBarCoord_def, MvPolynomial.coe_smul, MvPolynomial.coe_add,
        MvPolynomial.coe_X, MvPolynomial.coe_X]
    | inr i =>
      rw [MvPolynomial.aeval_X, toComplexSubstMap, ← pVar_def, toComplexAlgEquiv_pVar,
        zCoord_def, zBarCoord_def, MvPolynomial.coe_smul]
      congr 1
      rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub]
      simp_rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
  have happ := DFunLike.congr_fun hhom P
  rw [AlgHom.comp_apply, MvPolynomial.coeToMvPowerSeries.algHom_apply, Algebra.algebraMap_self,
    MvPowerSeries.map_id, RingHom.id_apply] at happ
  exact happ

private noncomputable def toComplexLinPoly (N : ℕ) : PhaseVar N → ComplexPhasePoly N
  | Sum.inl i => ((1 / 2 : ℂ)) • (zCoord i + zBarCoord i)
  | Sum.inr i => ((-Complex.I / 2 : ℂ)) • (zCoord i - zBarCoord i)

private lemma toComplexSubstMap_eq_coe {N : ℕ} (v : PhaseVar N) :
    toComplexSubstMap N v = (toComplexLinPoly N v : PhasePowerSeries N) := by
  cases v with
  | inl i =>
    simp [toComplexSubstMap, toComplexLinPoly, zCoord_def, zBarCoord_def]
  | inr i =>
    rw [toComplexSubstMap, toComplexLinPoly, zCoord_def, zBarCoord_def, MvPolynomial.coe_smul]
    congr 1
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub]
    simp_rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]

private lemma isHomogeneous_toComplexLinPoly {N : ℕ} (v : PhaseVar N) :
    (toComplexLinPoly N v).IsHomogeneous 1 := by
  cases v with
  | inl i =>
    rw [toComplexLinPoly, zCoord_def, zBarCoord_def, MvPolynomial.smul_eq_C_mul]
    exact ((MvPolynomial.isHomogeneous_X ℂ _).add (MvPolynomial.isHomogeneous_X ℂ _)).C_mul _
  | inr i =>
    rw [toComplexLinPoly, zCoord_def, zBarCoord_def, MvPolynomial.smul_eq_C_mul]
    exact ((MvPolynomial.isHomogeneous_X ℂ _).sub (MvPolynomial.isHomogeneous_X ℂ _)).C_mul _

/-- `toComplexPowerSeriesEquiv` preserves homogeneous degree `k` components. -/
theorem toComplexPowerSeriesEquiv_homogeneousComponent {N : ℕ} (k : ℕ)
    (F : PhasePowerSeries N) :
    toComplexPowerSeriesEquiv N (MvPowerSeries.homogeneousComponent k F) =
      MvPowerSeries.homogeneousComponent k (toComplexPowerSeriesEquiv N F) := by
  rw [toComplexPowerSeriesEquiv_apply_subst, toComplexPowerSeriesEquiv_apply_subst]
  have hdeg_zero : ∀ (e d : PhaseVar N →₀ ℕ), e.degree ≠ d.degree →
      MvPowerSeries.coeff d (e.prod fun v m => toComplexSubstMap N v ^ m) = 0 := by
    intro e d hed
    have hprod : (e.prod fun v m => toComplexSubstMap N v ^ m) =
        ((e.prod fun v m => toComplexLinPoly N v ^ m : ComplexPhasePoly N) :
          PhasePowerSeries N) := by
      simp_rw [toComplexSubstMap_eq_coe, ← MvPolynomial.coe_pow]
      rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_finsuppProd]
      rfl
    have hhom : (e.prod fun v m => toComplexLinPoly N v ^ m).IsHomogeneous e.degree := by
      have hsub : e.degree = ∑ v ∈ e.support, 1 * e v := by
        simp [Finsupp.degree_apply]
      rw [hsub]
      refine MvPolynomial.IsHomogeneous.prod e.support _ _ fun v _ => ?_
      exact (isHomogeneous_toComplexLinPoly v).pow (e v)
    rw [hprod, MvPolynomial.coeff_coe]
    exact hhom.coeff_eq_zero hed.symm
  ext d
  rw [MvPowerSeries.coeff_homogeneousComponent,
    MvPowerSeries.coeff_subst (hasSubst_toComplexSubstMap N),
    MvPowerSeries.coeff_subst (hasSubst_toComplexSubstMap N)]
  by_cases hd : d.degree = k
  · rw [ite_eq_left hd]
    refine finsum_congr fun e => ?_
    rw [MvPowerSeries.coeff_homogeneousComponent]
    by_cases he : e.degree = k
    · rw [ite_eq_left he]
    · rw [ite_eq_right he, zero_smul, hdeg_zero e d (by omega), smul_zero]
  · rw [ite_eq_right hd]
    refine finsum_eq_zero_of_forall_eq_zero fun e => ?_
    rw [MvPowerSeries.coeff_homogeneousComponent]
    by_cases he : e.degree = k
    · rw [ite_eq_left he, hdeg_zero e d (by omega), smul_zero]
    · rw [ite_eq_right he, zero_smul]

/-- Complex coordinate bridge on degree-`k` homogeneous polynomial components of a power series. -/
theorem toComplexAlgEquiv_homogeneousComponentPolynomial {N : ℕ} (k : ℕ)
    (F : PhasePowerSeries N) :
    MvPowerSeries.homogeneousComponentPolynomial k (toComplexPowerSeriesEquiv N F) =
      toComplexAlgEquiv N (MvPowerSeries.homogeneousComponentPolynomial k F) := by
  rw [← MvPolynomial.coe_inj (R := ℂ) (σ := PhaseVar N),
    MvPowerSeries.coe_homogeneousComponentPolynomial,
    ← toComplexPowerSeriesEquiv_homogeneousComponent,
    ← MvPowerSeries.coe_homogeneousComponentPolynomial, toComplexPowerSeriesEquiv_coe]

private lemma eq_of_homogeneousComponent_eq {σ R : Type*} [CommSemiring R]
    {F G : MvPowerSeries σ R}
    (h : ∀ k, MvPowerSeries.homogeneousComponent k F = MvPowerSeries.homogeneousComponent k G) :
    F = G := by
  ext d
  have hd := congrArg (MvPowerSeries.coeff d) (h d.degree)
  simpa [MvPowerSeries.coeff_homogeneousComponent] using hd

/-- Complex coordinate bridge for `freeTimeDerivPS` (`main2_copy_.tex:496-502`, `565`). -/
theorem toComplexPowerSeriesEquiv_freeTimeDerivPS {N : ℕ} (F : PhasePowerSeries N) :
    toComplexPowerSeriesEquiv N (freeTimeDerivPS F) =
      (-Complex.I) • complexRotGenPS (toComplexPowerSeriesEquiv N F) := by
  refine eq_of_homogeneousComponent_eq fun k => ?_
  rw [← toComplexPowerSeriesEquiv_homogeneousComponent, ← freeTimeDerivPS_homogeneousComponent,
    ← MvPowerSeries.coe_homogeneousComponentPolynomial k F, freeTimeDerivPS_coe,
    toComplexPowerSeriesEquiv_coe, toComplexAlgEquiv_freeTimeDeriv, MvPolynomial.coe_smul,
    ← complexRotGenPS_coe, ← toComplexPowerSeriesEquiv_coe,
    MvPowerSeries.coe_homogeneousComponentPolynomial,
    toComplexPowerSeriesEquiv_homogeneousComponent,
    complexRotGenPS_homogeneousComponent, ← map_smul]

/-- A formal power series `F` is conserved under free motion iff `\mathcal{L}[\tilde{F}] = 0`. -/
theorem isFreeConservedPS_iff_complexRotGenPS_eq_zero {N : ℕ} (F : PhasePowerSeries N) :
    IsFreeConservedPS F ↔ complexRotGenPS (toComplexPowerSeriesEquiv N F) = 0 := by
  rw [isFreeConservedPS_iff, ← (toComplexPowerSeriesEquiv N).injective.eq_iff, map_zero,
    toComplexPowerSeriesEquiv_freeTimeDerivPS, smul_eq_zero]
  simp [Complex.I_ne_zero]

/-- If `complexRotGenPS G = 0`, every odd-degree homogeneous component of `G` vanishes. -/
theorem complexRotGenPS_eq_zero_odd_homogeneousComponent {N : ℕ} {G : PhasePowerSeries N}
    (hG : complexRotGenPS G = 0) {k : ℕ} (hk : Odd k) :
    MvPowerSeries.homogeneousComponent k G = 0 := by
  ext d
  rw [MvPowerSeries.coeff_homogeneousComponent, MvPowerSeries.coeff_zero]
  split_ifs with hd
  · have h0 := congrArg (MvPowerSeries.coeff d) hG
    rw [coeff_complexRotGenPS, MvPowerSeries.coeff_zero, mul_eq_zero] at h0
    rcases h0 with hdeg | hc
    · have hdz : deltaDeg d = 0 := Int.cast_eq_zero.mp hdeg
      rw [deltaDeg_def, sub_eq_zero] at hdz
      have hzd : zDeg d = zBarDeg d := Int.natCast_inj.mp hdz
      have hdeven : d.degree = 2 * zDeg d := by
        rw [degree_eq_zDeg_add_zBarDeg, ← hzd, two_mul]
      rw [hd] at hdeven
      rcases hk with ⟨m, rfl⟩
      omega
    · exact hc
  · rfl

/-- If `complexRotGenPS G = 0`, every degree-`k` homogeneous component polynomial is balanced and
belongs to `\mathbb{C}[\{z_i \bar{z}_j\}]`. -/
theorem complexRotGenPS_eq_zero_mem_balancedComplexSubalgebra {N : ℕ}
    {G : PhasePowerSeries N} (hG : complexRotGenPS G = 0) (k : ℕ) :
    MvPowerSeries.homogeneousComponentPolynomial k G ∈ balancedComplexSubalgebra N := by
  rw [← isBalanced_iff_mem_balancedComplexSubalgebra, ← complexRotGen_eq_zero_iff_isBalanced,
    ← MvPolynomial.coe_inj (R := ℂ) (σ := PhaseVar N), ← complexRotGenPS_coe,
    MvPowerSeries.coe_homogeneousComponentPolynomial, complexRotGenPS_homogeneousComponent, hG,
    map_zero, MvPolynomial.coe_zero]

/-- If `complexRotGenPS G = 0`, every homogeneous component of `G` is the image of an element of
`balancedComplexSubalgebra N`. -/
theorem complexRotGenPS_eq_zero_homogeneousComponent_mem_balanced {N : ℕ}
    {G : PhasePowerSeries N} (hG : complexRotGenPS G = 0) (k : ℕ) :
    ∃ P ∈ balancedComplexSubalgebra N,
      (P : PhasePowerSeries N) = MvPowerSeries.homogeneousComponent k G :=
  ⟨MvPowerSeries.homogeneousComponentPolynomial k G,
    complexRotGenPS_eq_zero_mem_balancedComplexSubalgebra hG k,
    MvPowerSeries.coe_homogeneousComponentPolynomial k G⟩

/-- Characterization of `complexRotGenPS G = 0` by its homogeneous component polynomials. -/
theorem complexRotGenPS_eq_zero_iff_forall_mem_balancedComplexSubalgebra {N : ℕ}
    (G : PhasePowerSeries N) :
    complexRotGenPS G = 0 ↔
      ∀ k : ℕ, MvPowerSeries.homogeneousComponentPolynomial k G ∈ balancedComplexSubalgebra N := by
  refine ⟨fun hG k => complexRotGenPS_eq_zero_mem_balancedComplexSubalgebra hG k, fun hk => ?_⟩
  refine eq_of_homogeneousComponent_eq fun k => ?_
  rw [← complexRotGenPS_homogeneousComponent, ← MvPowerSeries.coe_homogeneousComponentPolynomial,
    complexRotGenPS_coe, map_zero]
  have h0 : complexRotGen (MvPowerSeries.homogeneousComponentPolynomial k G) = 0 :=
    (complexRotGen_eq_zero_iff_isBalanced _).mpr
      ((isBalanced_iff_mem_balancedComplexSubalgebra _).mpr (hk k))
  rw [h0, MvPolynomial.coe_zero]

/-- If `F` is a free-conserved formal power series, every odd-degree homogeneous component of `F`
vanishes (`main2_copy_.tex:496-502`). -/
theorem isFreeConservedPS_odd_homogeneousComponent {N : ℕ} {F : PhasePowerSeries N}
    (hF : IsFreeConservedPS F) {k : ℕ} (hk : Odd k) :
    MvPowerSeries.homogeneousComponent k F = 0 := by
  have hL : complexRotGenPS (toComplexPowerSeriesEquiv N F) = 0 :=
    (isFreeConservedPS_iff_complexRotGenPS_eq_zero F).mp hF
  have h0 := complexRotGenPS_eq_zero_odd_homogeneousComponent hL hk
  rw [← toComplexPowerSeriesEquiv_homogeneousComponent] at h0
  exact (toComplexPowerSeriesEquiv N).injective (by simpa using h0)

/-- If `F` is a free-conserved formal power series, every degree-`k` homogeneous component
polynomial lies in `\mathbb{C}[\{C_{ij}^+, C_{ij}^-\}]` (`main2_copy_.tex:496-502`). -/
theorem isFreeConservedPS_mem_freeConservedSubalgebra {N : ℕ} {F : PhasePowerSeries N}
    (hF : IsFreeConservedPS F) (k : ℕ) :
    MvPowerSeries.homogeneousComponentPolynomial k F ∈ freeConservedSubalgebra N := by
  rw [← isFreeConserved_iff_mem_freeConservedSubalgebra, isFreeConserved_iff,
    ← MvPolynomial.coe_inj (R := ℂ) (σ := PhaseVar N), ← freeTimeDerivPS_coe,
    MvPowerSeries.coe_homogeneousComponentPolynomial, freeTimeDerivPS_homogeneousComponent,
    (isFreeConservedPS_iff F).mp hF, map_zero, MvPolynomial.coe_zero]

/-- If `F` is a free-conserved formal power series, every homogeneous component of `F` is the
image of an element of `freeConservedSubalgebra N`. -/
theorem isFreeConservedPS_homogeneousComponent_mem_freeConserved {N : ℕ}
    {F : PhasePowerSeries N} (hF : IsFreeConservedPS F) (k : ℕ) :
    ∃ Q ∈ freeConservedSubalgebra N,
      (Q : PhasePowerSeries N) = MvPowerSeries.homogeneousComponent k F :=
  ⟨MvPowerSeries.homogeneousComponentPolynomial k F,
    isFreeConservedPS_mem_freeConservedSubalgebra hF k,
    MvPowerSeries.coe_homogeneousComponentPolynomial k F⟩

/-- If `F` is a free-conserved formal power series, the complex-coordinate image of every
homogeneous component belongs to `\mathbb{C}[\{z_i \bar{z}_j\}]`. -/
theorem isFreeConservedPS_toComplex_mem_balanced {N : ℕ} {F : PhasePowerSeries N}
    (hF : IsFreeConservedPS F) (k : ℕ) :
    toComplexAlgEquiv N (MvPowerSeries.homogeneousComponentPolynomial k F) ∈
      balancedComplexSubalgebra N :=
  (freeConservedSubalgebra_map_eq_balanced _).mp
    (isFreeConservedPS_mem_freeConservedSubalgebra hF k)

/-- Characterization of free-conserved formal power series by membership of all homogeneous
components in `\mathbb{C}[\{C_{ij}^+, C_{ij}^-\}]`. -/
theorem isFreeConservedPS_iff_forall_mem_freeConservedSubalgebra {N : ℕ}
    (F : PhasePowerSeries N) :
    IsFreeConservedPS F ↔
      ∀ k : ℕ, MvPowerSeries.homogeneousComponentPolynomial k F ∈ freeConservedSubalgebra N := by
  refine ⟨fun hF k => isFreeConservedPS_mem_freeConservedSubalgebra hF k, fun hk => ?_⟩
  rw [isFreeConservedPS_iff]
  refine eq_of_homogeneousComponent_eq fun k => ?_
  rw [← freeTimeDerivPS_homogeneousComponent, ← MvPowerSeries.coe_homogeneousComponentPolynomial,
    freeTimeDerivPS_coe, map_zero]
  have h0 : freeTimeDeriv (MvPowerSeries.homogeneousComponentPolynomial k F) = 0 :=
    (isFreeConserved_iff _).mp ((isFreeConserved_iff_mem_freeConservedSubalgebra _).mpr (hk k))
  rw [h0, MvPolynomial.coe_zero]

/-- Total energy `E`, viewed as a formal power series, is conserved under free motion
(`main2_copy_.tex:421`, `496-502`). -/
theorem isFreeConservedPS_totalEnergy {N : ℕ} :
    IsFreeConservedPS (totalEnergy N : PhasePowerSeries N) := by
  rw [isFreeConservedPS_iff, freeTimeDerivPS_coe,
    (isFreeConserved_iff _).mp isFreeConserved_totalEnergy, MvPolynomial.coe_zero]

/-- Unconditional `N = 2` non-vacuity witness for `IsFreeConservedPS` showing `C_{0,1}^-` is
nonzero and conserved as a formal power series, whereas `x_0` is not
(`main2_copy_.tex:496-502`, `512`). -/
theorem free_motion_ps_nonvacuity_witness :
    IsFreeConservedPS (quadMinus (N := 2) 0 1 : PhasePowerSeries 2) ∧
      (quadMinus (N := 2) 0 1 : PhasePowerSeries 2) ≠ 0 ∧
      ¬ IsFreeConservedPS (xVar (N := 2) 0 : PhasePowerSeries 2) := by
  rcases free_motion_nonvacuity_witness with ⟨hcons, -, hnz, hnot⟩
  have hconsPS : IsFreeConservedPS (quadMinus (N := 2) 0 1 : PhasePowerSeries 2) := by
    rw [isFreeConservedPS_iff, freeTimeDerivPS_coe, (isFreeConserved_iff _).mp hcons,
      MvPolynomial.coe_zero]
  have hnzPS : (quadMinus (N := 2) 0 1 : PhasePowerSeries 2) ≠ 0 := by
    intro h0
    exact hnz (MvPolynomial.coe_inj.mp (h0.trans MvPolynomial.coe_zero.symm))
  have hnotPS : ¬ IsFreeConservedPS (xVar (N := 2) 0 : PhasePowerSeries 2) := by
    intro hx
    rw [isFreeConservedPS_iff, freeTimeDerivPS_coe] at hx
    exact hnot ((isFreeConserved_iff _).mpr
      (MvPolynomial.coe_inj.mp (hx.trans MvPolynomial.coe_zero.symm)))
  exact ⟨hconsPS, hnzPS, hnotPS⟩

end

end Papers.arxiv_2607_18872
