module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camille Garnier, Julien Lavauzelle, Jade
   Nardi, Ilaria Zappatore, "New perspectives for code locality in the rank metric",
   arXiv:2607.24295 (v1), https://arxiv.org/abs/2607.24295. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.OreExtension.Division
public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import Papers.arxiv_2607_24295.LocalityDefs
public import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Frobenius Ore Polynomials, q-Polynomial Codes, and Gabidulin Codes

Formalization of Frobenius Ore polynomials (`OrePoly F K`), `q`-degree, evaluation into
`Module.End F K`, reduction modulo `X ^ (Module.finrank F K) - 1`, the linearized-polynomial
kernel dimension bound, `q`-polynomial evaluation codes, Gabidulin codes and their Maximum Rank
Distance (MRD) parameters, and Tamo--Barg Ore-polynomial code spaces, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.24295».OrePoly`, `Papers.«arxiv-2607.24295».qDeg`,
  `Papers.«arxiv-2607.24295».oreEvalEnd`, `Papers.«arxiv-2607.24295».oreModPowSubOne`:
  Frobenius Ore polynomials, `q`-degree, evaluation into `End_F(K)`, and reduction mod `X^m - 1`.
* `Papers.«arxiv-2607.24295».oreCoeffPoly`, `Papers.«arxiv-2607.24295».oreToLinearizedPoly`,
  `Papers.«arxiv-2607.24295».prop_kernel`, `Papers.«arxiv-2607.24295».oreSubmoduleLtEquivEnd`:
  `q`-linearized polynomial bridge, kernel bound, and `F_{q^m}{τ}_{<m} ≃ₗ[F] End_F(F_{q^m})`.
* `Papers.«arxiv-2607.24295».qPolyCode`, `Papers.«arxiv-2607.24295».qPolyCodeK`,
  `Papers.«arxiv-2607.24295».lem_parameters_evaluation_q_pol`:
  `q`-polynomial codes over `U ≤ K` and their dimension and minimum rank distance bounds.
* `Papers.«arxiv-2607.24295».oreSubmoduleLt`, `Papers.«arxiv-2607.24295».gabidulinCode`,
  `Papers.«arxiv-2607.24295».gabidulinCodeK`, `Papers.«arxiv-2607.24295».isMRDCode_gabidulinCode`,
  `Papers.«arxiv-2607.24295».tamoBargPolySpace`, `Papers.«arxiv-2607.24295».tamoBargCode`,
  `Papers.«arxiv-2607.24295».tamoBargCodeK`:
  Gabidulin codes, their exact MRD parameters, and Tamo--Barg Ore-polynomial code spaces.

## Source correspondence

* `arXiv:2607.24295v1`, `paper.tex` Section 6, Subsection 6.1 and Tamo--Barg definitions in
  Subsection 6.2 (Definition 6.2, Proposition 6.3, Definition 6.4, Lemma 6.5, and Theorem 6.7).
-/

public section

namespace Papers.arxiv_2607_24295

open Module Polynomial TauCeti

/-! ### Frobenius Ore polynomials, `q`-degree, and evaluation into `End_F(K)` -/

/-- The noncommutative ring `K{τ}` of Frobenius Ore polynomials over `K / F`, with multiplication
governed by `X * C a = C (a ^ |F|) * X`. -/
abbrev OrePoly (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K] :=
  TauCeti.OreExtension (FiniteField.frobeniusAlgHom F K) 0

section OrePolyAndCodes

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- The `q`-degree `deg_q(f)` of a Frobenius Ore polynomial `f : OrePoly F K`. -/
def qDeg (f : OrePoly F K) : ℕ := f.natDegree
theorem qDeg_def (f : OrePoly F K) : qDeg f = f.natDegree := by rfl
@[simp] theorem qDeg_zero : qDeg (0 : OrePoly F K) = 0 := OreExtension.natDegree_zero
@[simp] theorem qDeg_one : qDeg (1 : OrePoly F K) = 0 := OreExtension.natDegree_one
@[simp] theorem qDeg_C (a : K) : qDeg (OreExtension.C a : OrePoly F K) = 0 :=
  OreExtension.natDegree_C a
@[simp] theorem qDeg_X : qDeg (OreExtension.X : OrePoly F K) = 1 := OreExtension.natDegree_X
@[simp] theorem qDeg_X_pow (n : ℕ) : qDeg ((OreExtension.X : OrePoly F K) ^ n) = n :=
  OreExtension.natDegree_X_pow n
@[simp] theorem qDeg_neg (f : OrePoly F K) : qDeg (-f) = qDeg f := OreExtension.natDegree_neg f
theorem qDeg_add_le (f g : OrePoly F K) : qDeg (f + g) ≤ max (qDeg f) (qDeg g) :=
  OreExtension.natDegree_add_le f g
theorem qDeg_smul_le {S : Type*} [SMulZeroClass S K] (c : S) (f : OrePoly F K) :
    qDeg (c • f) ≤ qDeg f :=
  OreExtension.natDegree_le_iff.mpr fun _ hi ↦ by
    rw [OreExtension.coeff_smul, OreExtension.coeff_eq_zero_of_natDegree_lt hi, smul_zero]
theorem qDeg_mul {f g : OrePoly F K} (hf : f ≠ 0) (hg : g ≠ 0) :
    qDeg (f * g) = qDeg f + qDeg g :=
  OreExtension.natDegree_mul (FiniteField.frobeniusAlgHom F K).injective hf hg
theorem qDeg_pow {g : OrePoly F K} (hg : g ≠ 0) (j : ℕ) : qDeg (g ^ j) = j * qDeg g := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', qDeg_mul hg (pow_ne_zero j hg), ih, Nat.succ_mul, add_comm]

private theorem frobeniusAlgHom_apply_card (a : K) :
    FiniteField.frobeniusAlgHom F K a = a ^ Fintype.card F := by
  have h := TauCeti.FiniteField.frobeniusAlgHom_pow_apply (K := F) (A := K) 1 a
  rwa [pow_one, pow_one, Nat.card_eq_fintype_card] at h

/-- The `F`-algebra homomorphism `OrePoly F K →ₐ[F] Module.End F K` evaluating an Ore polynomial
as an `F`-linear endomorphism of `K` by sending `C a` to left multiplication by `a` and `X` to
`x ↦ x ^ |F|`. -/
noncomputable def oreEvalEnd : OrePoly F K →ₐ[F] Module.End F K :=
  OreExtension.liftAlgHom (Algebra.lmul F K) (FiniteField.frobeniusAlgHom F K).toLinearMap
    fun a ↦ by ext x; simp [map_mul]

@[simp] theorem oreEvalEnd_C (a : K) :
    oreEvalEnd (OreExtension.C a : OrePoly F K) = Algebra.lmul F K a :=
  OreExtension.liftAlgHom_C _ _ _ a
theorem oreEvalEnd_C_apply (a x : K) :
    oreEvalEnd (OreExtension.C a : OrePoly F K) x = a * x := by simp [oreEvalEnd_C]
@[simp] theorem oreEvalEnd_X :
    oreEvalEnd (OreExtension.X : OrePoly F K) = (FiniteField.frobeniusAlgHom F K).toLinearMap :=
  OreExtension.liftAlgHom_X _ _ _
theorem oreEvalEnd_X_apply (x : K) :
    oreEvalEnd (OreExtension.X : OrePoly F K) x = x ^ Fintype.card F := by
  rw [oreEvalEnd_X, AlgHom.toLinearMap_apply, frobeniusAlgHom_apply_card]
theorem oreEvalEnd_X_pow (i : ℕ) :
    oreEvalEnd ((OreExtension.X : OrePoly F K) ^ i) =
      (FiniteField.frobeniusAlgHom F K).toLinearMap ^ i := by rw [map_pow, oreEvalEnd_X]
theorem oreEvalEnd_X_pow_apply (i : ℕ) (x : K) :
    oreEvalEnd ((OreExtension.X : OrePoly F K) ^ i) x = x ^ (Fintype.card F ^ i) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', map_mul, mul_apply_eq_comp, ih, oreEvalEnd_X_apply, ← pow_mul, pow_succ]
theorem oreEvalEnd_monomial (i : ℕ) (a : K) :
    oreEvalEnd (OreExtension.monomial i a : OrePoly F K) =
      Algebra.lmul F K a * (FiniteField.frobeniusAlgHom F K).toLinearMap ^ i := by
  rw [← OreExtension.C_mul_X_pow_eq_monomial, map_mul, oreEvalEnd_C, oreEvalEnd_X_pow]
@[simp] theorem oreEvalEnd_monomial_apply (i : ℕ) (a x : K) :
    oreEvalEnd (OreExtension.monomial i a : OrePoly F K) x = a * x ^ (Fintype.card F ^ i) := by
  rw [oreEvalEnd_monomial, mul_apply_eq_comp, ← oreEvalEnd_X_pow, oreEvalEnd_X_pow_apply]; simp
theorem oreEvalEnd_mul_apply (f g : OrePoly F K) (x : K) :
    oreEvalEnd (f * g) x = oreEvalEnd f (oreEvalEnd g x) := by rw [map_mul, mul_apply_eq_comp]
@[simp] theorem oreEvalEnd_smul_apply (a : K) (f : OrePoly F K) (x : K) :
    oreEvalEnd (a • f) x = a * oreEvalEnd f x := by
  rw [OreExtension.smul_eq_C_mul, oreEvalEnd_mul_apply, oreEvalEnd_C_apply]

private theorem coeff_X_pow_sub_one {m i : ℕ} (hi0 : i ≠ 0) :
    OreExtension.coeff ((OreExtension.X : OrePoly F K) ^ m - 1) i = if m = i then 1 else 0 := by
  rw [OreExtension.coeff_sub, OreExtension.X_pow_eq_monomial, ← OreExtension.C_one,
    OreExtension.coeff_monomial, OreExtension.coeff_C]; simp [hi0]

/-- For `1 ≤ m`, `(X : OrePoly F K) ^ m - 1` has `natDegree` equal to `m`. -/
theorem natDegree_X_pow_sub_one {m : ℕ} (hm : 1 ≤ m) :
    ((OreExtension.X : OrePoly F K) ^ m - 1).natDegree = m := by
  refine le_antisymm (OreExtension.natDegree_le_iff.mpr fun i hi ↦ ?_)
    (OreExtension.le_natDegree_of_ne_zero ?_)
  · rw [coeff_X_pow_sub_one (by omega)]; exact ite_eq_right_iff.mpr (by omega)
  · rw [coeff_X_pow_sub_one (by omega)]; simp

/-- For `1 ≤ m`, `(X : OrePoly F K) ^ m - 1` is monic. -/
theorem monic_X_pow_sub_one {m : ℕ} (hm : 1 ≤ m) :
    ((OreExtension.X : OrePoly F K) ^ m - 1).Monic := by
  rw [OreExtension.monic_iff, OreExtension.leadingCoeff_def, natDegree_X_pow_sub_one hm,
    coeff_X_pow_sub_one (by omega)]; simp

/-! ### Reduction modulo `X ^ (finrank F K) - 1` -/

/-- Canonical remainder of `f : OrePoly F K` modulo `X ^ (Module.finrank F K) - 1`. -/
noncomputable def oreModPowSubOne [FiniteDimensional F K] (f : OrePoly F K) : OrePoly F K :=
  OreExtension.modByUnit f
    (monic_X_pow_sub_one (F := F) (K := K)
      (Module.finrank_pos (R := F) (M := K))).isUnit_leadingCoeff
theorem oreModPowSubOne_def [FiniteDimensional F K] (f : OrePoly F K) :
    oreModPowSubOne f = OreExtension.modByUnit f
      (monic_X_pow_sub_one (F := F) (K := K)
        (Module.finrank_pos (R := F) (M := K))).isUnit_leadingCoeff := by rfl

theorem exists_mul_add_oreModPowSubOne [FiniteDimensional F K] (f : OrePoly F K) :
    ∃ s : OrePoly F K,
      s * ((OreExtension.X : OrePoly F K) ^ Module.finrank F K - 1) + oreModPowSubOne f = f := by
  rw [oreModPowSubOne_def]
  exact ⟨OreExtension.divByUnit f _, OreExtension.divByUnit_mul_add_modByUnit f _⟩

theorem oreModPowSubOne_eq_zero_or_qDeg_lt [FiniteDimensional F K] (f : OrePoly F K) :
    oreModPowSubOne f = 0 ∨ qDeg (oreModPowSubOne f) < Module.finrank F K := by
  have hpos : 1 ≤ Module.finrank F K := Module.finrank_pos (R := F) (M := K)
  have h := OreExtension.modByUnit_eq_zero_or_natDegree_lt f
    (monic_X_pow_sub_one (F := F) (K := K) hpos).isUnit_leadingCoeff
  rwa [← oreModPowSubOne_def, ← qDeg_def, natDegree_X_pow_sub_one hpos] at h

theorem qDeg_oreModPowSubOne_lt [FiniteDimensional F K] (f : OrePoly F K) :
    qDeg (oreModPowSubOne f) < Module.finrank F K := by
  rcases oreModPowSubOne_eq_zero_or_qDeg_lt f with h0 | hlt
  · rw [h0, qDeg_zero]; exact Module.finrank_pos (R := F) (M := K)
  · exact hlt

private theorem eq_oreModPowSubOne_of_eq [FiniteDimensional F K] {p s r : OrePoly F K}
    (hp : p = s * ((OreExtension.X : OrePoly F K) ^ Module.finrank F K - 1) + r)
    (hr : r = 0 ∨ qDeg r < Module.finrank F K) : oreModPowSubOne p = r := by
  have hpos : 1 ≤ Module.finrank F K := Module.finrank_pos (R := F) (M := K)
  have hdeg : r = 0 ∨
      r.natDegree < ((OreExtension.X : OrePoly F K) ^ Module.finrank F K - 1).natDegree := by
    rwa [natDegree_X_pow_sub_one hpos, ← qDeg_def]
  rw [oreModPowSubOne_def]
  exact ((OreExtension.eq_divByUnit_and_modByUnit_of_eq
    (monic_X_pow_sub_one (F := F) (K := K) hpos).isUnit_leadingCoeff hp hdeg).2).symm

theorem oreModPowSubOne_eq_self_of_qDeg_lt [FiniteDimensional F K] {f : OrePoly F K}
    (hf : f = 0 ∨ qDeg f < Module.finrank F K) : oreModPowSubOne f = f :=
  eq_oreModPowSubOne_of_eq (s := 0) (by simp) hf
@[simp] theorem oreModPowSubOne_zero [FiniteDimensional F K] :
    oreModPowSubOne (0 : OrePoly F K) = 0 := oreModPowSubOne_eq_self_of_qDeg_lt (Or.inl rfl)
@[simp] theorem oreModPowSubOne_idem [FiniteDimensional F K] (f : OrePoly F K) :
    oreModPowSubOne (oreModPowSubOne f) = oreModPowSubOne f :=
  oreModPowSubOne_eq_self_of_qDeg_lt (oreModPowSubOne_eq_zero_or_qDeg_lt f)

theorem oreModPowSubOne_add [FiniteDimensional F K] (f g : OrePoly F K) :
    oreModPowSubOne (f + g) = oreModPowSubOne f + oreModPowSubOne g := by
  obtain ⟨s₁, hs₁⟩ := exists_mul_add_oreModPowSubOne f
  obtain ⟨s₂, hs₂⟩ := exists_mul_add_oreModPowSubOne g
  exact eq_oreModPowSubOne_of_eq (s := s₁ + s₂) (by rw [add_mul, add_add_add_comm, hs₁, hs₂])
    (Or.inr ((qDeg_add_le _ _).trans_lt
      (max_lt (qDeg_oreModPowSubOne_lt f) (qDeg_oreModPowSubOne_lt g))))

theorem oreModPowSubOne_smul [FiniteDimensional F K] {S : Type*} [SMulZeroClass S K]
    [IsScalarTower S K K] (c : S) (f : OrePoly F K) :
    oreModPowSubOne (c • f) = c • oreModPowSubOne f := by
  have hc : ∀ p : OrePoly F K, c • p = (c • (1 : K)) • p := fun p ↦ by rw [smul_assoc, one_smul]
  rw [hc f, hc (oreModPowSubOne f)]; set a : K := c • (1 : K)
  obtain ⟨s, hs⟩ := exists_mul_add_oreModPowSubOne f
  refine eq_oreModPowSubOne_of_eq (s := a • s) ?_
    (Or.inr ((qDeg_smul_le a _).trans_lt (qDeg_oreModPowSubOne_lt f)))
  conv_lhs => rw [← hs]
  rw [OreExtension.smul_eq_C_mul, mul_add, ← mul_assoc, ← OreExtension.smul_eq_C_mul,
    ← OreExtension.smul_eq_C_mul]

@[simp] theorem oreModPowSubOne_neg [FiniteDimensional F K] (f : OrePoly F K) :
    oreModPowSubOne (-f) = -oreModPowSubOne f := by simpa using oreModPowSubOne_smul (-1 : K) f
theorem oreModPowSubOne_sub [FiniteDimensional F K] (f g : OrePoly F K) :
    oreModPowSubOne (f - g) = oreModPowSubOne f - oreModPowSubOne g := by
  rw [sub_eq_add_neg, oreModPowSubOne_add, oreModPowSubOne_neg, sub_eq_add_neg]

/-- Over a finite-dimensional extension `K / F` of finite fields,
`(frobeniusAlgHom F K) ^ finrank F K = id`. -/
theorem frobeniusAlgHom_pow_finrank [FiniteDimensional F K] :
    (FiniteField.frobeniusAlgHom F K) ^ Module.finrank F K = AlgHom.id F K := by
  have := Module.finite_of_finite F (M := K); let _ : Fintype K := Fintype.ofFinite K
  ext x
  rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, AlgHom.id_apply, Nat.card_eq_fintype_card,
    ← Module.card_eq_pow_finrank (K := F) (V := K), FiniteField.pow_card]

@[simp] theorem oreEvalEnd_X_pow_sub_one [FiniteDimensional F K] :
    oreEvalEnd ((OreExtension.X : OrePoly F K) ^ Module.finrank F K - 1) = 0 := by
  ext x
  rw [map_sub, map_one, LinearMap.sub_apply, one_apply_eq_self, LinearMap.zero_apply,
    oreEvalEnd_X_pow_apply]
  have hx := AlgHom.congr_fun (frobeniusAlgHom_pow_finrank (F := F) (K := K)) x
  rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card,
    AlgHom.id_apply] at hx
  exact sub_eq_zero.mpr hx

@[simp] theorem oreEvalEnd_oreModPowSubOne [FiniteDimensional F K] (f : OrePoly F K) :
    oreEvalEnd (oreModPowSubOne f) = oreEvalEnd f := by
  obtain ⟨s, hs⟩ := exists_mul_add_oreModPowSubOne f
  simpa [map_add, map_mul, oreEvalEnd_X_pow_sub_one] using
    congrArg (oreEvalEnd (F := F) (K := K)) hs

/-! ### Bridge to `q`-linearized polynomials in `K[X]` and kernel dimension bound -/

/-- `K`-linear map sending `f : OrePoly F K` to the ordinary polynomial in `K[X]` with the same
coefficients. -/
noncomputable def oreCoeffPoly : OrePoly F K →ₗ[K] K[X] :=
  (Finsupp.lsum K Polynomial.monomial).comp OreExtension.leftCoeffLinearEquiv.toLinearMap

@[simp] theorem oreCoeffPoly_monomial (n : ℕ) (a : K) :
    oreCoeffPoly (OreExtension.monomial n a : OrePoly F K) = Polynomial.monomial n a := by
  simp [oreCoeffPoly]
@[simp] theorem coeff_oreCoeffPoly (f : OrePoly F K) (i : ℕ) :
    (oreCoeffPoly f).coeff i = OreExtension.coeff f i := by
  induction f using OreExtension.induction_on with
  | zero => simp
  | add n a p _ _ ih => simp [Polynomial.coeff_monomial, ih, Finsupp.single_apply]
@[simp] theorem oreCoeffPoly_eq_zero_iff {f : OrePoly F K} : oreCoeffPoly f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ map_zero _⟩
  ext i; simpa [coeff_oreCoeffPoly] using congrArg (fun P : K[X] ↦ P.coeff i) h
@[simp] theorem natDegree_oreCoeffPoly (f : OrePoly F K) :
    (oreCoeffPoly f).natDegree = qDeg f := by
  by_cases hf : f = 0
  · subst hf; simp
  · refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_)
      (Polynomial.le_natDegree_of_ne_zero ?_)
    · rw [coeff_oreCoeffPoly]; exact OreExtension.coeff_eq_zero_of_natDegree_lt hi
    · rw [coeff_oreCoeffPoly, qDeg_def, ← OreExtension.leadingCoeff_def]
      exact mt OreExtension.leadingCoeff_eq_zero.mp hf

/-- `K`-linear map sending `f : OrePoly F K` to its `q`-linearized polynomial `∑ a_i X^{q^i}`. -/
noncomputable def oreToLinearizedPoly : OrePoly F K →ₗ[K] K[X] :=
  (Polynomial.qLinearizedMap K (Fintype.card F)).comp oreCoeffPoly
theorem oreToLinearizedPoly_apply (f : OrePoly F K) :
    oreToLinearizedPoly f =
      Polynomial.qLinearizedMap K (Fintype.card F) (oreCoeffPoly f) := by rfl
theorem oreToLinearizedPoly_eq_sum (f : OrePoly F K) :
    oreToLinearizedPoly f = ∑ i ∈ f.toFinsupp.support,
      Polynomial.C (OreExtension.coeff f i) * Polynomial.X ^ (Fintype.card F ^ i) := by
  conv_lhs => rw [← OreExtension.sum_monomial_eq f]
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [oreToLinearizedPoly_apply, oreCoeffPoly_monomial, Polynomial.qLinearizedMap_monomial,
    Polynomial.C_mul_X_pow_eq_monomial]
@[simp] theorem oreToLinearizedPoly_eq_zero_iff {f : OrePoly F K} :
    oreToLinearizedPoly f = 0 ↔ f = 0 := by
  rw [oreToLinearizedPoly_apply, Polynomial.qLinearizedMap_eq_zero_iff Fintype.one_lt_card,
    oreCoeffPoly_eq_zero_iff]
theorem natDegree_oreToLinearizedPoly {f : OrePoly F K} (hf : f ≠ 0) :
    (oreToLinearizedPoly f).natDegree = Fintype.card F ^ qDeg f := by
  rw [oreToLinearizedPoly_apply,
    Polynomial.natDegree_qLinearizedMap Fintype.one_lt_card (oreCoeffPoly_eq_zero_iff.not.mpr hf),
    natDegree_oreCoeffPoly]
theorem coeff_oreToLinearizedPoly_pow (f : OrePoly F K) (i : ℕ) :
    (oreToLinearizedPoly f).coeff (Fintype.card F ^ i) = OreExtension.coeff f i := by
  rw [oreToLinearizedPoly_apply, Polynomial.coeff_qLinearizedMap_pow Fintype.one_lt_card,
    coeff_oreCoeffPoly]
@[simp] theorem eval_oreToLinearizedPoly (f : OrePoly F K) (x : K) :
    (oreToLinearizedPoly f).eval x = oreEvalEnd f x := by
  induction f using OreExtension.induction_on with
  | zero => simp
  | add n a p _ _ ih =>
    rw [map_add, Polynomial.eval_add, ih, oreToLinearizedPoly_apply, oreCoeffPoly_monomial,
      Polynomial.qLinearizedMap_monomial, Polynomial.eval_monomial, map_add, LinearMap.add_apply,
      oreEvalEnd_monomial_apply, add_comm]

/-- Every `q`-linearized polynomial `P ∈ K[X]` arises from an Ore polynomial `f : OrePoly F K`. -/
theorem exists_orePoly_of_isQLinearized {P : K[X]} (hP : P.IsQLinearized (Nat.card F)) :
    ∃ f : OrePoly F K, oreToLinearizedPoly f = P := by
  rw [Nat.card_eq_fintype_card,
    Polynomial.isQLinearized_iff_mem_range_qLinearizedMap Fintype.one_lt_card] at hP
  obtain ⟨g, rfl⟩ := hP
  refine ⟨⟨Finsupp.onFinset g.support g.coeff fun _ ↦ Polynomial.mem_support_iff.mpr⟩, ?_⟩
  rw [oreToLinearizedPoly_apply]; congr 1; ext i
  rw [coeff_oreCoeffPoly, OreExtension.coeff_def, Finsupp.onFinset_apply]

/-- Kernel dimension bound for any nonzero Frobenius Ore polynomial `f : OrePoly F K`. -/
theorem finrank_ker_oreEvalEnd_le_qDeg [FiniteDimensional F K] {f : OrePoly F K} (hf : f ≠ 0) :
    Module.finrank F (LinearMap.ker (oreEvalEnd f)) ≤ qDeg f := by
  classical
  let Ker : Submodule F K := LinearMap.ker (oreEvalEnd f)
  have := Module.finite_of_finite F (M := Ker); let _ : Fintype Ker := Fintype.ofFinite Ker
  have hP0 : oreToLinearizedPoly f ≠ 0 := oreToLinearizedPoly_eq_zero_iff.not.mpr hf
  let S : Finset K := (Finset.univ : Finset Ker).map ⟨Subtype.val, Subtype.val_injective⟩
  have hS_sub : S ⊆ (oreToLinearizedPoly f).roots.toFinset := fun x hx ↦ by
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def,
      eval_oreToLinearizedPoly]; exact u.2
  have hcard : Fintype.card F ^ Module.finrank F Ker ≤ Fintype.card F ^ qDeg f :=
    calc Fintype.card F ^ Module.finrank F Ker
        = Fintype.card Ker := (Module.card_eq_pow_finrank (K := F) (V := Ker)).symm
      _ = S.card := (Finset.card_map _).symm
      _ ≤ (oreToLinearizedPoly f).roots.toFinset.card := Finset.card_le_card hS_sub
      _ ≤ (oreToLinearizedPoly f).roots.card := Multiset.toFinset_card_le _
      _ ≤ (oreToLinearizedPoly f).natDegree := Polynomial.card_roots' _
      _ = Fintype.card F ^ qDeg f := natDegree_oreToLinearizedPoly hf
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hcard

/-- If the canonical remainder `oreModPowSubOne f` of `f : OrePoly F K` modulo
`X ^ (finrank F K) - 1` is nonzero, then `dim_F ker(oreEvalEnd f) ≤ qDeg (oreModPowSubOne f)`. -/
theorem prop_kernel [FiniteDimensional F K] {f : OrePoly F K} (hf : oreModPowSubOne f ≠ 0) :
    Module.finrank F (LinearMap.ker (oreEvalEnd f)) ≤ qDeg (oreModPowSubOne f) := by
  rw [← oreEvalEnd_oreModPowSubOne f]; exact finrank_ker_oreEvalEnd_le_qDeg hf

/-! ### Bounded `q`-degree subspaces and the isomorphism `K{τ}_{<m} ≃ₗ[F] End_F(K)` -/

variable (F K) in
/-- The `K`-linear subspace `K{τ}_{<k}` of Frobenius Ore polynomials that are `0` or have
`q`-degree strictly smaller than `k`. -/
def oreSubmoduleLt (k : ℕ) : Submodule K (OrePoly F K) where
  carrier := {f | ∀ i : ℕ, k ≤ i → OreExtension.coeff f i = 0}
  add_mem' {f g} hf hg i hi := by simp [hf i hi, hg i hi]
  zero_mem' _ _ := by simp
  smul_mem' c {f} hf i hi := by simp [hf i hi]

theorem mem_oreSubmoduleLt_iff_coeff {k : ℕ} {f : OrePoly F K} :
    f ∈ oreSubmoduleLt F K k ↔ ∀ i : ℕ, k ≤ i → OreExtension.coeff f i = 0 := by rfl

@[simp] theorem mem_oreSubmoduleLt_iff {k : ℕ} {f : OrePoly F K} :
    f ∈ oreSubmoduleLt F K k ↔ f = 0 ∨ qDeg f < k := by
  rw [mem_oreSubmoduleLt_iff_coeff]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [OreExtension.ext_iff]
  · refine ⟨fun h ↦ ?_, ?_⟩
    · by_cases hf : f = 0
      · exact Or.inl hf
      · have hle : f.natDegree ≤ k - 1 :=
          OreExtension.natDegree_le_iff.mpr fun i hi ↦ h i (by omega)
        exact Or.inr (by rw [qDeg_def]; omega)
    · rintro (rfl | hlt) i hi
      · simp
      · exact OreExtension.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hi)

theorem mul_C_mem_oreSubmoduleLt {k : ℕ} {f : OrePoly F K} (hf : f ∈ oreSubmoduleLt F K k)
    (a : K) : f * OreExtension.C a ∈ oreSubmoduleLt F K k := by
  rcases mem_oreSubmoduleLt_iff.mp hf with rfl | hlt
  · simp
  · by_cases h0 : f * OreExtension.C a = 0
    · simp [h0]
    · exact mem_oreSubmoduleLt_iff.mpr (Or.inr
        (by rw [qDeg_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0), qDeg_C, add_zero]
            exact hlt))

private theorem coeff_sum_fin {k : ℕ} (v : Fin k → K) (m : ℕ) :
    OreExtension.coeff (∑ i : Fin k, (OreExtension.monomial i.1 (v i) : OrePoly F K)) m =
      if hm : m < k then v ⟨m, hm⟩ else 0 := by
  rw [OreExtension.finsetSum_coeff]; split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m, hm⟩ (fun b _ hb ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
    · simp
    · have hbm : b.1 ≠ m := fun h ↦ hb (Fin.ext h); simp [OreExtension.coeff_monomial, hbm]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have him : i.1 ≠ m := by omega
    simp [OreExtension.coeff_monomial, him]

private noncomputable def oreSubmoduleLtEquivPi (k : ℕ) :
    oreSubmoduleLt F K k ≃ₗ[K] (Fin k → K) where
  toFun f i := OreExtension.coeff f.1 i.1
  invFun v := ⟨∑ i : Fin k, OreExtension.monomial i.1 (v i), fun m hm ↦ by
    rw [coeff_sum_fin]; split_ifs with h <;> [omega; rfl]⟩
  left_inv f := by
    ext m; change OreExtension.coeff _ m = OreExtension.coeff f.1 m
    rw [coeff_sum_fin]; split_ifs with hm
    · rfl
    · exact (mem_oreSubmoduleLt_iff_coeff.mp f.2 m (by omega)).symm
  right_inv v := by
    ext i; change OreExtension.coeff _ i.1 = v i
    rw [coeff_sum_fin]; split_ifs with hi <;> [rfl; exact absurd i.2 hi]
  map_add' f g := by ext i; simp
  map_smul' c f := by ext i; simp

@[simp] theorem finrank_oreSubmoduleLt (k : ℕ) : Module.finrank K (oreSubmoduleLt F K k) = k := by
  rw [(oreSubmoduleLtEquivPi (F := F) (K := K) k).finrank_eq, Module.finrank_fin_fun]
theorem finrank_oreSubmoduleLt_restrictScalars [FiniteDimensional F K] (k : ℕ) :
    Module.finrank F ((oreSubmoduleLt F K k).restrictScalars F) = Module.finrank F K * k := by
  let e : (oreSubmoduleLt F K k).restrictScalars F ≃ₗ[F] (Fin k → K) :=
    (oreSubmoduleLtEquivPi (F := F) (K := K) k).restrictScalars F
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm]

@[simp] theorem oreEvalEnd_eq_zero_iff [FiniteDimensional F K] {f : OrePoly F K} :
    oreEvalEnd f = 0 ↔ oreModPowSubOne f = 0 := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ by rw [← oreEvalEnd_oreModPowSubOne f, hf, map_zero]⟩
  by_contra hne
  have hle := prop_kernel hne
  have hker : LinearMap.ker (oreEvalEnd f) = ⊤ := by ext x; simp [hf]
  rw [hker, finrank_top] at hle; exact Nat.not_lt.mpr hle (qDeg_oreModPowSubOne_lt f)
theorem oreEvalEnd_eq_iff [FiniteDimensional F K] {f g : OrePoly F K} :
    oreEvalEnd f = oreEvalEnd g ↔ oreModPowSubOne f = oreModPowSubOne g := by
  rw [← sub_eq_zero, ← map_sub, oreEvalEnd_eq_zero_iff, oreModPowSubOne_sub, sub_eq_zero]
theorem oreEvalEnd_eq_iff_exists_mul [FiniteDimensional F K] {f g : OrePoly F K} :
    oreEvalEnd f = oreEvalEnd g ↔ ∃ s : OrePoly F K,
      f - g = s * ((OreExtension.X : OrePoly F K) ^ Module.finrank F K - 1) := by
  rw [← sub_eq_zero, ← map_sub, oreEvalEnd_eq_zero_iff, oreModPowSubOne_def,
    OreExtension.modByUnit_eq_zero_iff_exists_mul]

/-- The `F`-linear isomorphism `K{τ}_{< finrank F K} ≃ₗ[F] Module.End F K` from `oreEvalEnd`. -/
noncomputable def oreSubmoduleLtEquivEnd [FiniteDimensional F K] :
    (oreSubmoduleLt F K (Module.finrank F K)).restrictScalars F ≃ₗ[F] Module.End F K := by
  let S := (oreSubmoduleLt F K (Module.finrank F K)).restrictScalars F
  let e : S ≃ₗ[F] (Fin (Module.finrank F K) → K) :=
    (oreSubmoduleLtEquivPi (F := F) (K := K) (Module.finrank F K)).restrictScalars F
  have _ : FiniteDimensional F S := Module.Finite.equiv e.symm
  let L : S →ₗ[F] Module.End F K := oreEvalEnd.toLinearMap.domRestrict S
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; rintro ⟨f, hf⟩ hLf; ext1
    exact (oreModPowSubOne_eq_self_of_qDeg_lt (mem_oreSubmoduleLt_iff.mp hf)).symm.trans
      (oreEvalEnd_eq_zero_iff.mp hLf)
  let b : (Fin (Module.finrank F K) → K) ≃ₗ[F] (K →ₗ[F] K) := (Module.finBasis F K).constr F
  have hdim : Module.finrank F S = Module.finrank F (Module.End F K) := by
    rw [e.finrank_eq, ← b.finrank_eq]
  exact LinearEquiv.ofBijective L
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

@[simp] theorem oreSubmoduleLtEquivEnd_apply [FiniteDimensional F K]
    (f : (oreSubmoduleLt F K (Module.finrank F K)).restrictScalars F) :
    oreSubmoduleLtEquivEnd f = oreEvalEnd (f : OrePoly F K) := by rfl

/-! ### `q`-polynomial codes, parameter bounds, Gabidulin codes, and Tamo--Barg spaces -/

/-- `K`-linear restriction map `f ↦ (oreEvalEnd f)|_U` sending an Ore polynomial to Hom(U, K). -/
noncomputable def oreRestrictToSubspaceK (U : Submodule F K) : OrePoly F K →ₗ[K] (U →ₗ[F] K) where
  toFun f := (oreEvalEnd f).domRestrict U
  map_add' f g := by ext u; simp
  map_smul' a f := by ext u; simp [smul_eq_mul]
@[simp] theorem oreRestrictToSubspaceK_apply (U : Submodule F K) (f : OrePoly F K) (u : U) :
    oreRestrictToSubspaceK U f u = oreEvalEnd f (u : K) := by rfl

/-- `F`-linear restriction map `f ↦ (oreEvalEnd f)|_U` sending an Ore polynomial to Hom(U, K). -/
noncomputable def oreRestrictToSubspace (U : Submodule F K) : OrePoly F K →ₗ[F] (U →ₗ[F] K) :=
  (oreRestrictToSubspaceK U).restrictScalars F
@[simp] theorem oreRestrictToSubspace_apply (U : Submodule F K) (f : OrePoly F K) (u : U) :
    oreRestrictToSubspace U f u = oreEvalEnd f (u : K) := by rfl
@[simp] theorem oreRestrictToSubspace_oreModPowSubOne [FiniteDimensional F K] (U : Submodule F K)
    (f : OrePoly F K) :
    oreRestrictToSubspace U (oreModPowSubOne f) = oreRestrictToSubspace U f := by ext u; simp

/-- The `F`-linear `q`-polynomial rank-metric code `π_U(𝓕) ⊆ Hom(U, K)` over `U ≤ K`. -/
noncomputable def qPolyCode (U : Submodule F K) (𝓕 : Submodule F (OrePoly F K)) :
    RankMetricCode F U K := 𝓕.map (oreRestrictToSubspace U)
theorem qPolyCode_def (U : Submodule F K) (𝓕 : Submodule F (OrePoly F K)) :
    qPolyCode U 𝓕 = 𝓕.map (oreRestrictToSubspace U) := by rfl
@[simp] theorem mem_qPolyCode_iff {U : Submodule F K} {𝓕 : Submodule F (OrePoly F K)}
    {φ : U →ₗ[F] K} : φ ∈ qPolyCode U 𝓕 ↔ ∃ f ∈ 𝓕, oreRestrictToSubspace U f = φ := by rfl

/-- The `K`-linear `q`-polynomial code `π_U(𝓕) ≤ (U →ₗ[F] K)` associated to `𝓕 ≤ OrePoly F K`. -/
noncomputable def qPolyCodeK (U : Submodule F K) (𝓕 : Submodule K (OrePoly F K)) :
    Submodule K (U →ₗ[F] K) := 𝓕.map (oreRestrictToSubspaceK U)
theorem qPolyCodeK_def (U : Submodule F K) (𝓕 : Submodule K (OrePoly F K)) :
    qPolyCodeK U 𝓕 = 𝓕.map (oreRestrictToSubspaceK U) := by rfl
@[simp] theorem mem_qPolyCodeK_iff {U : Submodule F K} {𝓕 : Submodule K (OrePoly F K)}
    {φ : U →ₗ[F] K} : φ ∈ qPolyCodeK U 𝓕 ↔ ∃ f ∈ 𝓕, oreRestrictToSubspaceK U f = φ := by rfl
@[simp] theorem restrictScalars_qPolyCodeK (U : Submodule F K) (𝓕 : Submodule K (OrePoly F K)) :
    (qPolyCodeK U 𝓕).restrictScalars F = qPolyCode U (𝓕.restrictScalars F) := by
  ext φ; simp [mem_qPolyCodeK_iff, mem_qPolyCode_iff, LinearMap.ext_iff]
@[simp] theorem rankPuncture_inclusion_qPolyCode {U W : Submodule F K} (hWU : W ≤ U)
    (𝓕 : Submodule F (OrePoly F K)) :
    rankPuncture (Submodule.inclusion hWU) (qPolyCode U 𝓕) = qPolyCode W 𝓕 := by
  ext φ; simp only [mem_rankPuncture_iff, mem_qPolyCode_iff]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, by ext w; rfl⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨oreRestrictToSubspace U f, ⟨f, hf, rfl⟩, by ext w; rfl⟩

private theorem finrank_ker_oreRestrict_le [FiniteDimensional F K] (U : Submodule F K)
    {f : OrePoly F K} (hf : f ≠ 0) :
    Module.finrank F (LinearMap.ker (oreRestrictToSubspace U f)) ≤ qDeg f := by
  have hmap_le : (LinearMap.ker (oreRestrictToSubspace U f)).map U.subtype ≤
      LinearMap.ker (oreEvalEnd f) := by rintro _ ⟨u, hu, rfl⟩; exact hu
  have heq := (Submodule.equivMapOfInjective U.subtype (Submodule.injective_subtype U)
    (LinearMap.ker (oreRestrictToSubspace U f))).symm.finrank_eq
  exact (heq ▸ Submodule.finrank_mono hmap_le).trans (finrank_ker_oreEvalEnd_le_qDeg hf)

/-- Injectivity of `oreRestrictToSubspace U` on any `F`-subspace `𝓕 ≤ OrePoly F K` whose nonzero
elements have `q`-degree strictly smaller than `finrank F U`. -/
theorem injective_domRestrict_oreRestrictToSubspace [FiniteDimensional F K] {U : Submodule F K}
    {𝓕 : Submodule F (OrePoly F K)} {δ : ℕ} (hδ : δ < Module.finrank F U)
    (hdeg : ∀ f ∈ 𝓕, f ≠ 0 → qDeg f ≤ δ) :
    Function.Injective ((oreRestrictToSubspace U).domRestrict 𝓕) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨f, hf⟩ h0; ext1; change f = 0; by_contra hf0
  have hker : LinearMap.ker (oreRestrictToSubspace U f) = ⊤ := by
    ext u; exact ⟨fun _ ↦ trivial, fun _ ↦ LinearMap.congr_fun h0 u⟩
  have hle := finrank_ker_oreRestrict_le U hf0
  rw [hker, finrank_top] at hle; exact Nat.not_lt.mpr (hle.trans (hdeg f hf hf0)) hδ

theorem finrank_qPolyCode [FiniteDimensional F K] {U : Submodule F K}
    {𝓕 : Submodule F (OrePoly F K)} {δ : ℕ} (hδ : δ < Module.finrank F U)
    (hdeg : ∀ f ∈ 𝓕, f ≠ 0 → qDeg f ≤ δ) :
    Module.finrank F (qPolyCode U 𝓕) = Module.finrank F 𝓕 := by
  have hmap : qPolyCode U 𝓕 = LinearMap.range ((oreRestrictToSubspace U).domRestrict 𝓕) := by
    ext φ; simp [qPolyCode_def]
  rw [hmap, LinearMap.finrank_range_of_inj (injective_domRestrict_oreRestrictToSubspace hδ hdeg)]

theorem finrank_qPolyCodeK [FiniteDimensional F K] {U : Submodule F K}
    {𝓕 : Submodule K (OrePoly F K)} {δ : ℕ} (hδ : δ < Module.finrank F U)
    (hdeg : ∀ f ∈ 𝓕, f ≠ 0 → qDeg f ≤ δ) :
    Module.finrank K (qPolyCodeK U 𝓕) = Module.finrank K 𝓕 := by
  have hmap : qPolyCodeK U 𝓕 = LinearMap.range ((oreRestrictToSubspaceK U).domRestrict 𝓕) := by
    ext φ; simp [qPolyCodeK_def]
  rw [hmap]
  exact LinearMap.finrank_range_of_inj fun x y hxy ↦
    injective_domRestrict_oreRestrictToSubspace (U := U) (𝓕 := 𝓕.restrictScalars F) hδ hdeg
      (by ext u; exact LinearMap.congr_fun hxy u)

theorem sub_le_minRankDist_qPolyCode [FiniteDimensional F K] {U : Submodule F K}
    {𝓕 : Submodule F (OrePoly F K)} {δ : ℕ} (hδ : δ < Module.finrank F U)
    (hdeg : ∀ f ∈ 𝓕, f ≠ 0 → qDeg f ≤ δ) (h𝓕 : 𝓕 ≠ ⊥) :
    Module.finrank F U - δ ≤ minRankDist (qPolyCode U 𝓕) := by
  obtain ⟨f₀, hf₀, hf₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝓕
  have hinj := injective_domRestrict_oreRestrictToSubspace hδ hdeg
  have hφ₀_ne : oreRestrictToSubspace U f₀ ≠ 0 := fun h ↦
    hf₀_ne (congrArg Subtype.val (hinj (a₁ := ⟨f₀, hf₀⟩) (a₂ := 0) (by simpa using h)))
  rw [minRankDist_def]
  refine le_csInf ⟨rankWeight (oreRestrictToSubspace U f₀), oreRestrictToSubspace U f₀,
    ⟨f₀, hf₀, rfl⟩, hφ₀_ne, rfl⟩ ?_
  rintro w ⟨φ, ⟨f, hf, rfl⟩, hφ_ne, rfl⟩
  have hf_ne : f ≠ 0 := fun h ↦ hφ_ne (by simp [h])
  have hker_le := (finrank_ker_oreRestrict_le U hf_ne).trans (hdeg f hf hf_ne)
  have hrn := LinearMap.finrank_range_add_finrank_ker (oreRestrictToSubspace U f)
  rw [← rankWeight_def] at hrn; omega

/-- Parameter lemma for `q`-polynomial evaluation codes: if every nonzero `f ∈ 𝓕` satisfies
`qDeg f ≤ δ < finrank F U`, then `oreRestrictToSubspace U` is injective on `𝓕`,
`finrank F (qPolyCode U 𝓕) = finrank F 𝓕`, and `finrank F U - δ ≤ minRankDist (qPolyCode U 𝓕)`
whenever `𝓕 ≠ ⊥`. -/
theorem lem_parameters_evaluation_q_pol [FiniteDimensional F K] {U : Submodule F K}
    {𝓕 : Submodule F (OrePoly F K)} {δ : ℕ} (hδ : δ < Module.finrank F U)
    (hdeg : ∀ f ∈ 𝓕, f ≠ 0 → qDeg f ≤ δ) :
    Function.Injective ((oreRestrictToSubspace U).domRestrict 𝓕) ∧
      Module.finrank F (qPolyCode U 𝓕) = Module.finrank F 𝓕 ∧
      (𝓕 ≠ ⊥ → Module.finrank F U - δ ≤ minRankDist (qPolyCode U 𝓕)) :=
  ⟨injective_domRestrict_oreRestrictToSubspace hδ hdeg, finrank_qPolyCode hδ hdeg,
    sub_le_minRankDist_qPolyCode hδ hdeg⟩

/-- The `F`-linear Gabidulin code `Gab_k(U) = π_U(K{τ}_{<k}) ⊆ Hom(U, K)`. -/
noncomputable def gabidulinCode (U : Submodule F K) (k : ℕ) : RankMetricCode F U K :=
  qPolyCode U ((oreSubmoduleLt F K k).restrictScalars F)
theorem gabidulinCode_def (U : Submodule F K) (k : ℕ) :
    gabidulinCode U k = qPolyCode U ((oreSubmoduleLt F K k).restrictScalars F) := by rfl
@[simp] theorem mem_gabidulinCode_iff {U : Submodule F K} {k : ℕ} {φ : U →ₗ[F] K} :
    φ ∈ gabidulinCode U k ↔ ∃ f ∈ oreSubmoduleLt F K k, oreRestrictToSubspace U f = φ := by rfl

/-- The `K`-linear Gabidulin code `Gab_k(U) = π_U(K{τ}_{<k}) ≤ (U →ₗ[F] K)`. -/
noncomputable def gabidulinCodeK (U : Submodule F K) (k : ℕ) : Submodule K (U →ₗ[F] K) :=
  qPolyCodeK U (oreSubmoduleLt F K k)
theorem gabidulinCodeK_def (U : Submodule F K) (k : ℕ) :
    gabidulinCodeK U k = qPolyCodeK U (oreSubmoduleLt F K k) := by rfl
@[simp] theorem mem_gabidulinCodeK_iff {U : Submodule F K} {k : ℕ} {φ : U →ₗ[F] K} :
    φ ∈ gabidulinCodeK U k ↔ ∃ f ∈ oreSubmoduleLt F K k, oreRestrictToSubspaceK U f = φ := by rfl
@[simp] theorem restrictScalars_gabidulinCodeK (U : Submodule F K) (k : ℕ) :
    (gabidulinCodeK U k).restrictScalars F = gabidulinCode U k :=
  restrictScalars_qPolyCodeK U (oreSubmoduleLt F K k)

theorem finrank_gabidulinCodeK [FiniteDimensional F K] {U : Submodule F K} {k : ℕ}
    (hkU : k ≤ Module.finrank F U) : Module.finrank K (gabidulinCodeK U k) = k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have hbot : oreSubmoduleLt F K 0 = ⊥ := by ext f; simp
    simp [gabidulinCodeK_def, qPolyCodeK_def, hbot]
  · rw [gabidulinCodeK_def, finrank_qPolyCodeK (δ := k - 1) (by omega)
      (fun f hf hf0 ↦ by have := (mem_oreSubmoduleLt_iff.mp hf).resolve_left hf0; omega),
      finrank_oreSubmoduleLt]

theorem finrank_gabidulinCode [FiniteDimensional F K] {U : Submodule F K} {k : ℕ}
    (hkU : k ≤ Module.finrank F U) :
    Module.finrank F (gabidulinCode U k) = Module.finrank F K * k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have hbot : (oreSubmoduleLt F K 0).restrictScalars F = ⊥ := by ext f; simp
    simp [gabidulinCode_def, qPolyCode_def, hbot]
  · rw [gabidulinCode_def, finrank_qPolyCode (δ := k - 1) (by omega)
      (fun f hf hf0 ↦ by
        have hlt := (mem_oreSubmoduleLt_iff.mp (show f ∈ oreSubmoduleLt F K k from hf)).resolve_left
          hf0
        omega),
      finrank_oreSubmoduleLt_restrictScalars]

theorem gabidulinCode_ne_bot [FiniteDimensional F K] {U : Submodule F K} {k : ℕ}
    (hk : 1 ≤ k) (hkU : k ≤ Module.finrank F U) : gabidulinCode U k ≠ ⊥ := by
  intro hbot; have hdim := finrank_gabidulinCode hkU; rw [hbot, finrank_bot] at hdim
  exact (Nat.mul_pos (Module.finrank_pos (R := F) (M := K)) (by omega)).ne' hdim.symm

/-- Exact minimum rank distance `d_R(Gab_k(U)) = dim_F U - k + 1` for `1 ≤ k ≤ dim_F U`. -/
theorem minRankDist_gabidulinCode [FiniteDimensional F K] {U : Submodule F K} {k : ℕ}
    (hk : 1 ≤ k) (hkU : k ≤ Module.finrank F U) :
    minRankDist (gabidulinCode U k) = Module.finrank F U - k + 1 := by
  have hdeg : ∀ f ∈ (oreSubmoduleLt F K k).restrictScalars F, f ≠ 0 → qDeg f ≤ k - 1 := by
    intro f hf h0
    have hlt := (mem_oreSubmoduleLt_iff.mp (show f ∈ oreSubmoduleLt F K k from hf)).resolve_left h0
    omega
  have h𝓕_ne : (oreSubmoduleLt F K k).restrictScalars F ≠ ⊥ := fun hbot ↦
    gabidulinCode_ne_bot hk hkU (by simp [gabidulinCode_def, qPolyCode_def, hbot])
  have hlow : Module.finrank F U - k + 1 ≤ minRankDist (gabidulinCode U k) := by
    have h := sub_le_minRankDist_qPolyCode (U := U) (δ := k - 1) (by omega) hdeg h𝓕_ne
    rw [← gabidulinCode_def] at h; omega
  apply le_antisymm _ hlow
  let b : Module.Basis (Fin (Module.finrank F U)) F U := Module.finBasis F U
  let W_U : Submodule F U :=
    Submodule.span F (Set.range (b ∘ Fin.castLE (by omega : k - 1 ≤ Module.finrank F U)))
  have hdim_WU : Module.finrank F W_U = k - 1 := by
    dsimp only [W_U]
    rw [finrank_span_eq_card (b.linearIndependent.comp _ (Fin.castLE_injective _)),
      Fintype.card_fin]
  let W : Submodule F K := W_U.map U.subtype
  have hdim_W : Module.finrank F W = k - 1 := hdim_WU ▸
    (Submodule.equivMapOfInjective U.subtype (Submodule.injective_subtype U) W_U).symm.finrank_eq
  obtain ⟨f, hfP⟩ :=
    exists_orePoly_of_isQLinearized (Submodule.isQLinearized_subspacePolynomial W)
  have hf_ne : f ≠ 0 := fun h ↦
    (Submodule.monic_subspacePolynomial W).ne_zero (by rw [← hfP, h]; simp)
  have hf_deg : qDeg f = k - 1 := by
    have hpow := natDegree_oreToLinearizedPoly hf_ne
    rw [hfP, Submodule.natDegree_subspacePolynomial, Nat.card_eq_fintype_card, hdim_W] at hpow
    exact Nat.pow_right_injective Fintype.one_lt_card hpow.symm
  have hf_mem : f ∈ oreSubmoduleLt F K k := mem_oreSubmoduleLt_iff.mpr (Or.inr (by omega))
  let φ : U →ₗ[F] K := oreRestrictToSubspace U f
  have hinj := injective_domRestrict_oreRestrictToSubspace (U := U) (δ := k - 1) (by omega) hdeg
  have hφ_ne : φ ≠ 0 := fun h ↦
    hf_ne (congrArg Subtype.val (hinj (a₁ := ⟨f, hf_mem⟩) (a₂ := 0) (by simpa using h)))
  have hWU_ker : W_U ≤ LinearMap.ker φ := fun u hu ↦ by
    change oreEvalEnd f (u : K) = 0
    rw [← eval_oreToLinearizedPoly, hfP, Submodule.eval_subspacePolynomial_eq_zero_iff]
    exact Submodule.mem_map_of_mem hu
  have hker_ge : k - 1 ≤ Module.finrank F (LinearMap.ker φ) :=
    hdim_WU ▸ Submodule.finrank_mono hWU_ker
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [← rankWeight_def] at hrn
  have hw_mem : rankWeight φ ∈ {w : ℕ | ∃ ψ ∈ gabidulinCode U k, ψ ≠ 0 ∧ rankWeight ψ = w} :=
    ⟨φ, ⟨f, hf_mem, rfl⟩, hφ_ne, rfl⟩
  rw [minRankDist_def]; exact (Nat.sInf_le hw_mem).trans (by omega)

/-- Every Gabidulin code `gabidulinCode U k` with `1 ≤ k ≤ dim_F U` is MRD in `Hom_F(U, K)`. -/
theorem isMRDCode_gabidulinCode [FiniteDimensional F K] {U : Submodule F K} {k : ℕ}
    (hk : 1 ≤ k) (hkU : k ≤ Module.finrank F U) : IsMRDCode (gabidulinCode U k) := by
  have hUK : Module.finrank F U ≤ Module.finrank F K := Submodule.finrank_le U
  rw [isMRDCode_iff]; refine ⟨gabidulinCode_ne_bot hk hkU, ?_⟩
  rw [finrank_gabidulinCode hkU, minRankDist_gabidulinCode hk hkU, max_eq_left hUK,
    min_eq_right hUK]; congr 1; omega

/-- `K`-linear coefficient combination map `(f_0, ..., f_{k/r - 1}) ↦ ∑ j, f_j * g^j`. -/
noncomputable def tamoBargCoeffMap (g : OrePoly F K) (r k : ℕ) :
    (Fin (k / r) → oreSubmoduleLt F K r) →ₗ[K] OrePoly F K where
  toFun f := ∑ j : Fin (k / r), (f j : OrePoly F K) * g ^ (j : ℕ)
  map_add' f₁ f₂ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, Finset.smul_sum,
      OreExtension.smul_eq_C_mul, mul_assoc]
@[simp] theorem tamoBargCoeffMap_apply (g : OrePoly F K) (r k : ℕ)
    (f : Fin (k / r) → oreSubmoduleLt F K r) :
    tamoBargCoeffMap g r k f = ∑ j : Fin (k / r), (f j : OrePoly F K) * g ^ (j : ℕ) := by rfl

/-- The `K`-linear Tamo--Barg Ore-polynomial space `{∑_{j < k/r} f_j * g^j | f_j ∈ K{τ}_{<r}}`. -/
noncomputable def tamoBargPolySpace (g : OrePoly F K) (r k : ℕ) : Submodule K (OrePoly F K) :=
  LinearMap.range (tamoBargCoeffMap g r k)
theorem tamoBargPolySpace_def (g : OrePoly F K) (r k : ℕ) :
    tamoBargPolySpace g r k = LinearMap.range (tamoBargCoeffMap g r k) := by rfl
@[simp] theorem mem_tamoBargPolySpace_iff {g : OrePoly F K} {r k : ℕ} {p : OrePoly F K} :
    p ∈ tamoBargPolySpace g r k ↔ ∃ f : Fin (k / r) → oreSubmoduleLt F K r,
      ∑ j : Fin (k / r), (f j : OrePoly F K) * g ^ (j : ℕ) = p := by rfl

/-- The `K`-linear Tamo--Barg rank-metric code `TB(U, g, k) = π_U(tamoBargPolySpace g r k)`. -/
noncomputable def tamoBargCodeK (U : Submodule F K) (g : OrePoly F K) (r k : ℕ) :
    Submodule K (U →ₗ[F] K) := qPolyCodeK U (tamoBargPolySpace g r k)
theorem tamoBargCodeK_def (U : Submodule F K) (g : OrePoly F K) (r k : ℕ) :
    tamoBargCodeK U g r k = qPolyCodeK U (tamoBargPolySpace g r k) := by rfl
@[simp] theorem mem_tamoBargCodeK_iff {U : Submodule F K} {g : OrePoly F K} {r k : ℕ}
    {φ : U →ₗ[F] K} : φ ∈ tamoBargCodeK U g r k ↔
      ∃ p ∈ tamoBargPolySpace g r k, oreRestrictToSubspaceK U p = φ := by rfl

/-- The `F`-linear Tamo--Barg rank-metric code `TB(U, g, k) ⊆ Hom(U, K)`. -/
noncomputable def tamoBargCode (U : Submodule F K) (g : OrePoly F K) (r k : ℕ) :
    RankMetricCode F U K := qPolyCode U ((tamoBargPolySpace g r k).restrictScalars F)
theorem tamoBargCode_def (U : Submodule F K) (g : OrePoly F K) (r k : ℕ) :
    tamoBargCode U g r k = qPolyCode U ((tamoBargPolySpace g r k).restrictScalars F) := by rfl
@[simp] theorem mem_tamoBargCode_iff {U : Submodule F K} {g : OrePoly F K} {r k : ℕ}
    {φ : U →ₗ[F] K} : φ ∈ tamoBargCode U g r k ↔
      ∃ p ∈ tamoBargPolySpace g r k, oreRestrictToSubspace U p = φ := by rfl
@[simp] theorem restrictScalars_tamoBargCodeK (U : Submodule F K) (g : OrePoly F K) (r k : ℕ) :
    (tamoBargCodeK U g r k).restrictScalars F = tamoBargCode U g r k :=
  restrictScalars_qPolyCodeK U (tamoBargPolySpace g r k)

end OrePolyAndCodes

end Papers.arxiv_2607_24295
