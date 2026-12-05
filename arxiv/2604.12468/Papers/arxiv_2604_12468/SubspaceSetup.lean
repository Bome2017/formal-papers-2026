module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadrita Paul, Anwesh Ray,
   "Multivariable automatic arrays and transcendence", arXiv:2604.12468 (v4),
   https://arxiv.org/abs/2604.12468v4. Original paper copyright (c) 2026 Aadrita Paul, Anwesh Ray
   (retained under license), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
   disclaimer of warranties; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensor is implied. See
   Papers/arxiv_2604_12468/README.md. -/

public import Papers.arxiv_2604_12468.ApproxRational

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.NumberTheory.NumberField.PlacesOver.FinitePlace

/-!
# Subspace Vectors, Linear Forms, and Height Bounds (`arXiv:2604.12468v4`, Section 4)

This module formalizes the `(2^r + 1)`-dimensional subspace setup and local/global estimates used
in the proof of Theorem A of Aadrita Paul and Anwesh Ray, *Multivariable automatic arrays and
transcendence* (`arXiv:2604.12468v4`, Section 4):

1. `subspaceVecInt` and `subspaceVec`: the `(2^r + 1)`-dimensional vectors
   `x_n = ((x_{n,I})_{I ⊆ {1, …, r}}, -P_n(a_1, …, a_r))` and the inclusion-exclusion identity
   `sum_subspaceVec_inl`.
2. `transcendenceForms`: the `(2^r + 1)` linearly independent forms over `F = ℚ⟮α⟯` at infinite
   places of `ℚ` and at the finite places `primePlacesDivProd` dividing `a_1 ⋯ a_r`.
3. `euclidApproxProd_subspaceVec_le`: exact cancellation of the first `2^r` coordinates via the
   product formula and upper bound on `euclidApproxProd`.
4. `euclidMulHeight_subspaceVec_le` and `prod_pow_le_euclidMulHeight_subspaceVec`: upper and lower
   bounds on `euclidMulHeight x_n` via Proposition 4.1 and coordinate GCD cancellation.

## Main declarations

- `Papers.arxiv_2604_12468.subspaceVecInt`
- `Papers.arxiv_2604_12468.subspaceVec`
- `Papers.arxiv_2604_12468.transcendenceForms`
- `Papers.arxiv_2604_12468.primePlacesDivProd`
- `Papers.arxiv_2604_12468.euclidApproxProd_subspaceVec_le`
- `Papers.arxiv_2604_12468.euclidMulHeight_subspaceVec_le`
- `Papers.arxiv_2604_12468.prod_pow_le_euclidMulHeight_subspaceVec`
-/

public section

open Filter Finset MvPolynomial NumberField TauCeti

namespace Papers.arxiv_2604_12468
/-! ### Subspace vector, linear forms, and local/global estimates -/

section SubspaceSetup

variable {r : ℕ}

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma int_finset_gcd_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    0 ≤ s.gcd f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.gcd_insert]
    exact Int.natCast_nonneg _

/-- The integer vector `x_n ∈ ℤ^{2^r + 1}` constructed in the proof of Theorem A (`v4.tex`,
lines 815 and 880–888):
- for `.inl I` (`I : Finset (Fin r)`),
  `x_I = (-1)^{|I|} (∏ i ∉ I, a_i^{r₀(i) + s₀(i)}) (∏ i ∈ I, a_i^{r₀(i)})`;
- for `.inr ()`, `x_{2^r+1} = -P_n(a_1, …, a_r)`. -/
noncomputable def subspaceVecInt (a r₀ s₀ : Fin r → ℕ) (c' : (Fin r → ℕ) → ℤ) :
    (Finset (Fin r) ⊕ Unit) → ℤ
  | .inl I =>
    (-1 : ℤ) ^ I.card *
      (∏ i ∈ Finset.univ \ I, (a i : ℤ) ^ (r₀ i + s₀ i)) *
      (∏ i ∈ I, (a i : ℤ) ^ r₀ i)
  | .inr () => -MvPolynomial.aeval (fun i ↦ (a i : ℤ)) (approxPoly c' r₀ s₀)

/-- Rational vector `x_n ∈ ℚ^{2^r + 1}` obtained by casting `subspaceVecInt` to `ℚ`. -/
noncomputable def subspaceVec (a r₀ s₀ : Fin r → ℕ) (c' : (Fin r → ℕ) → ℤ)
    (j : Finset (Fin r) ⊕ Unit) : ℚ :=
  (subspaceVecInt a r₀ s₀ c' j : ℚ)

@[simp]
lemma subspaceVec_inl (a r₀ s₀ : Fin r → ℕ) (c' : (Fin r → ℕ) → ℤ) (I : Finset (Fin r)) :
    subspaceVec a r₀ s₀ c' (.inl I) =
      (-1 : ℚ) ^ I.card *
        (∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ (r₀ i + s₀ i)) *
        (∏ i ∈ I, (a i : ℚ) ^ r₀ i) := by
  simp [subspaceVec, subspaceVecInt]

@[simp]
lemma subspaceVec_inr (a r₀ s₀ : Fin r → ℕ) (c' : (Fin r → ℕ) → ℤ) :
    subspaceVec a r₀ s₀ c' (.inr ()) =
      -(MvPolynomial.aeval (fun i ↦ (a i : ℚ)) (approxPoly c' r₀ s₀)) := by
  unfold subspaceVec subspaceVecInt
  rw [Int.cast_neg]
  congr 1
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq']
  push_cast
  rfl

lemma subspaceVecInt_inl_ne_zero {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i) (r₀ s₀ : Fin r → ℕ)
    (c' : (Fin r → ℕ) → ℤ) (I : Finset (Fin r)) :
    subspaceVecInt a r₀ s₀ c' (.inl I) ≠ 0 := by
  dsimp only [subspaceVecInt]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) ?_) ?_
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := ha i; omega))
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := ha i; omega))

lemma subspaceVec_ne_zero {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i) (r₀ s₀ : Fin r → ℕ)
    (c' : (Fin r → ℕ) → ℤ) :
    subspaceVec a r₀ s₀ c' ≠ 0 := by
  intro h0
  have h1 : subspaceVec a r₀ s₀ c' (.inl ∅) = 0 := congrFun h0 (.inl ∅)
  rw [subspaceVec] at h1
  exact subspaceVecInt_inl_ne_zero ha r₀ s₀ c' ∅ (Int.cast_eq_zero.mp h1)

/-- Inclusion-exclusion identity `∑_{I ⊆ {1, …, r}} x_I = ∏_{i=1}^r a_i^{r₀(i)} (a_i^{s₀(i)} - 1)`
(`v4.tex`, line 893). -/
lemma sum_subspaceVecInt_inl (a r₀ s₀ : Fin r → ℕ) (c' : (Fin r → ℕ) → ℤ) :
    (∑ I : Finset (Fin r), subspaceVecInt a r₀ s₀ c' (.inl I)) =
      ∏ i : Fin r, (a i : ℤ) ^ r₀ i * ((a i : ℤ) ^ s₀ i - 1) := by
  have hfac : ∀ i : Fin r, (a i : ℤ) ^ r₀ i * ((a i : ℤ) ^ s₀ i - 1) =
      (a i : ℤ) ^ (r₀ i + s₀ i) + (-(a i : ℤ) ^ r₀ i) := fun i ↦ by
    rw [pow_add]; ring
  simp_rw [hfac]
  rw [Finset.prod_add]
  symm
  refine Finset.sum_bij (fun I _ ↦ Finset.univ \ I)
    (fun I _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
    (fun I₁ _ I₂ _ h ↦ by
      rw [← Finset.sdiff_sdiff_eq_self (Finset.subset_univ I₁),
        ← Finset.sdiff_sdiff_eq_self (Finset.subset_univ I₂), h])
    (fun J _ ↦ ⟨Finset.univ \ J, Finset.mem_univ _,
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ J)⟩)
    fun I _ ↦ ?_
  dsimp only [subspaceVecInt]
  rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ I)]
  have hneg : ∏ i ∈ Finset.univ \ I, -(a i : ℤ) ^ r₀ i =
      (-1 : ℤ) ^ (Finset.univ \ I).card * ∏ i ∈ Finset.univ \ I, (a i : ℤ) ^ r₀ i := by
    have h1 : ∀ i : Fin r, -(a i : ℤ) ^ r₀ i = (-1 : ℤ) * (a i : ℤ) ^ r₀ i :=
      fun _ ↦ (neg_one_mul _).symm
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const]
  rw [hneg]
  ring

lemma sum_subspaceVec_inl (a r₀ s₀ : Fin r → ℕ) (c' : (Fin r → ℕ) → ℤ) :
    (∑ I : Finset (Fin r), subspaceVec a r₀ s₀ c' (.inl I)) = approxDenom a r₀ s₀ := by
  have h := congrArg (Int.cast : ℤ → ℚ) (sum_subspaceVecInt_inl a r₀ s₀ c')
  rw [approxDenom_def]
  simpa [subspaceVec] using h

/-- The `(2^r + 1)` linear forms `L_{v, i}` over `F` used in the Subspace Theorem (`v4.tex`,
lines 812–814 and 867–878): coordinate projections at finite places and at the first `2^r`
coordinates of infinite places, and `αF (∑_I x_I) + x_{2^r+1}` as the `(2^r+1)`-st form at
infinite places. -/
noncomputable def transcendenceForms {F : Type*} [Field F] (αF : F) :
    Place ℚ → (Finset (Fin r) ⊕ Unit) → Module.Dual F ((Finset (Fin r) ⊕ Unit) → F)
  | .inl _, .inl I => LinearMap.proj (.inl I)
  | .inl _, .inr () =>
      αF • (∑ I : Finset (Fin r), LinearMap.proj (.inl I)) + LinearMap.proj (.inr ())
  | .inr _, j => LinearMap.proj j

lemma linearIndependent_transcendenceForms {F : Type*} [Field F] (αF : F) (p : Place ℚ) :
    LinearIndependent F (transcendenceForms (r := r) αF p) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  cases p with
  | inr v =>
    intro j
    have h := LinearMap.congr_fun hg (Pi.single j 1)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, transcendenceForms,
      LinearMap.proj_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact h
  | inl v =>
    have h_inr : g (.inr ()) = 0 := by
      have h := LinearMap.congr_fun hg (Pi.single (.inr ()) 1)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, transcendenceForms, LinearMap.add_apply, LinearMap.proj_apply,
        Pi.single_apply, reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_zero, Finset.sum_const_zero,
        zero_add, mul_one] at h
      exact h
    intro j
    rcases j with I | ⟨⟩
    · have h := LinearMap.congr_fun hg (Pi.single (.inl I) 1)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, transcendenceForms, LinearMap.proj_apply,
        Pi.single_apply, Sum.inl.injEq, ↓reduceIte, h_inr, zero_smul,
        LinearMap.zero_apply, add_zero, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ] at h
      exact h
    · exact h_inr

private lemma transcendenceForms_inl_inr_apply {F : Type*} [Field F] [Algebra ℚ F] (αF : F)
    (v : InfinitePlace ℚ) {a r₀ s₀ : Fin r → ℕ} (hd : approxDenom a r₀ s₀ ≠ 0)
    (c' : (Fin r → ℕ) → ℤ) :
    transcendenceForms αF (.inl v) (.inr ())
        (fun j ↦ algebraMap ℚ F (subspaceVec a r₀ s₀ c' j)) =
      algebraMap ℚ F (approxDenom a r₀ s₀) *
        (αF - algebraMap ℚ F
          (MvPolynomial.aeval (fun i ↦ (a i : ℚ)) (approxPoly c' r₀ s₀) /
            approxDenom a r₀ s₀)) := by
  simp only [transcendenceForms, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.proj_apply, smul_eq_mul]
  rw [← map_sum, sum_subspaceVec_inl, subspaceVec_inr, map_neg, map_div₀]
  have hdF : algebraMap ℚ F (approxDenom a r₀ s₀) ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective _)).mpr hd
  field_simp [hdF]
  ring

/-- The finite set `S₀` of finite places of `ℚ` dividing `a_1 ⋯ a_r`. -/
noncomputable def primePlacesDivProd {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i) : Finset (FinitePlace ℚ) :=
  (NumberField.FinitePlace.hasFiniteMulSupport (K := ℚ)
    (x := ∏ i : Fin r, (a i : ℚ))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      have hai : a i ≠ 0 := by have := ha i; omega
      exact Nat.cast_ne_zero.mpr hai)).toFinset

private lemma finitePlace_apply_natCast_le_one (v : FinitePlace ℚ) (n : ℕ) :
    v (n : ℚ) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc v ((n + 1 : ℕ) : ℚ) = v ((n : ℚ) + 1) := by push_cast; rfl
      _ ≤ max (v (n : ℚ)) (v 1) := v.add_le _ _
      _ ≤ 1 := max_le ih (by simp)

private lemma finitePlace_apply_intCast_le_one (v : FinitePlace ℚ) (z : ℤ) :
    v (z : ℚ) ≤ 1 := by
  rcases Int.natAbs_eq z with h | h
  · rw [h]; exact finitePlace_apply_natCast_le_one v _
  · rw [h, Int.cast_neg]
    change v.1 (-(z.natAbs : ℚ)) ≤ 1
    rw [AbsoluteValue.map_neg]
    exact finitePlace_apply_natCast_le_one v _

private lemma finitePlace_apply_base_eq_one_of_not_mem {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i)
    {v : FinitePlace ℚ} (hv : v ∉ primePlacesDivProd ha) (i : Fin r) :
    v (a i : ℚ) = 1 := by
  have hprod : v (∏ j : Fin r, (a j : ℚ)) = 1 := by
    by_contra hne
    exact hv ((Set.Finite.mem_toFinset _).mpr hne)
  rw [map_prod] at hprod
  refine le_antisymm (finitePlace_apply_natCast_le_one v (a i)) ?_
  by_contra hlt
  push Not at hlt
  have hprod_lt : (∏ j : Fin r, v (a j : ℚ)) < 1 := by
    calc ∏ j : Fin r, v (a j : ℚ)
        ≤ ∏ j : Fin r, (if j = i then v (a i : ℚ) else 1) := by
          refine finset_prod_le_prod_nonneg Finset.univ (fun j _ ↦ apply_nonneg v _) fun j _ ↦ ?_
          split_ifs with hji
          · subst hji; exact le_rfl
          · exact finitePlace_apply_natCast_le_one v (a j)
      _ = v (a i : ℚ) := by simp
      _ < 1 := hlt
  linarith

private lemma finitePlace_subspaceVec_inl_eq_one_of_not_mem {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i)
    (r₀ s₀ : Fin r → ℕ) (c' : (Fin r → ℕ) → ℤ) {v : FinitePlace ℚ}
    (hv : v ∉ primePlacesDivProd ha) (I : Finset (Fin r)) :
    v (subspaceVec a r₀ s₀ c' (.inl I)) = 1 := by
  change v.1 (subspaceVec a r₀ s₀ c' (.inl I)) = 1
  rw [subspaceVec_inl, map_mul, map_mul, map_pow, AbsoluteValue.map_neg, map_one, one_pow, one_mul,
    map_prod, map_prod]
  have h1 : ∀ i : Fin r, v.1 (a i : ℚ) = 1 := fun i ↦
    finitePlace_apply_base_eq_one_of_not_mem ha hv i
  simp only [map_pow, h1, one_pow, Finset.prod_const_one, mul_one]

/-- Exact product-formula cancellation over `S = {∞} ∪ S₀` for the first `2^r` coordinates
(`v4.tex`, lines 828 and 920). -/
private lemma prod_subspace_first_coords_eq_one {F : Type*} [Field F] [Algebra ℚ F]
    {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i) (r₀ s₀ : Fin r → ℕ) (c' : (Fin r → ℕ) → ℤ)
    {w : AbsoluteValue ℚ ℝ → AbsoluteValue F ℝ}
    (hwInf : ∀ v : InfinitePlace ℚ, (w v.1).LiesOver v.1)
    (hwFin : ∀ v ∈ primePlacesDivProd ha, (w v.1).LiesOver v.1) (αF : F) :
    (∏ v : InfinitePlace ℚ, ∏ I : Finset (Fin r),
        (w v.1 (transcendenceForms αF (.inl v) (.inl I)
          (fun j ↦ algebraMap ℚ F (subspaceVec a r₀ s₀ c' j)))) ^
            ((v.mult : ℝ) / (Module.finrank ℚ ℚ : ℝ))) *
      (∏ v ∈ primePlacesDivProd ha, ∏ I : Finset (Fin r),
        (w v.1 (transcendenceForms αF (.inr v) (.inl I)
          (fun j ↦ algebraMap ℚ F (subspaceVec a r₀ s₀ c' j)))) ^
            (1 / (Module.finrank ℚ ℚ : ℝ))) = 1 := by
  let x := subspaceVec a r₀ s₀ c'
  have hinf : ∀ v : InfinitePlace ℚ, ∀ I : Finset (Fin r),
      (w v.1 (transcendenceForms αF (.inl v) (.inl I)
        (fun j ↦ algebraMap ℚ F (x j)))) ^ ((v.mult : ℝ) / (Module.finrank ℚ ℚ : ℝ)) =
        v (x (.inl I)) := by
    intro v I
    obtain rfl := Subsingleton.elim v Rat.infinitePlace
    simp only [transcendenceForms, LinearMap.proj_apply, Module.finrank_self,
      Rat.isReal_infinitePlace.mult_eq_one, Nat.cast_one, div_one, Real.rpow_one]
    exact AbsoluteValue.ext_iff.mp (hwInf Rat.infinitePlace).under_eq _
  have hfin : ∀ v ∈ primePlacesDivProd ha, ∀ I : Finset (Fin r),
      (w v.1 (transcendenceForms αF (.inr v) (.inl I)
        (fun j ↦ algebraMap ℚ F (x j)))) ^ (1 / (Module.finrank ℚ ℚ : ℝ)) =
        v (x (.inl I)) := by
    intro v hv I
    simp only [transcendenceForms, LinearMap.proj_apply, Module.finrank_self, Nat.cast_one, div_one,
      Real.rpow_one]
    exact AbsoluteValue.ext_iff.mp (hwFin v hv).under_eq _
  calc
    (∏ v : InfinitePlace ℚ, ∏ I : Finset (Fin r),
        (w v.1 (transcendenceForms αF (.inl v) (.inl I)
          (fun j ↦ algebraMap ℚ F (x j)))) ^ ((v.mult : ℝ) / (Module.finrank ℚ ℚ : ℝ))) *
      (∏ v ∈ primePlacesDivProd ha, ∏ I : Finset (Fin r),
        (w v.1 (transcendenceForms αF (.inr v) (.inl I)
          (fun j ↦ algebraMap ℚ F (x j)))) ^ (1 / (Module.finrank ℚ ℚ : ℝ)))
      = (∏ v : InfinitePlace ℚ, ∏ I : Finset (Fin r), v (x (.inl I))) *
          (∏ v ∈ primePlacesDivProd ha, ∏ I : Finset (Fin r), v (x (.inl I))) := by
          congr 1
          · exact Finset.prod_congr rfl fun v _ ↦ Finset.prod_congr rfl fun I _ ↦ hinf v I
          · exact Finset.prod_congr rfl fun v hv ↦ Finset.prod_congr rfl fun I _ ↦ hfin v hv I
    _ = ∏ I : Finset (Fin r),
          ((∏ v : InfinitePlace ℚ, v (x (.inl I))) *
            (∏ v ∈ primePlacesDivProd ha, v (x (.inl I)))) := by
          rw [Finset.prod_comm, Finset.prod_comm (s := primePlacesDivProd ha),
            ← Finset.prod_mul_distrib]
    _ = ∏ _I : Finset (Fin r), (1 : ℝ) := by
          refine Finset.prod_congr rfl fun I _ ↦ ?_
          have hxI : x (.inl I) ≠ 0 :=
            Int.cast_ne_zero.mpr (subspaceVecInt_inl_ne_zero ha r₀ s₀ c' I)
          have hsupp : Function.mulSupport (fun v : FinitePlace ℚ ↦ v (x (.inl I))) ⊆
              primePlacesDivProd ha := fun v hv ↦ by
            by_contra hv_not
            exact hv (finitePlace_subspaceVec_inl_eq_one_of_not_mem ha r₀ s₀ c' hv_not I)
          rw [← finprod_eq_prod_of_mulSupport_subset _ hsupp,
            Fintype.prod_subsingleton _ Rat.infinitePlace]
          have hpf := prod_mul_finprod_normPlaceAbs_eq_one (K := ℚ) hxI
          rw [Fintype.prod_subsingleton _ Rat.infinitePlace] at hpf
          simpa [Module.finrank_self, Rat.isReal_infinitePlace.mult_eq_one] using hpf
    _ = 1 := Finset.prod_const_one

/-- Upper bound on `euclidApproxProd` in terms of the archimedean remainder
`|(approxDenom a r₀ s₀ : ℝ)| * |α - multiAutoSeries a c'|` and `euclidMulHeight x_n`. -/
lemma euclidApproxProd_subspaceVec_le {F : Type*} [Field F] [Algebra ℚ F]
    {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i) {c' : (Fin r → ℕ) → ℤ} {M : ℕ}
    (hc' : ∀ m, |c' m| ≤ (M : ℤ)) (r₀ : Fin r → ℕ) {s₀ : Fin r → ℕ} (hs₀ : ∀ i, 1 ≤ s₀ i)
    (hper : ∀ (m : Fin r → ℕ) (i : Fin r), r₀ i ≤ m i →
      c' (Function.update m i (m i + s₀ i)) = c' m)
    {w : AbsoluteValue ℚ ℝ → AbsoluteValue F ℝ}
    (hwInf : ∀ v : InfinitePlace ℚ, (w v.1).LiesOver v.1)
    (hwFin : ∀ v ∈ primePlacesDivProd ha, (w v.1).LiesOver v.1)
    {α : ℝ} {αF : F}
    (hαF : ∀ q : ℚ, w Rat.infinitePlace.1 (αF - algebraMap ℚ F q) = |α - (q : ℝ)|) :
    let x := subspaceVec a r₀ s₀ c'
    euclidApproxProd ℚ (primePlacesDivProd ha) w (transcendenceForms αF) x ≤
      |(approxDenom a r₀ s₀ : ℝ)| * |α - multiAutoSeries a c'| *
        euclidMulHeight x ^ (-((2 ^ r + 1 : ℕ) : ℝ)) := by
  intro x
  let Sfin := primePlacesDivProd ha
  have hx_ne : x ≠ 0 := subspaceVec_ne_zero ha r₀ s₀ c'
  have hH_pos : 0 < euclidMulHeight x := euclidMulHeight_pos hx_ne
  have hcard : Fintype.card (Finset (Fin r) ⊕ Unit) = 2 ^ r + 1 := by simp
  have hout : ∀ v ∉ Sfin, normPlaceVec ℚ (.inr v) x = 1 := by
    intro v hv
    rw [rat_normPlaceVec_inr]
    refine le_antisymm ?_ ?_
    · refine Real.iSup_le (fun j ↦ ?_) zero_le_one
      exact finitePlace_apply_intCast_le_one v (subspaceVecInt a r₀ s₀ c' j)
    · have h1 : v (x (.inl ∅)) = 1 :=
        finitePlace_subspaceVec_inl_eq_one_of_not_mem ha r₀ s₀ c' hv ∅
      rw [← h1]
      exact le_ciSup (f := fun j ↦ v (x j)) (Finite.bddAbove_range _) (.inl ∅)
  have hH_prod : (∏ v : InfinitePlace ℚ, normPlaceVec ℚ (.inl v) x) *
      (∏ v ∈ Sfin, normPlaceVec ℚ (.inr v) x) = euclidMulHeight x :=
    prod_normPlaceVec_eq_euclidMulHeight_of_outside_eq_one hx_ne Sfin hout
  have hden_split :
      (∏ v : InfinitePlace ℚ, ∏ _j : Finset (Fin r) ⊕ Unit, normPlaceVec ℚ (.inl v) x) *
        (∏ v ∈ Sfin, ∏ _j : Finset (Fin r) ⊕ Unit, normPlaceVec ℚ (.inr v) x) =
      euclidMulHeight x ^ (2 ^ r + 1) := by
    simp only [Finset.prod_const, Finset.card_univ, hcard]
    calc (∏ v : InfinitePlace ℚ, normPlaceVec ℚ (.inl v) x ^ (2 ^ r + 1)) *
          ∏ v ∈ Sfin, normPlaceVec ℚ (.inr v) x ^ (2 ^ r + 1)
        = (∏ v : InfinitePlace ℚ, normPlaceVec ℚ (.inl v) x) ^ (2 ^ r + 1) *
            (∏ v ∈ Sfin, normPlaceVec ℚ (.inr v) x) ^ (2 ^ r + 1) := by
          rw [Finset.prod_pow, Finset.prod_pow]
      _ = euclidMulHeight x ^ (2 ^ r + 1) := by
          rw [← mul_pow, hH_prod]
  have hunder : ∀ (u : AbsoluteValue ℚ ℝ), (w u).LiesOver u →
      ∀ q : ℚ, w u (algebraMap ℚ F q) = u q :=
    fun u hu q ↦ AbsoluteValue.ext_iff.mp hu.under_eq q
  have hnum_first :
      (∏ v : InfinitePlace ℚ, ∏ I : Finset (Fin r),
          (w v.1 (transcendenceForms αF (.inl v) (.inl I)
            (fun j ↦ algebraMap ℚ F (x j)))) ^ ((v.mult : ℝ) / (Module.finrank ℚ ℚ : ℝ))) *
        (∏ v ∈ Sfin, ∏ I : Finset (Fin r),
          (w v.1 (transcendenceForms αF (.inr v) (.inl I)
            (fun j ↦ algebraMap ℚ F (x j)))) ^ (1 / (Module.finrank ℚ ℚ : ℝ))) = 1 :=
    prod_subspace_first_coords_eq_one ha r₀ s₀ c' hwInf hwFin αF
  have hfin_inr :
      (∏ v ∈ Sfin,
        (w v.1 (transcendenceForms αF (.inr v) (.inr ())
          (fun j ↦ algebraMap ℚ F (x j)))) ^ (1 / (Module.finrank ℚ ℚ : ℝ))) ≤ 1 := by
    refine (finset_prod_le_prod_nonneg Sfin (g := fun _ ↦ (1 : ℝ))
      (fun v _ ↦ Real.rpow_nonneg (apply_nonneg (w v.1) _) _) fun v hv ↦ ?_).trans_eq
      Finset.prod_const_one
    simp only [transcendenceForms, LinearMap.proj_apply, Module.finrank_self, Nat.cast_one, div_one,
      Real.rpow_one]
    rw [hunder _ (hwFin v hv)]
    exact finitePlace_apply_intCast_le_one v (subspaceVecInt a r₀ s₀ c' (.inr ()))
  have hrat_rep := (exists_approxPoly_rat_rep ha hc' r₀ hs₀ hper).1
  have hinf_inr :
      (∏ v : InfinitePlace ℚ,
        (w v.1 (transcendenceForms αF (.inl v) (.inr ())
          (fun j ↦ algebraMap ℚ F (x j)))) ^ ((v.mult : ℝ) / (Module.finrank ℚ ℚ : ℝ))) =
      |(approxDenom a r₀ s₀ : ℝ)| * |α - multiAutoSeries a c'| := by
    rw [Fintype.prod_subsingleton _ Rat.infinitePlace]
    simp only [Module.finrank_self, Rat.isReal_infinitePlace.mult_eq_one, Nat.cast_one, div_one,
      Real.rpow_one]
    rw [transcendenceForms_inl_inr_apply αF Rat.infinitePlace (approxDenom_ne_zero ha r₀ hs₀),
      map_mul, hunder _ (hwInf Rat.infinitePlace)]
    change (Rat.infinitePlace : InfinitePlace ℚ) (approxDenom a r₀ s₀) * _ = _
    rw [Rat.infinitePlace_apply, Rat.cast_abs, hαF, hrat_rep]
  rw [euclidApproxProd_def]
  have hsplit_num :
      (∏ v : InfinitePlace ℚ, ∏ j : Finset (Fin r) ⊕ Unit,
          (w v.1 (transcendenceForms αF (.inl v) j
            (fun k ↦ algebraMap ℚ F (x k)))) ^ ((v.mult : ℝ) / (Module.finrank ℚ ℚ : ℝ))) *
        (∏ v ∈ Sfin, ∏ j : Finset (Fin r) ⊕ Unit,
          (w v.1 (transcendenceForms αF (.inr v) j
            (fun k ↦ algebraMap ℚ F (x k)))) ^ (1 / (Module.finrank ℚ ℚ : ℝ))) ≤
      |(approxDenom a r₀ s₀ : ℝ)| * |α - multiAutoSeries a c'| := by
    simp only [Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), Finset.prod_mul_distrib]
    calc
      ((∏ v : InfinitePlace ℚ, ∏ I : Finset (Fin r),
          (w v.1 (transcendenceForms αF (.inl v) (.inl I)
            (fun k ↦ algebraMap ℚ F (x k)))) ^ ((v.mult : ℝ) / (Module.finrank ℚ ℚ : ℝ))) *
        ∏ v : InfinitePlace ℚ,
          (w v.1 (transcendenceForms αF (.inl v) (.inr ())
            (fun k ↦ algebraMap ℚ F (x k)))) ^ ((v.mult : ℝ) / (Module.finrank ℚ ℚ : ℝ))) *
      ((∏ v ∈ Sfin, ∏ I : Finset (Fin r),
          (w v.1 (transcendenceForms αF (.inr v) (.inl I)
            (fun k ↦ algebraMap ℚ F (x k)))) ^ (1 / (Module.finrank ℚ ℚ : ℝ))) *
        ∏ v ∈ Sfin,
          (w v.1 (transcendenceForms αF (.inr v) (.inr ())
            (fun k ↦ algebraMap ℚ F (x k)))) ^ (1 / (Module.finrank ℚ ℚ : ℝ)))
      = ((∏ v : InfinitePlace ℚ, ∏ I : Finset (Fin r),
            (w v.1 (transcendenceForms αF (.inl v) (.inl I)
              (fun k ↦ algebraMap ℚ F (x k)))) ^ ((v.mult : ℝ) / (Module.finrank ℚ ℚ : ℝ))) *
          (∏ v ∈ Sfin, ∏ I : Finset (Fin r),
            (w v.1 (transcendenceForms αF (.inr v) (.inl I)
              (fun k ↦ algebraMap ℚ F (x k)))) ^ (1 / (Module.finrank ℚ ℚ : ℝ)))) *
        ((∏ v : InfinitePlace ℚ,
            (w v.1 (transcendenceForms αF (.inl v) (.inr ())
              (fun k ↦ algebraMap ℚ F (x k)))) ^ ((v.mult : ℝ) / (Module.finrank ℚ ℚ : ℝ))) *
          (∏ v ∈ Sfin,
            (w v.1 (transcendenceForms αF (.inr v) (.inr ())
              (fun k ↦ algebraMap ℚ F (x k)))) ^ (1 / (Module.finrank ℚ ℚ : ℝ)))) := by ring
      _ = 1 * ((|(approxDenom a r₀ s₀ : ℝ)| * |α - multiAutoSeries a c'|) *
            ∏ v ∈ Sfin,
              (w v.1 (transcendenceForms αF (.inr v) (.inr ())
                (fun k ↦ algebraMap ℚ F (x k)))) ^ (1 / (Module.finrank ℚ ℚ : ℝ))) := by
          rw [hnum_first, hinf_inr]
      _ ≤ |(approxDenom a r₀ s₀ : ℝ)| * |α - multiAutoSeries a c'| := by
          rw [one_mul]
          exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hfin_inr
  dsimp only [Sfin] at hden_split hsplit_num
  simp only [Finset.prod_div_distrib]
  rw [← mul_div_mul_comm, hden_split, Real.rpow_neg hH_pos.le, Real.rpow_natCast, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hsplit_num (inv_nonneg.mpr (pow_nonneg hH_pos.le _))

/-- Upper bound on `euclidMulHeight (subspaceVec a r₀ s₀ c')` from Proposition 4.1 (`v4.tex`,
lines 834 and 929–933). -/
lemma euclidMulHeight_subspaceVec_le {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i)
    {c' : (Fin r → ℕ) → ℤ} {M : ℕ} (hc' : ∀ m, |c' m| ≤ (M : ℤ))
    (r₀ : Fin r → ℕ) {s₀ : Fin r → ℕ} (hs₀ : ∀ i, 1 ≤ s₀ i)
    (hper : ∀ (m : Fin r → ℕ) (i : Fin r), r₀ i ≤ m i →
      c' (Function.update m i (m i + s₀ i)) = c' m) :
    euclidMulHeight (subspaceVec a r₀ s₀ c') ≤
      Real.sqrt ((2 ^ r : ℝ) + ((2 ^ r : ℝ) * (M : ℝ)) ^ 2) *
        (∏ i : Fin r, ((r₀ i + s₀ i + 1 : ℕ) : ℝ)) *
        (∏ i : Fin r, (a i : ℝ) ^ (r₀ i + s₀ i)) := by
  let y := subspaceVecInt a r₀ s₀ c'
  have hy_ne : y ≠ 0 := fun h ↦ subspaceVecInt_inl_ne_zero ha r₀ s₀ c' ∅ (congrFun h (.inl ∅))
  have ha_ge1 : ∀ i : Fin r, (1 : ℝ) ≤ (a i : ℝ) := fun i ↦ by
    have : (2 : ℝ) ≤ (a i : ℝ) := Nat.ofNat_le_cast.mpr (ha i)
    linarith
  let A : ℝ := ∏ i : Fin r, (a i : ℝ) ^ (r₀ i + s₀ i)
  let B : ℝ := ∏ i : Fin r, ((r₀ i + s₀ i + 1 : ℕ) : ℝ)
  have hA_pos : 0 < A := Finset.prod_pos fun i _ ↦ pow_pos (by linarith [ha_ge1 i]) _
  have hB_ge1 : 1 ≤ B := by
    simpa [B] using finset_prod_le_prod_nonneg Finset.univ (fun _ _ ↦ zero_le_one) fun i _ ↦ by
      have h1 : 1 ≤ r₀ i + s₀ i + 1 := by omega
      have h2 : (1 : ℝ) ≤ ((r₀ i + s₀ i + 1 : ℕ) : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr h1
      simpa using h2
  have hy_inl : ∀ I : Finset (Fin r), |(y (.inl I) : ℝ)| ≤ A := by
    intro I
    dsimp only [y, subspaceVecInt, A]
    push_cast
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (by linarith [ha_ge1 i]) _),
      abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (by linarith [ha_ge1 i]) _)]
    have h1 : (∏ i ∈ I, (a i : ℝ) ^ r₀ i) ≤ ∏ i ∈ I, (a i : ℝ) ^ (r₀ i + s₀ i) :=
      finset_prod_le_prod_nonneg I (fun i _ ↦ pow_nonneg (by linarith [ha_ge1 i]) _) fun i _ ↦
        pow_le_pow_right₀ (ha_ge1 i) (Nat.le_add_right _ _)
    calc (∏ i ∈ Finset.univ \ I, (a i : ℝ) ^ (r₀ i + s₀ i)) * (∏ i ∈ I, (a i : ℝ) ^ r₀ i)
        ≤ (∏ i ∈ Finset.univ \ I, (a i : ℝ) ^ (r₀ i + s₀ i)) *
            (∏ i ∈ I, (a i : ℝ) ^ (r₀ i + s₀ i)) :=
          mul_le_mul_of_nonneg_left h1
            (Finset.prod_nonneg fun i _ ↦ pow_nonneg (by linarith [ha_ge1 i]) _)
      _ = ∏ i : Fin r, (a i : ℝ) ^ (r₀ i + s₀ i) :=
          Finset.prod_sdiff (Finset.subset_univ I)
  have hy_inr : |(y (.inr ()) : ℝ)| ≤ ((2 ^ r : ℝ) * (M : ℝ)) * B * A := by
    let P := approxPoly c' r₀ s₀
    obtain ⟨_, hdeg, hcoeff⟩ := exists_approxPoly_rat_rep ha hc' r₀ hs₀ hper
    let Box : Finset (Fin r → ℕ) := Fintype.piFinset fun i ↦ Finset.range (r₀ i + s₀ i + 1)
    let toFinsupp : (Fin r → ℕ) → (Fin r →₀ ℕ) := fun e ↦ Finsupp.equivFunOnFinite.symm e
    have hsupp_sub : P.support ⊆ Box.image toFinsupp := by
      intro d hd
      rw [Finset.mem_image]
      refine ⟨Finsupp.equivFunOnFinite d, ?_, Finsupp.equivFunOnFinite.symm_apply_apply d⟩
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have hle_deg : d i ≤ P.degreeOf i := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun s : Fin r →₀ ℕ ↦ s i) hd
      exact hle_deg.trans (hdeg i)
    have hP_eval : (y (.inr ()) : ℝ) =
        -(∑ d ∈ Box.image toFinsupp, (P.coeff d : ℝ) * ∏ i : Fin r, (a i : ℝ) ^ d i) := by
      dsimp only [y, subspaceVecInt, P]
      rw [Int.cast_neg]
      congr 1
      have hmap : ((MvPolynomial.aeval (fun i ↦ (a i : ℤ)) P : ℤ) : ℝ) =
          MvPolynomial.aeval (fun i ↦ (a i : ℝ)) P := by
        rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
          MvPolynomial.eval₂_eq']
        push_cast
        rfl
      rw [hmap, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      refine Finset.sum_subset hsupp_sub fun d _ hd_not ↦ ?_
      have hc0 : P.coeff d = 0 :=
        Classical.not_not.mp fun hne ↦ hd_not (MvPolynomial.mem_support_iff.mpr hne)
      simp [hc0]
    rw [hP_eval, abs_neg]
    calc |∑ d ∈ Box.image toFinsupp, (P.coeff d : ℝ) * ∏ i : Fin r, (a i : ℝ) ^ d i|
        ≤ ∑ d ∈ Box.image toFinsupp, |(P.coeff d : ℝ) * ∏ i : Fin r, (a i : ℝ) ^ d i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Box.image toFinsupp, ((2 ^ r : ℝ) * (M : ℝ)) * A := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hmon_nn : 0 ≤ ∏ i : Fin r, (a i : ℝ) ^ d i :=
            Finset.prod_nonneg fun i _ ↦ pow_nonneg (by linarith [ha_ge1 i]) _
          rw [abs_mul, abs_of_nonneg hmon_nn]
          have hc_real : |(P.coeff d : ℝ)| ≤ (2 ^ r : ℝ) * (M : ℝ) := by
            exact_mod_cast hcoeff d
          have hmon : (∏ i : Fin r, (a i : ℝ) ^ d i) ≤ A := by
            rcases Finset.mem_image.mp hd with ⟨e, he, rfl⟩
            rw [Fintype.mem_piFinset] at he
            refine finset_prod_le_prod_nonneg Finset.univ
              (fun i _ ↦ pow_nonneg (by linarith [ha_ge1 i]) _) fun i _ ↦ ?_
            have hei : e i ≤ r₀ i + s₀ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp (he i))
            simpa [toFinsupp] using pow_le_pow_right₀ (ha_ge1 i) hei
          exact mul_le_mul hc_real hmon hmon_nn (by positivity)
      _ = ((Box.image toFinsupp).card : ℝ) * (((2 ^ r : ℝ) * (M : ℝ)) * A) := by simp
      _ ≤ (Box.card : ℝ) * (((2 ^ r : ℝ) * (M : ℝ)) * A) := by
          gcongr
          exact Finset.card_image_le
      _ = ((2 ^ r : ℝ) * (M : ℝ)) * B * A := by
          have hcard_box : (Box.card : ℝ) = B := by
            dsimp only [Box, B]
            rw [Fintype.card_piFinset]
            push_cast
            simp
          rw [hcard_box]
          ring
  have hsum_sq :
      ∑ j : Finset (Fin r) ⊕ Unit, (y j : ℝ) ^ 2 ≤
        ((2 ^ r : ℝ) + ((2 ^ r : ℝ) * (M : ℝ)) ^ 2) * B ^ 2 * A ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    have hsum_inl : (∑ I : Finset (Fin r), (y (.inl I) : ℝ) ^ 2) ≤ (2 ^ r : ℝ) * B ^ 2 * A ^ 2 := by
      calc ∑ I : Finset (Fin r), (y (.inl I) : ℝ) ^ 2
          ≤ ∑ _I : Finset (Fin r), A ^ 2 := by
            refine Finset.sum_le_sum fun I _ ↦ ?_
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (y (.inl I) : ℝ), hy_inl I]) (hy_inl I)
        _ = (2 ^ r : ℝ) * A ^ 2 := by simp
        _ ≤ (2 ^ r : ℝ) * B ^ 2 * A ^ 2 := by
            have h2r : (0 : ℝ) < 2 ^ r := by positivity
            have hB2 : 1 ≤ B ^ 2 := by nlinarith
            nlinarith [mul_nonneg h2r.le (sq_nonneg A)]
    have hsq_inr : (y (.inr ()) : ℝ) ^ 2 ≤ ((2 ^ r : ℝ) * (M : ℝ)) ^ 2 * B ^ 2 * A ^ 2 := by
      have h1 : (y (.inr ()) : ℝ) ^ 2 ≤ (((2 ^ r : ℝ) * (M : ℝ)) * B * A) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (y (.inr ()) : ℝ), hy_inr]) hy_inr
      nlinarith [show (((2 ^ r : ℝ) * (M : ℝ)) * B * A) ^ 2 =
        ((2 ^ r : ℝ) * (M : ℝ)) ^ 2 * B ^ 2 * A ^ 2 by ring]
    nlinarith
  calc euclidMulHeight (subspaceVec a r₀ s₀ c')
      ≤ Real.sqrt (∑ j : Finset (Fin r) ⊕ Unit, (y j : ℝ) ^ 2) :=
        rat_euclidMulHeight_intCast_le_sqrt_sum_sq hy_ne
    _ ≤ Real.sqrt (((2 ^ r : ℝ) + ((2 ^ r : ℝ) * (M : ℝ)) ^ 2) * B ^ 2 * A ^ 2) :=
        Real.sqrt_le_sqrt hsum_sq
    _ = Real.sqrt ((2 ^ r : ℝ) + ((2 ^ r : ℝ) * (M : ℝ)) ^ 2) * B * A := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity), Real.sqrt_sq hA_pos.le]

/-- Sharp lower bound `∏_{i=1}^r a_i^{s_n(i)} ≤ euclidMulHeight x_n` via coordinate GCD
cancellation between `x_{∅}` and `x_{{1, …, r}}`. -/
lemma prod_pow_le_euclidMulHeight_subspaceVec {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i)
    (r₀ s₀ : Fin r → ℕ) (c' : (Fin r → ℕ) → ℤ) :
    (∏ i : Fin r, (a i : ℝ) ^ s₀ i) ≤ euclidMulHeight (subspaceVec a r₀ s₀ c') := by
  let y := subspaceVecInt a r₀ s₀ c'
  let g : ℤ := Finset.univ.gcd y
  have hy0_pos : 0 < y (.inl ∅) := by
    dsimp only [y, subspaceVecInt]
    simp only [card_empty, pow_zero, one_mul, sdiff_empty, prod_empty, mul_one]
    exact Finset.prod_pos fun i _ ↦ pow_pos (by have hai := ha i; omega) _
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have hdvd : g ∣ y (.inl ∅) := Finset.gcd_dvd (Finset.mem_univ (Sum.inl ∅))
    rw [hg0, zero_dvd_iff] at hdvd
    omega
  have hg_nonneg : 0 ≤ g := int_finset_gcd_nonneg Finset.univ y
  have hg_pos : 0 < g := lt_of_le_of_ne hg_nonneg (Ne.symm hg_ne)
  let z : (Finset (Fin r) ⊕ Unit) → ℤ := fun j ↦ y j / g
  have hgz : ∀ j, g * z j = y j := fun j ↦
    Int.mul_ediv_cancel' (Finset.gcd_dvd (Finset.mem_univ j))
  have hgcd_z : Finset.univ.gcd z = 1 := by
    let d := Finset.univ.gcd z
    have hd_nonneg : 0 ≤ d := int_finset_gcd_nonneg Finset.univ z
    have hd_ne : d ≠ 0 := fun hd0 ↦ by
      have hdvd : d ∣ z (.inl ∅) := Finset.gcd_dvd (Finset.mem_univ (Sum.inl ∅))
      rw [hd0, zero_dvd_iff] at hdvd
      have := hgz (.inl ∅)
      rw [hdvd, mul_zero] at this
      omega
    have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd_ne)
    have hgd_dvd : g * d ∣ g := by
      refine Finset.dvd_gcd fun j _ ↦ ?_
      rw [← hgz j]
      exact mul_dvd_mul_left g (Finset.gcd_dvd (Finset.mem_univ j))
    have hgd_le : g * d ≤ g := Int.le_of_dvd hg_pos hgd_dvd
    have hd_le1 : d ≤ 1 := by nlinarith
    omega
  have hz_smul : (fun j ↦ (z j : ℚ)) = (g : ℚ)⁻¹ • subspaceVec a r₀ s₀ c' := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, subspaceVec]
    have hgQ : (g : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hg_ne
    have h1 : (g : ℚ) * (z j : ℚ) = (y j : ℚ) := by exact_mod_cast hgz j
    rw [← h1, inv_mul_cancel_left₀ hgQ]
  let R : ℤ := ∏ i : Fin r, (a i : ℤ) ^ r₀ i
  let S : ℤ := ∏ i : Fin r, (a i : ℤ) ^ s₀ i
  have hR_pos : 0 < R := Finset.prod_pos fun i _ ↦ pow_pos (by have hai := ha i; omega) _
  have hS_pos : 0 < S := Finset.prod_pos fun i _ ↦ pow_pos (by have hai := ha i; omega) _
  have hg_dvd_R : g ∣ R := by
    have hdvd : g ∣ y (.inl Finset.univ) := Finset.gcd_dvd (Finset.mem_univ (Sum.inl Finset.univ))
    have huniv : y (.inl Finset.univ) = (-1 : ℤ) ^ r * R := by
      simp [y, subspaceVecInt, R]
    rw [huniv] at hdvd
    have hunit : IsUnit ((-1 : ℤ) ^ r) :=
      ⟨⟨(-1 : ℤ) ^ r, (-1 : ℤ) ^ r,
        by rw [← pow_add, ← two_mul, pow_mul]; norm_num,
        by rw [← pow_add, ← two_mul, pow_mul]; norm_num⟩, rfl⟩
    exact (hunit.dvd_mul_left).mp hdvd
  have hg_le_R : g ≤ R := Int.le_of_dvd hR_pos hg_dvd_R
  have hy0_eq : y (.inl ∅) = R * S := by
    dsimp only [y, subspaceVecInt, R, S]
    simp only [card_empty, pow_zero, one_mul, sdiff_empty, prod_empty, mul_one]
    simp_rw [pow_add, Finset.prod_mul_distrib]
  have hS_le_z0 : (∏ i : Fin r, (a i : ℤ) ^ s₀ i) ≤ z (.inl ∅) := by
    have hmul : g * S ≤ g * z (.inl ∅) := by
      rw [hgz (.inl ∅), hy0_eq]
      exact mul_le_mul_of_nonneg_right hg_le_R hS_pos.le
    exact Int.le_of_mul_le_mul_left hmul hg_pos
  have hS_real : (∏ i : Fin r, (a i : ℝ) ^ s₀ i) ≤ (z (.inl ∅) : ℝ) := by
    exact_mod_cast hS_le_z0
  calc (∏ i : Fin r, (a i : ℝ) ^ s₀ i)
      ≤ |(z (.inl ∅) : ℝ)| := hS_real.trans (le_abs_self _)
    _ ≤ ⨆ j : Finset (Fin r) ⊕ Unit, |(z j : ℝ)| :=
        le_ciSup (f := fun j ↦ |(z j : ℝ)|) (Finite.bddAbove_range _) (.inl ∅)
    _ ≤ euclidMulHeight (fun j ↦ (z j : ℚ)) :=
        rat_iSup_abs_le_euclidMulHeight_intCast_of_gcd_eq_one hgcd_z
    _ = euclidMulHeight (subspaceVec a r₀ s₀ c') := by
        rw [hz_smul, euclidMulHeight_smul (inv_ne_zero (Int.cast_ne_zero.mpr hg_ne))]

end SubspaceSetup

end Papers.arxiv_2604_12468
