module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Dannemüller, Tim Netzer, "Operator
   Systems in Duality", arXiv:2608.16395, https://arxiv.org/abs/2608.16395. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16395.BoundedOperatorsDuality
public import Papers.arxiv_2608_16395.ProductRealizations
public import Papers.arxiv_2608_16395.TensorProductsAndMaximality

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Morphism Characterizations of `d`-Maximality and `d`-Minimality

Formalization of the full `↔` morphism and matrix-algebra test characterizations of Remark 4.1
(`duality.tex` lines 915–959) and the concrete `B(H)` and tracial `C^*`-algebra instantiations of
Corollary 4.3 (`duality.tex` lines 1014–1016) from Markus Dannemüller and Tim Netzer,
*Operator Systems in Duality* (`arXiv:2608.16395`):
- `Papers.arxiv_2608_16395.operatorSystemDuality_herMatOperatorSystem_self`: self-duality of
  `herMatOperatorSystem k` under `herTracePairing k` for every `k : ℕ`.
- `Papers.arxiv_2608_16395.isDMaximal_iff_forall_herMat_isCompletelyPositive_of_isMPositive` and
  `Papers.arxiv_2608_16395.isDMaximal_iff_forall_isCompletelyPositive_of_isMPositive`:
  full `↔` equivalences for `d`-maximality via maps from `Mat_n(ℂ)` and from arbitrary operator
  systems (**Remark 4.1**, lines 917–926, 937–945).
- `Papers.arxiv_2608_16395.isDMinimal_iff_forall_herMat_cp_of_weak_continuous_isMPositive` and
  `Papers.arxiv_2608_16395.isDMinimal_iff_forall_cp_of_weak_continuous_isMPositive`:
  full `↔` equivalences for `d`-minimality via weakly continuous maps into `Mat_n(ℂ)` and into
  arbitrary operator systems admitting a dual (**Remark 4.1**, lines 928–935, 946–959).
- `Papers.arxiv_2608_16395.exists_selfDual_and_isDMaximal_iff_isDMinimal_boundedOperators` and
  `Papers.arxiv_2608_16395.exists_selfDual_and_isDMaximal_iff_isDMinimal_cstarAlgebra`:
  concrete **Corollary 4.3** (lines 1014–1016) for `B(H)` (`[SeparableSpace H]`) and tracial
  `C^*`-algebras.

## Source correspondence

- `duality.tex`, Section 4.1 (Remark 4.1 and Corollary 4.3,
  lines 915–959, 1014–1016).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Filter Function Matrix Set TensorProduct Topology
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace Kronecker Matrix.Norms.L2Operator
  MatrixOrder NNReal

namespace Papers.arxiv_2608_16395

section HerMatSelfDualityAndChoi

private def entryPairHerMat (m : ℕ) (p q : Fin m) (z : ℂ) : HerMat m :=
  ⟨Matrix.of fun i j ↦
      (if i = p ∧ j = q then z else 0) + (if i = q ∧ j = p then star z else 0), by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext i j
    simp only [conjTranspose_apply, of_apply, star_add]
    have h1 : star (if j = p ∧ i = q then z else 0) = (if i = q ∧ j = p then star z else 0) := by
      by_cases h : j = p ∧ i = q
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (i = q ∧ j = p) := fun g ↦ h ⟨g.2, g.1⟩
        simp [h, h']
    have h2 : star (if j = q ∧ i = p then star z else 0) = (if i = p ∧ j = q then z else 0) := by
      by_cases h : j = q ∧ i = p
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (i = p ∧ j = q) := fun g ↦ h ⟨g.2, g.1⟩
        simp [h, h']
    rw [h1, h2, add_comm]⟩

private lemma herMat_entry_conj (m : ℕ) (X : HerMat m) (i j : Fin m) :
    (X : Matrix (Fin m) (Fin m) ℂ) j i = star ((X : Matrix (Fin m) (Fin m) ℂ) i j) := by
  have h := congrFun (congrFun X.2.star_eq j) i
  rw [Matrix.star_eq_conjTranspose, conjTranspose_apply] at h
  exact h.symm

private lemma herTracePairing_entryPairHerMat (m : ℕ) (p q : Fin m) (z : ℂ) (X : HerMat m) :
    herTracePairing m (entryPairHerMat m p q z) X =
      2 * (z * star ((X : Matrix (Fin m) (Fin m) ℂ) p q)).re := by
  simp only [herTracePairing_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    entryPairHerMat, of_apply, add_mul, ite_mul, zero_mul]
  have hsum : (∑ i : Fin m, ∑ j : Fin m,
      ((if i = p ∧ j = q then z * (X : Matrix (Fin m) (Fin m) ℂ) j i else 0) +
        (if i = q ∧ j = p then star z * (X : Matrix (Fin m) (Fin m) ℂ) j i else 0))) =
      z * (X : Matrix (Fin m) (Fin m) ℂ) q p +
        star z * (X : Matrix (Fin m) (Fin m) ℂ) p q := by
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · simp
        · intro j _ hj; simp [hj]
        · intro hq; exact absurd (Finset.mem_univ q) hq
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    · rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single p]
        · simp
        · intro j _ hj; simp [hj]
        · intro hp; exact absurd (Finset.mem_univ p) hp
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
      · intro hq; exact absurd (Finset.mem_univ q) hq
  rw [hsum, herMat_entry_conj m X p q]
  have h2 : star z * (X : Matrix (Fin m) (Fin m) ℂ) p q =
      star (z * star ((X : Matrix (Fin m) (Fin m) ℂ) p q)) := by
    rw [star_mul', star_star, mul_comm]
  rw [h2, Complex.add_re, Complex.star_def, Complex.conj_re]; ring

private def choiElement (m : ℕ) : HerSpace m (HerMat m) :=
  have : FiniteDimensional ℝ (HerMat m) := finiteDim_herMat m
  let b := Module.finBasis ℝ (HerMat m)
  let r := Module.finrank ℝ (HerMat m)
  ∑ j : Fin r, b j ⊗ₜ[ℝ] transposeHerMat (functionalToHerMat m (b.coord j))

private lemma dualBasis_sum_eq (m : ℕ) (X : HerMat m) :
    have : FiniteDimensional ℝ (HerMat m) := finiteDim_herMat m
    let b := Module.finBasis ℝ (HerMat m)
    let r := Module.finrank ℝ (HerMat m)
    (∑ j : Fin r, herTracePairing m X (b j) • functionalToHerMat m (b.coord j)) = X := by
  have : FiniteDimensional ℝ (HerMat m) := finiteDim_herMat m
  let b := Module.finBasis ℝ (HerMat m)
  let r := Module.finrank ℝ (HerMat m)
  apply sub_eq_zero.mp
  refine (isDualPair_herTracePairing m).1 _ fun Y ↦ ?_
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, herTracePairing_symm m _ Y, map_sum]
  have hY : Y = ∑ j : Fin r, b.repr Y j • b j := (b.sum_repr Y).symm
  conv_rhs => rw [hY, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, herTracePairing_functionalToHerMat, Module.Basis.coord_apply,
    smul_eq_mul, smul_eq_mul, mul_comm]

private lemma kronToMatrix_choiElement_apply (m : ℕ) (pq₁ pq₂ : Fin m × Fin m) :
    kronToMatrix m m (choiElement m) pq₁ pq₂ =
      if pq₁.1 = pq₁.2 ∧ pq₂.1 = pq₂.2 then (1 : ℂ) else 0 := by
  have : FiniteDimensional ℝ (HerMat m) := finiteDim_herMat m
  let b := Module.finBasis ℝ (HerMat m)
  let r := Module.finrank ℝ (HerMat m)
  let bDual : Fin r → HerMat m := fun j ↦ functionalToHerMat m (b.coord j)
  rcases pq₁ with ⟨p₁, q₁⟩
  rcases pq₂ with ⟨p₂, q₂⟩
  have hlhs : kronToMatrix m m (choiElement m) (p₁, q₁) (p₂, q₂) =
      ∑ j : Fin r,
        (b j : Matrix (Fin m) (Fin m) ℂ) p₁ p₂ * (bDual j : Matrix (Fin m) (Fin m) ℂ) q₂ q₁ := by
    change kronToMatrix m m (∑ j : Fin r, b j ⊗ₜ[ℝ] transposeHerMat (bDual j)) (p₁, q₁) (p₂, q₂) = _
    rw [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [kronToMatrix_tmul, coe_transposeHerMat]
  rw [hlhs]
  have heval : ∀ z : ℂ,
      (∑ j : Fin r, (herTracePairing m (entryPairHerMat m p₂ p₁ z) (b j) : ℂ) *
        (bDual j : Matrix (Fin m) (Fin m) ℂ) q₂ q₁) =
      (if q₂ = p₂ ∧ q₁ = p₁ then z else 0) + (if q₂ = p₁ ∧ q₁ = p₂ then star z else 0) :=
    fun z ↦ by
      have hcoe_sum : ∀ f : Fin r → HerMat m,
          ((∑ j : Fin r, f j : HerMat m) : Matrix (Fin m) (Fin m) ℂ) =
            ∑ j : Fin r, (f j : Matrix (Fin m) (Fin m) ℂ) := fun f ↦ by
        induction (Finset.univ : Finset (Fin r)) using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih => rw [Finset.sum_cons, AddSubgroup.coe_add, ih, Finset.sum_cons]
      have hd := congrFun (congrFun (congrArg Subtype.val
        (dualBasis_sum_eq m (entryPairHerMat m p₂ p₁ z))) q₂) q₁
      rw [hcoe_sum, Matrix.sum_apply] at hd
      simpa [b, r, bDual, selfAdjoint.val_smul, Complex.real_smul, entryPairHerMat] using hd
  have h1 := heval 1
  have hI := heval Complex.I
  simp only [herTracePairing_entryPairHerMat, one_mul, Complex.star_def, Complex.conj_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, Complex.conj_im, mul_neg, sub_neg_eq_add,
    zero_add, Complex.ofReal_mul, Complex.ofReal_ofNat, map_one, Complex.conj_I] at h1 hI
  have hcomb : ((2⁻¹ : ℂ) * ∑ j : Fin r,
        (2 * (((b j : Matrix (Fin m) (Fin m) ℂ) p₂ p₁).re : ℂ)) *
          (bDual j : Matrix (Fin m) (Fin m) ℂ) q₂ q₁) -
      (Complex.I * (2⁻¹ : ℂ)) * ∑ j : Fin r,
        (2 * (((b j : Matrix (Fin m) (Fin m) ℂ) p₂ p₁).im : ℂ)) *
          (bDual j : Matrix (Fin m) (Fin m) ℂ) q₂ q₁ =
      (2⁻¹ : ℂ) * ((if q₂ = p₂ ∧ q₁ = p₁ then (1 : ℂ) else 0) +
        (if q₂ = p₁ ∧ q₁ = p₂ then (1 : ℂ) else 0)) -
      (Complex.I * (2⁻¹ : ℂ)) * ((if q₂ = p₂ ∧ q₁ = p₁ then Complex.I else 0) +
        (if q₂ = p₁ ∧ q₁ = p₂ then -Complex.I else 0)) := by
    rw [h1, hI]
  have hlhs_eq : ((2⁻¹ : ℂ) * ∑ j : Fin r,
        (2 * (((b j : Matrix (Fin m) (Fin m) ℂ) p₂ p₁).re : ℂ)) *
          (bDual j : Matrix (Fin m) (Fin m) ℂ) q₂ q₁) -
      (Complex.I * (2⁻¹ : ℂ)) * ∑ j : Fin r,
        (2 * (((b j : Matrix (Fin m) (Fin m) ℂ) p₂ p₁).im : ℂ)) *
          (bDual j : Matrix (Fin m) (Fin m) ℂ) q₂ q₁ =
      ∑ j : Fin r,
        (b j : Matrix (Fin m) (Fin m) ℂ) p₁ p₂ *
          (bDual j : Matrix (Fin m) (Fin m) ℂ) q₂ q₁ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbj : (b j : Matrix (Fin m) (Fin m) ℂ) p₁ p₂ =
        (((b j : Matrix (Fin m) (Fin m) ℂ) p₂ p₁).re : ℂ) -
          Complex.I * (((b j : Matrix (Fin m) (Fin m) ℂ) p₂ p₁).im : ℂ) := by
      rw [herMat_entry_conj m (b j) p₂ p₁, Complex.star_def]
      apply Complex.ext <;> simp
    rw [hbj]; ring
  rw [hlhs_eq] at hcomb
  rw [hcomb]
  by_cases ha : q₂ = p₂ ∧ q₁ = p₁ <;> by_cases hb : q₂ = p₁ ∧ q₁ = p₂
  · rcases ha with ⟨rfl, rfl⟩
    rcases hb with ⟨h, _⟩
    subst h
    simp only [and_self, ↓reduceIte]
    ring_nf
  · rcases ha with ⟨rfl, rfl⟩
    simp only [and_self, hb, ↓reduceIte, add_zero]
    ring_nf; rw [Complex.I_sq]; ring
  · rcases hb with ⟨rfl, rfl⟩
    have hno : ¬ (q₂ = q₁ ∧ q₁ = q₂) := ha
    simp only [hno, and_self, ↓reduceIte, zero_add]
    ring_nf; rw [Complex.I_sq]; ring
  · have hno : ¬ (p₁ = q₁ ∧ p₂ = q₂) := fun h ↦ ha ⟨h.2.symm, h.1.symm⟩
    simp [ha, hb, hno]

private lemma choiElement_mem_cone (m : ℕ) :
    choiElement m ∈ (herMatOperatorSystem m).cone m := by
  change (kronToMatrix m m (choiElement m)).PosSemidef
  let u₀ : Fin m × Fin m → ℂ := fun pq ↦ if pq.1 = pq.2 then 1 else 0
  have heq : kronToMatrix m m (choiElement m) = Matrix.vecMulVec u₀ (star u₀) := by
    ext pq₁ pq₂
    rw [kronToMatrix_choiElement_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    by_cases h1 : pq₁.1 = pq₁.2 <;> by_cases h2 : pq₂.1 = pq₂.2 <;> simp [u₀, h1, h2]
  rw [heq]
  exact Matrix.posSemidef_vecMulVec_self_star u₀

private lemma conjHerSpace_choiElement_eq_vecMulVec {m d : ℕ} (u : Fin d × Fin m → ℂ) :
    kronToMatrix d m
      (conjHerSpace (HerMat m) (Matrix.of fun p r ↦ star (u (r, p))) (choiElement m)) =
      Matrix.vecMulVec u (star u) := by
  let x : Matrix (Fin m) (Fin d) ℂ := Matrix.of fun p r ↦ star (u (r, p))
  change kronToMatrix d m (conjHerSpace (HerMat m) x (choiElement m)) = _
  rw [kronToMatrix_conjHerSpace]
  ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
  rw [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def]
  have h1 : ∀ pq₁ : Fin m × Fin m,
      ((x ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ * kronToMatrix m m (choiElement m)) (r₁, q₁) pq₁ *
        (x ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) pq₁ (r₂, q₂) =
      if pq₁ = (q₂, q₂) then
        (if q₁ = q₁ then u (r₁, q₁) else 0) * (starRingEnd ℂ) (u (r₂, q₂))
      else 0 := fun ⟨p₂, s₂⟩ ↦ by
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, kronecker_apply, Matrix.one_apply,
      kronToMatrix_choiElement_apply, RCLike.star_def]
    by_cases hs₂ : s₂ = q₂
    · subst hs₂
      by_cases hp₂ : p₂ = s₂
      · subst hp₂
        simp only [↓reduceIte, mul_one, and_true]
        rw [Finset.sum_eq_single (q₁, q₁)]
        · simp [x]
        · rintro ⟨p₁, s₁⟩ _ hne
          by_cases hs₁ : s₁ = q₁
          · subst hs₁
            have hp₁ : p₁ ≠ s₁ := fun h ↦ hne (Prod.ext h rfl)
            simp [hp₁]
          · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hs₁]
        · intro hq₁; exact absurd (Finset.mem_univ (q₁, q₁)) hq₁
      · have hne : (p₂, s₂) ≠ (s₂, s₂) := fun h ↦ hp₂ (Prod.mk.inj h).1
        simp [hp₂, hne]
    · have hne : (p₂, s₂) ≠ (q₂, q₂) := fun h ↦ hs₂ (Prod.mk.inj h).2
      simp [hs₂, hne]
  simp_rw [h1]
  simp

private lemma herMatOperatorSystem_cone_eq_sum_conj_choiElement {m d : ℕ}
    {P : HerSpace d (HerMat m)} (hP : P ∈ (herMatOperatorSystem m).cone d) :
    ∃ u : (Fin d × Fin m) → (Fin d × Fin m → ℂ),
      P = ∑ l : Fin d × Fin m,
        conjHerSpace (HerMat m) (Matrix.of fun p r ↦ star (u l (r, p))) (choiElement m) := by
  have hPSD : (kronToMatrix d m P).PosSemidef := hP
  have hH := hPSD.isHermitian
  let U : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ := (hH.eigenvectorUnitary : Matrix _ _ ℂ)
  let u : (Fin d × Fin m) → (Fin d × Fin m → ℂ) :=
    fun l pq ↦ (Real.sqrt (hH.eigenvalues l) : ℂ) * U pq l
  refine ⟨u, kronToMatrix_injective d m ?_⟩
  rw [map_sum]
  simp_rw [conjHerSpace_choiElement_eq_vecMulVec]
  have hspec : kronToMatrix d m P =
      U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  rw [hspec]
  ext pq₁ pq₂
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, conjTranspose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, u,
    star_mul', Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hnn : 0 ≤ hH.eigenvalues l := hPSD.eigenvalues_nonneg l
  set rt : ℂ := (Real.sqrt (hH.eigenvalues l) : ℂ)
  have hsq : rt * rt = (hH.eigenvalues l : ℂ) := by
    dsimp [rt]; norm_cast; exact Real.mul_self_sqrt hnn
  rw [← hsq]; ring

private def choiLinearMap {V₂ : Type*} [AddCommGroup V₂] [Module ℝ V₂] (m : ℕ) :
    HerSpace m V₂ →ₗ[ℝ] (HerMat m →ₗ[ℝ] V₂) :=
  TensorProduct.lift
    { toFun := fun M ↦
        { toFun := fun v ↦
            { toFun := fun X ↦ herTracePairing m (transposeHerMat M) X • v
              map_add' := fun X₁ X₂ ↦ by simp only [map_add, add_smul]
              map_smul' := fun r X ↦ by
                simp only [map_smul, RingHom.id_apply, smul_eq_mul, mul_smul] }
          map_add' := fun v₁ v₂ ↦ LinearMap.ext fun X ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_add, LinearMap.add_apply]
          map_smul' := fun r v ↦ LinearMap.ext fun X ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
            exact smul_comm _ _ _ }
      map_add' := fun M₁ M₂ ↦ LinearMap.ext fun v ↦ LinearMap.ext fun X ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, transposeHerMat_add, map_add,
          LinearMap.add_apply, add_smul]
      map_smul' := fun r M ↦ LinearMap.ext fun v ↦ LinearMap.ext fun X ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, transposeHerMat_smul, map_smul,
          LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul] }

private lemma ampMap_choiLinearMap_choiElement {V₂ : Type*} [AddCommGroup V₂] [Module ℝ V₂]
    (m : ℕ) (a : HerSpace m V₂) :
    ampMap m (choiLinearMap m a) (choiElement m) = a := by
  have : FiniteDimensional ℝ (HerMat m) := finiteDim_herMat m
  let b := Module.finBasis ℝ (HerMat m)
  let r := Module.finrank ℝ (HerMat m)
  induction a using TensorProduct.inductionOn with
  | tmul M v =>
    change ampMap m (choiLinearMap m (M ⊗ₜ[ℝ] v))
        (∑ j : Fin r, b j ⊗ₜ[ℝ] transposeHerMat (functionalToHerMat m (b.coord j))) = M ⊗ₜ[ℝ] v
    rw [map_sum]
    have hterm : ∀ j : Fin r,
        ampMap m (choiLinearMap m (M ⊗ₜ[ℝ] v))
          (b j ⊗ₜ[ℝ] transposeHerMat (functionalToHerMat m (b.coord j))) =
        (b.repr M j • b j) ⊗ₜ[ℝ] v := fun j ↦ by
      rw [ampMap_tmul]
      change b j ⊗ₜ[ℝ]
        (herTracePairing m (transposeHerMat M)
          (transposeHerMat (functionalToHerMat m (b.coord j))) • v) = _
      rw [herTracePairing_transposeHerMat, transposeHerMat_transposeHerMat,
        herTracePairing_functionalToHerMat, Module.Basis.coord_apply, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
    simp_rw [hterm]
    rw [← TensorProduct.sum_tmul, b.sum_repr M]
  | add a₁ a₂ ha₁ ha₂ =>
    have hadd : ampMap m (choiLinearMap m (a₁ + a₂)) =
        ampMap m (choiLinearMap m a₁) + ampMap m (choiLinearMap m a₂) := by
      refine TensorProduct.ext' fun A X ↦ ?_
      change A ⊗ₜ[ℝ] (choiLinearMap m (a₁ + a₂) X) =
        A ⊗ₜ[ℝ] (choiLinearMap m a₁ X) + A ⊗ₜ[ℝ] (choiLinearMap m a₂ X)
      rw [map_add, LinearMap.add_apply, TensorProduct.tmul_add]
    rw [hadd, LinearMap.add_apply, ha₁, ha₂]

theorem matrixDualPairing_herTrace_eq_trace_kron (k m : ℕ)
    (a b : HerSpace m (HerMat k)) :
    matrixDualPairing (herTracePairing k) m a b =
      (Matrix.trace (kronToMatrix m k a * kronToMatrix m k b)).re := by
  induction a using TensorProduct.inductionOn with
  | tmul A B =>
    induction b using TensorProduct.inductionOn with
    | tmul C D =>
      rw [matrixDualPairing_tmul, kronToMatrix_tmul, kronToMatrix_tmul, ← Matrix.mul_kronecker_mul]
      have htr_kr : Matrix.trace (((A : Matrix (Fin m) (Fin m) ℂ) * (C : Matrix (Fin m) (Fin m) ℂ))
          ⊗ₖ ((B : Matrix (Fin k) (Fin k) ℂ) * (D : Matrix (Fin k) (Fin k) ℂ))) =
          Matrix.trace ((A : Matrix (Fin m) (Fin m) ℂ) * (C : Matrix (Fin m) (Fin m) ℂ)) *
            Matrix.trace ((B : Matrix (Fin k) (Fin k) ℂ) * (D : Matrix (Fin k) (Fin k) ℂ)) := by
        simp only [Matrix.trace, Matrix.diag_apply, kronecker_apply, Fintype.sum_prod_type,
          Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      have himAC : (Matrix.trace
          ((A : Matrix (Fin m) (Fin m) ℂ) * (C : Matrix (Fin m) (Fin m) ℂ))).im = 0 := by
        rw [← Complex.conj_eq_iff_im, ← RCLike.star_def, ← Matrix.trace_conjTranspose,
          conjTranspose_mul, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
          A.2.star_eq, C.2.star_eq, Matrix.trace_mul_comm]
      have himBD : (Matrix.trace
          ((B : Matrix (Fin k) (Fin k) ℂ) * (D : Matrix (Fin k) (Fin k) ℂ))).im = 0 := by
        rw [← Complex.conj_eq_iff_im, ← RCLike.star_def, ← Matrix.trace_conjTranspose,
          conjTranspose_mul, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
          B.2.star_eq, D.2.star_eq, Matrix.trace_mul_comm]
      rw [htr_kr, herTracePairing_apply, herTracePairing_apply, Complex.mul_re, himAC, himBD,
        mul_zero, sub_zero]
    | add b₁ b₂ hb₁ hb₂ =>
      rw [map_add, hb₁, hb₂, map_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  | add a₁ a₂ ha₁ ha₂ =>
    rw [map_add, LinearMap.add_apply, ha₁, ha₂, map_add, Matrix.add_mul, Matrix.trace_add,
      Complex.add_re]

/-- Self-duality of `herMatOperatorSystem k` under `herTracePairing k` for every `k : ℕ`. -/
def operatorSystemDuality_herMatOperatorSystem_self (k : ℕ) :
    OperatorSystemDuality (herMatOperatorSystem k) (herMatOperatorSystem k) where
  pairing := herTracePairing k
  isDualPair := isDualPair_herTracePairing k
  levelwise_conic m := by
    have hiff : ∀ a : HerSpace m (HerMat k),
        a ∈ (herMatOperatorSystem k).cone m ↔
          ∀ b ∈ (herMatOperatorSystem k).cone m,
            0 ≤ matrixDualPairing (herTracePairing k) m a b := fun a ↦ by
      refine ⟨fun ha b hb ↦ ?_, fun hall ↦ ?_⟩
      · rw [matrixDualPairing_herTrace_eq_trace_kron]
        have hPSD : (kronToMatrix m k b).PosSemidef := hb
        have hH := hPSD.isHermitian
        let U : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ := (hH.eigenvectorUnitary : Matrix _ _ ℂ)
        have hspec : kronToMatrix m k b =
            U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
          simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
            hH.spectral_theorem
        rw [hspec, ← Matrix.mul_assoc, Matrix.trace_mul_cycle (kronToMatrix m k a)
          (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) Uᴴ]
        let Q := Uᴴ * kronToMatrix m k a * U
        have hQ : Q.PosSemidef := Matrix.PosSemidef.conjTranspose_mul_mul_same ha U
        have hassoc : Uᴴ * kronToMatrix m k a * (U *
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) =
            Q * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
          simp [Q, Matrix.mul_assoc]
        have htr_diag : Matrix.trace (Q * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) =
            ∑ pq : Fin m × Fin k, Q pq pq * (hH.eigenvalues pq : ℂ) := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
        rw [hassoc, htr_diag, Complex.re_sum]
        refine Finset.sum_nonneg fun pq _ ↦ ?_
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        have hd_nn : 0 ≤ (Q pq pq).re := (Complex.nonneg_iff.mp (hQ.diag_nonneg (i := pq))).1
        exact mul_nonneg hd_nn (hPSD.eigenvalues_nonneg pq)
      · change (kronToMatrix m k a).PosSemidef
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨kronToMatrix_isHermitian m k a, fun ξ ↦ ?_⟩
        have him : (star ξ ⬝ᵥ (kronToMatrix m k a *ᵥ ξ)).im = 0 := by
          have hh := kronToMatrix_isHermitian m k a
          rw [← Complex.conj_eq_iff_im, ← RCLike.star_def]
          conv_rhs => rw [star_dotProduct, star_mulVec, ← dotProduct_mulVec, hh.eq]
        rw [Complex.nonneg_iff]
        refine ⟨?_, him.symm⟩
        let y : Matrix (Fin k) (Fin m) ℂ := Matrix.of fun q p ↦ star (ξ (p, q))
        let b : HerSpace m (HerMat k) := conjHerSpace (HerMat k) y (choiElement k)
        have hb : b ∈ (herMatOperatorSystem k).cone m :=
          (herMatOperatorSystem k).conj_mem y (choiElement_mem_cone k)
        have h0 := hall b hb
        rw [matrixDualPairing_herTrace_eq_trace_kron,
          show kronToMatrix m k b = Matrix.vecMulVec ξ (star ξ) from
            conjHerSpace_choiElement_eq_vecMulVec ξ] at h0
        have htr : Matrix.trace (kronToMatrix m k a * Matrix.vecMulVec ξ (star ξ)) =
            star ξ ⬝ᵥ (kronToMatrix m k a *ᵥ ξ) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
            dotProduct, mulVec, Pi.star_apply]
          refine Finset.sum_congr rfl fun pq₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun pq₂ _ ↦ by ring
        rwa [htr] at h0
    refine ⟨?_, ?_⟩
    · ext b
      change b ∈ (herMatOperatorSystem k).cone m ↔
        ∀ a ∈ (herMatOperatorSystem k).cone m, 0 ≤ matrixDualPairing (herTracePairing k) m a b
      have hsym : ∀ a b, matrixDualPairing (herTracePairing k) m a b =
          matrixDualPairing (herTracePairing k) m b a := fun a b ↦ by
        rw [matrixDualPairing_herTrace_eq_trace_kron, matrixDualPairing_herTrace_eq_trace_kron,
          Matrix.trace_mul_comm]
      simp_rw [hsym _ b]
      exact hiff b
    · ext a
      exact hiff a

end HerMatSelfDualityAndChoi

section Remark41AndCorollary43

/-- **Remark 4.1 (matrix-algebra test for `d`-maximality, `duality.tex` lines 937–945)**: an
operator system `C₂` on `V₂` is `d`-maximal if and only if for every `n : ℕ`, every `d`-positive
linear map `ψ : HerMat n →ₗ[ℝ] V₂` from `herMatOperatorSystem n` into `C₂` is completely
positive. -/
theorem isDMaximal_iff_forall_herMat_isCompletelyPositive_of_isMPositive
    {V₂ : Type*} [AddCommGroup V₂] [Module ℝ V₂] (C₂ : OperatorSystem V₂) (d : ℕ) :
    IsDMaximal C₂ d ↔
      ∀ (n : ℕ) (ψ : HerMat n →ₗ[ℝ] V₂),
        (herMatOperatorSystem n).IsMPositive C₂ d ψ →
        (herMatOperatorSystem n).IsCompletelyPositive C₂ ψ := by
  refine ⟨fun hmax n ψ hpos ↦ isDMaximal_implies_isCompletelyPositive_of_isMPositive hmax hpos,
    fun htest m a ↦ ⟨fun ha x ↦ C₂.conj_mem x ha, fun hconj ↦ ?_⟩⟩
  let ψ := choiLinearMap m a
  have hpos : (herMatOperatorSystem m).IsMPositive C₂ d ψ := by
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨u, rfl⟩ := herMatOperatorSystem_cone_eq_sum_conj_choiElement hP
    rw [map_sum]
    refine Submodule.sum_mem (C₂.cone d) fun l _ ↦ ?_
    change ampMap d ψ (conjHerSpace (HerMat m) _ (choiElement m)) ∈ C₂.cone d
    rw [ampMap_conjHerSpace, ampMap_choiLinearMap_choiElement]
    exact hconj _
  have hcp := htest m ψ hpos
  rw [← ampMap_choiLinearMap_choiElement m a]
  exact hcp m ⟨choiElement m, choiElement_mem_cone m, rfl⟩

/-- **Remark 4.1 (full morphism characterization of `d`-maximality, `duality.tex` lines 917–926)**:
an operator system `C₂` on `V₂` is `d`-maximal if and only if for every real vector space `V₁` and
operator system `C₁ : OperatorSystem V₁`, every `d`-positive linear map `ψ : V₁ →ₗ[ℝ] V₂` is
completely positive. -/
theorem isDMaximal_iff_forall_isCompletelyPositive_of_isMPositive
    {V₂ : Type*} [AddCommGroup V₂] [Module ℝ V₂] (C₂ : OperatorSystem V₂) (d : ℕ) :
    IsDMaximal C₂ d ↔
      ∀ (V₁ : Type) [AddCommGroup V₁] [Module ℝ V₁] (C₁ : OperatorSystem V₁)
        (ψ : V₁ →ₗ[ℝ] V₂), C₁.IsMPositive C₂ d ψ → C₁.IsCompletelyPositive C₂ ψ := by
  refine ⟨fun hmax V₁ _ _ C₁ ψ hpos ↦
    isDMaximal_implies_isCompletelyPositive_of_isMPositive hmax hpos, fun hall ↦ ?_⟩
  rw [isDMaximal_iff_forall_herMat_isCompletelyPositive_of_isMPositive]
  intro n ψ hpos
  exact hall (HerMat n) (herMatOperatorSystem n) ψ hpos

/-- **Remark 4.1 (matrix-algebra test for `d`-minimality, `duality.tex` lines 946–959)**: for
operator systems `(C₁, D₁)` in duality, `D₁` is `d`-minimal if and only if for every `n : ℕ`, every
weakly continuous `d`-positive linear map `φ : W₁ →ₗ[ℝ] HerMat n` into `herMatOperatorSystem n`
(with `HerMat n` carrying `WeakBilin (herTracePairing n)`) is completely positive. -/
theorem isDMinimal_iff_forall_herMat_cp_of_weak_continuous_isMPositive
    {V₁ W₁ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    {C₁ : OperatorSystem V₁} {D₁ : OperatorSystem W₁} (hCD₁ : OperatorSystemDuality C₁ D₁)
    (d : ℕ) :
    IsDMinimal hCD₁ d ↔
      ∀ (n : ℕ) (φ : W₁ →ₗ[ℝ] HerMat n),
        Continuous (toWeakBilin (herTracePairing n).flip ∘ φ ∘
          (toWeakBilin hCD₁.pairing.flip).symm) →
        D₁.IsMPositive (herMatOperatorSystem n) d φ →
        D₁.IsCompletelyPositive (herMatOperatorSystem n) φ := by
  refine ⟨fun hmin n φ hφ hpos ↦
    isDMinimal_implies_isCompletelyPositive_of_weak_continuous_isMPositive hCD₁
      (operatorSystemDuality_herMatOperatorSystem_self n) hmin hφ hpos, fun htest ↦ ?_⟩
  rw [← isDMaximal_iff_isDMinimal hCD₁ d]
  have hconj1 : ∀ (k : ℕ) (w : HerSpace k W₁),
      conjHerSpace W₁ (1 : Matrix (Fin k) (Fin k) ℂ) w = w := fun k w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul A v =>
      rw [conjHerSpace_tmul]
      congr 1
      apply Subtype.ext
      simp [coe_conjHerMat]
    | add w₁ w₂ hw₁ hw₂ => rw [map_add, hw₁, hw₂]
  intro k a
  refine ⟨fun ha x ↦ C₁.conj_mem x ha, fun hconj ↦ ?_⟩
  rw [(hCD₁.levelwise_conic k).2]
  intro z hz
  change 0 ≤ matrixDualPairing hCD₁.pairing k a z
  let φ : W₁ →ₗ[ℝ] HerMat k := dualElemToHerMat hCD₁.pairing.flip k a
  have htoWeak_cont : Continuous (toWeakBilin (herTracePairing k).flip) :=
    WeakBilin.continuous_of_continuous_eval (herTracePairing k).flip fun B ↦ by
      have : FiniteDimensional ℝ (HerMat k) := finiteDim_herMat k
      exact LinearMap.continuous_of_finiteDimensional ((herTracePairing k).flip.flip B)
  have hφ_cont : Continuous (toWeakBilin (herTracePairing k).flip ∘ φ ∘
      (toWeakBilin hCD₁.pairing.flip).symm) :=
    htoWeak_cont.comp (dualElemToHerMat_weakContinuous hCD₁.pairing.flip k a)
  have hflip_pair : ∀ (x' : HerSpace k W₁) (y' : HerSpace k V₁),
      matrixDualPairing hCD₁.pairing.flip k x' y' =
        matrixDualPairing hCD₁.pairing k y' x' := fun x' y' ↦ by
    have hfl := LinearMap.congr_fun
      (LinearMap.congr_fun (matrixDualPairing_flip hCD₁.pairing k) x') y'
    exact hfl.symm
  have hφ_pos : D₁.IsMPositive (herMatOperatorSystem k) d φ := by
    rintro _ ⟨b, hb, rfl⟩
    change (kronToMatrix d k (ampMap d φ b)).PosSemidef
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨kronToMatrix_isHermitian d k _, fun ξ ↦ ?_⟩
    let y : Matrix (Fin d) (Fin k) ℂ := Matrix.of fun p q ↦ ξ (p, q)
    have hre : (star ξ ⬝ᵥ (kronToMatrix d k (ampMap d φ b) *ᵥ ξ)).re =
        matrixDualPairing hCD₁.pairing.flip k (conjHerSpace W₁ y b) a :=
      quadForm_kronToMatrix_ampMap_dualElemToHerMat hCD₁.pairing.flip d k a b y
    have him : (star ξ ⬝ᵥ (kronToMatrix d k (ampMap d φ b) *ᵥ ξ)).im = 0 := by
      have hh := kronToMatrix_isHermitian d k (ampMap d φ b)
      rw [← Complex.conj_eq_iff_im, ← RCLike.star_def]
      conv_rhs => rw [star_dotProduct, star_mulVec, ← dotProduct_mulVec, hh.eq]
    rw [Complex.nonneg_iff]
    refine ⟨?_, him.symm⟩
    rw [hre, hflip_pair]
    have hcs : matrixDualPairing hCD₁.pairing k a (conjHerSpace W₁ y b) =
        matrixDualPairing hCD₁.pairing d (conjHerSpace V₁ yᴴ a) b := by
      conv_lhs => rw [← conjTranspose_conjTranspose y]
      exact (matrixDualPairing_conjHerSpace hCD₁.pairing yᴴ a b).symm
    rw [hcs]
    have hb_dual := hb
    rw [(hCD₁.levelwise_conic d).1] at hb_dual
    exact hb_dual (hconj yᴴ)
  have hφ_cp := htest k φ hφ_cont hφ_pos
  have hz_psd : (kronToMatrix k k (ampMap k φ z)).PosSemidef := hφ_cp k ⟨z, hz, rfl⟩
  let ξ₁ : Fin k × Fin k → ℂ := fun pq ↦ if pq.1 = pq.2 then 1 else 0
  have hq_nn : 0 ≤ (star ξ₁ ⬝ᵥ (kronToMatrix k k (ampMap k φ z) *ᵥ ξ₁)).re := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hz_psd).2 ξ₁
    exact (Complex.nonneg_iff.mp h).1
  have hq_eq : (star ξ₁ ⬝ᵥ (kronToMatrix k k (ampMap k φ z) *ᵥ ξ₁)).re =
      matrixDualPairing hCD₁.pairing.flip k (conjHerSpace W₁ (1 : Matrix (Fin k) (Fin k) ℂ) z) a :=
    quadForm_kronToMatrix_ampMap_dualElemToHerMat hCD₁.pairing.flip k k a z 1
  rwa [hq_eq, hconj1 k z, hflip_pair z a] at hq_nn

/-- **Remark 4.1 (full morphism characterization of `d`-minimality, `duality.tex` lines 928–935)**:
for operator systems `(C₁, D₁)` in duality, `D₁` is `d`-minimal if and only if for every dual pair
of operator systems `(C₂, D₂)`, every weakly continuous `d`-positive linear map `φ : W₁ →ₗ[ℝ] W₂`
is completely positive. -/
theorem isDMinimal_iff_forall_cp_of_weak_continuous_isMPositive
    {V₁ W₁ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    {C₁ : OperatorSystem V₁} {D₁ : OperatorSystem W₁} (hCD₁ : OperatorSystemDuality C₁ D₁)
    (d : ℕ) :
    IsDMinimal hCD₁ d ↔
      ∀ (V₂ W₂ : Type) [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
        (C₂ : OperatorSystem V₂) (D₂ : OperatorSystem W₂) (hCD₂ : OperatorSystemDuality C₂ D₂)
        (φ : W₁ →ₗ[ℝ] W₂),
        Continuous (toWeakBilin hCD₂.pairing.flip ∘ φ ∘ (toWeakBilin hCD₁.pairing.flip).symm) →
        D₁.IsMPositive D₂ d φ →
        D₁.IsCompletelyPositive D₂ φ := by
  refine ⟨fun hmin V₂ W₂ _ _ _ _ C₂ D₂ hCD₂ φ hφ hpos ↦
    isDMinimal_implies_isCompletelyPositive_of_weak_continuous_isMPositive hCD₁ hCD₂ hmin hφ hpos,
    fun hall ↦ ?_⟩
  rw [isDMinimal_iff_forall_herMat_cp_of_weak_continuous_isMPositive]
  intro n φ hφ hpos
  exact hall (HerMat n) (HerMat n) (herMatOperatorSystem n) (herMatOperatorSystem n)
    (operatorSystemDuality_herMatOperatorSystem_self n) φ hφ hpos

/-- **Corollary 4.3 (`B(H)` instantiation, `duality.tex` lines 1014–1016)**: for any separable
complex Hilbert space `H` and any `d : ℕ`, `boundedOperatorsOpSys H` admits a self-duality `hBB`
(Theorem 3.1), and for every such self-duality `hBB`, `boundedOperatorsOpSys H` is `d`-maximal if
and only if it is `d`-minimal with respect to `hBB`. -/
theorem exists_selfDual_and_isDMaximal_iff_isDMinimal_boundedOperators
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (d : ℕ) :
    Nonempty (OperatorSystemDuality (boundedOperatorsOpSys H) (boundedOperatorsOpSys H)) ∧
      ∀ hBB : OperatorSystemDuality (boundedOperatorsOpSys H) (boundedOperatorsOpSys H),
        IsDMaximal (boundedOperatorsOpSys H) d ↔ IsDMinimal hBB d :=
  ⟨operatorSystemDuality_boundedOperators_self H,
    fun hBB ↦ isDMaximal_iff_isDMinimal_selfDual hBB d⟩

/-- **Corollary 4.3 (tracial `C^*`-algebra instantiation, `duality.tex` lines 1014–1016)**: for any
unital `C^*`-algebra `A` admitting a faithful tracial state `τ` and any `d : ℕ`, `cstarOpSys A`
admits a self-duality `hAA` (Theorem 3.2), and for every such self-duality `hAA`, `cstarOpSys A` is
`d`-maximal if and only if it is `d`-minimal with respect to `hAA`. -/
theorem exists_selfDual_and_isDMaximal_iff_isDMinimal_cstarAlgebra
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : A →L[ℂ] ℂ} (hτ : IsFaithfulTracialState τ) (d : ℕ) :
    Nonempty (OperatorSystemDuality (cstarOpSys A) (cstarOpSys A)) ∧
      ∀ hAA : OperatorSystemDuality (cstarOpSys A) (cstarOpSys A),
        IsDMaximal (cstarOpSys A) d ↔ IsDMinimal hAA d :=
  ⟨operatorSystemDuality_cstarAlgebra_self hτ, fun hAA ↦ isDMaximal_iff_isDMinimal_selfDual hAA d⟩

end Remark41AndCorollary43

end Papers.arxiv_2608_16395
