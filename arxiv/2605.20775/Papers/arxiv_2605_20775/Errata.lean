module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Benayadi, Sofiane Bouarroudj, Hamza El
   Ouali, "Pseudo-Euclidean Novikov Superalgebras: Structure and Properties", arXiv:2605.20775,
   https://arxiv.org/abs/2605.20775, DOI: https://doi.org/10.1016/j.bulsci.2026.103971. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20775.CotangentExtensions
public import Papers.arxiv_2605_20775.InductiveStructure
public import Papers.arxiv_2605_20775.AdmissibleDim2
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Counterexamples for Source Discrepancies

Concrete counterexamples on genuine coordinate superspaces over any field of characteristic zero
refuting the literal compiled statements of all nine errata in Saïd Benayadi, Sofiane Bouarroudj,
and Hamza El Ouali, *Pseudo-Euclidean Novikov Superalgebras: Structure and Properties*
(`arXiv:2605.20775`):

1. `erratum_thm7_11_counterexample`: Theorem `\ref{Thm7.11}` and its Corollary (missing superdim
   compatibility condition on purely odd `(0|1)`).
2. `erratum_example_L1761_counterexample`: Example preceding Proposition `\ref{rep1-b}` (arbitrary
   Novikov algebra `K` with `1 • 1 = 1` fails to yield a pseudo-Euclidean Novikov superalgebra).
3. `erratum_constriction1_counterexample`: Proposition `\ref{rep1-b}` and Theorem
   `\ref{constriction1}` (omitting the Manin parity-shift sign `(-1)^|u|` breaks left-multiplication
   skew-symmetry on `A_2^2(1)`).
4. `erratum_lemma4_sign_counterexample` and `erratum_lemma4_ker_counterexample`: Lemma
   `\ref{Lemma4}` and Theorem `\ref{double-ex2}` (missing Koszul sign `(-1)^|u|` in
   `D(u • v) = u • D(v)` and missing `b₀ ∈ ker ξ*` in System `\eqref{eq:claim4}`).
5. `erratum_lemma6_sign_counterexample` and `erratum_double_ex4_A22_counterexample`: Lemma
   `\ref{Lemma6}`, Theorem `\ref{double-ex4}`, Theorem `\ref{central1}`, and Corollary
   `\ref{start-abel2}` (missing Koszul sign `(-1)^|u|` in System `\eqref{eq:claim6}`, and omitted
   central scalar `+ λ e` in `Eq. \eqref{Produit4}` missing `A_2^2(1)`).
6. `erratum_prop_reduit_counterexample`: Proposition `\ref{reduit}`(i) (`I⊥` need not be totally
   isotropic for `0 ≠ e ∈ (A • A) ∩ (A • A)⊥`).
7. `erratum_solutioneven_part_i_counterexample` and `erratum_solutioneven_part_ii_counterexample`:
   Proposition `\ref{solutioneven}` (missing nilpotent `D` on `(0|2)` in Part (i) and impossible
   symmetric bilinear form on `(0|2)` in Part (ii)).
8. `erratum_solutioneven1_counterexample`: Proposition `\ref{solutioneven1}`(ii) (missing nonzero
   nilpotent `D` in cases `(iia)` and `(iic)` on `(1|1)`).
9. `erratum_remark_L1452_counterexample`: Remark at lines 1447–1453 (`⋆ = [·, ·]_•` fails on
   nonzero super-anticommutative `A_2^2(1)` because `[·, ·]_• = 2 • ⋆`).
-/

public section

namespace Papers.arxiv_2605_20775

open Superalgebra

/-! ### Private algebraic helpers -/

private lemma one_ne_neg_one_err {K : Type*} [Field K] [CharZero K] : (1 : K) ≠ -1 := fun h ↦
  two_ne_zero (show (2 : K) = 0 by calc (2 : K) = 1 + 1 := by ring
    _ = 1 + -(-1) := by simp
    _ = 0 := by rw [← h]; ring)

private lemma neg_one_ne_one_err {K : Type*} [Field K] [CharZero K] : (-1 : K) ≠ 1 :=
  one_ne_neg_one_err.symm

private lemma eq_zero_of_eq_neg_err {K : Type*} [Field K] [CharZero K] {a : K} (h : a = -a) :
    a = 0 :=
  (mul_eq_zero.mp (by rw [two_mul]; nth_rw 2 [h]; exact add_neg_cancel a)).resolve_left two_ne_zero

/-! ### Erratum 1: Theorem `\ref{Thm7.11}` and Corollary -/

section Erratum1

variable {K : Type*} [Field K] [CharZero K]

/-- **Erratum 1 (Theorem `\ref{Thm7.11}` and Corollary):** On the 1-dimensional purely odd trivial
superalgebra `A = (0|1)` (`Fin 1 → K`, `par = ![1]`, `mul = 0`, `star = 0`), `(A, •)` is a Novikov
(and left-Leibniz `L`-) superalgebra, `⋆ = 0` is super-anticommutative and satisfies identities
(a), (c), (d), and (e) of Proposition `\ref{Pr associe}`, and there exists an even super-bimodule
isomorphism `Φ : A ≃ₗ[K] A*`, yet `A` admits no pseudo-Euclidean bilinear form of either parity
`p : ZMod 2` (since `dim A₀ = 0 ≠ 1 = dim A₁` and `dim A₁ = 1` is odd). -/
theorem erratum_thm7_11_counterexample :
    let par : Fin 1 → ZMod 2 := ![1]
    let 𝒜 := coordGrading (K := K) par
    let _ := decompositionCoordGrading (K := K) par
    let mul : (Fin 1 → K) →ₗ[K] (Fin 1 → K) →ₗ[K] (Fin 1 → K) := 0
    let star : (Fin 1 → K) →ₗ[K] (Fin 1 → K) →ₗ[K] (Fin 1 → K) := 0
    IsNovikovSuper 𝒜 mul ∧ IsLeftLeibnizSuper 𝒜 mul ∧ IsLSuper 𝒜 mul ∧
      IsHomogeneousBilinearMap 𝒜 0 star ∧ IsSuperSkewBilin 𝒜 star ∧
      (∀ u v w : Fin 1 → K, star u (star v w) = 0) ∧
      (∀ u v w : Fin 1 → K, mul u (star v w) = 0) ∧
      (∀ ⦃i j : ZMod 2⦄ ⦃u v : Fin 1 → K⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : Fin 1 → K,
        star (mul u v) w = -(koszulSign i j • star v (mul u w))) ∧
      (∃ Φ : (Fin 1 → K) ≃ₗ[K] Module.Dual K (Fin 1 → K),
        IsSuperBimoduleIso 𝒜 𝒜 (dualGrading 𝒜) (rightMul 𝒜 mul) mul
          ((-1 : K) • dualAction 𝒜 𝒜 0 star) (dualAction 𝒜 𝒜 0 mul) 0 Φ.toLinearMap) ∧
      ∀ p : ZMod 2,
        ¬ ∃ B : LinearMap.BilinForm K (Fin 1 → K), IsPseudoEuclideanSuperspace 𝒜 p B := by
  let par : Fin 1 → ZMod 2 := ![1]
  let 𝒜 := coordGrading (K := K) par
  let _ := decompositionCoordGrading (K := K) par
  have hA0 : ∀ x : Fin 1 → K, x ∈ 𝒜 0 → x = 0 := fun x hx ↦ funext fun k ↦ by
    fin_cases k; exact mem_coordGrading_iff.mp hx 0 (by decide)
  have hhom0 : IsHomogeneousBilinearMap 𝒜 0
      (0 : (Fin 1 → K) →ₗ[K] (Fin 1 → K) →ₗ[K] (Fin 1 → K)) :=
    fun _ _ _ _ _ _ ↦ zero_mem _
  have hLeib0 : IsLeftLeibnizSuper 𝒜 (0 : (Fin 1 → K) →ₗ[K] (Fin 1 → K) →ₗ[K] (Fin 1 → K)) :=
    (isLeftLeibnizSuper_iff 𝒜).mpr ⟨hhom0, fun _ _ _ _ _ _ _ ↦ by simp⟩
  have hL0 : IsLSuper 𝒜 (0 : (Fin 1 → K) →ₗ[K] (Fin 1 → K) →ₗ[K] (Fin 1 → K)) :=
    (isLSuper_iff 𝒜).mpr ⟨hhom0, fun _ _ _ _ _ _ _ ↦ by simp⟩
  let Φ_to : (Fin 1 → K) →ₗ[K] Module.Dual K (Fin 1 → K) :=
    LinearMap.mk₂ K (fun x y ↦ x 0 * y 0)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])
  let Φ_inv : Module.Dual K (Fin 1 → K) →ₗ[K] (Fin 1 → K) :=
    { toFun := fun f _ ↦ f (Pi.single 0 1)
      map_add' := fun _ _ ↦ funext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ rfl }
  let Φ : (Fin 1 → K) ≃ₗ[K] Module.Dual K (Fin 1 → K) :=
    LinearEquiv.ofLinearMap Φ_to Φ_inv
      (LinearMap.ext fun f ↦ LinearMap.ext fun y ↦ by
        have hy : y = y 0 • Pi.single 0 1 := funext fun k ↦ by fin_cases k; simp
        conv_rhs => rw [hy]
        simp [Φ_to, Φ_inv, mul_comm])
      (LinearMap.ext fun x ↦ funext fun k ↦ by fin_cases k; simp [Φ_to, Φ_inv])
  refine ⟨(isNovikovSuper_iff 𝒜).mpr
      ⟨(isLeftSymmSuper_iff 𝒜).mpr ⟨hhom0, fun _ _ _ _ _ _ _ ↦ by simp⟩,
       (isRSuper_iff 𝒜).mpr ⟨hhom0, fun _ _ _ _ _ _ _ ↦ by simp⟩⟩, hLeib0, hL0,
    hhom0, (isSuperSkewBilin_iff 𝒜).mpr fun _ _ _ _ _ _ ↦ by simp,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ by simp,
    ⟨Φ, isSuperBimoduleIso_iff.mpr ⟨isSuperBimoduleHom_iff.mpr
      ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ mem_dualGrading_iff.mpr fun y hy ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl
        · simp [hA0 x hx]
        · simp at hy; simp [Φ, Φ_to, hy],
      fun _ _ _ _ ↦ by ext y; simp [rightMul_def, dualAction_def],
      fun _ _ _ _ ↦ by ext y; simp [dualAction_def]⟩, Φ.bijective⟩⟩, fun p ↦ ?_⟩
  rintro ⟨B, hPE⟩
  have h0 : Module.finrank K ↥(𝒜 0) = 0 := by rw [finrank_coordGrading_eq_card]; decide
  have h1 : Module.finrank K ↥(𝒜 1) = 1 := by rw [finrank_coordGrading_eq_card]; decide
  rcases eq_zero_or_eq_one p with rfl | rfl
  · have hev := hPE.even_finrank_odd_part
    rw [h1] at hev; rcases hev with ⟨m, hm⟩; omega
  · have heq := hPE.finrank_even_eq_finrank_odd
    rw [h0, h1] at heq; exact zero_ne_one heq

end Erratum1

/-! ### Erratum 2: Example preceding Proposition `\ref{rep1-b}` -/

section Erratum2

variable {K : Type*} [Field K] [CharZero K]

/-- **Erratum 2 (Example preceding Proposition `\ref{rep1-b}`):** The 1-dimensional purely even
commutative associative algebra `(K, •)` (`x • y = x * y`) is a Novikov algebra and `⋆ = 0`
satisfies identities (a), (c), (d), and (e) of Proposition `\ref{Pr associe}`, yet the odd
cotangent extension `(K × K*, evenAlgebraOddCotangentMul, evenAlgebraOddCotangentForm)` is not a
pseudo-Euclidean Novikov superalgebra because `((1, 0) * (1, 0)) * (1, 0) = (1, 0) ≠ 0`. -/
theorem erratum_example_L1761_counterexample :
    let mul : K →ₗ[K] K →ₗ[K] K := LinearMap.mul K K
    let star : K →ₗ[K] K →ₗ[K] K := 0
    IsNovikovSuper (purelyEvenGrading K K) mul ∧
      (∀ u v : K, star u v = -(star v u)) ∧ (∀ u v w : K, star u (star v w) = 0) ∧
      (∀ u v w : K, mul u (star v w) = 0) ∧
      (∀ u v w : K, star (mul u v) w = -(star v (mul u w))) ∧
      ¬ IsPseudoEuclideanNovikovSuper (prodGrading K K (Module.Dual K K)) 1
          evenAlgebraOddCotangentForm (evenAlgebraOddCotangentMul mul star) := by
  let mul : K →ₗ[K] K →ₗ[K] K := LinearMap.mul K K
  have hhom : IsHomogeneousBilinearMap (purelyEvenGrading K K) 0 mul := fun i j u v hu hv ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · trivial
    · simp [(mem_purelyEvenGrading_one_iff K K).mp hv]
    · simp [(mem_purelyEvenGrading_one_iff K K).mp hu]
    · simp [(mem_purelyEvenGrading_one_iff K K).mp hu, show (1 : ZMod 2) + 1 + 0 = 0 by decide]
  have hNov : IsNovikovSuper (purelyEvenGrading K K) mul := by
    rw [isNovikovSuper_iff, isLeftSymmSuper_iff, isRSuper_iff]
    refine ⟨⟨hhom, fun _ _ u v _ _ w ↦ by
      simp only [LinearMap.mulAssociator_apply, mul, LinearMap.mul_apply', mul_assoc, sub_self,
        smul_zero]⟩, ⟨hhom, fun i j u v hu hv w ↦ ?_⟩⟩
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [mul, LinearMap.mul_apply', koszulSign_zero_left, one_smul]; ring
    · simp [(mem_purelyEvenGrading_one_iff K K).mp hv]
    · simp [(mem_purelyEvenGrading_one_iff K K).mp hu]
    · simp [(mem_purelyEvenGrading_one_iff K K).mp hu]
  refine ⟨hNov, fun _ _ ↦ by simp, fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, ?_⟩
  intro hPN
  have h0 := hPN.derived_and_prod_properties.1 ((1 : K), (0 : Module.Dual K K))
    (by
      have hm := mul_mem_prodSubmodule (evenAlgebraOddCotangentMul mul 0)
        ((1 : K), (0 : Module.Dual K K)) ((1 : K), (0 : Module.Dual K K))
      have heq : evenAlgebraOddCotangentMul mul 0 ((1 : K), (0 : Module.Dual K K))
          ((1 : K), (0 : Module.Dual K K)) = ((1 : K), (0 : Module.Dual K K)) := by
        ext <;> simp [mul]
      rwa [heq] at hm)
    ((1 : K), (0 : Module.Dual K K))
  have h1 := congrArg Prod.fst h0; simp at h1

end Erratum2

/-! ### Erratum 3: Proposition `\ref{rep1-b}` and Theorem `\ref{constriction1}` -/

section Erratum3

variable {K A V : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V]

/-- The paper's literal parity-shifted dual action `(φ*)^Π_unshifted(u)(Π f) = Π(φ*(u)(f))`,
omitting the Manin parity-shift sign `(-1)^(d + |u|)`. -/
def unshiftedParityShiftDualAction (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]
    (𝒱 : ZMod 2 → Submodule K V) [DirectSum.Decomposition 𝒱] (d : ZMod 2)
    (φ : A →ₗ[K] V →ₗ[K] V) :
    A →ₗ[K] ParityShift (Module.Dual K V) →ₗ[K] ParityShift (Module.Dual K V) :=
  LinearMap.mk₂ K (fun u pf ↦ ParityShift.ofVal (dualAction 𝒜 𝒱 d φ u pf.val))
    (fun _ _ _ ↦ ParityShift.ext (by simp)) (fun _ _ _ ↦ ParityShift.ext (by simp))
    (fun _ _ _ ↦ ParityShift.ext (by simp)) (fun _ _ _ ↦ ParityShift.ext (by simp))

theorem unshiftedParityShiftDualAction_def (𝒜 : ZMod 2 → Submodule K A)
    [DirectSum.Decomposition 𝒜] (𝒱 : ZMod 2 → Submodule K V) [DirectSum.Decomposition 𝒱]
    (d : ZMod 2) (φ : A →ₗ[K] V →ₗ[K] V) (u : A) (pf : ParityShift (Module.Dual K V)) :
    unshiftedParityShiftDualAction 𝒜 𝒱 d φ u pf =
      ParityShift.ofVal (dualAction 𝒜 𝒱 d φ u pf.val) := by rfl

@[simp] theorem unshiftedParityShiftDualAction_apply (𝒜 : ZMod 2 → Submodule K A)
    [DirectSum.Decomposition 𝒜] (𝒱 : ZMod 2 → Submodule K V) [DirectSum.Decomposition 𝒱]
    (d : ZMod 2) (φ : A →ₗ[K] V →ₗ[K] V) (u : A) (pf : ParityShift (Module.Dual K V)) :
    (unshiftedParityShiftDualAction 𝒜 𝒱 d φ u pf).val = dualAction 𝒜 𝒱 d φ u pf.val := by rfl

/-- The paper's literal odd cotangent multiplication on `A × Π(A*)` from Theorem
`\ref{constriction1}`, built from `unshiftedParityShiftDualAction`. -/
def literalOddCotangentMul (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]
    (mul star : A →ₗ[K] A →ₗ[K] A) :
    (A × ParityShift (Module.Dual K A)) →ₗ[K]
      (A × ParityShift (Module.Dual K A)) →ₗ[K] (A × ParityShift (Module.Dual K A)) :=
  let _ := decompositionDualGrading 𝒜
  let _ := decompositionParityShift (dualGrading 𝒜)
  semidirectMul 𝒜 (parityShiftGrading (dualGrading 𝒜)) mul
    (-(unshiftedParityShiftDualAction 𝒜 𝒜 0 star))
    (unshiftedParityShiftDualAction 𝒜 𝒜 0 mul)

theorem literalOddCotangentMul_def (𝒜 : ZMod 2 → Submodule K A) [DirectSum.Decomposition 𝒜]
    (mul star : A →ₗ[K] A →ₗ[K] A) :
    literalOddCotangentMul 𝒜 mul star =
      let _ := decompositionDualGrading 𝒜
      let _ := decompositionParityShift (dualGrading 𝒜)
      semidirectMul 𝒜 (parityShiftGrading (dualGrading 𝒜)) mul
        (-(unshiftedParityShiftDualAction 𝒜 𝒜 0 star))
        (unshiftedParityShiftDualAction 𝒜 𝒜 0 mul) := by rfl

/-- **Erratum 3 (Theorem `\ref{constriction1}` and Proposition `\ref{rep1-b}`):** On the
`(1|1)` left-Leibniz `L`-superalgebra `A_2^2(1)` (`e₁ • e₁ = e₀`) with `⋆ = 0`, all hypotheses of
Theorem `\ref{constriction1}` hold, yet the literal unshifted odd cotangent multiplication fails
left-multiplication skew-symmetry with respect to `oddCotangentForm`. -/
theorem erratum_constriction1_counterexample [CharZero K] :
    let 𝒜 := coordGrading (K := K) modelA2_2Par
    let _ := decompositionCoordGrading (K := K) modelA2_2Par
    let _ := decompositionDualGrading 𝒜
    let _ := decompositionParityShift (dualGrading 𝒜)
    let mul := modelA2_2Mul (K := K) 1
    let star : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) := 0
    IsLeftLeibnizSuper 𝒜 mul ∧ IsLSuper 𝒜 mul ∧
      IsHomogeneousBilinearMap 𝒜 0 star ∧ IsSuperSkewBilin 𝒜 star ∧
      (∀ u v w : Fin 2 → K, star u (star v w) = 0) ∧
      (∀ u v w : Fin 2 → K, mul u (star v w) = 0) ∧
      (∀ ⦃i j : ZMod 2⦄ ⦃u v : Fin 2 → K⦄, u ∈ 𝒜 i → v ∈ 𝒜 j → ∀ w : Fin 2 → K,
        star (mul u v) w = -(koszulSign i j • star v (mul u w))) ∧
      ¬ IsLeftMulSkew (semidirectGrading 𝒜 (parityShiftGrading (dualGrading 𝒜)))
          oddCotangentForm (literalOddCotangentMul 𝒜 mul star) ∧
      ¬ IsPseudoEuclideanNovikovSuper (semidirectGrading 𝒜 (parityShiftGrading (dualGrading 𝒜))) 1
          oddCotangentForm (literalOddCotangentMul 𝒜 mul star) := by
  let 𝒜 := coordGrading (K := K) modelA2_2Par
  let _ := decompositionCoordGrading (K := K) modelA2_2Par
  let _ := decompositionDualGrading 𝒜
  let _ := decompositionParityShift (dualGrading 𝒜)
  let mul := modelA2_2Mul (K := K) 1
  obtain ⟨hL, hLs⟩ := doubleExt_isLeftLeibniz_and_isL_of_pseudoEuclideanNovikov
    (isPseudoEuclideanNovikovSuper_modelA2_2 (K := K) 1)
  have hhom0 : IsHomogeneousBilinearMap 𝒜 0
      (0 : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K)) := fun _ _ _ _ _ _ ↦ zero_mem _
  have hNotSkew :
      ¬ IsLeftMulSkew (semidirectGrading 𝒜 (parityShiftGrading (dualGrading 𝒜)))
          oddCotangentForm (literalOddCotangentMul 𝒜 mul 0) := by
    intro hSkew
    let e₁ : Fin 2 → K := Pi.single 1 1
    have he₁ : e₁ ∈ 𝒜 1 := pi_single_mem_coordGrading_of_eq modelA2_2Par_one 1
    let f₀ : Module.Dual K (Fin 2 → K) := LinearMap.proj (0 : Fin 2)
    have hf₀ : f₀ ∈ dualGrading 𝒜 0 := mem_dualGrading_iff.mpr fun x hx ↦ by
      have hx0 : x 0 = 0 := mem_coordGrading_iff.mp hx 0 (by simp)
      simpa [f₀] using hx0
    have hu : (e₁, (0 : ParityShift (Module.Dual K (Fin 2 → K)))) ∈
        semidirectGrading 𝒜 (parityShiftGrading (dualGrading 𝒜)) 1 :=
      mem_semidirectGrading_iff.mpr ⟨he₁, zero_mem _⟩
    have hsk := ((isLeftMulSkew_iff _).mp hSkew) 1 1 (e₁, 0) (e₁, 0) hu hu (0, ParityShift.ofVal f₀)
    have hmul1 : literalOddCotangentMul 𝒜 mul 0 (e₁, 0) (e₁, 0) = (mul e₁ e₁, 0) := by
      rw [literalOddCotangentMul_def,
        semidirectMul_apply_of_mem 𝒜 (parityShiftGrading (dualGrading 𝒜)) mul _ _
          (zero_mem (parityShiftGrading (dualGrading 𝒜) 0)) he₁]; simp
    have hmul2 : literalOddCotangentMul 𝒜 mul 0 (e₁, 0) (0, ParityShift.ofVal f₀) =
        (0, ParityShift.ofVal (dualAction 𝒜 𝒜 0 mul e₁ f₀)) := by
      rw [literalOddCotangentMul_def,
        semidirectMul_apply_of_mem 𝒜 (parityShiftGrading (dualGrading 𝒜)) mul _ _
          (zero_mem (parityShiftGrading (dualGrading 𝒜) 0)) (zero_mem (𝒜 0))]
      simp [unshiftedParityShiftDualAction_def]
    rw [hmul1, hmul2, oddCotangentForm_apply, oddCotangentForm_apply,
      dualAction_apply_of_mem 𝒜 𝒜 0 mul he₁ hf₀ e₁] at hsk
    have he11 : mul e₁ e₁ 0 = 1 := by simp [mul, e₁]
    simp only [ParityShift.val_zero, LinearMap.zero_apply, zero_add, koszulSign_zero_left,
      one_smul, koszulSign_one_one, Units.smul_def, f₀, LinearMap.proj_apply, he11] at hsk
    exact one_ne_neg_one_err (by simpa using hsk)
  refine ⟨hL, hLs, hhom0, (isSuperSkewBilin_iff 𝒜).mpr fun _ _ _ _ _ _ ↦ by simp,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ ↦ by simp, hNotSkew,
    fun hPN' ↦ hNotSkew ((isPseudoEuclideanNovikovSuper_iff _).mp hPN').2.2⟩

end Erratum3

/-! ### Erratum 4: Lemma `\ref{Lemma4}` and Theorem `\ref{double-ex2}` -/

section Erratum4

/-- Parity assignment `(0, 0, 1, 1)` on `Fin 4 → K` for the Erratum 4 counterexamples. -/
def err4Par : Fin 4 → ZMod 2 := ![0, 0, 1, 1]

/-- Even Gram matrix for the `(2|2)` base of the Erratum 4 counterexamples. -/
def err4Matrix (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]]

/-- Structure constants for the `(2|2)` base of Erratum 4a (`e₃ • e₃ = e₀, e₃ • e₁ = -e₂`). -/
def err4Const (K : Type*) [Field K] (i j k : Fin 4) : K :=
  if i = 3 ∧ j = 3 ∧ k = 0 then 1 else if i = 3 ∧ j = 1 ∧ k = 2 then -1 else 0

variable {K B : Type*} [Field K] [AddCommGroup B] [Module K B]

/-- The paper's literal System `\eqref{eq:claim4}` for an odd double extension of an even
pseudo-Euclidean Novikov superalgebra: omits both the Koszul sign `(-1)^|u|` in
`D(u • v) = u • D(v)` and the condition `b₀ ∈ ker ξ*`. -/
structure IsOddAdmissibleEvenLiteral (ℬ : ZMod 2 → Submodule K B) (form : LinearMap.BilinForm K B)
    (mul : B →ₗ[K] B →ₗ[K] B) (D ξ : B →ₗ[K] B) (b₀ c₀ : B) : Prop where
  skew_D : IsSuperSkewEnd ℬ form 1 D
  hom_ξ : TauCeti.LinearMap.IsHomogeneous ξ ℬ ℬ 1
  b₀_mem : b₀ ∈ ℬ 0
  c₀_mem : c₀ ∈ ℬ 0
  ξ_mul : ∀ u v : B, ξ (mul u v) = 0
  mul_ξ_left : ∀ u v : B, mul (ξ u) v = 0
  mul_D_left : ∀ u v : B, mul (D u) v = 0
  mul_ξ_comm : ∀ ⦃i j : ZMod 2⦄ ⦃u v : B⦄, u ∈ ℬ i → v ∈ ℬ j →
    mul u (ξ v) = koszulSign i j • mul v (ξ u)
  D_mul_literal : ∀ u v : B, D (mul u v) = mul u (D v)
  D_comp_ξ : ∀ ⦃i : ZMod 2⦄ ⦃u : B⦄, u ∈ ℬ i → D (ξ u) = koszulSign i 1 • mul u b₀
  ξ_sq : ξ.comp ξ = 0
  form_ξ_ξ : ∀ u v : B, form (ξ u) (ξ v) = 0
  ξ_comp_D : ξ.comp D = 0
  D_sq : D.comp D = 0
  leftMul_b₀ : ∀ v : B, mul b₀ v = 0
  rightMul_c₀ : ∀ u : B, mul u c₀ = 0
  ξ_b₀ : ξ b₀ = 0
  D_b₀ : D b₀ = 0
  form_ξ_c₀ : ∀ u : B, form (ξ u) c₀ = 0
  D_c₀ : D c₀ = 0
  form_b₀_c₀ : form b₀ c₀ = 0
  form_b₀_b₀ : form b₀ b₀ = 0

private lemma err4_coordForm_apply (x y : Fin 4 → K) :
    coordForm (err4Matrix K) x y = x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2 := by
  rw [coordForm_apply]
  simp only [Fin.sum_univ_four, err4Matrix, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

private lemma err4_coordMul_apply (x y : Fin 4 → K) :
    coordMul (err4Const K) x y = ![x 3 * y 3, 0, -(x 3 * y 1), 0] := by
  ext k; fin_cases k <;> simp [coordMul_apply, Fin.sum_univ_four, err4Const]

private lemma isPseudoEuclideanSuperspace_err4Form :
    IsPseudoEuclideanSuperspace (coordGrading (K := K) err4Par) 0 (coordForm (err4Matrix K)) :=
  isPseudoEuclideanSuperspace_coordForm_of_matrix err4Par 0 (err4Matrix K)
    (fun i j h ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [err4Par, err4Matrix, show (1 : ZMod 2) + 1 = 0 by decide] at h ⊢)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [err4Par, err4Matrix])
    (fun x hx ↦ funext fun k ↦ by
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
      simp only [Fin.sum_univ_four, err4Matrix, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, zero_mul, one_mul, neg_mul, zero_add, add_zero, neg_eq_zero]
        at h0 h1 h2 h3
      fin_cases k <;> assumption)

private lemma isPseudoEuclideanNovikovSuper_err4 :
    let _ := decompositionCoordGrading (K := K) err4Par
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) err4Par) 0
      (coordForm (err4Matrix K)) (coordMul (err4Const K)) := by
  let ℬ := coordGrading (K := K) err4Par
  let _ := decompositionCoordGrading (K := K) err4Par
  have hhom : IsHomogeneousBilinearMap ℬ 0 (coordMul (err4Const K)) := fun a b x y hx hy ↦
    mem_coordGrading_iff.mpr fun k hk ↦ by
      rw [err4_coordMul_apply]
      rcases eq_zero_or_eq_one a with rfl | rfl <;> rcases eq_zero_or_eq_one b with rfl | rfl
      · fin_cases k <;> simp [mem_coordGrading_iff.mp hx 3 (by decide)]
      · fin_cases k <;> simp [mem_coordGrading_iff.mp hx 3 (by decide)]
      · fin_cases k <;> simp [err4Par, mem_coordGrading_iff.mp hy 3 (by decide)] at hk ⊢
      · fin_cases k <;> simp [err4Par, mem_coordGrading_iff.mp hy 1 (by decide),
          show (1 : ZMod 2) + 1 + 0 = 0 by decide] at hk ⊢
  have htripleL : ∀ u v w : Fin 4 → K,
      coordMul (err4Const K) (coordMul (err4Const K) u v) w = 0 := fun u v w ↦ by
    rw [err4_coordMul_apply, err4_coordMul_apply]; ext k; fin_cases k <;> simp
  have htripleR : ∀ u v w : Fin 4 → K,
      coordMul (err4Const K) u (coordMul (err4Const K) v w) = 0 := fun u v w ↦ by
    rw [err4_coordMul_apply, err4_coordMul_apply]; ext k; fin_cases k <;> simp
  refine (isPseudoEuclideanNovikovSuper_iff ℬ).mpr ⟨isPseudoEuclideanSuperspace_err4Form,
    (isNovikovSuper_iff ℬ).mpr
      ⟨(isLeftSymmSuper_iff ℬ).mpr ⟨hhom, fun _ _ u v _ _ w ↦ by
          simp [LinearMap.mulAssociator_apply, htripleL, htripleR]⟩,
       (isRSuper_iff ℬ).mpr ⟨hhom, fun _ _ u v _ _ w ↦ by simp [htripleL]⟩⟩,
    (isLeftMulSkew_iff ℬ).mpr fun a b u v hu hv w ↦ by
      rw [err4_coordForm_apply, err4_coordForm_apply, err4_coordMul_apply, err4_coordMul_apply]
      rcases eq_zero_or_eq_one a with rfl | rfl
      · simp [mem_coordGrading_iff.mp hu 3 (by decide)]
      · rcases eq_zero_or_eq_one b with rfl | rfl
        · simp [mem_coordGrading_iff.mp hv 3 (by decide)]; ring
        · simp [mem_coordGrading_iff.mp hv 1 (by decide)]; ring⟩

/-- **Erratum 4a (Lemma `\ref{Lemma4}` and Theorem `\ref{double-ex2}`, missing Koszul sign):**
On the 4-dimensional `(2|2)` even pseudo-Euclidean Novikov superalgebra with `e₃ • e₃ = e₀` and
`e₃ • e₁ = -e₂`, the odd skew map `D(e₀) = e₂, D(e₃) = -e₁` with `ξ = 0, b₀ = c₀ = 0` satisfies the
paper's entire literal System `\eqref{eq:claim4}`, yet fails both `IsAlmostSemiDirectContext` and
`IsPseudoEuclideanNovikovSuper` for `oddDoubleExtEvenMul`. -/
theorem erratum_lemma4_sign_counterexample [CharZero K] :
    let ℬ := coordGrading (K := K) err4Par
    let _ := decompositionCoordGrading (K := K) err4Par
    let _ := decompositionCentralExtGrading ℬ 1
    let _ := decompositionDoubleExtGrading ℬ 1 1
    let form := coordForm (err4Matrix K)
    let mul := coordMul (err4Const K)
    ∃ D : (Fin 4 → K) →ₗ[K] (Fin 4 → K),
      IsPseudoEuclideanNovikovSuper ℬ 0 form mul ∧
      IsOddAdmissibleEvenLiteral ℬ form mul D 0 0 0 ∧
      ¬ IsAlmostSemiDirectContext (centralExtGrading ℬ 1) 1
          (centralExtMul mul (oddCentralForm ℬ form 0))
          (oddDoubleExtEvenTildeD form D 0) (oddDoubleExtEvenTildeXi form 0 0) (0, 0) 0 ∧
      ¬ IsPseudoEuclideanNovikovSuper (doubleExtGrading ℬ 1 1) 0 (doubleExtForm form 1 1)
          (oddDoubleExtEvenMul ℬ form mul D 0 0 0) := by
  let ℬ := coordGrading (K := K) err4Par
  let _ := decompositionCoordGrading (K := K) err4Par
  let _ := decompositionCentralExtGrading ℬ 1
  let _ := decompositionDoubleExtGrading ℬ 1 1
  let form := coordForm (err4Matrix K)
  let mul := coordMul (err4Const K)
  let D : (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
    { toFun := fun x ↦ ![0, -x 3, x 0, 0]
      map_add' := fun _ _ ↦ funext fun k ↦ by fin_cases k <;> simp [add_comm]
      map_smul' := fun _ _ ↦ funext fun k ↦ by fin_cases k <;> simp }
  have hD_hom : TauCeti.LinearMap.IsHomogeneous D ℬ ℬ 1 :=
    TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ mem_coordGrading_iff.mpr fun k hk ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl
      · fin_cases k <;> simp [D, err4Par, mem_coordGrading_iff.mp hx 3 (by decide)] at hk ⊢
      · fin_cases k <;> simp [D, err4Par, show (1 : ZMod 2) + 1 = 0 by decide,
          mem_coordGrading_iff.mp hx 0 (by decide)] at hk ⊢
  have hD_skew : IsSuperSkewEnd ℬ form 1 D :=
    isSuperSkewEnd_iff.mpr ⟨hD_hom, fun a u hu v ↦ by
      rw [err4_coordForm_apply, err4_coordForm_apply]
      rcases eq_zero_or_eq_one a with rfl | rfl
      · simp [D, mem_coordGrading_iff.mp hu 2 (by decide), mem_coordGrading_iff.mp hu 3 (by decide)]
      · simp [D, mem_coordGrading_iff.mp hu 0 (by decide),
          mem_coordGrading_iff.mp hu 1 (by decide)]⟩
  have hLit : IsOddAdmissibleEvenLiteral ℬ form mul D 0 0 0 :=
    { skew_D := hD_skew
      hom_ξ := TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ _ ↦ zero_mem _
      b₀_mem := zero_mem _, c₀_mem := zero_mem _
      ξ_mul := fun _ _ ↦ rfl, mul_ξ_left := fun _ _ ↦ by simp
      mul_D_left := fun u v ↦ by rw [err4_coordMul_apply]; ext k; fin_cases k <;> simp [D]
      mul_ξ_comm := fun _ _ _ _ _ _ ↦ by simp
      D_mul_literal := fun u v ↦ by
        rw [err4_coordMul_apply, err4_coordMul_apply]; ext k; fin_cases k <;> simp [D]
      D_comp_ξ := fun _ _ _ ↦ by simp, ξ_sq := rfl, form_ξ_ξ := fun _ _ ↦ by simp
      ξ_comp_D := rfl, D_sq := LinearMap.ext fun x ↦ funext fun k ↦ by fin_cases k <;> simp [D]
      leftMul_b₀ := fun _ ↦ by simp, rightMul_c₀ := fun _ ↦ by simp
      ξ_b₀ := rfl, D_b₀ := map_zero D, form_ξ_c₀ := fun _ ↦ by simp, D_c₀ := map_zero D
      form_b₀_c₀ := by simp, form_b₀_b₀ := by simp }
  have hPN := isPseudoEuclideanNovikovSuper_err4 (K := K)
  have hNotCtx : ¬ IsAlmostSemiDirectContext (centralExtGrading ℬ 1) 1
      (centralExtMul mul (oddCentralForm ℬ form 0))
      (oddDoubleExtEvenTildeD form D 0) (oddDoubleExtEvenTildeXi form 0 0) (0, 0) 0 := fun hCtx ↦ by
    have hAdm := (lemma4_oddSemiDirectEven_iff hPN hD_skew hLit.hom_ξ (zero_mem _)
      (zero_mem _)).mp hCtx
    have hdm := hAdm.D_mul (i := 1) (u := Pi.single 3 1)
      (pi_single_mem_coordGrading_of_eq (show err4Par 3 = 1 by decide) 1) (Pi.single 3 1)
    exact one_ne_neg_one_err (by simpa [err4_coordMul_apply, err4Const, D] using congrFun hdm 2)
  have hNotPN : ¬ IsPseudoEuclideanNovikovSuper (doubleExtGrading ℬ 1 1) 0 (doubleExtForm form 1 1)
      (oddDoubleExtEvenMul ℬ form mul D 0 0 0) := fun hPN' ↦ by
    have hLs := (doubleExt_isLeftLeibniz_and_isL_of_pseudoEuclideanNovikov hPN').2
    let f₃ : Fin 4 → K := Pi.single 3 1
    have hf₃ : f₃ ∈ ℬ 1 := pi_single_mem_coordGrading_of_eq (show err4Par 3 = 1 by decide) 1
    have hL := ((isLSuper_iff _).mp hLs).2 1 1 doubleExtD (doubleExtInlB f₃)
      (doubleExtD_mem ℬ 1 1) (doubleExtInlB_mem hf₃) (doubleExtInlB f₃)
    have hc := congrFun (congrArg (fun p : K × (Fin 4 → K) × K ↦ p.2.1) hL) 2
    exact one_ne_neg_one_err (by
      simpa [oddDoubleExtEvenMul_apply, doubleExtD_def, doubleExtInlB_def, mul,
        err4_coordMul_apply, err4Const, D, f₃] using hc)
  exact ⟨D, hPN, hLit, hNotCtx, hNotPN⟩

/-- **Erratum 4b (Lemma `\ref{Lemma4}` and Theorem `\ref{double-ex2}`, missing `b₀ ∈ ker ξ*`):**
On the 4-dimensional `(2|2)` trivial even pseudo-Euclidean Novikov superalgebra, the datum
`D = 0`, `ξ(e₃) = e₁`, `b₀ = e₀`, `c₀ = 0` satisfies the paper's entire literal System
`\eqref{eq:claim4}`, yet `b₀ ∉ ker ξ*`, so it fails both `IsAlmostSemiDirectContext` and
`IsPseudoEuclideanNovikovSuper` for `oddDoubleExtEvenMul`. -/
theorem erratum_lemma4_ker_counterexample [CharZero K] :
    let ℬ := coordGrading (K := K) err4Par
    let _ := decompositionCoordGrading (K := K) err4Par
    let _ := decompositionCentralExtGrading ℬ 1
    let _ := decompositionDoubleExtGrading ℬ 1 1
    let form := coordForm (err4Matrix K)
    let mul : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) := 0
    ∃ (ξ : (Fin 4 → K) →ₗ[K] (Fin 4 → K)) (b₀ : Fin 4 → K),
      IsPseudoEuclideanNovikovSuper ℬ 0 form mul ∧
      IsOddAdmissibleEvenLiteral ℬ form mul 0 ξ b₀ 0 ∧
      ¬ IsAlmostSemiDirectContext (centralExtGrading ℬ 1) 1
          (centralExtMul mul (oddCentralForm ℬ form ξ))
          (oddDoubleExtEvenTildeD form 0 b₀) (oddDoubleExtEvenTildeXi form ξ 0) (b₀, 0) 0 ∧
      ¬ IsPseudoEuclideanNovikovSuper (doubleExtGrading ℬ 1 1) 0 (doubleExtForm form 1 1)
          (oddDoubleExtEvenMul ℬ form mul 0 ξ b₀ 0) := by
  let ℬ := coordGrading (K := K) err4Par
  let _ := decompositionCoordGrading (K := K) err4Par
  let _ := decompositionCentralExtGrading ℬ 1
  let _ := decompositionDoubleExtGrading ℬ 1 1
  let form := coordForm (err4Matrix K)
  let mul : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) := 0
  let ξ : (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
    { toFun := fun x ↦ ![0, x 3, 0, 0]
      map_add' := fun _ _ ↦ funext fun k ↦ by fin_cases k <;> simp
      map_smul' := fun _ _ ↦ funext fun k ↦ by fin_cases k <;> simp }
  let b₀ : Fin 4 → K := Pi.single 0 1
  have hhom0 : IsHomogeneousBilinearMap ℬ 0 mul := fun _ _ _ _ _ _ ↦ zero_mem _
  have hPN : IsPseudoEuclideanNovikovSuper ℬ 0 form mul :=
    (isPseudoEuclideanNovikovSuper_iff ℬ).mpr ⟨isPseudoEuclideanSuperspace_err4Form,
      (isNovikovSuper_iff ℬ).mpr
        ⟨(isLeftSymmSuper_iff ℬ).mpr ⟨hhom0, fun _ _ _ _ _ _ _ ↦ by simp [mul]⟩,
         (isRSuper_iff ℬ).mpr ⟨hhom0, fun _ _ _ _ _ _ _ ↦ by simp [mul]⟩⟩,
      (isLeftMulSkew_iff ℬ).mpr fun _ _ _ _ _ _ _ ↦ by simp [mul]⟩
  have hξ_hom : TauCeti.LinearMap.IsHomogeneous ξ ℬ ℬ 1 :=
    TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ mem_coordGrading_iff.mpr fun k hk ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl
      · fin_cases k <;> simp [ξ, err4Par, mem_coordGrading_iff.mp hx 3 (by decide)] at hk ⊢
      · fin_cases k <;> simp [ξ, err4Par, show (1 : ZMod 2) + 1 = 0 by decide] at hk ⊢
  have hb₀ : b₀ ∈ ℬ 0 := pi_single_mem_coordGrading_of_eq (show err4Par 0 = 0 by decide) 1
  have hD_skew : IsSuperSkewEnd ℬ form 1 (0 : (Fin 4 → K) →ₗ[K] (Fin 4 → K)) :=
    isSuperSkewEnd_iff.mpr ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ _ ↦ zero_mem _,
      fun _ _ _ _ ↦ by simp⟩
  have hLit : IsOddAdmissibleEvenLiteral ℬ form mul 0 ξ b₀ 0 :=
    { skew_D := hD_skew, hom_ξ := hξ_hom, b₀_mem := hb₀, c₀_mem := zero_mem _
      ξ_mul := fun _ _ ↦ by simp [mul], mul_ξ_left := fun _ _ ↦ rfl, mul_D_left := fun _ _ ↦ rfl
      mul_ξ_comm := fun _ _ _ _ _ _ ↦ by simp [mul], D_mul_literal := fun _ _ ↦ rfl
      D_comp_ξ := fun _ _ _ ↦ by simp [mul]
      ξ_sq := LinearMap.ext fun x ↦ funext fun k ↦ by fin_cases k <;> simp [ξ]
      form_ξ_ξ := fun u v ↦ by rw [err4_coordForm_apply]; simp [ξ]
      ξ_comp_D := LinearMap.comp_zero ξ, D_sq := rfl, leftMul_b₀ := fun _ ↦ rfl
      rightMul_c₀ := fun _ ↦ rfl, ξ_b₀ := funext fun k ↦ by fin_cases k <;> simp [ξ, b₀]
      D_b₀ := rfl, form_ξ_c₀ := fun _ ↦ by simp, D_c₀ := rfl, form_b₀_c₀ := by simp
      form_b₀_b₀ := by rw [err4_coordForm_apply]; simp [b₀] }
  have hNotCtx : ¬ IsAlmostSemiDirectContext (centralExtGrading ℬ 1) 1
      (centralExtMul mul (oddCentralForm ℬ form ξ))
      (oddDoubleExtEvenTildeD form 0 b₀) (oddDoubleExtEvenTildeXi form ξ 0) (b₀, 0) 0 := by
    intro hCtx
    have hfb := ((lemma4_oddSemiDirectEven_iff hPN hD_skew hξ_hom hb₀
      (zero_mem _)).mp hCtx).form_ξ_b₀ (Pi.single 3 1)
    rw [err4_coordForm_apply] at hfb; simp [ξ, b₀] at hfb
  have hNotPN : ¬ IsPseudoEuclideanNovikovSuper (doubleExtGrading ℬ 1 1) 0 (doubleExtForm form 1 1)
      (oddDoubleExtEvenMul ℬ form mul 0 ξ b₀ 0) := fun hPN' ↦ by
    have hLs := (doubleExt_isLeftLeibniz_and_isL_of_pseudoEuclideanNovikov hPN').2
    let f₃ : Fin 4 → K := Pi.single 3 1
    have hf₃ : f₃ ∈ ℬ 1 := pi_single_mem_coordGrading_of_eq (show err4Par 3 = 1 by decide) 1
    have hL := ((isLSuper_iff _).mp hLs).2 1 1 doubleExtD (doubleExtInlB f₃)
      (doubleExtD_mem ℬ 1 1) (doubleExtInlB_mem hf₃) doubleExtD
    rw [oddDoubleExtEvenMul_inlB_d, oddDoubleExtEvenMul_d_d] at hL
    have hLHS : oddDoubleExtEvenMul ℬ form mul 0 ξ b₀ 0 doubleExtD (0, ξ f₃, form 0 f₃) =
        (0, 0, -form b₀ (ξ f₃)) := by
      ext <;> simp [oddDoubleExtEvenMul_apply, doubleExtD_def, mul]
    have hRHS : oddDoubleExtEvenMul ℬ form mul 0 ξ b₀ 0 (doubleExtInlB f₃) (doubleExtInlB b₀) =
        (0, 0, -form (ξ f₃) b₀) := by
      have hpar_b₀ : parityInvolution ℬ b₀ = b₀ := parityInvolution_of_mem_zero ℬ hb₀
      ext <;> simp [oddDoubleExtEvenMul_apply, doubleExtInlB_def, mul, hpar_b₀]
    rw [hLHS, hRHS] at hL
    have hc := congrArg (fun p : K × (Fin 4 → K) × K ↦ p.2.2) hL
    rw [err4_coordForm_apply, err4_coordForm_apply] at hc
    exact neg_one_ne_one_err (by simpa [ξ, b₀, f₃] using hc)
  exact ⟨ξ, b₀, hPN, hLit, hNotCtx, hNotPN⟩

end Erratum4

/-! ### Erratum 5: Lemma `\ref{Lemma6}`, Theorem `\ref{double-ex4}`, Theorem `\ref{central1}` -/

section Erratum5

/-- Parity assignment `(0,0,0,0,0,1,1,1,1,1)` on `Fin 10 → K` for Erratum 5a. -/
def err5Par : Fin 10 → ZMod 2 := fun i ↦ if i.val < 5 then 0 else 1

/-- Standard odd bilinear form on `(5|5)` pairing `e_i` with `f_i` (`i < 5`) for Erratum 5a. -/
def err5Form (K : Type*) [Field K] : LinearMap.BilinForm K (Fin 10 → K) :=
  LinearMap.mk₂ K
    (fun x y ↦ x 0 * y 5 + x 5 * y 0 + x 1 * y 6 + x 6 * y 1 +
      x 2 * y 7 + x 7 * y 2 + x 3 * y 8 + x 8 * y 3 + x 4 * y 9 + x 9 * y 4)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Odd pseudo-Euclidean Novikov multiplication on `(5|5)` (`f₄ • e₀ = f₁, f₄ • e₁ = -f₀,
f₄ • f₂ = e₃, f₄ • f₃ = e₂`) for Erratum 5a. -/
def err5Mul (K : Type*) [Field K] :
    (Fin 10 → K) →ₗ[K] (Fin 10 → K) →ₗ[K] (Fin 10 → K) :=
  LinearMap.mk₂ K
    (fun x y k ↦
      if k = 2 then x 9 * y 8 else if k = 3 then x 9 * y 7
      else if k = 5 then -(x 9 * y 1) else if k = 6 then x 9 * y 0 else 0)
    (fun _ _ _ ↦ funext fun k ↦ by fin_cases k <;> simp <;> ring)
    (fun _ _ _ ↦ funext fun k ↦ by fin_cases k <;> simp <;> ring)
    (fun _ _ _ ↦ funext fun k ↦ by fin_cases k <;> simp <;> ring)
    (fun _ _ _ ↦ funext fun k ↦ by fin_cases k <;> simp <;> ring)

/-- Odd skew-symmetric map `D(e₀) = f₂, D(e₂) = -f₀, D(f₁) = e₃, D(f₃) = e₁` on `(5|5)` for
Erratum 5a. -/
def err5D (K : Type*) [Field K] : (Fin 10 → K) →ₗ[K] (Fin 10 → K) where
  toFun x k :=
    if k = 1 then x 8 else if k = 3 then x 6 else if k = 5 then -x 2 else if k = 7 then x 0 else 0
  map_add' _ _ := funext fun k ↦ by fin_cases k <;> simp [add_comm]
  map_smul' _ _ := funext fun k ↦ by fin_cases k <;> simp

variable {K B : Type*} [Field K] [AddCommGroup B] [Module K B]

/-- The paper's literal System `\eqref{eq:claim6}` for an odd double extension of an odd
pseudo-Euclidean Novikov superalgebra: omits the Koszul sign `(-1)^|u|` in
`D(u • v) = u • D(v)`. -/
structure IsOddAdmissibleOddLiteral (ℬ : ZMod 2 → Submodule K B) (form : LinearMap.BilinForm K B)
    (mul : B →ₗ[K] B →ₗ[K] B) (D ξ : B →ₗ[K] B) (b₀ c₀ : B) : Prop where
  skew_D : IsSuperSkewEnd ℬ form 1 D
  hom_ξ : TauCeti.LinearMap.IsHomogeneous ξ ℬ ℬ 1
  b₀_mem : b₀ ∈ ℬ 0
  c₀_mem : c₀ ∈ ℬ 0
  ξ_mul : ∀ u v : B, ξ (mul u v) = 0
  mul_ξ_left : ∀ u v : B, mul (ξ u) v = 0
  mul_D_left : ∀ u v : B, mul (D u) v = 0
  mul_ξ_comm : ∀ ⦃i j : ZMod 2⦄ ⦃u v : B⦄, u ∈ ℬ i → v ∈ ℬ j →
    mul u (ξ v) = koszulSign i j • mul v (ξ u)
  D_mul_literal : ∀ u v : B, D (mul u v) = mul u (D v)
  D_comp_ξ : ∀ ⦃i : ZMod 2⦄ ⦃u : B⦄, u ∈ ℬ i → D (ξ u) = koszulSign i 1 • mul u b₀
  ξ_sq : ξ.comp ξ = 0
  D_sq : D.comp D = 0
  form_ξ_ξ : ∀ u v : B, form (ξ u) (ξ v) = 0
  ξ_comp_D : ξ.comp D = 0
  leftMul_b₀ : ∀ v : B, mul b₀ v = 0
  rightMul_c₀ : ∀ u : B, mul u c₀ = 0
  ξ_b₀ : ξ b₀ = 0
  form_ξ_b₀ : ∀ u : B, form (ξ u) b₀ = 0
  D_b₀ : D b₀ = 0
  form_ξ_c₀ : ∀ u : B, form (ξ u) c₀ = 0
  D_c₀ : D c₀ = 0

private lemma isPseudoEuclideanNovikovSuper_err5 :
    let _ := decompositionCoordGrading (K := K) err5Par
    IsPseudoEuclideanNovikovSuper (coordGrading (K := K) err5Par) 1 (err5Form K) (err5Mul K) := by
  let ℬ := coordGrading (K := K) err5Par
  let _ := decompositionCoordGrading (K := K) err5Par
  have hH : IsHomogeneousForm ℬ 1 (err5Form K) :=
    isHomogeneousForm_iff.mpr fun a b x y hx hy hab ↦ by
      have hx' := mem_coordGrading_iff.mp hx; have hy' := mem_coordGrading_iff.mp hy
      rcases eq_zero_or_eq_one a with rfl | rfl <;> rcases eq_zero_or_eq_one b with rfl | rfl
      · simp [err5Form, hx' 5 (by decide), hx' 6 (by decide), hx' 7 (by decide), hx' 8 (by decide),
          hx' 9 (by decide), hy' 5 (by decide), hy' 6 (by decide), hy' 7 (by decide),
          hy' 8 (by decide), hy' 9 (by decide)]
      · exact absurd rfl hab
      · exact absurd (by decide : (1 : ZMod 2) + 0 = 1) hab
      · simp [err5Form, hx' 0 (by decide), hx' 1 (by decide), hx' 2 (by decide), hx' 3 (by decide),
          hx' 4 (by decide), hy' 0 (by decide), hy' 1 (by decide), hy' 2 (by decide),
          hy' 3 (by decide), hy' 4 (by decide)]
  have hS : IsSuperSymmForm ℬ (err5Form K) :=
    isSuperSymmForm_iff.mpr fun a b x y hx hy ↦ by
      rcases eq_zero_or_eq_one a with rfl | rfl <;> rcases eq_zero_or_eq_one b with rfl | rfl
      · rw [isHomogeneousForm_iff.mp hH 0 0 y x hy hx (by decide),
          isHomogeneousForm_iff.mp hH 0 0 x y hx hy (by decide), smul_zero]
      · simp only [err5Form, LinearMap.mk₂_apply, koszulSign_zero_left, one_smul]; ring
      · simp only [err5Form, LinearMap.mk₂_apply, koszulSign_zero_right, one_smul]; ring
      · rw [isHomogeneousForm_iff.mp hH 1 1 y x hy hx (by decide),
          isHomogeneousForm_iff.mp hH 1 1 x y hx hy (by decide), smul_zero]
  have hPE : IsPseudoEuclideanSuperspace ℬ 1 (err5Form K) :=
    isPseudoEuclideanSuperspace_iff.mpr ⟨hH, hS, (nondegenerate_iff_separatingRight hH hS).mpr
      fun x hx ↦ funext fun k ↦ by
        fin_cases k <;> first
          | simpa [err5Form] using hx (Pi.single 5 1) | simpa [err5Form] using hx (Pi.single 6 1)
          | simpa [err5Form] using hx (Pi.single 7 1) | simpa [err5Form] using hx (Pi.single 8 1)
          | simpa [err5Form] using hx (Pi.single 9 1) | simpa [err5Form] using hx (Pi.single 0 1)
          | simpa [err5Form] using hx (Pi.single 1 1) | simpa [err5Form] using hx (Pi.single 2 1)
          | simpa [err5Form] using hx (Pi.single 3 1) | simpa [err5Form] using hx (Pi.single 4 1)⟩
  have hmul_hom : IsHomogeneousBilinearMap ℬ 0 (err5Mul K) := fun a b x y hx hy ↦
    mem_coordGrading_iff.mpr fun k hk ↦ by
      rcases eq_zero_or_eq_one a with rfl | rfl <;> rcases eq_zero_or_eq_one b with rfl | rfl
      · fin_cases k <;> simp [err5Mul, mem_coordGrading_iff.mp hx 9 (by decide)]
      · fin_cases k <;> simp [err5Mul, mem_coordGrading_iff.mp hx 9 (by decide)]
      · fin_cases k <;> simp [err5Mul, err5Par, mem_coordGrading_iff.mp hy 7 (by decide),
          mem_coordGrading_iff.mp hy 8 (by decide)] at hk ⊢
      · fin_cases k <;> simp [err5Mul, err5Par, mem_coordGrading_iff.mp hy 0 (by decide),
          mem_coordGrading_iff.mp hy 1 (by decide), show (1 : ZMod 2) + 1 + 0 = 0 by decide] at hk ⊢
  have htripleL : ∀ u v w : Fin 10 → K, err5Mul K (err5Mul K u v) w = 0 := fun u v w ↦
    funext fun k ↦ by fin_cases k <;> simp [err5Mul]
  have htripleR : ∀ u v w : Fin 10 → K, err5Mul K u (err5Mul K v w) = 0 := fun u v w ↦
    funext fun k ↦ by fin_cases k <;> simp [err5Mul]
  refine (isPseudoEuclideanNovikovSuper_iff ℬ).mpr ⟨hPE,
    (isNovikovSuper_iff ℬ).mpr
      ⟨(isLeftSymmSuper_iff ℬ).mpr ⟨hmul_hom, fun _ _ u v _ _ w ↦ by
          simp [LinearMap.mulAssociator_apply, htripleL, htripleR]⟩,
       (isRSuper_iff ℬ).mpr ⟨hmul_hom, fun _ _ u v _ _ w ↦ by simp [htripleL]⟩⟩,
    (isLeftMulSkew_iff ℬ).mpr fun a b u v hu hv w ↦ by
      rcases eq_zero_or_eq_one a with rfl | rfl
      · simp [err5Form, err5Mul, mem_coordGrading_iff.mp hu 9 (by decide)]
      · rcases eq_zero_or_eq_one b with rfl | rfl
        · simp [err5Form, err5Mul, mem_coordGrading_iff.mp hv 7 (by decide),
            mem_coordGrading_iff.mp hv 8 (by decide)]; ring
        · simp [err5Form, err5Mul, mem_coordGrading_iff.mp hv 0 (by decide),
            mem_coordGrading_iff.mp hv 1 (by decide)]; ring⟩

/-- **Erratum 5a (Lemma `\ref{Lemma6}` and Theorem `\ref{double-ex4}`, missing Koszul sign):**
On the 10-dimensional `(5|5)` odd pseudo-Euclidean Novikov superalgebra with `f₄ • e₀ = f₁`,
`f₄ • e₁ = -f₀`, `f₄ • f₂ = e₃`, `f₄ • f₃ = e₂`, the odd skew map `D(e₀) = f₂, D(e₂) = -f₀,
D(f₁) = e₃, D(f₃) = e₁` with `ξ = 0, b₀ = c₀ = 0` satisfies the paper's entire literal System
`\eqref{eq:claim6}`, yet fails both `IsAlmostSemiDirectContext` and `IsPseudoEuclideanNovikovSuper`
for `oddDoubleExtOddMul` (for any central parameter `lam`). -/
theorem erratum_lemma6_sign_counterexample [CharZero K] (lam : K) :
    let ℬ := coordGrading (K := K) err5Par
    let _ := decompositionCoordGrading (K := K) err5Par
    let _ := decompositionCentralExtGrading ℬ 0
    let _ := decompositionDoubleExtGrading ℬ 1 0
    let form := err5Form K
    let mul := err5Mul K
    let D := err5D K
    IsPseudoEuclideanNovikovSuper ℬ 1 form mul ∧
      IsOddAdmissibleOddLiteral ℬ form mul D 0 0 0 ∧
      ¬ IsAlmostSemiDirectContext (centralExtGrading ℬ 0) 1
          (centralExtMul mul (oddCentralForm ℬ form 0))
          (oddDoubleExtOddTildeD form D 0) (oddDoubleExtOddTildeXi form 0 0) (0, lam) 0 ∧
      ¬ IsPseudoEuclideanNovikovSuper (doubleExtGrading ℬ 1 0) 1 (doubleExtForm form 1 0)
          (oddDoubleExtOddMul ℬ form mul D 0 0 0 lam) := by
  let ℬ := coordGrading (K := K) err5Par
  let _ := decompositionCoordGrading (K := K) err5Par
  let _ := decompositionCentralExtGrading ℬ 0
  let _ := decompositionDoubleExtGrading ℬ 1 0
  let form := err5Form K
  let mul := err5Mul K
  let D := err5D K
  have hPN := isPseudoEuclideanNovikovSuper_err5 (K := K)
  have hD_hom : TauCeti.LinearMap.IsHomogeneous D ℬ ℬ 1 :=
    TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ mem_coordGrading_iff.mpr fun k hk ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl
      · fin_cases k <;> simp [D, err5D, err5Par, mem_coordGrading_iff.mp hx 6 (by decide),
          mem_coordGrading_iff.mp hx 8 (by decide)] at hk ⊢
      · fin_cases k <;> simp [D, err5D, err5Par, mem_coordGrading_iff.mp hx 0 (by decide),
          mem_coordGrading_iff.mp hx 2 (by decide), show (1 : ZMod 2) + 1 = 0 by decide] at hk ⊢
  have hD_skew : IsSuperSkewEnd ℬ form 1 D :=
    isSuperSkewEnd_iff.mpr ⟨hD_hom, fun a u hu v ↦ by
      rcases eq_zero_or_eq_one a with rfl | rfl
      · simp [form, err5Form, D, err5D, mem_coordGrading_iff.mp hu 6 (by decide),
          mem_coordGrading_iff.mp hu 8 (by decide)]
      · simp [form, err5Form, D, err5D, mem_coordGrading_iff.mp hu 0 (by decide),
          mem_coordGrading_iff.mp hu 2 (by decide)]⟩
  have hLit : IsOddAdmissibleOddLiteral ℬ form mul D 0 0 0 :=
    { skew_D := hD_skew
      hom_ξ := TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ _ ↦ zero_mem _
      b₀_mem := zero_mem _, c₀_mem := zero_mem _, ξ_mul := fun _ _ ↦ rfl
      mul_ξ_left := fun _ _ ↦ by simp
      mul_D_left := fun u v ↦ funext fun k ↦ by fin_cases k <;> simp [mul, err5Mul, D, err5D]
      mul_ξ_comm := fun _ _ _ _ _ _ ↦ by simp
      D_mul_literal := fun u v ↦ funext fun k ↦ by fin_cases k <;> simp [mul, err5Mul, D, err5D]
      D_comp_ξ := fun _ _ _ ↦ by simp, ξ_sq := rfl
      D_sq := LinearMap.ext fun x ↦ funext fun k ↦ by fin_cases k <;> simp [D, err5D]
      form_ξ_ξ := fun _ _ ↦ by simp, ξ_comp_D := rfl, leftMul_b₀ := fun _ ↦ by simp
      rightMul_c₀ := fun _ ↦ by simp, ξ_b₀ := rfl, form_ξ_b₀ := fun _ ↦ by simp
      D_b₀ := map_zero D, form_ξ_c₀ := fun _ ↦ by simp, D_c₀ := map_zero D }
  have hNotCtx : ¬ IsAlmostSemiDirectContext (centralExtGrading ℬ 0) 1
      (centralExtMul mul (oddCentralForm ℬ form 0))
      (oddDoubleExtOddTildeD form D 0) (oddDoubleExtOddTildeXi form 0 0) (0, lam) 0 := fun hCtx ↦ by
    have hAdm := (lemma6_oddSemiDirectOdd_iff lam hPN hD_skew hLit.hom_ξ (zero_mem _)
      (zero_mem _)).mp hCtx
    have hdm := hAdm.D_mul (i := 1) (u := Pi.single 9 1)
      (pi_single_mem_coordGrading_of_eq (show err5Par 9 = 1 by decide) 1) (Pi.single 0 1)
    exact one_ne_neg_one_err (by simpa [err5Mul, D, err5D] using congrFun hdm 3)
  have hNotPN : ¬ IsPseudoEuclideanNovikovSuper (doubleExtGrading ℬ 1 0) 1 (doubleExtForm form 1 0)
      (oddDoubleExtOddMul ℬ form mul D 0 0 0 lam) := fun hPN' ↦ by
    have hLs := (doubleExt_isLeftLeibniz_and_isL_of_pseudoEuclideanNovikov hPN').2
    let f₄ : Fin 10 → K := Pi.single 9 1; let e₀ : Fin 10 → K := Pi.single 0 1
    have hf₄ : f₄ ∈ ℬ 1 := pi_single_mem_coordGrading_of_eq (show err5Par 9 = 1 by decide) 1
    have hL := ((isLSuper_iff _).mp hLs).2 1 1 doubleExtD (doubleExtInlB f₄)
      (doubleExtD_mem ℬ 1 0) (doubleExtInlB_mem hf₄) (doubleExtInlB e₀)
    have hc := congrFun (congrArg (fun p : K × (Fin 10 → K) × K ↦ p.2.1) hL) 3
    exact one_ne_neg_one_err (by
      simpa [oddDoubleExtOddMul_apply, doubleExtD_def, doubleExtInlB_def, mul, err5Mul, D, err5D,
        f₄, e₀] using hc)
  exact ⟨hPN, hLit, hNotCtx, hNotPN⟩

/-- **Erratum 5b (`Eq. \eqref{Produit4}`, Theorem `\ref{central1}`, and Corollary
`\ref{start-abel2}`):** The 2-dimensional odd pseudo-Euclidean Novikov superalgebra `A_2^2(1)` has
degenerate square `A • A`, satisfying all hypotheses of Theorem `\ref{central1}`, yet it is not
isomorphic to any even double extension or any `lam = 0` odd double extension of any 0-dimensional
base `B` (all such double extensions have identically zero multiplication). -/
theorem erratum_double_ex4_A22_counterexample :
    let 𝒜 := coordGrading (K := K) modelA2_2Par
    let _ := decompositionCoordGrading (K := K) modelA2_2Par
    IsPseudoEuclideanNovikovSuper 𝒜 1 modelA2_2Form (modelA2_2Mul 1) ∧
      prodSubmodule (modelA2_2Mul (K := K) 1) ⊓
        (modelA2_2Form (K := K)).orthogonal (prodSubmodule (modelA2_2Mul 1)) ≠ ⊥ ∧
      ∀ (B : Type*) [AddCommGroup B] [Module K B] [FiniteDimensional K B]
        (ℬ : ZMod 2 → Submodule K B) [DirectSum.Decomposition ℬ]
        (formB : LinearMap.BilinForm K B) (mulB : B →ₗ[K] B →ₗ[K] B)
        (D ξ : B →ₗ[K] B) (b₀ c₀ : B),
        Module.finrank K B + 2 = Module.finrank K (Fin 2 → K) →
          ¬ Nonempty (PseudoEuclideanIso 𝒜 (doubleExtGrading ℬ 0 1) (modelA2_2Mul 1)
              (evenDoubleExtMul formB mulB D ξ b₀) modelA2_2Form (doubleExtForm formB 0 1)) ∧
          ¬ Nonempty (PseudoEuclideanIso 𝒜 (doubleExtGrading ℬ 1 0) (modelA2_2Mul 1)
              (oddDoubleExtOddMul ℬ formB mulB D ξ b₀ c₀ 0) modelA2_2Form
              (doubleExtForm formB 1 0)) := by
  let 𝒜 := coordGrading (K := K) modelA2_2Par
  let _ := decompositionCoordGrading (K := K) modelA2_2Par
  refine ⟨isPseudoEuclideanNovikovSuper_modelA2_2 1,
    prodSubmodule_degenerate_modelA2_2 one_ne_zero, ?_⟩
  intro B _ _ _ ℬ _ formB mulB D ξ b₀ c₀ hdim
  have hfin2 : Module.finrank K (Fin 2 → K) = 2 := by simp
  have hB0 : Module.finrank K B = 0 := by omega
  have hSub : Subsingleton B := Module.finrank_zero_iff.mp hB0
  have hzero : ∀ b : B, b = 0 := fun b ↦ Subsingleton.elim b 0
  have hne : modelA2_2Mul (K := K) 1 (Pi.single 1 1) (Pi.single 1 1) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0
  constructor
  · rintro ⟨iso⟩
    have hm := iso.map_mul (Pi.single 1 1) (Pi.single 1 1)
    have hE0 : evenDoubleExtMul formB mulB D ξ b₀
        (iso.toLinearEquiv (Pi.single 1 1)) (iso.toLinearEquiv (Pi.single 1 1)) = 0 := by
      ext <;> simp [evenDoubleExtMul_apply, hzero]
    rw [hE0] at hm; exact hne (iso.toLinearEquiv.injective (by simpa using hm))
  · rintro ⟨iso⟩
    have hm := iso.map_mul (Pi.single 1 1) (Pi.single 1 1)
    have hO0 : oddDoubleExtOddMul ℬ formB mulB D ξ b₀ c₀ 0
        (iso.toLinearEquiv (Pi.single 1 1)) (iso.toLinearEquiv (Pi.single 1 1)) = 0 := by
      ext <;> simp [oddDoubleExtOddMul_apply, hzero]
    rw [hO0] at hm; exact hne (iso.toLinearEquiv.injective (by simpa using hm))

end Erratum5

/-! ### Erratum 6: Proposition `\ref{reduit}`(i) -/

section Erratum6

/-- Purely even parity assignment `(0, 0, 0, 0)` on `Fin 4 → K` for Erratum 6. -/
def err6Par : Fin 4 → ZMod 2 := ![0, 0, 0, 0]

/-- Symmetric Gram matrix `e₀^* ⊙ e₁^* + e₂^* ⊗ e₂^* + e₃^* ⊗ e₃^*` for Erratum 6. -/
def err6Matrix (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- Structure constants for Erratum 6 (`e₂ • e₃ = e₀, e₂ • e₁ = -e₃`). -/
def err6Const (K : Type*) [Field K] (i j k : Fin 4) : K :=
  if i = 2 ∧ j = 3 ∧ k = 0 then 1 else if i = 2 ∧ j = 1 ∧ k = 3 then -1 else 0

variable {K : Type*} [Field K]

private lemma err6_coordForm_apply (x y : Fin 4 → K) :
    coordForm (err6Matrix K) x y = x 0 * y 1 + x 1 * y 0 + x 2 * y 2 + x 3 * y 3 := by
  rw [coordForm_apply]
  simp only [Fin.sum_univ_four, err6Matrix, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

private lemma err6_coordMul_apply (x y : Fin 4 → K) :
    coordMul (err6Const K) x y = ![x 2 * y 3, 0, 0, -(x 2 * y 1)] := by
  ext k; fin_cases k <;> simp [coordMul_apply, Fin.sum_univ_four, err6Const]

/-- **Erratum 6 (Proposition `\ref{reduit}`(i)):** In the 4-dimensional purely even pseudo-Euclidean
Novikov superalgebra with `⟨e₀, e₁⟩ = ⟨e₂, e₂⟩ = ⟨e₃, e₃⟩ = 1` and `e₂ • e₃ = e₀`, `e₂ • e₁ = -e₃`,
the nonzero homogeneous element `e₀` lies in `(A • A) ∩ (A • A)⊥`, and `I = K e₀` is a totally
isotropic graded two-sided ideal, yet `I⊥` is NOT totally isotropic (`⟨e₂, e₂⟩ = 1 ≠ 0`). -/
theorem erratum_prop_reduit_counterexample [CharZero K] :
    let 𝒜 := coordGrading (K := K) err6Par
    let _ := decompositionCoordGrading (K := K) err6Par
    let B := coordForm (err6Matrix K)
    let mul := coordMul (err6Const K)
    let e : Fin 4 → K := Pi.single 0 1
    let I := Submodule.span K ({e} : Set (Fin 4 → K))
    IsPseudoEuclideanNovikovSuper 𝒜 0 B mul ∧ e ≠ 0 ∧ e ∈ 𝒜 0 ∧
      e ∈ prodSubmodule mul ⊓ B.orthogonal (prodSubmodule mul) ∧
      I ≤ B.orthogonal I ∧ IsGradedSubmodule 𝒜 I ∧ IsTwoSidedIdeal mul I ∧
      ¬ (B.orthogonal I ≤ B.orthogonal (B.orthogonal I)) := by
  let 𝒜 := coordGrading (K := K) err6Par
  let _ := decompositionCoordGrading (K := K) err6Par
  let B := coordForm (err6Matrix K); let mul := coordMul (err6Const K)
  let e : Fin 4 → K := Pi.single 0 1; let I := Submodule.span K ({e} : Set (Fin 4 → K))
  have hPE : IsPseudoEuclideanSuperspace 𝒜 0 B :=
    isPseudoEuclideanSuperspace_coordForm_of_matrix err6Par 0 (err6Matrix K)
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp [err6Par] at h)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [err6Par, err6Matrix])
      (fun x hx ↦ funext fun k ↦ by
        have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
        simp only [Fin.sum_univ_four, err6Matrix, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero] at h0 h1 h2 h3
        fin_cases k <;> assumption)
  have hA1 : ∀ x : Fin 4 → K, x ∈ 𝒜 1 → x = 0 := fun x hx ↦ funext fun k ↦ by
    fin_cases k <;> exact mem_coordGrading_iff.mp hx _ (by decide)
  have hhom : IsHomogeneousBilinearMap 𝒜 0 mul := fun a b x y hx hy ↦
    mem_coordGrading_iff.mpr fun k hk ↦ by
      rcases eq_zero_or_eq_one a with rfl | rfl <;> rcases eq_zero_or_eq_one b with rfl | rfl
      · fin_cases k <;> simp [err6Par] at hk
      · simp [hA1 y hy]
      · simp [hA1 x hx]
      · simp [hA1 x hx]
  have htripleL : ∀ u v w : Fin 4 → K, mul (mul u v) w = 0 := fun u v w ↦ by
    rw [err6_coordMul_apply, err6_coordMul_apply]; ext k; fin_cases k <;> simp
  have hPN : IsPseudoEuclideanNovikovSuper 𝒜 0 B mul :=
    (isPseudoEuclideanNovikovSuper_iff 𝒜).mpr ⟨hPE,
      (isNovikovSuper_iff 𝒜).mpr
        ⟨(isLeftSymmSuper_iff 𝒜).mpr ⟨hhom, fun a b u v hu hv w ↦ by
            simp only [LinearMap.mulAssociator_apply, htripleL, zero_sub, smul_neg]
            rcases eq_zero_or_eq_one a with rfl | rfl <;> rcases eq_zero_or_eq_one b with rfl | rfl
            · rw [err6_coordMul_apply, err6_coordMul_apply, err6_coordMul_apply,
                err6_coordMul_apply]
              ext k; fin_cases k <;> simp; ring
            · simp [hA1 v hv]
            · simp [hA1 u hu]
            · simp [hA1 u hu]⟩,
         (isRSuper_iff 𝒜).mpr ⟨hhom, fun _ _ u v _ _ w ↦ by simp [htripleL]⟩⟩,
      (isLeftMulSkew_iff 𝒜).mpr fun a b u v hu hv w ↦ by
        rcases eq_zero_or_eq_one a with rfl | rfl <;> rcases eq_zero_or_eq_one b with rfl | rfl
        · rw [err6_coordForm_apply, err6_coordForm_apply, err6_coordMul_apply, err6_coordMul_apply]
          simp; ring
        · simp [hA1 v hv]
        · simp [hA1 u hu]
        · simp [hA1 u hu]⟩
  have he_ne : e ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [e] at h0
  have he_hom : e ∈ 𝒜 0 := pi_single_mem_coordGrading_of_eq (show err6Par 0 = 0 by decide) 1
  have he_prod : e ∈ prodSubmodule mul := by
    have hm := mul_mem_prodSubmodule mul (Pi.single 2 1) (Pi.single 3 1)
    have heq : mul (Pi.single 2 1) (Pi.single 3 1) = e := by
      rw [err6_coordMul_apply]; ext k; fin_cases k <;> simp [e]
    rwa [heq] at hm
  have he_orth : e ∈ B.orthogonal (prodSubmodule mul) :=
    LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx ↦
      (prodSubmodule_le_iff (U := LinearMap.ker (B.flip e))).mpr
        (fun u v ↦ by
          rw [LinearMap.mem_ker, LinearMap.BilinForm.flip_apply,
            err6_coordForm_apply, err6_coordMul_apply]; simp [e]) hx
  have hpart := prop_reduit_part_i hPN he_hom ⟨he_prod, he_orth⟩
  refine ⟨hPN, he_ne, he_hom, ⟨he_prod, he_orth⟩, hpart.1, hpart.2.1, hpart.2.2.1, fun hIso ↦ ?_⟩
  have he₂_mem : Pi.single 2 (1 : K) ∈ B.orthogonal I :=
    LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      rw [map_smul, LinearMap.smul_apply, err6_coordForm_apply]; simp [e]
  have h22 : B (Pi.single 2 1) (Pi.single 2 1) = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff.mp (hIso he₂_mem)) (Pi.single 2 1) he₂_mem
  rw [err6_coordForm_apply] at h22; simp at h22

end Erratum6

/-! ### Erratum 7: Proposition `\ref{solutioneven}` -/

section Erratum7

/-- Purely odd parity assignment `(1, 1)` on `Fin 2 → K` for Erratum 7. -/
def err7Par : Fin 2 → ZMod 2 := ![1, 1]

/-- Standard symplectic Gram matrix on `(0|2)` for Erratum 7a. -/
def err7Matrix (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) K :=
  ![![0, 1], ![-1, 0]]

/-- Nilpotent endomorphism `x ↦ ![x 1, 0]` (`e₀ ↦ 0, e₁ ↦ e₀`) on `Fin 2 → K` for Errata 7–8. -/
def nilEnd2 (K : Type*) [Field K] : (Fin 2 → K) →ₗ[K] (Fin 2 → K) where
  toFun x := ![x 1, 0]
  map_add' _ _ := funext fun k ↦ by fin_cases k <;> simp
  map_smul' _ _ := funext fun k ↦ by fin_cases k <;> simp

variable {K : Type*} [Field K]

private lemma err7_coordForm_apply (x y : Fin 2 → K) :
    coordForm (err7Matrix K) x y = x 0 * y 1 - x 1 * y 0 := by
  rw [coordForm_apply]
  simp only [Fin.sum_univ_two, err7Matrix, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- **Erratum 7a (Proposition `\ref{solutioneven}`(i)):** On the 2-dimensional purely odd trivial
even pseudo-Euclidean superspace `(0|2)` with symplectic form `⟨e₀, e₁⟩ = 1 = -⟨e₁, e₀⟩`, the
nonzero nilpotent map `D(e₀) = 0, D(e₁) = e₀` is even admissible both with `ξ = 0` (yet is not
diagonalizable in any basis) and with `ξ = D ≠ 0` (refuting `D = 0`). -/
theorem erratum_solutioneven_part_i_counterexample :
    let ℬ := coordGrading (K := K) err7Par
    let _ := decompositionCoordGrading (K := K) err7Par
    let form := coordForm (err7Matrix K)
    let D := nilEnd2 K
    IsPseudoEuclideanSuperspace ℬ 0 form ∧ Module.finrank K (Fin 2 → K) = 2 ∧ D ≠ 0 ∧
      IsEvenAdmissible ℬ form 0 D 0 0 ∧
      (¬ ∃ (e : Module.Basis (Fin 2) K (Fin 2 → K)) (a : K),
        D (e 0) = a • e 0 ∧ D (e 1) = (-a) • e 1) ∧
      IsEvenAdmissible ℬ form 0 D D 0 := by
  let ℬ := coordGrading (K := K) err7Par
  let _ := decompositionCoordGrading (K := K) err7Par
  let form := coordForm (err7Matrix K); let D := nilEnd2 K
  have hPE : IsPseudoEuclideanSuperspace ℬ 0 form :=
    isPseudoEuclideanSuperspace_coordForm_of_matrix err7Par 0 (err7Matrix K)
      (fun i j h ↦ by
        fin_cases i <;> fin_cases j <;>
          simp [err7Par, show (1 : ZMod 2) + 1 = 0 by decide] at h)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [err7Par, err7Matrix])
      (fun x hx ↦ funext fun k ↦ by
        have h0 := hx 0; have h1 := hx 1
        simp only [Fin.sum_univ_two, err7Matrix, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_mul, one_mul, neg_mul, zero_add, add_zero, neg_eq_zero] at h0 h1
        fin_cases k <;> assumption)
  have hD_ne : D ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg (fun f : (Fin 2 → K) →ₗ[K] (Fin 2 → K) ↦ f (Pi.single 1 1)) h) 0
    simp [D, nilEnd2] at h0
  have hD_sq : D.comp D = 0 :=
    LinearMap.ext fun x ↦ funext fun k ↦ by fin_cases k <;> simp [D, nilEnd2]
  have hD_hom : TauCeti.LinearMap.IsHomogeneous D ℬ ℬ 0 :=
    TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ mem_coordGrading_iff.mpr fun k hk ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl
      · fin_cases k <;> simp [D, nilEnd2, mem_coordGrading_iff.mp hx 1 (by decide)]
      · fin_cases k <;> simp [err7Par] at hk
  have hD_skew : IsSuperSkewEnd ℬ form 0 D :=
    isSuperSkewEnd_iff.mpr ⟨hD_hom, fun _ u _ v ↦ by
      rw [err7_coordForm_apply, err7_coordForm_apply]; simp [D, nilEnd2]⟩
  have hAdm0 : IsEvenAdmissible ℬ form 0 D 0 0 :=
    { skew_D := hD_skew, hom_ξ := TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ _ ↦ zero_mem _
      b₀_mem := zero_mem _, ξ_mul := fun _ _ ↦ rfl, mul_ξ_left := fun _ _ ↦ rfl
      mul_D_left := fun _ _ ↦ rfl, mul_ξ_comm := fun _ _ _ _ _ _ ↦ by simp
      D_mul := fun _ _ ↦ by simp, D_comp_ξ := fun _ ↦ by simp, ξ_sq := rfl, ξ_comp_D := rfl
      leftMul_b₀ := fun _ ↦ rfl, ξ_b₀ := rfl }
  have hAdmD : IsEvenAdmissible ℬ form 0 D D 0 :=
    { skew_D := hD_skew, hom_ξ := hD_hom, b₀_mem := zero_mem _, ξ_mul := fun _ _ ↦ by simp
      mul_ξ_left := fun _ _ ↦ rfl, mul_D_left := fun _ _ ↦ rfl
      mul_ξ_comm := fun _ _ _ _ _ _ ↦ by simp, D_mul := fun _ _ ↦ by simp
      D_comp_ξ := fun u ↦ by
        simpa using congrArg (fun f : (Fin 2 → K) →ₗ[K] (Fin 2 → K) ↦ f u) hD_sq
      ξ_sq := hD_sq, ξ_comp_D := hD_sq, leftMul_b₀ := fun _ ↦ rfl, ξ_b₀ := map_zero D }
  have hNotDiag : ¬ ∃ (e : Module.Basis (Fin 2) K (Fin 2 → K)) (a : K),
      D (e 0) = a • e 0 ∧ D (e 1) = (-a) • e 1 := by
    rintro ⟨e, a, h0, h1⟩
    have hsq0 : D (D (e 0)) = 0 := by
      simpa using congrArg (fun f : (Fin 2 → K) →ₗ[K] (Fin 2 → K) ↦ f (e 0)) hD_sq
    rw [h0, map_smul, h0, smul_smul] at hsq0
    have ha0 : a = 0 := by
      rcases smul_eq_zero.mp hsq0 with ha2 | he0
      · exact mul_self_eq_zero.mp ha2
      · exact absurd he0 (e.ne_zero 0)
    simp only [ha0, zero_smul, neg_zero] at h0 h1
    exact hD_ne (e.ext fun i ↦ by fin_cases i <;> [exact h0; exact h1])
  exact ⟨hPE, by simp, hD_ne, hAdm0, hNotDiag, hAdmD⟩

/-- **Erratum 7b (Proposition `\ref{solutioneven}`(ii)):** On a 2-dimensional purely odd superspace
`(0|2)` (`coordGrading err7Par`), every even supersymmetric bilinear form is alternating
(`form v v = 0` for all `v`), so no even pseudo-Euclidean form can satisfy
`form (e 0) (e 0) = -1` (refuting `-e₁^* ⊗ e₁^* - e₂^* ⊗ e₂^*`). -/
theorem erratum_solutioneven_part_ii_counterexample [CharZero K] :
    ∀ (form : LinearMap.BilinForm K (Fin 2 → K)),
      IsSuperSymmForm (coordGrading (K := K) err7Par) form →
        (∀ v : Fin 2 → K, form v v = 0) ∧
        ¬ ∃ e : Module.Basis (Fin 2) K (Fin 2 → K),
          form (e 0) (e 0) = -1 ∧ form (e 1) (e 1) = -1 := by
  intro form hSymm
  have hzero : ∀ v : Fin 2 → K, form v v = 0 := fun v ↦ by
    have hv : v ∈ coordGrading (K := K) err7Par 1 := mem_coordGrading_iff.mpr fun k hk ↦ by
      fin_cases k <;> simp [err7Par] at hk
    exact eq_zero_of_eq_neg_err (by simpa using (isSuperSymmForm_iff.mp hSymm) 1 1 v v hv hv)
  refine ⟨hzero, ?_⟩
  rintro ⟨e, h0, _⟩
  rw [hzero (e 0)] at h0
  exact one_ne_zero (neg_eq_zero.mp h0.symm)

end Erratum7

/-! ### Erratum 8: Proposition `\ref{solutioneven1}`(ii) -/

section Erratum8

variable {K : Type*} [Field K]

/-- **Erratum 8 (Proposition `\ref{solutioneven1}`(ii)):** On the 2-dimensional `(1|1)` trivial odd
pseudo-Euclidean superspace (`modelA2_2Par`, `modelA2_2Form`), the nonzero odd nilpotent map
`D(e₀) = 0, D(e₁) = e₀` satisfies `IsOddAdmissibleOdd` both with `ξ = 0, b₀ = c₀ = 0` (refuting
`D = 0` in case `(iia)`) and with `ξ = D ≠ 0, b₀ = c₀ = 0` (refuting `D = 0` in case `(iic)`). -/
theorem erratum_solutioneven1_counterexample :
    let ℬ := coordGrading (K := K) modelA2_2Par
    let _ := decompositionCoordGrading (K := K) modelA2_2Par
    let D := nilEnd2 K
    IsPseudoEuclideanSuperspace ℬ 1 modelA2_2Form ∧ Module.finrank K (Fin 2 → K) = 2 ∧ D ≠ 0 ∧
      IsOddAdmissibleOdd ℬ modelA2_2Form 0 D 0 0 0 ∧
      IsOddAdmissibleOdd ℬ modelA2_2Form 0 D D 0 0 := by
  let ℬ := coordGrading (K := K) modelA2_2Par
  let _ := decompositionCoordGrading (K := K) modelA2_2Par
  let D := nilEnd2 K
  have hPE : IsPseudoEuclideanSuperspace ℬ 1 modelA2_2Form :=
    ((isPseudoEuclideanNovikovSuper_iff ℬ).mp (isPseudoEuclideanNovikovSuper_modelA2_2 0)).1
  have hD_ne : D ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg (fun f : (Fin 2 → K) →ₗ[K] (Fin 2 → K) ↦ f (Pi.single 1 1)) h) 0
    simp [D, nilEnd2] at h0
  have hD_sq : D.comp D = 0 :=
    LinearMap.ext fun x ↦ funext fun k ↦ by fin_cases k <;> simp [D, nilEnd2]
  have hD_hom : TauCeti.LinearMap.IsHomogeneous D ℬ ℬ 1 :=
    TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ mem_coordGrading_iff.mpr fun k hk ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl
      · fin_cases k <;> simp [D, nilEnd2, mem_coordGrading_iff.mp hx 1 (by simp)]
      · fin_cases k <;>
          simp [D, nilEnd2, show (1 : ZMod 2) + 1 = 0 by decide] at hk ⊢
  have hD_skew : IsSuperSkewEnd ℬ modelA2_2Form 1 D :=
    isSuperSkewEnd_iff.mpr ⟨hD_hom, fun a u hu v ↦ by
      rcases eq_zero_or_eq_one a with rfl | rfl
      · simp [D, nilEnd2, mem_coordGrading_iff.mp hu 1 (by simp)]
      · simp [D, nilEnd2, mem_coordGrading_iff.mp hu 0 (by simp)]⟩
  have hAdm0 : IsOddAdmissibleOdd ℬ modelA2_2Form 0 D 0 0 0 :=
    { skew_D := hD_skew, hom_ξ := TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ _ ↦ zero_mem _
      b₀_mem := zero_mem _, c₀_mem := zero_mem _, ξ_mul := fun _ _ ↦ rfl
      mul_ξ_left := fun _ _ ↦ rfl, mul_D_left := fun _ _ ↦ rfl
      mul_ξ_comm := fun _ _ _ _ _ _ ↦ by simp, D_mul := fun _ _ _ _ ↦ by simp
      D_comp_ξ := fun _ _ _ ↦ by simp, ξ_sq := rfl, D_sq := hD_sq, form_ξ_ξ := fun _ _ ↦ by simp
      ξ_comp_D := rfl, leftMul_b₀ := fun _ ↦ rfl, rightMul_c₀ := fun _ ↦ rfl, ξ_b₀ := rfl
      form_ξ_b₀ := fun _ ↦ by simp, D_b₀ := map_zero D, form_ξ_c₀ := fun _ ↦ by simp
      D_c₀ := map_zero D }
  have hAdmD : IsOddAdmissibleOdd ℬ modelA2_2Form 0 D D 0 0 :=
    { skew_D := hD_skew, hom_ξ := hD_hom, b₀_mem := zero_mem _, c₀_mem := zero_mem _
      ξ_mul := fun _ _ ↦ by simp, mul_ξ_left := fun _ _ ↦ rfl, mul_D_left := fun _ _ ↦ rfl
      mul_ξ_comm := fun _ _ _ _ _ _ ↦ by simp, D_mul := fun _ _ _ _ ↦ by simp
      D_comp_ξ := fun _ u _ ↦ by
        simpa using congrArg (fun f : (Fin 2 → K) →ₗ[K] (Fin 2 → K) ↦ f u) hD_sq
      ξ_sq := hD_sq, D_sq := hD_sq, form_ξ_ξ := fun u v ↦ by simp [D, nilEnd2], ξ_comp_D := hD_sq
      leftMul_b₀ := fun _ ↦ rfl, rightMul_c₀ := fun _ ↦ rfl, ξ_b₀ := map_zero D
      form_ξ_b₀ := fun _ ↦ by simp, D_b₀ := map_zero D, form_ξ_c₀ := fun _ ↦ by simp
      D_c₀ := map_zero D }
  exact ⟨hPE, by simp, hD_ne, hAdm0, hAdmD⟩

end Erratum8

/-! ### Erratum 9: Remark at lines 1447–1453 (`⋆ = [·, ·]_•` vs `⋆ = •`) -/

section Erratum9

variable {K : Type*} [Field K]

/-- **Erratum 9 (Remark at lines 1447–1453):** On the `(1|1)`-dimensional odd pseudo-Euclidean
Novikov superalgebra `A_2^2(1)` (`f₁ • f₁ = e₁`, `⟨e₁, f₁⟩ = 1`), `(A_2^2(1), •)` is
super-anticommutative (`u • v = -(-1)^(|u||v|) v • u`) and its associated product satisfies
`⋆ = •`, yet `⋆ ≠ [·, ·]_•` because `[f₁, f₁]_• = 2 e₁ ≠ e₁ = f₁ ⋆ f₁`. -/
theorem erratum_remark_L1452_counterexample :
    let 𝒜 := coordGrading (K := K) modelA2_2Par
    let _ := decompositionCoordGrading (K := K) modelA2_2Par
    let mul := modelA2_2Mul (K := K) 1
    IsPseudoEuclideanNovikovSuper 𝒜 1 modelA2_2Form mul ∧
      IsSuperSkewBilin 𝒜 mul ∧
      IsAssociatedProd (modelA2_2Form (K := K)) mul mul ∧
      mul ≠ unnormSuperComm 𝒜 mul := by
  let 𝒜 := coordGrading (K := K) modelA2_2Par
  let _ := decompositionCoordGrading (K := K) modelA2_2Par
  let mul := modelA2_2Mul (K := K) 1
  have hPN : IsPseudoEuclideanNovikovSuper 𝒜 1 modelA2_2Form mul :=
    isPseudoEuclideanNovikovSuper_modelA2_2 1
  have hanti : IsSuperSkewBilin 𝒜 mul := (isSuperSkewBilin_iff 𝒜).mpr fun i j u v hu hv ↦ by
    ext k; fin_cases k
    · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · simp [mul, mem_coordGrading_iff.mp hu 1 (by simp)]
      · simp [mul, mem_coordGrading_iff.mp hu 1 (by simp)]
      · simp [mul, mem_coordGrading_iff.mp hv 1 (by simp)]
      · simp [mul, mul_comm]
    · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp [mul]
  have hstar : IsAssociatedProd (modelA2_2Form (K := K)) mul mul :=
    isAssociatedProd_iff.mpr fun u v w ↦ by simp [mul]; ring
  refine ⟨hPN, hanti, hstar, fun heq ↦ ?_⟩
  have hf1 : Pi.single 1 (1 : K) ∈ 𝒜 1 := pi_single_mem_coordGrading_of_eq modelA2_2Par_one 1
  have hval := congrFun (congrArg (fun f : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) ↦
    f (Pi.single 1 1) (Pi.single 1 1)) heq) 0
  rw [unnormSuperComm_apply_of_mem 𝒜 mul hf1 hf1] at hval
  simp only [mul, koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add, Pi.add_apply,
    modelA2_2Mul_apply, ↓reduceIte, Pi.single_eq_same, mul_one] at hval
  exact one_ne_zero (show (1 : K) = 0 by linear_combination -hval)

end Erratum9

end Papers.arxiv_2605_20775
