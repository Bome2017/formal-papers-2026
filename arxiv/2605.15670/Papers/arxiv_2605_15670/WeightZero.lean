module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azhar Farooq, "Rota Baxter Operators on
   Truncated Polynomial Algebras", arXiv:2605.15670, https://arxiv.org/abs/2605.15670. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2605_15670.Preliminaries

/-!
# Weight-Zero Rota–Baxter Operators on Truncated Polynomial Algebras

This module formalizes the classification of weight-$0$ Rota–Baxter operators on the truncated
multivariate polynomial algebra $R = K[x_1, \dots, x_n] / \mathfrak{m}^2$ over a field $K$ of
characteristic zero, together with their block-matrix representation, parameterisation bijections,
and the $n = 3$ example with a concrete non-degenerate realization. All theorems are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_15670.apply_one_mem_linPart_of_isRotaBaxterOperator_zero`,
  `Papers.arxiv_2605_15670.map_linPart_le_of_isRotaBaxterOperator_zero`,
  `Papers.arxiv_2605_15670.range_le_linPart_of_isRotaBaxterOperator_zero`,
  `Papers.arxiv_2605_15670.range_le_and_apply_one_mem_and_map_le_of_isRotaBaxterOperator_zero`:
  any weight-$0$ Rota–Baxter operator $P : R \to_K R$ satisfies $\mathrm{im}(P) \subseteq V$,
  $P(1) \in V$, and $P(V) \subseteq V$.
- `Papers.arxiv_2605_15670.sq_eq_zero_of_isRotaBaxterOperator_zero`,
  `Papers.arxiv_2605_15670.comp_self_eq_zero_of_isRotaBaxterOperator_zero`,
  `Papers.arxiv_2605_15670.apply_apply_eq_zero_of_isRotaBaxterOperator_zero`: any weight-$0$
  Rota–Baxter operator satisfies $P^2 = 0$.
- `Papers.arxiv_2605_15670.isRotaBaxterOperator_zero_of_range_le_of_sq_eq_zero`,
  `Papers.arxiv_2605_15670.isRotaBaxterOperator_zero_iff`: full characterization
  $\mathrm{IsRotaBaxterOperator}\,0\,P \iff \mathrm{im}(P) \subseteq V \land P^2 = 0$.
- `Papers.arxiv_2605_15670.wtZeroOp`, `Papers.arxiv_2605_15670.wtZeroBlockMatrix`,
  `Papers.arxiv_2605_15670.WeightZeroParam`, `Papers.arxiv_2605_15670.WeightZeroMatrixParam`,
  `Papers.arxiv_2605_15670.rotaBaxterZeroEquivParam`,
  `Papers.arxiv_2605_15670.rotaBaxterZeroEquivMatrixParam`: operator and block-matrix forms
  $\begin{pmatrix} 0 & 0 \\ v_0 & L \end{pmatrix}$ and explicit bijections with
  $\mathcal{RB}_0 = \{(v_0, L) \mid L^2 = 0,\, L v_0 = 0\}$.
- `Papers.arxiv_2605_15670.wtZeroFinFourMatrix`,
  `Papers.arxiv_2605_15670.isRotaBaxterOperator_zero_three_iff_exists_wtZeroFinFourMatrix`,
  `Papers.arxiv_2605_15670.wtZeroNThreeSampleOp`,
  `Papers.arxiv_2605_15670.not_isRotaBaxterOperator_zero_id`: explicit $4 \times 4$ matrix form
  for $n = 3$, non-degenerate $n = 3$ witness, and negative benchmark on `LinearMap.id`.

## Source correspondence

- `main.tex` (`arXiv:2605.15670`), Section 3 `\label{sec:wt0}`:
  - Definition `\label{RB0}` (lines 112–117): `isRotaBaxterOperator_zero_iff_paper`.
  - Lemma `\label{lem:im_in_V}` (lines 119–157):
    `apply_one_mem_linPart_of_isRotaBaxterOperator_zero`,
    `map_linPart_le_of_isRotaBaxterOperator_zero`,
    `range_le_linPart_of_isRotaBaxterOperator_zero`,
    `range_le_and_apply_one_mem_and_map_le_of_isRotaBaxterOperator_zero`.
  - Lemma `\label{lem:P2zero}` (lines 159–169):
    `apply_apply_eq_zero_of_isRotaBaxterOperator_zero`,
    `comp_self_eq_zero_of_isRotaBaxterOperator_zero`,
    `sq_eq_zero_of_isRotaBaxterOperator_zero`.
  - Theorem `\label{thm:wt0}` (lines 171–184):
    `isRotaBaxterOperator_zero_of_range_le_of_sq_eq_zero`,
    `isRotaBaxterOperator_zero_iff`.
  - Subsection 3.1 `\label{Pmatrix}` (lines 186–203): `wtZeroOp`, `wtZeroBlockMatrix`,
    `wtZeroBlockMatrix_sq_eq_zero_iff`, `toMatrix_stdBasis_wtZeroOp`,
    `range_le_linPart_iff_exists_toMatrix_stdBasis_eq_wtZeroBlockMatrix`,
    `isRotaBaxterOperator_zero_iff_exists_wtZeroBlockMatrix`, `WeightZeroParam`,
    `WeightZeroMatrixParam`, `rotaBaxterZeroEquivParam`, `rotaBaxterZeroEquivMatrixParam`.
  - Example `\label{ex:n3}` (lines 204–215): `wtZeroFinFourMatrix`,
    `isRotaBaxterOperator_zero_three_iff_exists_wtZeroFinFourMatrix`, `wtZeroNThreeSampleOp`,
    `not_isRotaBaxterOperator_zero_id`.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2605_15670
noncomputable section

section WeightZeroClassification

private lemma apply_one_mem_and_apply_apply_one_eq_zero_of_isRotaBaxterOperator_zero
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {P : TruncPolyAlg K n →ₗ[K] TruncPolyAlg K n}
    (hP : IsRotaBaxterOperator (0 : K) P) :
    P 1 ∈ linPart K n ∧ P (P 1) = 0 := by
  let α : K := scalarPart (P 1)
  let v₀ : TruncPolyAlg K n := (linProj (P 1) : TruncPolyAlg K n)
  have hv₀ : v₀ ∈ linPart K n := (linProj (P 1)).2
  have hP1 : P 1 = algebraMap K (TruncPolyAlg K n) α + v₀ :=
    eq_algebraMap_scalarPart_add_linProj (P 1)
  have h11 := (isRotaBaxterOperator_zero_iff_paper P).mp hP 1 1
  rw [one_mul, mul_one, ← two_smul K (P 1), map_smul] at h11
  have hlhs11 : P 1 * P 1 = algebraMap K (TruncPolyAlg K n) (α * α) + (α • v₀ + α • v₀) := by
    conv_lhs => rw [hP1]
    exact algebraMap_add_mul_algebraMap_add α α hv₀ hv₀
  have hrhs11 : (2 : K) • P (P 1) =
      algebraMap K (TruncPolyAlg K n) (2 * (α * α)) + (α • v₀ + α • v₀) + (2 : K) • P v₀ := by
    calc (2 : K) • P (P 1)
        = (2 : K) • (α • (algebraMap K (TruncPolyAlg K n) α + v₀) + P v₀) := by
            conv_lhs => rw [hP1, map_add, Algebra.algebraMap_eq_smul_one, map_smul, hP1]
      _ = ((2 : K) * α) • algebraMap K (TruncPolyAlg K n) α + ((2 : K) * α) • v₀ +
            (2 : K) • P v₀ := by simp only [smul_add, smul_smul]
      _ = algebraMap K (TruncPolyAlg K n) (2 * (α * α)) + (α • v₀ + α • v₀) +
            (2 : K) • P v₀ := by
            rw [Algebra.smul_def, ← map_mul, mul_assoc, two_mul α, add_smul]
  have h2Pv₀ : (2 : K) • P v₀ = algebraMap K (TruncPolyAlg K n) (-(α ^ 2)) := by
    have hsum : algebraMap K (TruncPolyAlg K n) (α * α) + (α • v₀ + α • v₀) =
        algebraMap K (TruncPolyAlg K n) (2 * (α * α)) + (2 : K) • P v₀ + (α • v₀ + α • v₀) := by
      calc algebraMap K (TruncPolyAlg K n) (α * α) + (α • v₀ + α • v₀)
          = P 1 * P 1 := hlhs11.symm
        _ = (2 : K) • P (P 1) := h11
        _ = algebraMap K (TruncPolyAlg K n) (2 * (α * α)) + (2 : K) • P v₀ +
              (α • v₀ + α • v₀) := by rw [hrhs11]; abel
    have hsub := eq_sub_of_add_eq' (add_right_cancel hsum).symm
    rw [hsub, ← map_sub (algebraMap K (TruncPolyAlg K n))]; congr 1; ring
  let c : K := -(α ^ 2) / 2
  have hc2 : (2 : K) * c = -(α ^ 2) := mul_div_cancel₀ _ two_ne_zero
  have hPv₀ : P v₀ = algebraMap K (TruncPolyAlg K n) c := by
    calc P v₀ = (2 : K)⁻¹ • ((2 : K) • P v₀) := by
            rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      _ = (2 : K)⁻¹ • algebraMap K (TruncPolyAlg K n) (-(α ^ 2)) := by rw [h2Pv₀]
      _ = algebraMap K (TruncPolyAlg K n) c := by rw [Algebra.smul_def, ← map_mul, ← div_eq_inv_mul]
  have hv1 := (isRotaBaxterOperator_zero_iff_paper P).mp hP v₀ 1
  rw [mul_one] at hv1
  have hlhs_v1 : P v₀ * P 1 = algebraMap K (TruncPolyAlg K n) (c * α) + c • v₀ := by
    rw [hPv₀, hP1, mul_add, ← map_mul, ← Algebra.smul_def]
  have harg_v1 : v₀ * P 1 + P v₀ = α • v₀ + algebraMap K (TruncPolyAlg K n) c := by
    rw [hP1, mul_add, mul_eq_zero_of_mem_linPart hv₀ hv₀, add_zero, mul_comm,
      ← Algebra.smul_def, hPv₀]
  have hrhs_v1 : P (v₀ * P 1 + P v₀) =
      algebraMap K (TruncPolyAlg K n) (2 * (α * c)) + c • v₀ := by
    calc P (v₀ * P 1 + P v₀)
        = P (α • v₀ + algebraMap K (TruncPolyAlg K n) c) := by rw [harg_v1]
      _ = α • P v₀ + c • P 1 := by
            rw [map_add, map_smul, Algebra.algebraMap_eq_smul_one, map_smul]
      _ = α • algebraMap K (TruncPolyAlg K n) c +
            c • (algebraMap K (TruncPolyAlg K n) α + v₀) := by rw [hPv₀, hP1]
      _ = algebraMap K (TruncPolyAlg K n) (α * c) +
            (algebraMap K (TruncPolyAlg K n) (c * α) + c • v₀) := by
            rw [smul_add, Algebra.smul_def α, Algebra.smul_def c (algebraMap K _ α),
              ← map_mul, ← map_mul]
      _ = algebraMap K (TruncPolyAlg K n) (2 * (α * c)) + c • v₀ := by
            rw [← add_assoc, ← map_add]; congr 2; ring
  have hca_eq : c * α = 2 * (α * c) := by
    simpa [hv₀] using congr_arg scalarPart (hlhs_v1.symm.trans (hv1.trans hrhs_v1))
  have hca : c * α = 0 := by
    have hsub : (2 : K) * (α * c) - c * α = c * α := by ring
    rw [← hca_eq, sub_self] at hsub; exact hsub.symm
  have hα3 : α ^ 3 = 0 := by
    have hneg : -(α ^ 3) = 0 := by
      calc -(α ^ 3) = (-(α ^ 2)) * α := by ring
        _ = ((2 : K) * c) * α := by rw [hc2]
        _ = (2 : K) * (c * α) := by ring
        _ = 0 := by rw [hca, mul_zero]
    exact neg_eq_zero.mp hneg
  have hα : α = 0 := eq_zero_of_pow_eq_zero hα3
  have hc0 : c = 0 := by simp [c, hα]
  have hP1' : P 1 = v₀ := by simp [hP1, hα]
  exact ⟨by rw [hP1']; exact hv₀, by rw [hP1', hPv₀, hc0, map_zero]⟩

/-- If $P : R \to_K R$ is a Rota–Baxter operator of weight $0$, then $P(1) \in V$. -/
theorem apply_one_mem_linPart_of_isRotaBaxterOperator_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {P : TruncPolyAlg K n →ₗ[K] TruncPolyAlg K n}
    (hP : IsRotaBaxterOperator (0 : K) P) : P 1 ∈ linPart K n :=
  (apply_one_mem_and_apply_apply_one_eq_zero_of_isRotaBaxterOperator_zero hP).1

/-- Over any field $K$, if $P : R \to_K R$ is a Rota–Baxter operator of weight $0$, then
$P(V) \subseteq V$. -/
theorem map_linPart_le_of_isRotaBaxterOperator_zero {K : Type*} [Field K]
    {n : ℕ} {P : TruncPolyAlg K n →ₗ[K] TruncPolyAlg K n}
    (hP : IsRotaBaxterOperator (0 : K) P) : (linPart K n).map P ≤ linPart K n := by
  rintro _ ⟨u, hu, rfl⟩
  let β : K := scalarPart (P u)
  let u' : TruncPolyAlg K n := (linProj (P u) : TruncPolyAlg K n)
  have hu' : u' ∈ linPart K n := (linProj (P u)).2
  have hPu : P u = algebraMap K (TruncPolyAlg K n) β + u' :=
    eq_algebraMap_scalarPart_add_linProj (P u)
  have huu := (isRotaBaxterOperator_zero_iff_paper P).mp hP u u
  have harg : u * P u + P u * u = (2 * β) • u := by
    rw [hPu, mul_add, add_mul, mul_eq_zero_of_mem_linPart hu hu',
      mul_eq_zero_of_mem_linPart hu' hu, add_zero, add_zero, mul_comm u _,
      ← Algebra.smul_def, two_mul, add_smul]
  rw [harg, map_smul] at huu
  have hsp : β * β = (2 * β) * β := by simpa [β, scalarPart_mul] using congr_arg scalarPart huu
  have hβ2 : β * β = 0 := by
    have hsub : (2 * β) * β - β * β = β * β := by ring
    rw [← hsp, sub_self] at hsub; exact hsub.symm
  exact mem_linPart_iff.mpr (mul_self_eq_zero.mp hβ2)

/-- If $P : R \to_K R$ is a Rota–Baxter operator of weight $0$, then $\mathrm{im}(P) \subseteq V$.
-/
theorem range_le_linPart_of_isRotaBaxterOperator_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {P : TruncPolyAlg K n →ₗ[K] TruncPolyAlg K n}
    (hP : IsRotaBaxterOperator (0 : K) P) : LinearMap.range P ≤ linPart K n := by
  rintro _ ⟨x, rfl⟩
  rw [eq_algebraMap_scalarPart_add_linProj x, map_add, Algebra.algebraMap_eq_smul_one, map_smul]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (apply_one_mem_linPart_of_isRotaBaxterOperator_zero hP))
    (map_linPart_le_of_isRotaBaxterOperator_zero hP ⟨_, (linProj x).2, rfl⟩)

/-- Combined conclusion of the image inclusion lemma: $\mathrm{im}(P) \subseteq V$,
$P(1) \in V$, and $P(V) \subseteq V$. -/
theorem range_le_and_apply_one_mem_and_map_le_of_isRotaBaxterOperator_zero
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {P : TruncPolyAlg K n →ₗ[K] TruncPolyAlg K n} (hP : IsRotaBaxterOperator (0 : K) P) :
    LinearMap.range P ≤ linPart K n ∧ P 1 ∈ linPart K n ∧ (linPart K n).map P ≤ linPart K n :=
  ⟨range_le_linPart_of_isRotaBaxterOperator_zero hP,
    apply_one_mem_linPart_of_isRotaBaxterOperator_zero hP,
    map_linPart_le_of_isRotaBaxterOperator_zero hP⟩

/-- Pointwise vanishing of $P^2$: if $P : R \to_K R$ is a weight-$0$ Rota–Baxter operator, then
$P(P(x)) = 0$ for every $x \in R$. -/
theorem apply_apply_eq_zero_of_isRotaBaxterOperator_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {P : Module.End K (TruncPolyAlg K n)}
    (hP : IsRotaBaxterOperator (0 : K) P) (x : TruncPolyAlg K n) : P (P x) = 0 := by
  have h1 := apply_one_mem_and_apply_apply_one_eq_zero_of_isRotaBaxterOperator_zero hP
  have hv : ∀ v ∈ linPart K n, P (P v) = 0 := fun v hv ↦ by
    have hv1 := (isRotaBaxterOperator_zero_iff_paper P).mp hP v 1
    have hPv : P v ∈ linPart K n := map_linPart_le_of_isRotaBaxterOperator_zero hP ⟨v, hv, rfl⟩
    rw [mul_eq_zero_of_mem_linPart hPv h1.1, mul_eq_zero_of_mem_linPart hv h1.1, zero_add,
      mul_one] at hv1
    exact hv1.symm
  rw [eq_algebraMap_scalarPart_add_linProj x, map_add, map_add,
    Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1.2, smul_zero, zero_add]
  exact hv _ (linProj x).2

/-- Composition form of $P^2 = 0$ for any weight-$0$ Rota–Baxter operator $P : R \to_K R$. -/
theorem comp_self_eq_zero_of_isRotaBaxterOperator_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {P : Module.End K (TruncPolyAlg K n)} (hP : IsRotaBaxterOperator (0 : K) P) :
    P.comp P = 0 :=
  LinearMap.ext (apply_apply_eq_zero_of_isRotaBaxterOperator_zero hP)

/-- If $P : R \to_K R$ is a Rota–Baxter operator of weight $0$, then $P^2 = 0$. -/
theorem sq_eq_zero_of_isRotaBaxterOperator_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {P : Module.End K (TruncPolyAlg K n)} (hP : IsRotaBaxterOperator (0 : K) P) :
    P ^ 2 = 0 := by
  rw [pow_two P, Module.End.mul_eq_comp]; exact comp_self_eq_zero_of_isRotaBaxterOperator_zero hP

/-- Over any commutative ring $K$, any $K$-linear endomorphism $P : R \to_K R$ satisfying
$\mathrm{im}(P) \subseteq V$ and $P^2 = 0$ is a Rota–Baxter operator of weight $0$. -/
theorem isRotaBaxterOperator_zero_of_range_le_of_sq_eq_zero {K : Type*} [CommRing K]
    {n : ℕ} {P : Module.End K (TruncPolyAlg K n)}
    (him : LinearMap.range P ≤ linPart K n) (hsq : P ^ 2 = 0) :
    IsRotaBaxterOperator (0 : K) P := by
  rw [isRotaBaxterOperator_zero_iff_paper]
  intro x y
  have hPx : P x ∈ linPart K n := him ⟨x, rfl⟩
  have hPy : P y ∈ linPart K n := him ⟨y, rfl⟩
  have hlhs : P x * P y = 0 := mul_eq_zero_of_mem_linPart hPx hPy
  have hxP : x * P y = scalarPart x • P y := by
    conv_lhs => rw [eq_algebraMap_scalarPart_add_linProj x]
    rw [add_mul, mul_eq_zero_of_mem_linPart (linProj x).2 hPy, add_zero, ← Algebra.smul_def]
  have hPy_eq : P x * y = scalarPart y • P x := by
    conv_lhs => rw [eq_algebraMap_scalarPart_add_linProj y]
    rw [mul_add, mul_eq_zero_of_mem_linPart hPx (linProj y).2, add_zero, mul_comm,
      ← Algebra.smul_def]
  have hP2 : ∀ z : TruncPolyAlg K n, P (P z) = 0 := fun z ↦ by
    have hz : (P ^ 2) z = 0 := by rw [hsq]; rfl
    simpa [pow_two P, mul_apply_eq_comp] using hz
  rw [hlhs, hxP, hPy_eq, map_add, map_smul, map_smul, hP2 y, hP2 x, smul_zero, smul_zero,
    add_zero]

/-- Weight-$0$ classification on $R = K[x_1, \dots, x_n] / \mathfrak{m}^2$: a $K$-linear
endomorphism $P : R \to_K R$ is a Rota–Baxter operator of weight $0$ iff
$\mathrm{im}(P) \subseteq V$ and $P^2 = 0$. -/
theorem isRotaBaxterOperator_zero_iff {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (P : Module.End K (TruncPolyAlg K n)) :
    IsRotaBaxterOperator (0 : K) P ↔ LinearMap.range P ≤ linPart K n ∧ P ^ 2 = 0 :=
  ⟨fun hP ↦ ⟨range_le_linPart_of_isRotaBaxterOperator_zero hP,
      sq_eq_zero_of_isRotaBaxterOperator_zero hP⟩,
    fun ⟨him, hsq⟩ ↦ isRotaBaxterOperator_zero_of_range_le_of_sq_eq_zero him hsq⟩

end WeightZeroClassification

section WeightZeroOperatorAndMatrix

/-- Construct the $K$-linear endomorphism $P : R \to_K R$ with image in $V$ from $(v_0, L) \in
V \times \mathrm{End}_K(V)$ by $P(a + u) = a v_0 + L(u)$. -/
def wtZeroOp {K : Type*} [CommRing K] {n : ℕ} (v₀ : linPart K n)
    (L : Module.End K (linPart K n)) : Module.End K (TruncPolyAlg K n) where
  toFun x := scalarPart x • (v₀ : TruncPolyAlg K n) + (L (linProj x) : TruncPolyAlg K n)
  map_add' x y := by simp only [map_add, add_smul, Submodule.coe_add]; abel
  map_smul' c x := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, Submodule.coe_smul, smul_add, mul_smul]

/-- Explicit pointwise formula for `wtZeroOp`. -/
theorem wtZeroOp_def {K : Type*} [CommRing K] {n : ℕ} (v₀ : linPart K n)
    (L : Module.End K (linPart K n)) (x : TruncPolyAlg K n) :
    wtZeroOp v₀ L x =
      scalarPart x • (v₀ : TruncPolyAlg K n) + (L (linProj x) : TruncPolyAlg K n) := rfl

/-- `wtZeroOp v₀ L` evaluates on `1` to `(v₀ : TruncPolyAlg K n)`. -/
@[simp]
theorem wtZeroOp_one {K : Type*} [CommRing K] {n : ℕ} (v₀ : linPart K n)
    (L : Module.End K (linPart K n)) : wtZeroOp v₀ L 1 = (v₀ : TruncPolyAlg K n) := by
  simp [wtZeroOp_def, scalarPart_one]

/-- `wtZeroOp v₀ L` evaluates on `algebraMap K R a` to `a • (v₀ : TruncPolyAlg K n)`. -/
@[simp]
theorem wtZeroOp_algebraMap {K : Type*} [CommRing K] {n : ℕ} (v₀ : linPart K n)
    (L : Module.End K (linPart K n)) (a : K) :
    wtZeroOp v₀ L (algebraMap K (TruncPolyAlg K n) a) = a • (v₀ : TruncPolyAlg K n) := by
  simp [wtZeroOp_def]

/-- `wtZeroOp v₀ L` evaluates on `(u : TruncPolyAlg K n)` for `u ∈ linPart K n` to
`(L u : TruncPolyAlg K n)`. -/
@[simp]
theorem wtZeroOp_coe_linPart {K : Type*} [CommRing K] {n : ℕ} (v₀ : linPart K n)
    (L : Module.End K (linPart K n)) (u : linPart K n) :
    wtZeroOp v₀ L (u : TruncPolyAlg K n) = (L u : TruncPolyAlg K n) := by
  simp [wtZeroOp_def]

/-- `wtZeroOp v₀ L` evaluates on $a + u$ ($a \in K$, $u \in V$) to $a v_0 + L(u)$. -/
theorem wtZeroOp_algebraMap_add_coe_linPart {K : Type*} [CommRing K] {n : ℕ} (v₀ : linPart K n)
    (L : Module.End K (linPart K n)) (a : K) (u : linPart K n) :
    wtZeroOp v₀ L (algebraMap K (TruncPolyAlg K n) a + (u : TruncPolyAlg K n)) =
      a • (v₀ : TruncPolyAlg K n) + (L u : TruncPolyAlg K n) := by simp

/-- The range of `wtZeroOp v₀ L` is contained in $V = \mathrm{linPart}(K, n)$. -/
theorem range_wtZeroOp_le_linPart {K : Type*} [CommRing K] {n : ℕ} (v₀ : linPart K n)
    (L : Module.End K (linPart K n)) : LinearMap.range (wtZeroOp v₀ L) ≤ linPart K n := by
  rintro _ ⟨x, rfl⟩
  rw [wtZeroOp_def]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ v₀.2) (L (linProj x)).2

private theorem wtZeroOp_sq_apply {K : Type*} [CommRing K] {n : ℕ} (v₀ : linPart K n)
    (L : Module.End K (linPart K n)) (x : TruncPolyAlg K n) :
    (wtZeroOp v₀ L ^ 2) x =
      scalarPart x • (L v₀ : TruncPolyAlg K n) + ((L ^ 2) (linProj x) : TruncPolyAlg K n) := by
  have hinner : wtZeroOp v₀ L x =
      ((scalarPart x • v₀ + L (linProj x) : linPart K n) : TruncPolyAlg K n) := by
    simp [wtZeroOp_def]
  rw [pow_two (wtZeroOp v₀ L), mul_apply_eq_comp, hinner, wtZeroOp_coe_linPart, map_add,
    map_smul, Submodule.coe_add, Submodule.coe_smul, pow_two L, mul_apply_eq_comp]

/-- Square-vanishing characterization: `(wtZeroOp v₀ L) ^ 2 = 0` iff `L ^ 2 = 0` and `L v₀ = 0`.
-/
theorem wtZeroOp_sq_eq_zero_iff {K : Type*} [CommRing K] {n : ℕ} (v₀ : linPart K n)
    (L : Module.End K (linPart K n)) : wtZeroOp v₀ L ^ 2 = 0 ↔ L ^ 2 = 0 ∧ L v₀ = 0 := by
  refine ⟨fun h ↦ ⟨LinearMap.ext fun u ↦ ?_, ?_⟩, fun ⟨hL2, hLv₀⟩ ↦ LinearMap.ext fun x ↦ ?_⟩
  · have hu : (wtZeroOp v₀ L ^ 2) (u : TruncPolyAlg K n) = 0 := by rw [h]; rfl
    rw [wtZeroOp_sq_apply, scalarPart_coe_linPart, zero_smul, zero_add, linProj_coe] at hu
    exact Subtype.ext hu
  · have h1 : (wtZeroOp v₀ L ^ 2) 1 = 0 := by rw [h]; rfl
    rw [wtZeroOp_sq_apply, scalarPart_one, one_smul, linProj_one, map_zero, Submodule.coe_zero,
      add_zero] at h1
    exact Subtype.ext h1
  · simp [wtZeroOp_sq_apply, hL2, hLv₀]

/-- Over any commutative ring $K$, if $L^2 = 0$ and $L(v_0) = 0$, then `wtZeroOp v₀ L` is a
weight-$0$ Rota–Baxter operator on `TruncPolyAlg K n`. -/
theorem isRotaBaxterOperator_zero_wtZeroOp_of_sq_eq_zero {K : Type*} [CommRing K] {n : ℕ}
    {v₀ : linPart K n} {L : Module.End K (linPart K n)} (hL2 : L ^ 2 = 0) (hLv₀ : L v₀ = 0) :
    IsRotaBaxterOperator (0 : K) (wtZeroOp v₀ L) :=
  isRotaBaxterOperator_zero_of_range_le_of_sq_eq_zero (range_wtZeroOp_le_linPart v₀ L)
    ((wtZeroOp_sq_eq_zero_iff v₀ L).mpr ⟨hL2, hLv₀⟩)

/-- Over a field $K$ of characteristic zero, `wtZeroOp v₀ L` is a weight-$0$ Rota–Baxter operator
iff `L ^ 2 = 0` and `L v₀ = 0`. -/
theorem isRotaBaxterOperator_zero_wtZeroOp_iff {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (v₀ : linPart K n) (L : Module.End K (linPart K n)) :
    IsRotaBaxterOperator (0 : K) (wtZeroOp v₀ L) ↔ L ^ 2 = 0 ∧ L v₀ = 0 := by
  rw [isRotaBaxterOperator_zero_iff, wtZeroOp_sq_eq_zero_iff]
  exact and_iff_right (range_wtZeroOp_le_linPart v₀ L)

/-- Characterization of endomorphisms $P : R \to_K R$ with $\mathrm{im}(P) \subseteq V$ as
operators `wtZeroOp v₀ L`. -/
theorem range_le_linPart_iff_exists_wtZeroOp {K : Type*} [CommRing K] {n : ℕ}
    (P : Module.End K (TruncPolyAlg K n)) :
    LinearMap.range P ≤ linPart K n ↔
      ∃ (v₀ : linPart K n) (L : Module.End K (linPart K n)), P = wtZeroOp v₀ L := by
  refine ⟨fun him ↦ ?_, ?_⟩
  · refine ⟨⟨P 1, him ⟨1, rfl⟩⟩,
      (P.comp (linPart K n).subtype).codRestrict (linPart K n) (fun u ↦ him ⟨u.1, rfl⟩), ?_⟩
    apply linearMap_ext_of_one_of_linPart
    · simp
    · intro u hu; rw [wtZeroOp_coe_linPart _ _ ⟨u, hu⟩]; rfl
  · rintro ⟨v₀, L, rfl⟩; exact range_wtZeroOp_le_linPart v₀ L

/-- Over a field $K$ of characteristic zero, $P : R \to_K R$ is a weight-$0$ Rota–Baxter operator
iff $P = \mathrm{wtZeroOp}(v_0, L)$ for some $v_0 \in V$ and $L \in \mathrm{End}_K(V)$ with
$L^2 = 0$ and $L(v_0) = 0$. -/
theorem isRotaBaxterOperator_zero_iff_exists_wtZeroOp {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (P : Module.End K (TruncPolyAlg K n)) :
    IsRotaBaxterOperator (0 : K) P ↔
      ∃ (v₀ : linPart K n) (L : Module.End K (linPart K n)),
        L ^ 2 = 0 ∧ L v₀ = 0 ∧ P = wtZeroOp v₀ L := by
  constructor
  · intro hP
    obtain ⟨v₀, L, rfl⟩ :=
      (range_le_linPart_iff_exists_wtZeroOp P).mp (range_le_linPart_of_isRotaBaxterOperator_zero hP)
    obtain ⟨hL2, hLv₀⟩ := (isRotaBaxterOperator_zero_wtZeroOp_iff v₀ L).mp hP
    exact ⟨v₀, L, hL2, hLv₀, rfl⟩
  · rintro ⟨v₀, L, hL2, hLv₀, rfl⟩
    exact isRotaBaxterOperator_zero_wtZeroOp_of_sq_eq_zero hL2 hLv₀

/-- Block matrix $\begin{pmatrix} 0 & 0 \\ v_0 & L \end{pmatrix}$ over `Unit ⊕ Fin n` representing
a weight-$0$ operator in the standard basis $(1, \bar{x}_1, \dots, \bar{x}_n)$. -/
def wtZeroBlockMatrix {K : Type*} [CommRing K] {n : ℕ} (v₀ : Fin n → K)
    (L : Matrix (Fin n) (Fin n) K) : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) K :=
  Matrix.fromBlocks 0 0 (Matrix.replicateCol Unit v₀) L

/-- Definitional unfolding of `wtZeroBlockMatrix`. -/
theorem wtZeroBlockMatrix_def {K : Type*} [CommRing K] {n : ℕ} (v₀ : Fin n → K)
    (L : Matrix (Fin n) (Fin n) K) :
    wtZeroBlockMatrix v₀ L = Matrix.fromBlocks 0 0 (Matrix.replicateCol Unit v₀) L := rfl

/-- Top-left block entry of `wtZeroBlockMatrix v₀ L` is `0`. -/
@[simp] theorem wtZeroBlockMatrix_apply₁₁ {K : Type*} [CommRing K] {n : ℕ} (v₀ : Fin n → K)
    (L : Matrix (Fin n) (Fin n) K) (u₁ u₂ : Unit) :
    wtZeroBlockMatrix v₀ L (.inl u₁) (.inl u₂) = 0 := rfl

/-- Top-right block entry of `wtZeroBlockMatrix v₀ L` is `0`. -/
@[simp] theorem wtZeroBlockMatrix_apply₁₂ {K : Type*} [CommRing K] {n : ℕ} (v₀ : Fin n → K)
    (L : Matrix (Fin n) (Fin n) K) (u : Unit) (j : Fin n) :
    wtZeroBlockMatrix v₀ L (.inl u) (.inr j) = 0 := rfl

/-- Bottom-left block entry of `wtZeroBlockMatrix v₀ L` is `v₀ i`. -/
@[simp] theorem wtZeroBlockMatrix_apply₂₁ {K : Type*} [CommRing K] {n : ℕ} (v₀ : Fin n → K)
    (L : Matrix (Fin n) (Fin n) K) (i : Fin n) (u : Unit) :
    wtZeroBlockMatrix v₀ L (.inr i) (.inl u) = v₀ i := rfl

/-- Bottom-right block entry of `wtZeroBlockMatrix v₀ L` is `L i j`. -/
@[simp] theorem wtZeroBlockMatrix_apply₂₂ {K : Type*} [CommRing K] {n : ℕ} (v₀ : Fin n → K)
    (L : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    wtZeroBlockMatrix v₀ L (.inr i) (.inr j) = L i j := rfl

/-- Squaring `wtZeroBlockMatrix v₀ L` yields `wtZeroBlockMatrix (Matrix.mulVec L v₀) (L ^ 2)`.
-/
theorem wtZeroBlockMatrix_sq {K : Type*} [CommRing K] {n : ℕ} (v₀ : Fin n → K)
    (L : Matrix (Fin n) (Fin n) K) :
    wtZeroBlockMatrix v₀ L ^ 2 = wtZeroBlockMatrix (Matrix.mulVec L v₀) (L ^ 2) := by
  rw [pow_two (wtZeroBlockMatrix v₀ L), wtZeroBlockMatrix_def, Matrix.fromBlocks_multiply]
  simp [Matrix.replicateCol_mulVec, pow_two L, wtZeroBlockMatrix_def]

/-- Matrix square-vanishing condition: `wtZeroBlockMatrix v₀ L ^ 2 = 0` iff `L ^ 2 = 0` and
`Matrix.mulVec L v₀ = 0`. -/
theorem wtZeroBlockMatrix_sq_eq_zero_iff {K : Type*} [CommRing K] {n : ℕ} (v₀ : Fin n → K)
    (L : Matrix (Fin n) (Fin n) K) :
    wtZeroBlockMatrix v₀ L ^ 2 = 0 ↔ L ^ 2 = 0 ∧ Matrix.mulVec L v₀ = 0 := by
  rw [wtZeroBlockMatrix_sq, wtZeroBlockMatrix_def, ← Matrix.fromBlocks_zero,
    Matrix.fromBlocks_inj]
  simp [and_comm]

/-- Matrix of `wtZeroOp v₀ L` in `stdBasis K n` is `wtZeroBlockMatrix` with vector `linCoord v₀.1`
and matrix of `L` in `barXBasis K n`. -/
theorem toMatrix_stdBasis_wtZeroOp {K : Type*} [CommRing K] {n : ℕ}
    (v₀ : linPart K n) (L : Module.End K (linPart K n)) :
    LinearMap.toMatrix (stdBasis K n) (stdBasis K n) (wtZeroOp v₀ L) =
      wtZeroBlockMatrix (linCoord (v₀ : TruncPolyAlg K n))
        (LinearMap.toMatrix (barXBasis K n) (barXBasis K n) L) := by
  ext r c
  rcases r with u | i <;> rcases c with v | j
  · cases u; cases v; simp [LinearMap.toMatrix_apply]
  · cases u; simp [LinearMap.toMatrix_apply, wtZeroOp_def]
  · cases v; simp [LinearMap.toMatrix_apply]
  · have hbj : linProj (barX K n j) = barXBasis K n j :=
      Subtype.ext (by rw [coe_linProj_of_mem_linPart (barX_mem_linPart j), coe_barXBasis_apply])
    simp [LinearMap.toMatrix_apply, wtZeroOp_def, hbj]

/-- An endomorphism $P : R \to_K R$ satisfies $\mathrm{im}(P) \subseteq V$ iff its matrix in
`stdBasis K n` has the block form `wtZeroBlockMatrix v₀ L`. -/
theorem range_le_linPart_iff_exists_toMatrix_stdBasis_eq_wtZeroBlockMatrix
    {K : Type*} [CommRing K] {n : ℕ} (P : Module.End K (TruncPolyAlg K n)) :
    LinearMap.range P ≤ linPart K n ↔
      ∃ (v₀ : Fin n → K) (L : Matrix (Fin n) (Fin n) K),
        LinearMap.toMatrix (stdBasis K n) (stdBasis K n) P = wtZeroBlockMatrix v₀ L := by
  refine ⟨fun him ↦ ?_, ?_⟩
  · let M := LinearMap.toMatrix (stdBasis K n) (stdBasis K n) P
    refine ⟨fun i ↦ M (.inr i) (.inl ()), M.toBlocks₂₂, ?_⟩
    ext r c
    rcases r with u | i <;> rcases c with v | j
    · cases u; cases v
      simpa [M, LinearMap.toMatrix_apply] using mem_linPart_iff.mp (him ⟨1, rfl⟩)
    · cases u
      simpa [M, LinearMap.toMatrix_apply] using mem_linPart_iff.mp (him ⟨barX K n j, rfl⟩)
    · cases v; rfl
    · rfl
  · rintro ⟨v₀, L, hM⟩ _ ⟨x, rfl⟩
    rw [mem_linPart_iff, ← stdBasis_repr_inl, ← LinearMap.toMatrix_mulVec_repr (stdBasis K n), hM,
      wtZeroBlockMatrix_def, Matrix.fromBlocks_mulVec]
    simp

/-- Over a field $K$ of characteristic zero, $P : R \to_K R$ is a weight-$0$ Rota–Baxter operator
iff its matrix in `stdBasis K n` equals `wtZeroBlockMatrix v₀ L` for some $v_0 \in K^n$ and
$L \in M_n(K)$ satisfying $L^2 = 0$ and $L v_0 = 0$. -/
theorem isRotaBaxterOperator_zero_iff_exists_wtZeroBlockMatrix
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (P : Module.End K (TruncPolyAlg K n)) :
    IsRotaBaxterOperator (0 : K) P ↔
      ∃ (v₀ : Fin n → K) (L : Matrix (Fin n) (Fin n) K),
        L ^ 2 = 0 ∧ Matrix.mulVec L v₀ = 0 ∧
          LinearMap.toMatrix (stdBasis K n) (stdBasis K n) P = wtZeroBlockMatrix v₀ L := by
  rw [isRotaBaxterOperator_zero_iff,
    range_le_linPart_iff_exists_toMatrix_stdBasis_eq_wtZeroBlockMatrix]
  constructor
  · rintro ⟨⟨v₀, L, hM⟩, hsq⟩
    have hM2 : LinearMap.toMatrix (stdBasis K n) (stdBasis K n) P ^ 2 = 0 := by
      rw [LinearMap.toMatrix_pow, hsq, map_zero]
    rw [hM, wtZeroBlockMatrix_sq_eq_zero_iff] at hM2
    exact ⟨v₀, L, hM2.1, hM2.2, hM⟩
  · rintro ⟨v₀, L, hL2, hLv₀, hM⟩
    refine ⟨⟨v₀, L, hM⟩, ?_⟩
    apply (LinearMap.toMatrix (stdBasis K n) (stdBasis K n)).injective
    rw [← LinearMap.toMatrix_pow, map_zero, hM, wtZeroBlockMatrix_sq_eq_zero_iff]
    exact ⟨hL2, hLv₀⟩

/-- Parameter space $\mathcal{RB}_0 = \{(v_0, L) \in V \times \mathrm{End}_K(V) \mid L^2 = 0,\;
L v_0 = 0\}$. -/
abbrev WeightZeroParam (K : Type*) [CommRing K] (n : ℕ) : Type _ :=
  {p : linPart K n × Module.End K (linPart K n) // p.2 ^ 2 = 0 ∧ p.2 p.1 = 0}

/-- Definitional unfolding of `WeightZeroParam`. -/
theorem WeightZeroParam_def (K : Type*) [CommRing K] (n : ℕ) :
    WeightZeroParam K n =
      {p : linPart K n × Module.End K (linPart K n) // p.2 ^ 2 = 0 ∧ p.2 p.1 = 0} := rfl

/-- Extensionality for `WeightZeroParam K n`. -/
@[ext]
theorem WeightZeroParam.ext {K : Type*} [CommRing K] {n : ℕ} {p q : WeightZeroParam K n}
    (h1 : p.1.1 = q.1.1) (h2 : p.1.2 = q.1.2) : p = q :=
  Subtype.ext (Prod.ext h1 h2)

/-- Matrix parameter space $\{(v_0, L) \in K^n \times M_n(K) \mid L^2 = 0,\; L v_0 = 0\}$. -/
abbrev WeightZeroMatrixParam (K : Type*) [CommRing K] (n : ℕ) : Type _ :=
  {p : (Fin n → K) × Matrix (Fin n) (Fin n) K // p.2 ^ 2 = 0 ∧ Matrix.mulVec p.2 p.1 = 0}

/-- Definitional unfolding of `WeightZeroMatrixParam`. -/
theorem WeightZeroMatrixParam_def (K : Type*) [CommRing K] (n : ℕ) :
    WeightZeroMatrixParam K n =
      {p : (Fin n → K) × Matrix (Fin n) (Fin n) K //
        p.2 ^ 2 = 0 ∧ Matrix.mulVec p.2 p.1 = 0} := rfl

/-- Extensionality for `WeightZeroMatrixParam K n`. -/
@[ext]
theorem WeightZeroMatrixParam.ext {K : Type*} [CommRing K] {n : ℕ}
    {p q : WeightZeroMatrixParam K n} (h1 : p.1.1 = q.1.1) (h2 : p.1.2 = q.1.2) : p = q :=
  Subtype.ext (Prod.ext h1 h2)

/-- Canonical bijection between weight-$0$ Rota–Baxter operators on `TruncPolyAlg K n` and
`WeightZeroParam K n`. -/
def rotaBaxterZeroEquivParam (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    RotaBaxterOperator (0 : K) (TruncPolyAlg K n) ≃ WeightZeroParam K n where
  toFun P :=
    ⟨(⟨P 1, apply_one_mem_linPart_of_isRotaBaxterOperator_zero P.isRotaBaxterOperator⟩,
      (P.toLinearMap.comp (linPart K n).subtype).codRestrict (linPart K n) fun u ↦
        range_le_linPart_of_isRotaBaxterOperator_zero P.isRotaBaxterOperator ⟨u.1, rfl⟩),
      LinearMap.ext fun u ↦ Subtype.ext <| by
        simpa [pow_two, mul_apply_eq_comp] using
          apply_apply_eq_zero_of_isRotaBaxterOperator_zero P.isRotaBaxterOperator u.1,
      Subtype.ext <|
        apply_apply_eq_zero_of_isRotaBaxterOperator_zero P.isRotaBaxterOperator 1⟩
  invFun p :=
    RotaBaxterOperator.ofIsRotaBaxterOperator (wtZeroOp p.1.1 p.1.2)
      (isRotaBaxterOperator_zero_wtZeroOp_of_sq_eq_zero p.2.1 p.2.2)
  left_inv P := RotaBaxterOperator.ext <| LinearMap.congr_fun <|
    linearMap_ext_of_one_of_linPart (wtZeroOp_one _ _) fun u hu ↦
      wtZeroOp_coe_linPart _ _ ⟨u, hu⟩
  right_inv p := WeightZeroParam.ext (Subtype.ext (wtZeroOp_one p.1.1 p.1.2))
    (LinearMap.ext fun u ↦ Subtype.ext (wtZeroOp_coe_linPart p.1.1 p.1.2 u))

/-- Definitional unfolding of `rotaBaxterZeroEquivParam`. -/
theorem rotaBaxterZeroEquivParam_def (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (P : RotaBaxterOperator (0 : K) (TruncPolyAlg K n)) :
    (rotaBaxterZeroEquivParam K n P).1 =
      (⟨P 1, apply_one_mem_linPart_of_isRotaBaxterOperator_zero P.isRotaBaxterOperator⟩,
        (P.toLinearMap.comp (linPart K n).subtype).codRestrict (linPart K n) fun u ↦
          range_le_linPart_of_isRotaBaxterOperator_zero P.isRotaBaxterOperator ⟨u.1, rfl⟩) :=
  rfl

/-- First parameter component of `rotaBaxterZeroEquivParam K n P` coerces to `P 1`. -/
@[simp]
theorem rotaBaxterZeroEquivParam_apply_fst_coe {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (P : RotaBaxterOperator (0 : K) (TruncPolyAlg K n)) :
    ((rotaBaxterZeroEquivParam K n P).1.1 : TruncPolyAlg K n) = P 1 := rfl

/-- Second parameter component of `rotaBaxterZeroEquivParam K n P` acts on `u ∈ linPart K n` as
`P (u : TruncPolyAlg K n)`. -/
@[simp]
theorem rotaBaxterZeroEquivParam_apply_snd_apply_coe {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (P : RotaBaxterOperator (0 : K) (TruncPolyAlg K n)) (u : linPart K n) :
    ((rotaBaxterZeroEquivParam K n P).1.2 u : TruncPolyAlg K n) = P (u : TruncPolyAlg K n) := rfl

/-- Inverse of `rotaBaxterZeroEquivParam` has underlying linear map `wtZeroOp p.1.1 p.1.2`. -/
@[simp]
theorem rotaBaxterZeroEquivParam_symm_toLinearMap {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (p : WeightZeroParam K n) :
    ((rotaBaxterZeroEquivParam K n).symm p).toLinearMap = wtZeroOp p.1.1 p.1.2 := rfl

/-- Pointwise evaluation of `(rotaBaxterZeroEquivParam K n).symm p`. -/
@[simp]
theorem rotaBaxterZeroEquivParam_symm_apply {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (p : WeightZeroParam K n) (x : TruncPolyAlg K n) :
    (rotaBaxterZeroEquivParam K n).symm p x = wtZeroOp p.1.1 p.1.2 x := rfl

/-- Canonical bijection between `WeightZeroParam K n` and `WeightZeroMatrixParam K n` via
`barXBasis K n`. -/
def weightZeroParamEquivMatrixParam (K : Type*) [CommRing K] (n : ℕ) :
    WeightZeroParam K n ≃ WeightZeroMatrixParam K n where
  toFun p :=
    ⟨(linCoord (p.1.1 : TruncPolyAlg K n),
      LinearMap.toMatrix (barXBasis K n) (barXBasis K n) p.1.2),
      by rw [LinearMap.toMatrix_pow, p.2.1, map_zero],
      by
        have hm := LinearMap.toMatrix_mulVec_repr (barXBasis K n) (barXBasis K n) p.1.2 p.1.1
        have hrepr : ⇑((barXBasis K n).repr p.1.1) = linCoord (p.1.1 : TruncPolyAlg K n) :=
          funext (barXBasis_repr_apply p.1.1)
        rw [hrepr] at hm
        rw [hm, p.2.2, map_zero]; rfl⟩
  invFun q :=
    ⟨((linPartEquivFun K n).symm q.1.1,
      Matrix.toLin (barXBasis K n) (barXBasis K n) q.1.2),
      by rw [← Matrix.toLin_pow, q.2.1, map_zero],
      by
        dsimp only
        have hmv := Matrix.repr_toLin (barXBasis K n) (barXBasis K n) q.1.2
          ((linPartEquivFun K n).symm q.1.1)
        have hrepr : ⇑((barXBasis K n).repr ((linPartEquivFun K n).symm q.1.1)) = q.1.1 := by
          ext i; rw [barXBasis_repr_apply]
          exact congr_fun ((linPartEquivFun K n).apply_symm_apply q.1.1) i
        rw [hrepr, q.2.2] at hmv
        apply (barXBasis K n).repr.injective
        ext i; rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]; exact congr_fun hmv i⟩
  left_inv p := WeightZeroParam.ext
    (by apply (linPartEquivFun K n).injective; rw [(linPartEquivFun K n).apply_symm_apply]; rfl)
    (Matrix.toLin_toMatrix _ _ _)
  right_inv q := WeightZeroMatrixParam.ext
    (by
      change linCoord ((linPartEquivFun K n).symm q.1.1 : TruncPolyAlg K n) = q.1.1
      exact (linPartEquivFun K n).apply_symm_apply q.1.1)
    (LinearMap.toMatrix_toLin _ _ _)

/-- Definitional unfolding of `weightZeroParamEquivMatrixParam`. -/
theorem weightZeroParamEquivMatrixParam_def (K : Type*) [CommRing K] (n : ℕ)
    (p : WeightZeroParam K n) :
    (weightZeroParamEquivMatrixParam K n p).1 =
      (linCoord (p.1.1 : TruncPolyAlg K n),
        LinearMap.toMatrix (barXBasis K n) (barXBasis K n) p.1.2) := rfl

/-- Canonical bijection between weight-$0$ Rota–Baxter operators on `TruncPolyAlg K n` and
`WeightZeroMatrixParam K n`. -/
def rotaBaxterZeroEquivMatrixParam (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    RotaBaxterOperator (0 : K) (TruncPolyAlg K n) ≃ WeightZeroMatrixParam K n :=
  (rotaBaxterZeroEquivParam K n).trans (weightZeroParamEquivMatrixParam K n)

/-- Definitional unfolding of `rotaBaxterZeroEquivMatrixParam`. -/
theorem rotaBaxterZeroEquivMatrixParam_def (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    rotaBaxterZeroEquivMatrixParam K n =
      (rotaBaxterZeroEquivParam K n).trans (weightZeroParamEquivMatrixParam K n) := rfl

/-- Vector coordinate component of `rotaBaxterZeroEquivMatrixParam K n P` is `linCoord (P 1)`. -/
@[simp] theorem rotaBaxterZeroEquivMatrixParam_apply_fst {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (P : RotaBaxterOperator (0 : K) (TruncPolyAlg K n)) :
    (rotaBaxterZeroEquivMatrixParam K n P).1.1 = linCoord (P 1) := rfl

/-- Matrix block component of `rotaBaxterZeroEquivMatrixParam K n P` has `(i, j)`-entry
`linCoord (P (barX K n j)) i`. -/
@[simp] theorem rotaBaxterZeroEquivMatrixParam_apply_snd_apply {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (P : RotaBaxterOperator (0 : K) (TruncPolyAlg K n)) (i j : Fin n) :
    (rotaBaxterZeroEquivMatrixParam K n P).1.2 i j = linCoord (P (barX K n j)) i := by
  rw [rotaBaxterZeroEquivMatrixParam_def, Equiv.trans_apply, weightZeroParamEquivMatrixParam_def]
  dsimp only
  rw [LinearMap.toMatrix_apply, barXBasis_repr_apply, rotaBaxterZeroEquivParam_apply_snd_apply_coe,
    coe_barXBasis_apply]

/-- Assembling the image of `P` under `rotaBaxterZeroEquivMatrixParam` into `wtZeroBlockMatrix`
recovers the matrix of `P` in `stdBasis K n`. -/
theorem wtZeroBlockMatrix_rotaBaxterZeroEquivMatrixParam {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (P : RotaBaxterOperator (0 : K) (TruncPolyAlg K n)) :
    wtZeroBlockMatrix (rotaBaxterZeroEquivMatrixParam K n P).1.1
        (rotaBaxterZeroEquivMatrixParam K n P).1.2 =
      LinearMap.toMatrix (stdBasis K n) (stdBasis K n) P.toLinearMap := by
  ext r c
  rcases r with u | i <;> rcases c with v | j
  · cases u; cases v
    simpa [LinearMap.toMatrix_apply] using
      (mem_linPart_iff.mp (apply_one_mem_linPart_of_isRotaBaxterOperator_zero
        P.isRotaBaxterOperator)).symm
  · cases u
    simpa [LinearMap.toMatrix_apply] using
      (mem_linPart_iff.mp (range_le_linPart_of_isRotaBaxterOperator_zero
        P.isRotaBaxterOperator ⟨barX K n j, rfl⟩)).symm
  · cases v
    simp [LinearMap.toMatrix_apply]
  · simp [LinearMap.toMatrix_apply]

/-- The inverse of `rotaBaxterZeroEquivMatrixParam K n` acts as the linear map determined by
`wtZeroBlockMatrix q.1.1 q.1.2` in `stdBasis K n`. -/
@[simp]
theorem rotaBaxterZeroEquivMatrixParam_symm_toLinearMap {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (q : WeightZeroMatrixParam K n) :
    ((rotaBaxterZeroEquivMatrixParam K n).symm q).toLinearMap =
      Matrix.toLin (stdBasis K n) (stdBasis K n) (wtZeroBlockMatrix q.1.1 q.1.2) := by
  apply (LinearMap.toMatrix (stdBasis K n) (stdBasis K n)).injective
  rw [LinearMap.toMatrix_toLin, ← wtZeroBlockMatrix_rotaBaxterZeroEquivMatrixParam,
    Equiv.apply_symm_apply]

/-- Pointwise evaluation of `(rotaBaxterZeroEquivMatrixParam K n).symm q`. -/
@[simp]
theorem rotaBaxterZeroEquivMatrixParam_symm_apply {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (q : WeightZeroMatrixParam K n) (x : TruncPolyAlg K n) :
    (rotaBaxterZeroEquivMatrixParam K n).symm q x =
      Matrix.toLin (stdBasis K n) (stdBasis K n) (wtZeroBlockMatrix q.1.1 q.1.2) x := by
  rw [← RotaBaxterOperator.toLinearMap_apply, rotaBaxterZeroEquivMatrixParam_symm_toLinearMap]

end WeightZeroOperatorAndMatrix

section WeightZeroExampleNThree

/-- Explicit $4 \times 4$ matrix form of a weight-$0$ Rota–Baxter operator for $n = 3$ in the
ordered basis $(1, \bar{x}_1, \bar{x}_2, \bar{x}_3)$. -/
def wtZeroFinFourMatrix {K : Type*} [CommRing K] (a : Fin 3 → K)
    (L : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of <| Fin.cases (fun _ ↦ 0) (fun i ↦ Fin.cases (a i) (L i))

/-- Definitional unfolding of `wtZeroFinFourMatrix`. -/
theorem wtZeroFinFourMatrix_def {K : Type*} [CommRing K] (a : Fin 3 → K)
    (L : Matrix (Fin 3) (Fin 3) K) :
    wtZeroFinFourMatrix a L =
      Matrix.of (Fin.cases (fun _ ↦ 0) (fun i ↦ Fin.cases (a i) (L i))) := rfl

/-- The `(0, 0)` entry of `wtZeroFinFourMatrix a L` is `0`. -/
@[simp] theorem wtZeroFinFourMatrix_zero_zero {K : Type*} [CommRing K] (a : Fin 3 → K)
    (L : Matrix (Fin 3) (Fin 3) K) : wtZeroFinFourMatrix a L 0 0 = 0 := rfl

/-- The `(0, j.succ)` entry of `wtZeroFinFourMatrix a L` is `0`. -/
@[simp] theorem wtZeroFinFourMatrix_zero_succ {K : Type*} [CommRing K] (a : Fin 3 → K)
    (L : Matrix (Fin 3) (Fin 3) K) (j : Fin 3) : wtZeroFinFourMatrix a L 0 j.succ = 0 := rfl

/-- The `(i.succ, 0)` entry of `wtZeroFinFourMatrix a L` is `a i`. -/
@[simp] theorem wtZeroFinFourMatrix_succ_zero {K : Type*} [CommRing K] (a : Fin 3 → K)
    (L : Matrix (Fin 3) (Fin 3) K) (i : Fin 3) : wtZeroFinFourMatrix a L i.succ 0 = a i := rfl

/-- The `(i.succ, j.succ)` entry of `wtZeroFinFourMatrix a L` is `L i j`. -/
@[simp] theorem wtZeroFinFourMatrix_succ_succ {K : Type*} [CommRing K] (a : Fin 3 → K)
    (L : Matrix (Fin 3) (Fin 3) K) (i j : Fin 3) :
    wtZeroFinFourMatrix a L i.succ j.succ = L i j := rfl

/-- Matching between the `finBasis K 3` matrix of $P$ being `wtZeroFinFourMatrix a L` and its
`stdBasis K 3` matrix being `wtZeroBlockMatrix a L`. -/
theorem toMatrix_finBasis_three_eq_wtZeroFinFourMatrix_iff {K : Type*} [CommRing K]
    (P : Module.End K (TruncPolyAlg K 3)) (a : Fin 3 → K) (L : Matrix (Fin 3) (Fin 3) K) :
    LinearMap.toMatrix (finBasis K 3) (finBasis K 3) P = wtZeroFinFourMatrix a L ↔
      LinearMap.toMatrix (stdBasis K 3) (stdBasis K 3) P = wtZeroBlockMatrix a L := by
  constructor <;> intro h <;> ext r c
  · rcases r with u | i <;> rcases c with v | j
    · cases u; cases v
      simpa [LinearMap.toMatrix_apply] using
        congr_arg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 0 0) h
    · cases u
      simpa [LinearMap.toMatrix_apply] using
        congr_arg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 0 j.succ) h
    · cases v
      simpa [LinearMap.toMatrix_apply] using
        congr_arg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M i.succ 0) h
    · simpa [LinearMap.toMatrix_apply] using
        congr_arg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M i.succ j.succ) h
  · refine Fin.cases (fun c' ↦ ?_) (fun i c' ↦ ?_) r c
    · refine Fin.cases ?_ (fun j ↦ ?_) c'
      · simpa [LinearMap.toMatrix_apply] using
          congr_arg (fun M : Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) K ↦ M (.inl ()) (.inl ())) h
      · simpa [LinearMap.toMatrix_apply] using
          congr_arg (fun M : Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) K ↦ M (.inl ()) (.inr j)) h
    · refine Fin.cases ?_ (fun j ↦ ?_) c'
      · simpa [LinearMap.toMatrix_apply] using
          congr_arg (fun M : Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) K ↦ M (.inr i) (.inl ())) h
      · simpa [LinearMap.toMatrix_apply] using
          congr_arg (fun M : Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) K ↦ M (.inr i) (.inr j)) h

/-- For $n = 3$ over a field $K$ of characteristic zero, $P : R \to_K R$ is a weight-$0$
Rota–Baxter operator iff its matrix in `finBasis K 3` is `wtZeroFinFourMatrix a L` with
$L^2 = 0$ and $L a = 0$. -/
theorem isRotaBaxterOperator_zero_three_iff_exists_wtZeroFinFourMatrix
    {K : Type*} [Field K] [CharZero K] (P : Module.End K (TruncPolyAlg K 3)) :
    IsRotaBaxterOperator (0 : K) P ↔
      ∃ (a : Fin 3 → K) (L : Matrix (Fin 3) (Fin 3) K),
        L ^ 2 = 0 ∧ Matrix.mulVec L a = 0 ∧
          LinearMap.toMatrix (finBasis K 3) (finBasis K 3) P = wtZeroFinFourMatrix a L := by
  rw [isRotaBaxterOperator_zero_iff_exists_wtZeroBlockMatrix]
  exact exists₂_congr fun a L ↦ by rw [toMatrix_finBasis_three_eq_wtZeroFinFourMatrix_iff]

/-- Sample column vector $a = (1, 0, 0)^T$ for a non-degenerate $n = 3$ witness. -/
def wtZeroNThreeSampleVec (K : Type*) [CommRing K] : Fin 3 → K := Pi.single 0 1

/-- Definitional unfolding of `wtZeroNThreeSampleVec`. -/
theorem wtZeroNThreeSampleVec_def (K : Type*) [CommRing K] :
    wtZeroNThreeSampleVec K = Pi.single 0 1 := rfl

/-- Sample $3 \times 3$ nilpotent matrix $L = E_{0, 1}$ for a non-degenerate $n = 3$ witness. -/
def wtZeroNThreeSampleMatrix (K : Type*) [CommRing K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.single 0 1 1

/-- Definitional unfolding of `wtZeroNThreeSampleMatrix`. -/
theorem wtZeroNThreeSampleMatrix_def (K : Type*) [CommRing K] :
    wtZeroNThreeSampleMatrix K = Matrix.single 0 1 1 := rfl

private theorem wtZeroNThreeSampleMatrix_sq_eq_zero (K : Type*) [CommRing K] :
    wtZeroNThreeSampleMatrix K ^ 2 = 0 := by
  rw [pow_two (wtZeroNThreeSampleMatrix K), wtZeroNThreeSampleMatrix_def]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [Matrix.single]

private theorem wtZeroNThreeSampleMatrix_mulVec_sampleVec_eq_zero (K : Type*) [CommRing K] :
    Matrix.mulVec (wtZeroNThreeSampleMatrix K) (wtZeroNThreeSampleVec K) = 0 := by
  rw [wtZeroNThreeSampleMatrix_def, wtZeroNThreeSampleVec_def]
  ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; simp [Matrix.single]

/-- Concrete non-degenerate weight-$0$ Rota–Baxter operator on `TruncPolyAlg K 3` with
$P(1) = \bar{x}_1$, $P(\bar{x}_1) = 0$, $P(\bar{x}_2) = \bar{x}_1$, and $P(\bar{x}_3) = 0$. -/
def wtZeroNThreeSampleOp (K : Type*) [CommRing K] : Module.End K (TruncPolyAlg K 3) :=
  Matrix.toLin (finBasis K 3) (finBasis K 3)
    (wtZeroFinFourMatrix (wtZeroNThreeSampleVec K) (wtZeroNThreeSampleMatrix K))

/-- Definitional unfolding of `wtZeroNThreeSampleOp`. -/
theorem wtZeroNThreeSampleOp_def (K : Type*) [CommRing K] :
    wtZeroNThreeSampleOp K = Matrix.toLin (finBasis K 3) (finBasis K 3)
      (wtZeroFinFourMatrix (wtZeroNThreeSampleVec K) (wtZeroNThreeSampleMatrix K)) := rfl

/-- `wtZeroNThreeSampleOp K` is a weight-$0$ Rota–Baxter operator on `TruncPolyAlg K 3`. -/
theorem isRotaBaxterOperator_zero_wtZeroNThreeSampleOp (K : Type*) [CommRing K] :
    IsRotaBaxterOperator (0 : K) (wtZeroNThreeSampleOp K) := by
  have hM : LinearMap.toMatrix (stdBasis K 3) (stdBasis K 3) (wtZeroNThreeSampleOp K) =
      wtZeroBlockMatrix (wtZeroNThreeSampleVec K) (wtZeroNThreeSampleMatrix K) := by
    rw [← toMatrix_finBasis_three_eq_wtZeroFinFourMatrix_iff, wtZeroNThreeSampleOp_def,
      LinearMap.toMatrix_toLin]
  refine isRotaBaxterOperator_zero_of_range_le_of_sq_eq_zero ?_ ?_
  · exact (range_le_linPart_iff_exists_toMatrix_stdBasis_eq_wtZeroBlockMatrix _).mpr ⟨_, _, hM⟩
  · apply (LinearMap.toMatrix (stdBasis K 3) (stdBasis K 3)).injective
    rw [← LinearMap.toMatrix_pow, map_zero, hM, wtZeroBlockMatrix_sq_eq_zero_iff]
    exact ⟨wtZeroNThreeSampleMatrix_sq_eq_zero K,
      wtZeroNThreeSampleMatrix_mulVec_sampleVec_eq_zero K⟩

/-- Evaluation of `wtZeroNThreeSampleOp K` on `1` equals `barX K 3 0`. -/
@[simp] theorem wtZeroNThreeSampleOp_one (K : Type*) [CommRing K] :
    wtZeroNThreeSampleOp K 1 = barX K 3 0 := by
  rw [wtZeroNThreeSampleOp_def, ← finBasis_zero (K := K) (n := 3), Matrix.toLin_self,
    Fin.sum_univ_succ, wtZeroFinFourMatrix_zero_zero, zero_smul, zero_add]
  simp_rw [wtZeroFinFourMatrix_succ_zero, finBasis_succ, wtZeroNThreeSampleVec_def]
  rw [Fin.sum_univ_three]; simp

/-- Over any nontrivial commutative ring $K$, `wtZeroNThreeSampleOp K 1 ≠ 0` (so $v_0 \ne 0$). -/
theorem wtZeroNThreeSampleOp_one_ne_zero (K : Type*) [CommRing K] [Nontrivial K] :
    wtZeroNThreeSampleOp K 1 ≠ 0 := by
  rw [wtZeroNThreeSampleOp_one]; intro h
  have h0 := congr_arg (fun x ↦ linCoord x 0) h; simp at h0

/-- Evaluation of `wtZeroNThreeSampleOp K` on `barX K 3 1` equals `barX K 3 0`. -/
@[simp] theorem wtZeroNThreeSampleOp_barX_one (K : Type*) [CommRing K] :
    wtZeroNThreeSampleOp K (barX K 3 1) = barX K 3 0 := by
  rw [wtZeroNThreeSampleOp_def, ← finBasis_succ (K := K) (n := 3) 1, Matrix.toLin_self,
    Fin.sum_univ_succ, wtZeroFinFourMatrix_zero_succ, zero_smul, zero_add]
  simp_rw [wtZeroFinFourMatrix_succ_succ, finBasis_succ, wtZeroNThreeSampleMatrix_def]
  rw [Fin.sum_univ_three]; simp [Matrix.single]

/-- Over any nontrivial commutative ring $K$, `wtZeroNThreeSampleOp K (barX K 3 1) ≠ 0` (so
$L \ne 0$). -/
theorem wtZeroNThreeSampleOp_barX_one_ne_zero (K : Type*) [CommRing K] [Nontrivial K] :
    wtZeroNThreeSampleOp K (barX K 3 1) ≠ 0 := by
  rw [wtZeroNThreeSampleOp_barX_one]; intro h
  have h0 := congr_arg (fun x ↦ linCoord x 0) h; simp at h0

/-- Negative benchmark: over any nontrivial commutative ring $K$ and any $n \in \mathbb{N}$, the
identity map on `TruncPolyAlg K n` is not a weight-$0$ Rota–Baxter operator. -/
theorem not_isRotaBaxterOperator_zero_id (K : Type*) [CommRing K] [Nontrivial K] (n : ℕ) :
    ¬ IsRotaBaxterOperator (0 : K) (LinearMap.id : Module.End K (TruncPolyAlg K n)) := by
  intro h
  have h11 := (isRotaBaxterOperator_zero_iff_paper _).mp h 1 1
  simp only [LinearMap.id_apply, mul_one] at h11
  have h0 : (1 : TruncPolyAlg K n) - 1 = 1 + 1 - 1 := congr_arg (· - 1) h11
  rw [sub_self, add_sub_cancel_right] at h0; exact one_ne_zero h0.symm

end WeightZeroExampleNThree

end
end Papers.arxiv_2605_15670
