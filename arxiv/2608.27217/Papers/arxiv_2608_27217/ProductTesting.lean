module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oren Akresh, Jacob Beckey, "Tight Bounds
   for Purity and Product Testing from Partial Transposition", arXiv:2608.27217,
   https://arxiv.org/abs/2608.27217. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27217.PurityTesting
public import CslibFrontier.Foundations.Quantum.Bipartite
public import Mathlib.MeasureTheory.Measure.Prod
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Logic.Equiv.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PPT-BOTH Product Testing Lower Bound (Theorem 4)

Formalizes the bipartite (`k = 2`) product-testing bias bound and sample-complexity lower bound
against PPT-BOTH measurements from Oren Akresh and Jacob Beckey, *Tight Bounds for Purity and
Product Testing from Partial Transposition* (`arXiv:2608.27217`, Main Text, End Matter, and
Supplemental Material):

* **Bipartite distinguishing bias bound (`thm:product-testing-LB`, `main.tex` lines 235–257,
  353–371, 595–624)**: for every `d ≥ 1`, `n : ℕ`, and PPT-BOTH effect `M` on
  `(ℂ^d ⊗ ℂ^d)^{⊗ n}` (where partial transposition `Γ_S` transposes both `A_i` and `B_i` for
  each `i ∈ S`),
  `‖tr(M (ρ_prod^(n) - τ_{d²}^{⊗ n}))‖ ≤ n (n - 1) / d` and
  `‖tr(M (ρ_prod^(n) - ρ_far^(n)))‖ ≤ n (n - 1) / d + n (n - 1) / (2 d²)`.
* **Haar bipartite entanglement concentration**: via the exact 2-copy Haar reduced-purity
  expectation `𝔼_{U ∈ U(d²)}[tr(ψ_A(U)²)] = 2 d / (d² + 1)` and Markov's inequality, a
  Haar-random pure state on `ℂ^d ⊗ ℂ^d` is `ε`-close to the product states with probability at
  most `2 d / ((d² + 1) (1 - ε²)²)`.
* **Theorem 4 (`thm:product-testing-LB`, `main.tex` lines 235–237, 549–624)**: for every
  `0 < ε < 1`, all `d ≥ 1` with `8 / (1 - ε²)² ≤ d`, and every PPT-BOTH `ε`-product tester `P`
  on `n` copies, `√d / 3 ≤ n` (so `n = Ω(√d)`).

## Main definitions

* `Papers.arxiv_2608_27217.bipartiteTensor`: the within-copy bipartite tensor product
  `A ⊗̃ B` on `(Fin n → ι × κ)`.
* `Papers.arxiv_2608_27217.bipartiteProdSymState`: the Haar-averaged `n`-copy product state
  `ρ_prod^(n) = σ_A^(n) ⊗̃ σ_B^(n)`.
* `Papers.arxiv_2608_27217.bipartiteFarSymState`: the Haar-averaged `n`-copy bipartite state
  `ρ_far^(n) = σ_{AB}^(n)`.
* `Papers.arxiv_2608_27217.IsProductTester`: two-outcome `n`-copy `ε`-product tester on
  `ℂ^d ⊗ ℂ^d`.

## Main results

* `Papers.arxiv_2608_27217.pptBoth_bipartite_prod_vs_maxMixed_bias_le`
* `Papers.arxiv_2608_27217.pptBoth_product_testing_bias_le`
* `Papers.arxiv_2608_27217.traceDistance_pureState_pureState`
* `Papers.arxiv_2608_27217.haar_integral_reduced_purity`
* `Papers.arxiv_2608_27217.pptBoth_product_testing_sample_lower_bound`
-/

public section

namespace Papers.arxiv_2608_27217

open Matrix Cslib.Quantum MeasureTheory
open scoped ComplexOrder Kronecker MatrixOrder

variable {ι κ : Type*}

/-! ### Within-copy bipartite tensor product `A ⊗̃ B` -/

/-- The within-copy bipartite tensor product `A ⊗̃ B` (`main.tex` lines 221, 598, 604) on
`(ℂ^ι ⊗ ℂ^κ)^{⊗ n}`, indexing Alice's and Bob's registers jointly by `Fin n → ι × κ`. -/
def bipartiteTensor {n : ℕ} (A : Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (B : Matrix (Fin n → κ) (Fin n → κ) ℂ) :
    Matrix (Fin n → ι × κ) (Fin n → ι × κ) ℂ :=
  Matrix.of fun x y => A (Prod.fst ∘ x) (Prod.fst ∘ y) * B (Prod.snd ∘ x) (Prod.snd ∘ y)

@[simp]
theorem bipartiteTensor_apply {n : ℕ} (A : Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (B : Matrix (Fin n → κ) (Fin n → κ) ℂ) (x y : Fin n → ι × κ) :
    bipartiteTensor A B x y =
      A (Prod.fst ∘ x) (Prod.fst ∘ y) * B (Prod.snd ∘ x) (Prod.snd ∘ y) := by
  rfl

/-- `bipartiteTensor A B` is the Kronecker product `A ⊗ₖ B` reindexed along
`Equiv.arrowProdEquivProdArrow`. -/
theorem bipartiteTensor_eq_reindex_kronecker {n : ℕ} (A : Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (B : Matrix (Fin n → κ) (Fin n → κ) ℂ) :
    bipartiteTensor A B =
      Matrix.reindex
        (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => ι) (fun _ => κ)).symm
        (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => ι) (fun _ => κ)).symm
        (A ⊗ₖ B) := by
  ext x y
  rfl

/-- `bipartiteTensor` is additive in the left argument. -/
theorem bipartiteTensor_add_left {n : ℕ} (A₁ A₂ : Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (B : Matrix (Fin n → κ) (Fin n → κ) ℂ) :
    bipartiteTensor (A₁ + A₂) B = bipartiteTensor A₁ B + bipartiteTensor A₂ B := by
  ext x y
  simp [bipartiteTensor_apply, add_mul]

/-- `bipartiteTensor` is additive in the right argument. -/
theorem bipartiteTensor_add_right {n : ℕ} (A : Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (B₁ B₂ : Matrix (Fin n → κ) (Fin n → κ) ℂ) :
    bipartiteTensor A (B₁ + B₂) = bipartiteTensor A B₁ + bipartiteTensor A B₂ := by
  ext x y
  simp [bipartiteTensor_apply, mul_add]

/-- `bipartiteTensor` respects subtraction in the left argument. -/
theorem bipartiteTensor_sub_left {n : ℕ} (A₁ A₂ : Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (B : Matrix (Fin n → κ) (Fin n → κ) ℂ) :
    bipartiteTensor (A₁ - A₂) B = bipartiteTensor A₁ B - bipartiteTensor A₂ B := by
  ext x y
  simp [bipartiteTensor_apply, sub_mul]

/-- `bipartiteTensor` respects subtraction in the right argument. -/
theorem bipartiteTensor_sub_right {n : ℕ} (A : Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (B₁ B₂ : Matrix (Fin n → κ) (Fin n → κ) ℂ) :
    bipartiteTensor A (B₁ - B₂) = bipartiteTensor A B₁ - bipartiteTensor A B₂ := by
  ext x y
  simp [bipartiteTensor_apply, mul_sub]

/-- `bipartiteTensor` is multiplicative: `(A₁ ⊗̃ B₁) * (A₂ ⊗̃ B₂) = (A₁ * A₂) ⊗̃ (B₁ * B₂)`. -/
theorem bipartiteTensor_mul [Fintype ι] [Fintype κ] {n : ℕ}
    (A₁ A₂ : Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (B₁ B₂ : Matrix (Fin n → κ) (Fin n → κ) ℂ) :
    bipartiteTensor A₁ B₁ * bipartiteTensor A₂ B₂ = bipartiteTensor (A₁ * A₂) (B₁ * B₂) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => ι) (fun _ => κ)
  ext x y
  simp only [Matrix.mul_apply, bipartiteTensor_apply]
  refine (Fintype.sum_equiv e _
      (fun p =>
        (A₁ (Prod.fst ∘ x) p.1 * B₁ (Prod.snd ∘ x) p.2) *
          (A₂ p.1 (Prod.fst ∘ y) * B₂ p.2 (Prod.snd ∘ y)))
      (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

/-- `bipartiteTensor` preserves Hermiticity. -/
theorem isHermitian_bipartiteTensor {n : ℕ} {A : Matrix (Fin n → ι) (Fin n → ι) ℂ}
    {B : Matrix (Fin n → κ) (Fin n → κ) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (bipartiteTensor A B).IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply, bipartiteTensor_apply, bipartiteTensor_apply,
    star_mul, mul_comm]
  have hAxy : star (A (Prod.fst ∘ y) (Prod.fst ∘ x)) = A (Prod.fst ∘ x) (Prod.fst ∘ y) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq _) _
  have hBxy : star (B (Prod.snd ∘ y) (Prod.snd ∘ x)) = B (Prod.snd ∘ x) (Prod.snd ∘ y) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB.eq _) _
  rw [hAxy, hBxy]

/-- Trace of `bipartiteTensor A B` is `tr(A) * tr(B)`. -/
theorem trace_bipartiteTensor [Fintype ι] [Fintype κ] {n : ℕ}
    (A : Matrix (Fin n → ι) (Fin n → ι) ℂ) (B : Matrix (Fin n → κ) (Fin n → κ) ℂ) :
    (bipartiteTensor A B).trace = A.trace * B.trace := by
  rw [bipartiteTensor_eq_reindex_kronecker, trace_reindex, Matrix.trace_kronecker]

/-- Trace norm of `bipartiteTensor A B` is `‖A‖₁ * ‖B‖₁`. -/
theorem traceNorm_bipartiteTensor [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {n : ℕ}
    (A : Matrix (Fin n → ι) (Fin n → ι) ℂ) (B : Matrix (Fin n → κ) (Fin n → κ) ℂ) :
    (bipartiteTensor A B).traceNorm = A.traceNorm * B.traceNorm := by
  rw [bipartiteTensor_eq_reindex_kronecker, traceNorm_reindex, traceNorm_kronecker]

/-- Partial transposition of `A ⊗̃ B` on sites `S ⊆ Fin n` acts simultaneously on `A` and `B`
(`main.tex` line 247). -/
theorem partialTranspose_bipartiteTensor {n : ℕ} (S : Finset (Fin n))
    (A : Matrix (Fin n → ι) (Fin n → ι) ℂ) (B : Matrix (Fin n → κ) (Fin n → κ) ℂ) :
    partialTranspose S (bipartiteTensor A B) =
      bipartiteTensor (partialTranspose S A) (partialTranspose S B) := by
  ext x y
  simp only [partialTranspose_apply, bipartiteTensor_apply]
  have h1 : Prod.fst ∘ swapOn S x y = swapOn S (Prod.fst ∘ x) (Prod.fst ∘ y) := by
    funext i; by_cases hi : i ∈ S <;> simp [hi]
  have h2 : Prod.fst ∘ swapOn S y x = swapOn S (Prod.fst ∘ y) (Prod.fst ∘ x) := by
    funext i; by_cases hi : i ∈ S <;> simp [hi]
  have h3 : Prod.snd ∘ swapOn S x y = swapOn S (Prod.snd ∘ x) (Prod.snd ∘ y) := by
    funext i; by_cases hi : i ∈ S <;> simp [hi]
  have h4 : Prod.snd ∘ swapOn S y x = swapOn S (Prod.snd ∘ y) (Prod.snd ∘ x) := by
    funext i; by_cases hi : i ∈ S <;> simp [hi]
  rw [h1, h2, h3, h4]

/-- The maximally mixed state on `ι × κ` is the Kronecker product `τ_ι ⊗ₖ τ_κ`. -/
theorem maxMixed_prod_eq_kronecker [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    maxMixed (ι × κ) = maxMixed ι ⊗ₖ maxMixed κ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [maxMixed_apply, kroneckerMap_apply, maxMixed_apply, maxMixed_apply]
  by_cases ha : a₁ = a₂
  · by_cases hb : b₁ = b₂
    · subst ha; subst hb
      simp only [↓reduceIte, Fintype.card_prod, Nat.cast_mul, mul_inv]
    · have hne : (a₁, b₁) ≠ (a₂, b₂) := fun h => hb (Prod.mk.inj h).2
      rw [ite_eq_right hne, ite_eq_right hb, mul_zero]
  · have hne : (a₁, b₁) ≠ (a₂, b₂) := fun h => ha (Prod.mk.inj h).1
    rw [ite_eq_right hne, ite_eq_right ha, zero_mul]

/-- `bipartiteTensor` distributes over `tensorWithTail` with maximally mixed tails. -/
theorem bipartiteTensor_tensorWithTail_maxMixed [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {m n : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin m → ι) (Fin m → ι) ℂ) (B : Matrix (Fin m → κ) (Fin m → κ) ℂ) :
    bipartiteTensor (tensorWithTail hm A (maxMixed ι)) (tensorWithTail hm B (maxMixed κ)) =
      tensorWithTail hm (bipartiteTensor A B) (maxMixed (ι × κ)) := by
  ext x y
  simp only [bipartiteTensor_apply, tensorWithTail_apply]
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) rfl ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [maxMixed_prod_eq_kronecker]
  rfl

/-- `bipartiteTensor` of `tensorPower n ρ` and `tensorPower n σ` equals `tensorPower n (ρ ⊗ₖ σ)`. -/
theorem bipartiteTensor_tensorPower {n : ℕ} (ρ : Matrix ι ι ℂ) (σ : Matrix κ κ ℂ) :
    bipartiteTensor (tensorPower n ρ) (tensorPower n σ) = tensorPower n (ρ ⊗ₖ σ) := by
  ext x y
  simp only [bipartiteTensor_apply, tensorPower_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rfl

/-- `pureState (prodState u v) = pureState u ⊗ₖ pureState v`. -/
theorem pureState_prodState (u : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ κ) :
    pureState (prodState u v) = pureState u ⊗ₖ pureState v := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [pureState_apply, prodState_apply, kroneckerMap_apply, star_mul]
  ring

/-- Partial transposition on the last site fixes `tensorWithTail (Nat.le_succ m) A (maxMixed ι)`. -/
theorem partialTranspose_last_tensorWithTail_maxMixed [Fintype ι] [DecidableEq ι] (m : ℕ)
    (A : Matrix (Fin m → ι) (Fin m → ι) ℂ) :
    partialTranspose {Fin.last m} (tensorWithTail (Nat.le_succ m) A (maxMixed ι)) =
      tensorWithTail (Nat.le_succ m) A (maxMixed ι) := by
  ext x y
  simp only [partialTranspose_apply, tensorWithTail_apply]
  have h1 : (fun i : Fin m => swapOn {Fin.last m} x y (Fin.castLE (Nat.le_succ m) i)) =
      fun i : Fin m => x (Fin.castLE (Nat.le_succ m) i) := by
    funext i
    have hne : Fin.castLE (Nat.le_succ m) i ≠ Fin.last m := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castLE, Fin.val_last] at this
      omega
    simp [hne]
  have h2 : (fun i : Fin m => swapOn {Fin.last m} y x (Fin.castLE (Nat.le_succ m) i)) =
      fun i : Fin m => y (Fin.castLE (Nat.le_succ m) i) := by
    funext i
    have hne : Fin.castLE (Nat.le_succ m) i ≠ Fin.last m := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castLE, Fin.val_last] at this
      omega
    simp [hne]
  rw [h1, h2]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have hjeq : j = Fin.last m := by
    apply Fin.ext
    have hjlt := j.2
    simp only [Fin.val_last]
    omega
  subst hjeq
  simp only [swapOn_apply, Finset.mem_singleton, ↓reduceIte, maxMixed_apply]
  by_cases hxy : x (Fin.last m) = y (Fin.last m)
  · simp [hxy]
  · have hyx : y (Fin.last m) ≠ x (Fin.last m) := Ne.symm hxy
    rw [ite_eq_right hyx, ite_eq_right hxy]

/-! ### Bipartite distinguishing ensembles `ρ_prod^(n)` and `ρ_far^(n)` -/

/-- The Haar-averaged `n`-copy bipartite product state `ρ_prod^(n) = σ_A^(n) ⊗̃ σ_B^(n)`
(`main.tex` Eq. (242), (604)). -/
noncomputable def bipartiteProdSymState (d n : ℕ) :
    Matrix (Fin n → Fin d × Fin d) (Fin n → Fin d × Fin d) ℂ :=
  bipartiteTensor (symState (Fin d) n) (symState (Fin d) n)

/-- The Haar-averaged `n`-copy global bipartite pure state `ρ_far^(n) = σ_{AB}^(n)`
(`main.tex` Eq. (242), (598)). -/
noncomputable def bipartiteFarSymState (d n : ℕ) :
    Matrix (Fin n → Fin d × Fin d) (Fin n → Fin d × Fin d) ℂ :=
  symState (Fin d × Fin d) n

/-- At `n = 0`, `ρ_prod^(0) = 1`. -/
theorem bipartiteProdSymState_zero (d : ℕ) : bipartiteProdSymState d 0 = 1 := by
  ext x y
  simp only [bipartiteProdSymState, bipartiteTensor_apply, symState_zero, Matrix.one_apply]
  have h1 : Prod.fst ∘ x = Prod.fst ∘ y := Subsingleton.elim _ _
  have h2 : Prod.snd ∘ x = Prod.snd ∘ y := Subsingleton.elim _ _
  have hxy : x = y := Subsingleton.elim _ _
  rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hxy, mul_one]

/-- At `n = 1`, `ρ_prod^(1) = τ_{d²}^{⊗ 1}` (`main.tex` line 606). -/
theorem bipartiteProdSymState_one (d : ℕ) :
    bipartiteProdSymState d 1 = tensorPower 1 (maxMixed (Fin d × Fin d)) := by
  rw [bipartiteProdSymState, symState_one_eq_tensorPower_maxMixed,
    bipartiteTensor_tensorPower, ← maxMixed_prod_eq_kronecker]

/-- `ρ_prod^(n)` equals the product Haar expectation
`𝔼_{U, V ∈ U(d)}[(|ψ_A(U)⟩⟨ψ_A(U)| ⊗ |ψ_B(V)⟩⟨ψ_B(V)|)^{⊗ n}]` (`main.tex` Eq. (242)). -/
theorem bipartiteProdSymState_eq_haar_average {d : ℕ} (hd : 1 ≤ d)
    [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin d) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] (n : ℕ) :
    matrixIntegral (μ.prod μ)
        (fun p : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
          tensorPower n (pureState (prodState (haarPureState p.1 ⟨0, hd⟩)
            (haarPureState p.2 ⟨0, hd⟩)))) =
      bipartiteProdSymState d n := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  ext x y
  rw [matrixIntegral_apply, bipartiteProdSymState, bipartiteTensor_apply]
  let f : Matrix.unitaryGroup (Fin d) ℂ → ℂ :=
    fun U => tensorPower n (pureState (haarPureState U ⟨0, hd⟩)) (Prod.fst ∘ x) (Prod.fst ∘ y)
  let g : Matrix.unitaryGroup (Fin d) ℂ → ℂ :=
    fun V => tensorPower n (pureState (haarPureState V ⟨0, hd⟩)) (Prod.snd ∘ x) (Prod.snd ∘ y)
  have hfn :
      (fun p : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
          tensorPower n (pureState (prodState (haarPureState p.1 ⟨0, hd⟩)
            (haarPureState p.2 ⟨0, hd⟩))) x y) =
        fun p => f p.1 * g p.2 := by
    funext p
    rw [pureState_prodState, ← bipartiteTensor_tensorPower, bipartiteTensor_apply]
  rw [hfn, MeasureTheory.integral_prod_mul f g]
  have hA := congrFun (congrFun (haar_average_pureState_tensorPower (⟨0, hd⟩ : Fin d) μ n)
    (Prod.fst ∘ x)) (Prod.fst ∘ y)
  have hB := congrFun (congrFun (haar_average_pureState_tensorPower (⟨0, hd⟩ : Fin d) μ n)
    (Prod.snd ∘ x)) (Prod.snd ∘ y)
  simp only [matrixIntegral_apply] at hA hB
  rw [hA, hB]

/-- `ρ_far^(n)` equals the Haar expectation `𝔼_{U ∈ U(d²)}[|ψ(U)⟩⟨ψ(U)|^{⊗ n}]`
(`main.tex` Eq. (242)). -/
theorem bipartiteFarSymState_eq_haar_average {d : ℕ} (hd : 1 ≤ d)
    [MeasurableSpace (Matrix.unitaryGroup (Fin d × Fin d) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin d × Fin d) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Fin d × Fin d) ℂ)) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] (n : ℕ) :
    matrixIntegral μ
        (fun U : Matrix.unitaryGroup (Fin d × Fin d) ℂ =>
          tensorPower n (pureState (haarPureState U (⟨0, hd⟩, ⟨0, hd⟩)))) =
      bipartiteFarSymState d n :=
  haar_average_pureState_tensorPower (⟨0, hd⟩, ⟨0, hd⟩) μ n

/-! ### Bipartite telescoping identity and bias bound (`main.tex` Eq. (359)–(371), (600)–(623)) -/

/-- One-step bipartite depolarization difference (`main.tex` Eq. (608)–(610)):
`ρ_prod^(m+1) - ρ_prod^(m) ⊗ τ_{d²} = D_{m+1}(σ_A^(m+1)) ⊗̃ σ_B^(m+1) +
(σ_A^(m) ⊗ τ_d) ⊗̃ D_{m+1}(σ_B^(m+1))`. -/
theorem bipartiteProdSymState_succ_sub_tail (d m : ℕ) :
    bipartiteProdSymState d (m + 1) -
        tensorWithTail (Nat.le_succ m) (bipartiteProdSymState d m) (maxMixed (Fin d × Fin d)) =
      bipartiteTensor (singleDepolarize (Fin d) m) (symState (Fin d) (m + 1)) +
        bipartiteTensor
          (tensorWithTail (Nat.le_succ m) (symState (Fin d) m) (maxMixed (Fin d)))
          (singleDepolarize (Fin d) m) := by
  rw [bipartiteProdSymState, bipartiteProdSymState, ← bipartiteTensor_tensorWithTail_maxMixed,
    singleDepolarize_eq, bipartiteTensor_sub_left, bipartiteTensor_sub_right]
  abel

/-- Bipartite telescoping identity (`main.tex` Eq. (359)–(364), (607)–(610)):
for `k ≤ n`,
`ρ_prod^(n) - ρ_prod^(k) ⊗ τ_{d²}^{⊗ (n - k)} =
  ∑_{m=k}^{n-1} [D_{m+1}(σ_A^(m+1)) ⊗̃ σ_B^(m+1) +
    (σ_A^(m) ⊗ τ_d) ⊗̃ D_{m+1}(σ_B^(m+1))] ⊗ τ_{d²}^{⊗ (n - m - 1)}`. -/
theorem bipartiteProdSymState_sub_tail_eq_sum (d : ℕ) {k n : ℕ} (hk : k ≤ n) :
    bipartiteProdSymState d n -
        tensorWithTail hk (bipartiteProdSymState d k) (maxMixed (Fin d × Fin d)) =
      ∑ m ∈ (Finset.Ico k n).attach,
        tensorWithTail (Nat.succ_le_of_lt (Finset.mem_Ico.mp m.2).2)
          (bipartiteTensor (singleDepolarize (Fin d) m.1) (symState (Fin d) (m.1 + 1)) +
            bipartiteTensor
              (tensorWithTail (Nat.le_succ m.1) (symState (Fin d) m.1) (maxMixed (Fin d)))
              (singleDepolarize (Fin d) m.1))
          (maxMixed (Fin d × Fin d)) := by
  induction n with
  | zero =>
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    rw [tensorWithTail_self, sub_self, Finset.sum_eq_zero]
    intro m _
    have := Finset.mem_Ico.mp m.2
    omega
  | succ r ih =>
    by_cases hkr : k = r + 1
    · subst hkr
      rw [tensorWithTail_self, sub_self, Finset.sum_eq_zero]
      intro m _
      have := Finset.mem_Ico.mp m.2
      omega
    · have hk' : k ≤ r := by omega
      let f : (m : ℕ) → Matrix (Fin (m + 1) → Fin d × Fin d) (Fin (m + 1) → Fin d × Fin d) ℂ :=
        fun m =>
          bipartiteTensor (singleDepolarize (Fin d) m) (symState (Fin d) (m + 1)) +
            bipartiteTensor
              (tensorWithTail (Nat.le_succ m) (symState (Fin d) m) (maxMixed (Fin d)))
              (singleDepolarize (Fin d) m)
      have hterm :
          bipartiteProdSymState d (r + 1) -
              tensorWithTail hk (bipartiteProdSymState d k) (maxMixed (Fin d × Fin d)) =
            f r +
              tensorWithTail (Nat.le_succ r)
                (bipartiteProdSymState d r -
                  tensorWithTail hk' (bipartiteProdSymState d k) (maxMixed (Fin d × Fin d)))
                (maxMixed (Fin d × Fin d)) := by
        dsimp only [f]
        rw [← bipartiteProdSymState_succ_sub_tail, tensorWithTail_sub,
          tensorWithTail_tensorWithTail]
        abel
      rw [hterm, ih hk', tensorWithTail_sum]
      have hr_mem : r ∈ Finset.Ico k (r + 1) := by simp [hk']
      have h1 :
          (∑ m ∈ (Finset.Ico k (r + 1)).attach,
              tensorWithTail (Nat.succ_le_of_lt (Finset.mem_Ico.mp m.2).2) (f m.1)
                (maxMixed (Fin d × Fin d))) =
            (∑ m ∈ (Finset.Ico k (r + 1)).attach.filter (fun m => m.1 = r),
                tensorWithTail (Nat.succ_le_of_lt (Finset.mem_Ico.mp m.2).2) (f m.1)
                  (maxMixed (Fin d × Fin d))) +
              (∑ m ∈ (Finset.Ico k (r + 1)).attach.filter (fun m => m.1 ≠ r),
                tensorWithTail (Nat.succ_le_of_lt (Finset.mem_Ico.mp m.2).2) (f m.1)
                  (maxMixed (Fin d × Fin d))) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have hfilt_eq :
          (Finset.Ico k (r + 1)).attach.filter (fun m => m.1 = r) = {⟨r, hr_mem⟩} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_singleton,
          Subtype.ext_iff]
      have hfirst :
          (∑ m ∈ (Finset.Ico k (r + 1)).attach.filter (fun m => m.1 = r),
              tensorWithTail (Nat.succ_le_of_lt (Finset.mem_Ico.mp m.2).2) (f m.1)
                (maxMixed (Fin d × Fin d))) = f r := by
        rw [hfilt_eq, Finset.sum_singleton, tensorWithTail_self]
      have hrest :
          (∑ m ∈ (Finset.Ico k (r + 1)).attach.filter (fun m => m.1 ≠ r),
              tensorWithTail (Nat.succ_le_of_lt (Finset.mem_Ico.mp m.2).2) (f m.1)
                (maxMixed (Fin d × Fin d))) =
            ∑ m ∈ (Finset.Ico k r).attach,
              tensorWithTail (Nat.le_succ r)
                (tensorWithTail (Nat.succ_le_of_lt (Finset.mem_Ico.mp m.2).2) (f m.1)
                  (maxMixed (Fin d × Fin d)))
                (maxMixed (Fin d × Fin d)) := by
        refine Finset.sum_bij
          (fun m hm => ⟨m.1, by
            have hmem := Finset.mem_Ico.mp m.2
            have hne : m.1 ≠ r := (Finset.mem_filter.mp hm).2
            exact Finset.mem_Ico.mpr ⟨hmem.1, by omega⟩⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_attach _ _
        · intro a _ b _ h
          exact Subtype.ext (by simpa using congrArg Subtype.val h)
        · intro m _
          have hm := Finset.mem_Ico.mp m.2
          refine ⟨⟨m.1, Finset.mem_Ico.mpr ⟨hm.1, by omega⟩⟩, ?_, Subtype.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_attach, true_and]
          omega
        · intro m _
          rw [tensorWithTail_tensorWithTail]
      rw [h1, hfirst, hrest]

/-- **Bipartite product vs. maximally mixed bias bound (`main.tex` Eq. (355), (367)–(371),
(612)–(623))**: for every `d ≥ 1`, `n : ℕ`, and every PPT-BOTH effect `M` on
`(ℂ^d ⊗ ℂ^d)^{⊗ n}`,
`‖tr(M (ρ_prod^(n) - τ_{d²}^{⊗ n}))‖ ≤ n (n - 1) / d`. -/
theorem pptBoth_bipartite_prod_vs_maxMixed_bias_le {d n : ℕ} (hd : 1 ≤ d)
    {M : Matrix (Fin n → Fin d × Fin d) (Fin n → Fin d × Fin d) ℂ} (hM : IsPPTBothEffect M) :
    ‖(M * (bipartiteProdSymState d n - tensorPower n (maxMixed (Fin d × Fin d)))).trace‖ ≤
      (n : ℝ) * ((n : ℝ) - 1) / (d : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have htail :
      tensorWithTail (Nat.zero_le n) (bipartiteProdSymState d 0) (maxMixed (Fin d × Fin d)) =
        tensorPower n (maxMixed (Fin d × Fin d)) := by
    rw [bipartiteProdSymState_zero, tensorWithTail_zero_one]
  rw [← htail, bipartiteProdSymState_sub_tail_eq_sum d (Nat.zero_le n), Finset.mul_sum, trace_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ m ∈ (Finset.Ico 0 n).attach,
      ‖(M * tensorWithTail (Nat.succ_le_of_lt (Finset.mem_Ico.mp m.2).2)
          (bipartiteTensor (singleDepolarize (Fin d) m.1) (symState (Fin d) (m.1 + 1)) +
            bipartiteTensor
              (tensorWithTail (Nat.le_succ m.1) (symState (Fin d) m.1) (maxMixed (Fin d)))
              (singleDepolarize (Fin d) m.1))
          (maxMixed (Fin d × Fin d))).trace‖ ≤
        2 * (m.1 : ℝ) / (d : ℝ) := by
    intro m _
    have hm_lt : m.1 < n := (Finset.mem_Ico.mp m.2).2
    have hm_le : m.1 + 1 ≤ n := Nat.succ_le_of_lt hm_lt
    let j : Fin n := Fin.castLE hm_le (Fin.last m.1)
    let X : Matrix (Fin (m.1 + 1) → Fin d × Fin d) (Fin (m.1 + 1) → Fin d × Fin d) ℂ :=
      bipartiteTensor (singleDepolarize (Fin d) m.1) (symState (Fin d) (m.1 + 1))
    let Y : Matrix (Fin (m.1 + 1) → Fin d × Fin d) (Fin (m.1 + 1) → Fin d × Fin d) ℂ :=
      bipartiteTensor
        (tensorWithTail (Nat.le_succ m.1) (symState (Fin d) m.1) (maxMixed (Fin d)))
        (singleDepolarize (Fin d) m.1)
    rw [tensorWithTail_add, mul_add, trace_add]
    refine (norm_add_le _ _).trans ?_
    have hMj := isPPTBothEffect_iff.mp hM {j}
    have hX_bound :
        ‖(M * tensorWithTail hm_le X (maxMixed (Fin d × Fin d))).trace‖ ≤
          (m.1 : ℝ) / (d : ℝ) := by
      rw [← trace_partialTranspose_mul {j}]
      have hX_herm : (partialTranspose {j} (tensorWithTail hm_le X
          (maxMixed (Fin d × Fin d)))).IsHermitian :=
        isHermitian_partialTranspose {j}
          (isHermitian_tensorWithTail hm_le
            (isHermitian_bipartiteTensor (isHermitian_singleDepolarize m.1)
              (isHermitian_symState (m.1 + 1)))
            isHermitian_maxMixed)
      have hX_tr : (partialTranspose {j} (tensorWithTail hm_le X
          (maxMixed (Fin d × Fin d)))).trace = 0 := by
        rw [trace_partialTranspose, trace_tensorWithTail, trace_bipartiteTensor,
          trace_singleDepolarize, zero_mul, zero_mul]
      refine (norm_trace_mul_le_half_traceNorm hMj.1 hMj.2 hX_herm hX_tr).trans ?_
      rw [partialTranspose_singleton_tensorWithTail hm_le (Fin.last m.1) X
          (maxMixed (Fin d × Fin d)),
        traceNorm_tensorWithTail_of_isDensityMatrix hm_le _ isDensityMatrix_maxMixed,
        partialTranspose_bipartiteTensor, traceNorm_bipartiteTensor,
        traceNorm_partialTranspose_last_symState, mul_one]
      have hlem := half_traceNorm_partialTranspose_singleDepolarize_le (ι := Fin d) m.1
      rw [Fintype.card_fin] at hlem
      have hdiv : (m.1 : ℝ) / ((d : ℝ) + (m.1 : ℝ)) ≤ (m.1 : ℝ) / (d : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd_pos
          (by linarith [Nat.cast_nonneg (α := ℝ) m.1])
      linarith
    have hY_bound :
        ‖(M * tensorWithTail hm_le Y (maxMixed (Fin d × Fin d))).trace‖ ≤
          (m.1 : ℝ) / (d : ℝ) := by
      rw [← trace_partialTranspose_mul {j}]
      have hY_herm : (partialTranspose {j} (tensorWithTail hm_le Y
          (maxMixed (Fin d × Fin d)))).IsHermitian :=
        isHermitian_partialTranspose {j}
          (isHermitian_tensorWithTail hm_le
            (isHermitian_bipartiteTensor
              (isHermitian_tensorWithTail (Nat.le_succ m.1) (isHermitian_symState m.1)
                isHermitian_maxMixed)
              (isHermitian_singleDepolarize m.1))
            isHermitian_maxMixed)
      have hY_tr : (partialTranspose {j} (tensorWithTail hm_le Y
          (maxMixed (Fin d × Fin d)))).trace = 0 := by
        rw [trace_partialTranspose, trace_tensorWithTail, trace_bipartiteTensor,
          trace_singleDepolarize, mul_zero, zero_mul]
      refine (norm_trace_mul_le_half_traceNorm hMj.1 hMj.2 hY_herm hY_tr).trans ?_
      rw [partialTranspose_singleton_tensorWithTail hm_le (Fin.last m.1) Y
          (maxMixed (Fin d × Fin d)),
        traceNorm_tensorWithTail_of_isDensityMatrix hm_le _ isDensityMatrix_maxMixed,
        partialTranspose_bipartiteTensor, traceNorm_bipartiteTensor,
        partialTranspose_last_tensorWithTail_maxMixed,
        traceNorm_tensorWithTail_of_isDensityMatrix (Nat.le_succ m.1) _ isDensityMatrix_maxMixed,
        traceNorm_eq_trace_re_of_posSemidef (posSemidef_symState m.1),
        trace_symState, Complex.one_re, one_mul]
      have hlem := half_traceNorm_partialTranspose_singleDepolarize_le (ι := Fin d) m.1
      rw [Fintype.card_fin] at hlem
      have hdiv : (m.1 : ℝ) / ((d : ℝ) + (m.1 : ℝ)) ≤ (m.1 : ℝ) / (d : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd_pos
          (by linarith [Nat.cast_nonneg (α := ℝ) m.1])
      linarith
    calc
      ‖(M * tensorWithTail hm_le X (maxMixed (Fin d × Fin d))).trace‖ +
          ‖(M * tensorWithTail hm_le Y (maxMixed (Fin d × Fin d))).trace‖
          ≤ (m.1 : ℝ) / (d : ℝ) + (m.1 : ℝ) / (d : ℝ) := add_le_add hX_bound hY_bound
      _ = 2 * (m.1 : ℝ) / (d : ℝ) := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  have hsum :
      (∑ m ∈ (Finset.Ico 0 n).attach, (2 * (m.1 : ℝ) / (d : ℝ))) =
        (2 / (d : ℝ)) * ∑ m ∈ Finset.Ico 0 n, (m : ℝ) := by
    rw [Finset.sum_attach (Finset.Ico 0 n) (fun m => 2 * (m : ℝ) / (d : ℝ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hsum]
  have hIco : (∑ m ∈ Finset.Ico 0 n, (m : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have h := sum_Ico_sub_eq n n le_rfl
    rw [Nat.sub_self] at h
    rw [h]
    ring
  rw [hIco]
  ring_nf
  rfl

/-- **Theorem 4 bias bound (`thm:product-testing-LB`, `main.tex` Eq. (252)–(256), (600)–(624))**:
for every `d ≥ 1`, `n : ℕ`, and PPT-BOTH effect `M` on `(ℂ^d ⊗ ℂ^d)^{⊗ n}`,
`‖tr(M (ρ_prod^(n) - ρ_far^(n)))‖ ≤ n (n - 1) / d + n (n - 1) / (2 d²)`. -/
theorem pptBoth_product_testing_bias_le {d n : ℕ} (hd : 1 ≤ d)
    {M : Matrix (Fin n → Fin d × Fin d) (Fin n → Fin d × Fin d) ℂ} (hM : IsPPTBothEffect M) :
    ‖(M * (bipartiteProdSymState d n - bipartiteFarSymState d n)).trace‖ ≤
      (n : ℝ) * ((n : ℝ) - 1) / (d : ℝ) +
        (n : ℝ) * ((n : ℝ) - 1) / (2 * (d : ℝ) ^ 2) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hsplit :
      bipartiteProdSymState d n - bipartiteFarSymState d n =
        (bipartiteProdSymState d n - tensorPower n (maxMixed (Fin d × Fin d))) -
          (bipartiteFarSymState d n - tensorPower n (maxMixed (Fin d × Fin d))) := by
    abel
  rw [hsplit, mul_sub, trace_sub]
  refine (norm_sub_le _ _).trans ?_
  have h1 := pptBoth_bipartite_prod_vs_maxMixed_bias_le hd hM
  have h2 := pptBoth_purity_bias_le_general (ι := Fin d × Fin d) n hM
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq] at h2
  exact add_le_add h1 h2

/-! ### Exact trace distance between pure states and bipartite overlap-to-purity bound -/

/-- For any two vectors `u, v : EuclideanSpace ℂ ι`, `tr(|u⟩⟨u| |v⟩⟨v|) = ‖⟨u, v⟩‖²`. -/
theorem trace_pureState_mul_pureState [Fintype ι] (u v : EuclideanSpace ℂ ι) :
    (pureState u * pureState v).trace = ((‖inner ℂ u v‖ ^ 2 : ℝ) : ℂ) := by
  have hinner : inner ℂ u v = ∑ i : ι, star (u.ofLp i) * v.ofLp i := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have htr : (pureState u * pureState v).trace =
      (∑ i : ι, star (u.ofLp i) * v.ofLp i) * (∑ j : ι, u.ofLp j * star (v.ofLp j)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply]
    rw [Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hconj : (∑ j : ι, u.ofLp j * star (v.ofLp j)) = star (inner ℂ u v) := by
    rw [hinner, star_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  rw [htr, ← hinner, hconj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Exact trace distance between two pure states (`main.tex` line 244, Eq. (578)):
for unit vectors `ψ, φ : EuclideanSpace ℂ ι`,
`traceDistance (pureState ψ) (pureState φ) = √(1 - ‖⟨φ, ψ⟩‖²)`. -/
theorem traceDistance_pureState_pureState [Fintype ι] [DecidableEq ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    traceDistance (pureState ψ) (pureState φ) = Real.sqrt (1 - ‖inner ℂ φ ψ‖ ^ 2) := by
  set c : ℂ := inner ℂ φ ψ
  set r : ℝ := ‖c‖
  have hr0 : 0 ≤ r := norm_nonneg c
  have hr1 : r ≤ 1 := by
    calc
      r = ‖inner ℂ φ ψ‖ := rfl
      _ ≤ ‖φ‖ * ‖ψ‖ := norm_inner_le_norm φ ψ
      _ = 1 := by rw [hφ, hψ, mul_one]
  let u : ℂ := if c = 0 then 1 else c / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    by_cases hc : c = 0
    · simp [u, hc]
    · have hr_pos : 0 < r := norm_pos_iff.mpr hc
      simp only [u, ite_eq_right hc, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos]
      exact div_self hr_pos.ne'
  let φ' : EuclideanSpace ℂ ι := u • φ
  have hφ'_norm : ‖φ'‖ = 1 := by rw [norm_smul, hu_norm, hφ, mul_one]
  have hpure_φ' : pureState φ' = pureState φ := pureState_smul_of_norm_eq_one u hu_norm φ
  have hinner_φ'ψ : inner ℂ φ' ψ = (r : ℂ) := by
    rw [inner_smul_left]
    by_cases hc : c = 0
    · simp [u, hc, r, c]
    · have hr_pos : 0 < r := norm_pos_iff.mpr hc
      simp only [u, ite_eq_right hc, map_div₀, Complex.conj_ofReal]
      rw [div_mul_eq_mul_div, Complex.conj_mul']
      change ((r : ℂ) ^ 2) / (r : ℂ) = (r : ℂ)
      rw [sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
  have hinner_ψφ' : inner ℂ ψ φ' = (r : ℂ) := by
    rw [← inner_conj_symm, hinner_φ'ψ]
    exact Complex.conj_ofReal r
  by_cases hr_eq : r = 1
  · have hdiff_sq : ‖ψ - φ'‖ ^ 2 = 0 := by
      have h := norm_sub_sq (𝕜 := ℂ) ψ φ'
      rw [hψ, hφ'_norm, hinner_ψφ', RCLike.re_eq_complex_re, Complex.ofReal_re, hr_eq] at h
      linarith
    have hEq : ψ = φ' := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    rw [hEq, hpure_φ', traceDistance_self, hr_eq]
    norm_num
  · have hr_lt : r < 1 := lt_of_le_of_ne hr1 hr_eq
    set a : ℝ := Real.sqrt ((1 + r) / 2)
    set b : ℝ := Real.sqrt ((1 - r) / 2)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
    have ha2 : a ^ 2 = (1 + r) / 2 := Real.sq_sqrt (by linarith)
    have hb2 : b ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by linarith)
    have h2ab : 2 * a * b = Real.sqrt (1 - r ^ 2) := by
      have hprod : a * b = Real.sqrt ((1 - r ^ 2) / 4) := by
        rw [← Real.sqrt_mul (by linarith)]
        congr 1; ring
      have hsq4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [mul_assoc, hprod, Real.sqrt_div (by nlinarith), hsq4]
      ring
    let u₁ : EuclideanSpace ℂ ι := (((2 * a)⁻¹ : ℝ) : ℂ) • (ψ + φ')
    let u₂ : EuclideanSpace ℂ ι := (((2 * b)⁻¹ : ℝ) : ℂ) • (ψ - φ')
    have hu₁_norm : ‖u₁‖ = 1 := by
      have hsq : ‖ψ + φ'‖ ^ 2 = (2 * a) ^ 2 := by
        have h := norm_add_sq (𝕜 := ℂ) ψ φ'
        rw [hψ, hφ'_norm, hinner_ψφ', RCLike.re_eq_complex_re, Complex.ofReal_re] at h
        nlinarith [ha2]
      have hnorm : ‖ψ + φ'‖ = 2 * a := by
        nlinarith [norm_nonneg (ψ + φ'), ha_pos]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (by positivity)), hnorm, inv_mul_cancel₀ (by positivity)]
    have hu₂_norm : ‖u₂‖ = 1 := by
      have hsq : ‖ψ - φ'‖ ^ 2 = (2 * b) ^ 2 := by
        have h := norm_sub_sq (𝕜 := ℂ) ψ φ'
        rw [hψ, hφ'_norm, hinner_ψφ', RCLike.re_eq_complex_re, Complex.ofReal_re] at h
        nlinarith [hb2]
      have hnorm : ‖ψ - φ'‖ = 2 * b := by
        nlinarith [norm_nonneg (ψ - φ'), hb_pos]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (by positivity)), hnorm, inv_mul_cancel₀ (by positivity)]
    have hu₁₂_orth : inner ℂ u₁ u₂ = 0 := by
      rw [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hψ, hφ'_norm, hinner_ψφ',
        hinner_φ'ψ]
      simp
    have hψ_eq : ψ = (a : ℂ) • u₁ + (b : ℂ) • u₂ := by
      simp only [u₁, u₂, smul_smul]
      have hca : (a : ℂ) * (((2 * a)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul]
        have : a * (2 * a)⁻¹ = (2 : ℝ)⁻¹ := by field_simp [ha_pos.ne']
        rw [this]; norm_num
      have hcb : (b : ℂ) * (((2 * b)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul]
        have : b * (2 * b)⁻¹ = (2 : ℝ)⁻¹ := by field_simp [hb_pos.ne']
        rw [this]; norm_num
      rw [hca, hcb, ← smul_add, add_add_sub_cancel, ← two_smul ℂ ψ, smul_smul,
        inv_mul_cancel₀ (by norm_num), one_smul]
    have hφ'_eq : φ' = (a : ℂ) • u₁ - (b : ℂ) • u₂ := by
      simp only [u₁, u₂, smul_smul]
      have hca : (a : ℂ) * (((2 * a)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul]
        have : a * (2 * a)⁻¹ = (2 : ℝ)⁻¹ := by field_simp [ha_pos.ne']
        rw [this]; norm_num
      have hcb : (b : ℂ) * (((2 * b)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul]
        have : b * (2 * b)⁻¹ = (2 : ℝ)⁻¹ := by field_simp [hb_pos.ne']
        rw [this]; norm_num
      rw [hca, hcb, ← smul_sub, add_sub_sub_cancel, ← two_smul ℂ φ', smul_smul,
        inv_mul_cancel₀ (by norm_num), one_smul]
    set s2 : ℝ := Real.sqrt 2
    have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
    have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    let v : EuclideanSpace ℂ ι := ((s2⁻¹ : ℝ) : ℂ) • (u₁ + u₂)
    let w : EuclideanSpace ℂ ι := ((s2⁻¹ : ℝ) : ℂ) • (u₁ - u₂)
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖u₁ + u₂‖ ^ 2 = s2 ^ 2 := by
        have h := norm_add_sq (𝕜 := ℂ) u₁ u₂
        rw [hu₁_norm, hu₂_norm, hu₁₂_orth, RCLike.re_eq_complex_re, Complex.zero_re] at h
        linarith [hs2_sq]
      have hnorm : ‖u₁ + u₂‖ = s2 := by nlinarith [norm_nonneg (u₁ + u₂), hs2_pos]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs2_pos),
        hnorm, inv_mul_cancel₀ hs2_pos.ne']
    have hw_norm : ‖w‖ = 1 := by
      have hsq : ‖u₁ - u₂‖ ^ 2 = s2 ^ 2 := by
        have h := norm_sub_sq (𝕜 := ℂ) u₁ u₂
        rw [hu₁_norm, hu₂_norm, hu₁₂_orth, RCLike.re_eq_complex_re, Complex.zero_re] at h
        linarith [hs2_sq]
      have hnorm : ‖u₁ - u₂‖ = s2 := by nlinarith [norm_nonneg (u₁ - u₂), hs2_pos]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs2_pos),
        hnorm, inv_mul_cancel₀ hs2_pos.ne']
    have hvw_orth : inner ℂ v w = 0 := by
      have hu₂₁_orth : inner ℂ u₂ u₁ = 0 := by
        rw [← inner_conj_symm, hu₁₂_orth, map_zero]
      rw [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hu₁_norm, hu₂_norm, hu₁₂_orth,
        hu₂₁_orth]
      simp
    have hdiff_eq :
        pureState ψ - pureState φ' =
          ((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ) • (pureState v - pureState w) := by
      rw [← h2ab]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, pureState_apply]
      rw [hψ_eq, hφ'_eq]
      simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, v, w, star_add, star_sub, star_mul, Complex.star_def,
        Complex.conj_ofReal]
      have hs2_inv : ((s2 : ℂ)⁻¹) * ((s2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, ← sq, hs2_sq]
        norm_num
      push_cast
      calc
        ((a : ℂ) * u₁.ofLp i + (b : ℂ) * u₂.ofLp i) *
              (starRingEnd ℂ (u₁.ofLp j) * (a : ℂ) + starRingEnd ℂ (u₂.ofLp j) * (b : ℂ)) -
            ((a : ℂ) * u₁.ofLp i - (b : ℂ) * u₂.ofLp i) *
              (starRingEnd ℂ (u₁.ofLp j) * (a : ℂ) - starRingEnd ℂ (u₂.ofLp j) * (b : ℂ))
            = 2 * (a : ℂ) * (b : ℂ) *
                (u₁.ofLp i * starRingEnd ℂ (u₂.ofLp j) +
                  u₂.ofLp i * starRingEnd ℂ (u₁.ofLp j)) := by
              ring
        _ = 2 * (a : ℂ) * (b : ℂ) *
              (2 * (2 : ℂ)⁻¹ *
                (u₁.ofLp i * starRingEnd ℂ (u₂.ofLp j) +
                  u₂.ofLp i * starRingEnd ℂ (u₁.ofLp j))) := by
              ring
        _ = 2 * (a : ℂ) * (b : ℂ) *
              (2 * (((s2 : ℂ)⁻¹) * ((s2 : ℂ)⁻¹)) *
                (u₁.ofLp i * starRingEnd ℂ (u₂.ofLp j) +
                  u₂.ofLp i * starRingEnd ℂ (u₁.ofLp j))) := by
              rw [hs2_inv]
        _ = 2 * (a : ℂ) * (b : ℂ) *
              (((s2 : ℂ)⁻¹) * (u₁.ofLp i + u₂.ofLp i) *
                  ((starRingEnd ℂ (u₁.ofLp j) + starRingEnd ℂ (u₂.ofLp j)) * ((s2 : ℂ)⁻¹)) -
                ((s2 : ℂ)⁻¹) * (u₁.ofLp i - u₂.ofLp i) *
                  ((starRingEnd ℂ (u₁.ofLp j) - starRingEnd ℂ (u₂.ofLp j)) *
                    ((s2 : ℂ)⁻¹))) := by
              ring
    rw [← hpure_φ']
    apply le_antisymm
    · unfold traceDistance
      rw [hdiff_eq, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have htri : (pureState v - pureState w).traceNorm ≤
          (pureState v).traceNorm + (pureState w).traceNorm := by
        simpa [sub_eq_add_neg, Matrix.traceNorm_neg] using
          Matrix.traceNorm_add_le (pureState v) (-pureState w)
      have hv_tn : (pureState v).traceNorm = 1 := by
        rw [traceNorm_eq_trace_re_of_posSemidef (posSemidef_pureState v), trace_pureState, hv_norm]
        simp
      have hw_tn : (pureState w).traceNorm = 1 := by
        rw [traceNorm_eq_trace_re_of_posSemidef (posSemidef_pureState w), trace_pureState, hw_norm]
        simp
      rw [hv_tn, hw_tn] at htri
      nlinarith [Real.sqrt_nonneg (1 - r ^ 2)]
    · have hPv_psd : (pureState v).PosSemidef := posSemidef_pureState v
      have hQv_psd : (1 - pureState v).PosSemidef := by
        have hP2 : pureState v * pureState v = pureState v :=
          pureState_mul_self_of_norm_eq_one v hv_norm
        have hQh : (1 - pureState v).IsHermitian :=
          isHermitian_one.sub (posSemidef_pureState v).isHermitian
        have hQ2 : (1 - pureState v) * (1 - pureState v) = 1 - pureState v := by
          rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP2]
          abel
        have heq : 1 - pureState v = (1 - pureState v)ᴴ * (1 - pureState v) := by
          rw [hQh.eq, hQ2]
        rw [heq]
        exact posSemidef_conjTranspose_mul_self (1 - pureState v)
      have htr0 : (pureState ψ - pureState φ').trace = 0 := by
        rw [trace_sub, trace_pureState, trace_pureState, hψ, hφ'_norm]
        simp
      have hbound := abs_re_trace_mul_le_half_traceNorm hPv_psd hQv_psd htr0
      have htr_val : (pureState v * (pureState ψ - pureState φ')).trace.re =
          Real.sqrt (1 - r ^ 2) := by
        rw [hdiff_eq, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_sub, trace_sub,
          trace_pureState_mul_pureState v v, trace_pureState_mul_pureState v w,
          inner_self_eq_norm_sq_to_K, hv_norm, hvw_orth]
        simp
      unfold traceDistance
      rw [htr_val, abs_of_nonneg (Real.sqrt_nonneg _)] at hbound
      exact hbound

/-- For any bipartite vector `ψ` and unit vectors `u, v`, the fourth power of the product overlap
is bounded by the reduced-state purity:
`‖⟨u ⊗ v, ψ⟩‖⁴ ≤ tr(ψ_A²)`, where `ψ_A = partialTraceRight (pureState ψ)`. -/
theorem norm_inner_prodState_pow_four_le_purity [Fintype ι] [Fintype κ] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ (ι × κ)) {u : EuclideanSpace ℂ ι} {v : EuclideanSpace ℂ κ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖inner ℂ (prodState u v) ψ‖ ^ 4 ≤ ((partialTraceRight (pureState ψ) ^ 2).trace).re := by
  let ρA : Matrix ι ι ℂ := partialTraceRight (pureState ψ)
  have hρA_psd : ρA.PosSemidef := posSemidef_partialTraceRight (posSemidef_pureState ψ)
  let z : EuclideanSpace ℂ κ :=
    WithLp.toLp 2 fun j : κ => ∑ i : ι, star (u.ofLp i) * ψ.ofLp (i, j)
  have hinner_vz : inner ℂ (prodState u v) ψ = inner ℂ v z := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type_right,
      Pi.star_apply, prodState_apply, star_mul, z]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h1 : ‖inner ℂ (prodState u v) ψ‖ ≤ ‖z‖ := by
    rw [hinner_vz]
    calc
      ‖inner ℂ v z‖ ≤ ‖v‖ * ‖z‖ := norm_inner_le_norm v z
      _ = ‖z‖ := by rw [hv, one_mul]
  let x : EuclideanSpace ℂ ι := WithLp.toLp 2 (ρA *ᵥ u.ofLp)
  have hz_sq : ‖z‖ ^ 2 = (inner ℂ u x).re := by
    have hcx : inner ℂ z z = inner ℂ u x := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        mulVec, ρA, partialTraceRight_apply, pureState_apply, z, x]
      simp_rw [star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [inner_self_eq_norm_sq_to_K] at hcx
    have hre := congrArg Complex.re hcx
    simpa [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] using hre
  have h2 : ‖z‖ ^ 2 ≤ ‖x‖ := by
    rw [hz_sq]
    calc
      (inner ℂ u x).re ≤ ‖inner ℂ u x‖ := Complex.re_le_norm _
      _ ≤ ‖u‖ * ‖x‖ := norm_inner_le_norm u x
      _ = ‖x‖ := by rw [hu, one_mul]
  have hx_sq : ‖x‖ ^ 2 = (pureState u * (ρA ^ 2)).trace.re := by
    have hcx : inner ℂ x x = (pureState u * (ρA ^ 2)).trace := by
      have hρA2 : ρA ^ 2 = ρAᴴ * ρA := by rw [sq, hρA_psd.isHermitian.eq]
      rw [hρA2]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
        Matrix.conjTranspose_apply, x]
      simp_rw [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [inner_self_eq_norm_sq_to_K] at hcx
    have hre := congrArg Complex.re hcx
    simpa [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] using hre
  have h3 : (pureState u * (ρA ^ 2)).trace.re ≤ (ρA ^ 2).trace.re := by
    have hQu_psd : (1 - pureState u).PosSemidef := by
      have hP2 : pureState u * pureState u = pureState u :=
        pureState_mul_self_of_norm_eq_one u hu
      have hQh : (1 - pureState u).IsHermitian :=
        isHermitian_one.sub (posSemidef_pureState u).isHermitian
      have hQ2 : (1 - pureState u) * (1 - pureState u) = 1 - pureState u := by
        rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP2]
        abel
      have heq : 1 - pureState u = (1 - pureState u)ᴴ * (1 - pureState u) := by
        rw [hQh.eq, hQ2]
      rw [heq]
      exact posSemidef_conjTranspose_mul_self (1 - pureState u)
    have hρ2_psd : (ρA ^ 2).PosSemidef := by
      have heq : ρA ^ 2 = ρAᴴ * ρA := by rw [sq, hρA_psd.isHermitian.eq]
      rw [heq]
      exact posSemidef_conjTranspose_mul_self ρA
    have hnn := (Complex.le_def.mp (Matrix.PosSemidef.trace_mul_nonneg hQu_psd hρ2_psd)).1
    rw [sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, Complex.zero_re] at hnn
    linarith
  have hpow4 : ‖inner ℂ (prodState u v) ψ‖ ^ 4 ≤ ‖z‖ ^ 4 := by
    have hsq : ‖inner ℂ (prodState u v) ψ‖ ^ 2 ≤ ‖z‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc
      ‖inner ℂ (prodState u v) ψ‖ ^ 4 = (‖inner ℂ (prodState u v) ψ‖ ^ 2) ^ 2 := by ring
      _ ≤ (‖z‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
      _ = ‖z‖ ^ 4 := by ring
  have hpow4' : ‖z‖ ^ 4 ≤ ‖x‖ ^ 2 := by
    calc
      ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
      _ ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
  linarith [hpow4, hpow4', hx_sq, h3]

/-! ### Exact 2-copy Haar reduced-purity expectation and Markov entanglement bound -/

/-- The 2-copy swap operator acting on Alice's subsystem (`SWAP_A ⊗̃ I_B`). -/
def swapA (d : ℕ) : Matrix (Fin 2 → Fin d × Fin d) (Fin 2 → Fin d × Fin d) ℂ :=
  bipartiteTensor (permOp (Fin d) 2 (Equiv.swap 0 1)) (1 : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ)

/-- Pointwise 2-copy swap identity: `tr((SWAP_A ⊗̃ I_B) ρ^{⊗ 2}) = tr((partialTraceRight ρ)²)`. -/
theorem trace_swapA_mul_tensorPower_two {d : ℕ}
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (swapA d * tensorPower 2 ρ).trace = (partialTraceRight ρ ^ 2).trace := by
  let e : (Fin 2 → Fin d × Fin d) ≃ (Fin d × Fin d) × (Fin d × Fin d) :=
    { toFun := fun x => (x 0, x 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  have htr : (swapA d * tensorPower 2 ρ).trace =
      ∑ x : Fin 2 → Fin d × Fin d,
        ρ ((x 1).1, (x 0).2) (x 0) * ρ ((x 0).1, (x 1).2) (x 1) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    let y₀ : Fin 2 → Fin d × Fin d :=
      fun i => if i = 0 then ((x 1).1, (x 0).2) else ((x 0).1, (x 1).2)
    rw [Finset.sum_eq_single y₀]
    · have hswap : swapA d x y₀ = 1 := by
        simp only [swapA, bipartiteTensor_apply, permOp_apply, Matrix.one_apply]
        have h1 : (Prod.fst ∘ x) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = Prod.fst ∘ y₀ := by
          funext i; fin_cases i <;> simp [y₀]
        have h2 : Prod.snd ∘ x = Prod.snd ∘ y₀ := by
          funext i; fin_cases i <;> simp [y₀]
        rw [ite_eq_left h1, ite_eq_left h2, mul_one]
      rw [hswap, one_mul, tensorPower_apply, Fin.prod_univ_two]
      simp [y₀]
    · intro y _ hy
      have hzero : swapA d x y = 0 := by
        simp only [swapA, bipartiteTensor_apply, permOp_apply, Matrix.one_apply]
        by_cases h1 : (Prod.fst ∘ x) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = Prod.fst ∘ y
        · by_cases h2 : Prod.snd ∘ x = Prod.snd ∘ y
          · exfalso
            apply hy
            funext i
            have h1i := congrFun h1 i
            have h2i := congrFun h2 i
            fin_cases i
            · simp only [Function.comp_apply] at h1i h2i
              exact Prod.ext h1i.symm h2i.symm
            · simp only [Function.comp_apply] at h1i h2i
              exact Prod.ext h1i.symm h2i.symm
          · rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      rw [hzero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [htr]
  refine (Fintype.sum_equiv e _
      (fun p : (Fin d × Fin d) × (Fin d × Fin d) =>
        ρ (p.2.1, p.1.2) p.1 * ρ (p.1.1, p.2.2) p.2)
      (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type, sq]
  simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    partialTraceRight_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc
    ∑ a₀ : Fin d, ∑ b₀ : Fin d, ∑ a₁ : Fin d, ∑ b₁ : Fin d,
        ρ (a₁, b₀) (a₀, b₀) * ρ (a₀, b₁) (a₁, b₁)
        = ∑ a₀ : Fin d, ∑ a₁ : Fin d, ∑ b₀ : Fin d, ∑ b₁ : Fin d,
            ρ (a₁, b₀) (a₀, b₀) * ρ (a₀, b₁) (a₁, b₁) := by
          refine Finset.sum_congr rfl fun a₀ _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ a₁ : Fin d, ∑ a₀ : Fin d, ∑ b₀ : Fin d, ∑ b₁ : Fin d,
            ρ (a₁, b₀) (a₀, b₀) * ρ (a₀, b₁) (a₁, b₁) := by
          rw [Finset.sum_comm]

/-- Helper: `Finset.univ : Finset (Equiv.Perm (Fin 2))` equals `{1, Equiv.swap 0 1}`. -/
private theorem perm_fin_two_univ :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
  ext π
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases hfin2 (π 0) with h0 | h0
  · left
    ext i
    fin_cases i
    · exact congrArg Fin.val h0
    · have hne : π 1 ≠ 0 := fun h1 =>
        absurd (π.injective (h1.trans h0.symm)) (by decide)
      rcases hfin2 (π 1) with h1 | h1
      · exact absurd h1 hne
      · exact congrArg Fin.val h1
  · right
    ext i
    fin_cases i
    · exact congrArg Fin.val h0
    · have hne : π 1 ≠ 1 := fun h1 =>
        absurd (π.injective (h1.trans h0.symm)) (by decide)
      rcases hfin2 (π 1) with h1 | h1
      · exact congrArg Fin.val h1
      · exact absurd h1 hne

/-- Helper: trace of the 2-copy swap operator on `Fin d` equals `d`. -/
private theorem trace_permOp_swap_two (d : ℕ) :
    (permOp (Fin d) 2 (Equiv.swap 0 1)).trace = (d : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, permOp_apply]
  rw [Finset.sum_boole]
  have heq :
      (Finset.univ.filter fun x : Fin 2 → Fin d => x ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = x) =
        Finset.univ.image (fun a : Fin d => (fun _ : Fin 2 => a)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      refine ⟨x 0, ?_⟩
      funext i
      fin_cases i
      · rfl
      · have h0 := congrFun hx 0
        simp only [Function.comp_apply, Equiv.swap_apply_left] at h0
        exact h0.symm
    · rintro ⟨a, rfl⟩
      funext i; rfl
  rw [heq, Finset.card_image_of_injective _ (fun a b h => congrFun h 0),
    Finset.card_univ, Fintype.card_fin]

/-- Trace of `swapA d * symState (Fin d × Fin d) 2` equals `2 d / (d² + 1)`. -/
theorem trace_swapA_mul_symState_two {d : ℕ} (hd : 1 ≤ d) :
    (swapA d * symState (Fin d × Fin d) 2).trace =
      (2 * (d : ℂ)) / ((d : ℂ) ^ 2 + 1) := by
  have hsym2 : symProj (Fin d × Fin d) 2 =
      ((2 : ℂ)⁻¹) • (1 + permOp (Fin d × Fin d) 2 (Equiv.swap 0 1)) := by
    ext x y
    rw [symProj_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, perm_fin_two_univ]
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
      intro h
      have := congrFun (congrArg DFunLike.coe h) 0
      simp at this
    rw [Finset.sum_pair hne, Nat.factorial_two]
    simp only [Nat.cast_ofNat, permOp_apply, Matrix.one_apply]
    rfl
  have htr1 : (swapA d).trace = (d : ℂ) ^ 3 := by
    rw [swapA, trace_bipartiteTensor, trace_permOp_swap_two, Matrix.trace_one,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  have hperm_bip :
      permOp (Fin d × Fin d) 2 (Equiv.swap 0 1) =
        bipartiteTensor (permOp (Fin d) 2 (Equiv.swap 0 1))
          (permOp (Fin d) 2 (Equiv.swap 0 1)) := by
    ext x y
    simp only [permOp_apply, bipartiteTensor_apply]
    by_cases h1 : (Prod.fst ∘ x) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = Prod.fst ∘ y
    · by_cases h2 : (Prod.snd ∘ x) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = Prod.snd ∘ y
      · have hxy : x ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = y := by
          funext i
          exact Prod.ext (congrFun h1 i) (congrFun h2 i)
        rw [ite_eq_left hxy, ite_eq_left h1, ite_eq_left h2, mul_one]
      · have hne : x ∘ ⇑(Equiv.swap (0 : Fin 2) 1) ≠ y :=
          fun h => h2 (congrArg (Prod.snd ∘ ·) h)
        rw [ite_eq_right hne, ite_eq_right h2, mul_zero]
    · have hne : x ∘ ⇑(Equiv.swap (0 : Fin 2) 1) ≠ y :=
        fun h => h1 (congrArg (Prod.fst ∘ ·) h)
      rw [ite_eq_right hne, ite_eq_right h1, zero_mul]
  have htr2 : (swapA d * permOp (Fin d × Fin d) 2 (Equiv.swap 0 1)).trace = (d : ℂ) ^ 3 := by
    have hmul :
        swapA d * permOp (Fin d × Fin d) 2 (Equiv.swap 0 1) =
          bipartiteTensor (1 : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ)
            (permOp (Fin d) 2 (Equiv.swap 0 1)) := by
      rw [swapA, hperm_bip, bipartiteTensor_mul, Matrix.one_mul, ← permOp_mul,
        Equiv.swap_mul_self, permOp_one]
    rw [hmul, trace_bipartiteTensor, trace_permOp_swap_two, Matrix.trace_one,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  rw [symState_eq_smul_symProj, Matrix.mul_smul, trace_smul, smul_eq_mul, hsym2,
    Matrix.mul_smul, trace_smul, smul_eq_mul, mul_add, Matrix.mul_one, trace_add, htr1, htr2]
  have hdim_mul : symDim (Fintype.card (Fin d × Fin d)) 2 * 2 = d * d * (d * d + 1) := by
    have h := symDim_succ_mul (d * d) 1
    rw [symDim_one] at h
    simpa [Fintype.card_prod, Fintype.card_fin, mul_comm] using h
  have hdim_c : (symDim (Fintype.card (Fin d × Fin d)) 2 : ℂ) * 2 =
      (d : ℂ) ^ 2 * ((d : ℂ) ^ 2 + 1) := by
    have h := congrArg (Nat.cast (R := ℂ)) hdim_mul
    push_cast at h
    linear_combination h
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2_ne : (d : ℂ) ^ 2 + 1 ≠ 0 := by
    have hre : ((d : ℂ) ^ 2 + 1).re = (d : ℝ) ^ 2 + 1 := by
      have hc : (d : ℂ) ^ 2 + 1 = (((d : ℝ) ^ 2 + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.ofReal_re]
    intro h0
    rw [h0, Complex.zero_re] at hre
    nlinarith
  have hdim_eq : (symDim (Fintype.card (Fin d × Fin d)) 2 : ℂ) =
      (d : ℂ) ^ 2 * ((d : ℂ) ^ 2 + 1) / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)]
    exact hdim_c
  rw [hdim_eq]
  field_simp [hd_ne, hd2_ne]
  ring

/-- Exact 2-copy Haar expectation of the reduced-state purity on `ℂ^d ⊗ ℂ^d`:
`𝔼_{U ∈ U(d²)}[tr(ψ_A(U)²)] = 2 d / (d² + 1)`. -/
theorem haar_integral_reduced_purity {d : ℕ} (hd : 1 ≤ d)
    [MeasurableSpace (Matrix.unitaryGroup (Fin d × Fin d) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin d × Fin d) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Fin d × Fin d) ℂ)) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] :
    (∫ U : Matrix.unitaryGroup (Fin d × Fin d) ℂ,
        ((partialTraceRight (pureState (haarPureState U (⟨0, hd⟩, ⟨0, hd⟩))) ^ 2).trace).re ∂μ) =
      2 * (d : ℝ) / ((d : ℝ) ^ 2 + 1) := by
  let i₀ : Fin d × Fin d := (⟨0, hd⟩, ⟨0, hd⟩)
  change (∫ U : Matrix.unitaryGroup (Fin d × Fin d) ℂ,
      ((partialTraceRight (pureState (haarPureState U i₀)) ^ 2).trace).re ∂μ) = _
  have hpt : ∀ U : Matrix.unitaryGroup (Fin d × Fin d) ℂ,
      ((partialTraceRight (pureState (haarPureState U i₀)) ^ 2).trace).re =
        ((swapA d * tensorPower 2 (pureState (haarPureState U i₀))).trace).re := fun U =>
    congrArg Complex.re (trace_swapA_mul_tensorPower_two _).symm
  simp_rw [hpt]
  have hint : ∀ x y,
      Integrable (fun U : Matrix.unitaryGroup (Fin d × Fin d) ℂ =>
        tensorPower 2 (pureState (haarPureState U i₀)) x y) μ :=
    fun x y => integrable_tensorPower_pureState_haarPureState_entry i₀ μ 2 x y
  rw [← re_trace_mul_matrixIntegral (swapA d) _ hint,
    haar_average_pureState_tensorPower i₀ μ 2, trace_swapA_mul_symState_two hd]
  have hreal : (2 * (d : ℂ)) / ((d : ℂ) ^ 2 + 1) =
      ((2 * (d : ℝ) / ((d : ℝ) ^ 2 + 1) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hreal, Complex.ofReal_re]

/-- Markov bound on the Haar probability that a random bipartite pure state on `ℂ^d ⊗ ℂ^d` has
reduced-state purity at least `(1 - ε²)²`:
`Pr_U[(1 - ε²)² ≤ tr(ψ_A(U)²)] ≤ 2 d / ((d² + 1) (1 - ε²)²)`. -/
theorem haar_prob_high_purity_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    [MeasurableSpace (Matrix.unitaryGroup (Fin d × Fin d) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin d × Fin d) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Fin d × Fin d) ℂ)) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] :
    μ.real {U : Matrix.unitaryGroup (Fin d × Fin d) ℂ |
        (1 - ε ^ 2) ^ 2 ≤
          ((partialTraceRight (pureState (haarPureState U (⟨0, hd⟩, ⟨0, hd⟩))) ^ 2).trace).re} ≤
      2 * (d : ℝ) / (((d : ℝ) ^ 2 + 1) * (1 - ε ^ 2) ^ 2) := by
  let i₀ : Fin d × Fin d := (⟨0, hd⟩, ⟨0, hd⟩)
  let f : Matrix.unitaryGroup (Fin d × Fin d) ℂ → ℝ :=
    fun U => ((partialTraceRight (pureState (haarPureState U i₀)) ^ 2).trace).re
  let c : ℝ := (1 - ε ^ 2) ^ 2
  have hc_pos : 0 < c := by
    have : 0 < 1 - ε ^ 2 := by nlinarith
    positivity
  have hf_cont : Continuous f := by
    have heq : f = fun U =>
        ((swapA d * tensorPower 2 (pureState (haarPureState U i₀))).trace).re := by
      funext U
      exact congrArg Complex.re (trace_swapA_mul_tensorPower_two _).symm
    rw [heq]
    refine Complex.continuous_re.comp ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
    exact continuous_const.mul
      (continuous_tensorPower_pureState_haarPureState_entry i₀ 2 y x)
  have hf_nn : ∀ U, 0 ≤ f U := by
    intro U
    let ρA := partialTraceRight (pureState (haarPureState U i₀))
    have hpsd : ρA.PosSemidef := posSemidef_partialTraceRight (posSemidef_pureState _)
    have h2 : (ρA ^ 2).PosSemidef := by
      have heq : ρA ^ 2 = ρAᴴ * ρA := by rw [sq, hpsd.isHermitian.eq]
      rw [heq]
      exact posSemidef_conjTranspose_mul_self ρA
    have htr := (Complex.le_def.mp (Matrix.PosSemidef.trace_mul_nonneg Matrix.PosSemidef.one h2)).1
    simpa [f, ρA] using htr
  let bad : Set (Matrix.unitaryGroup (Fin d × Fin d) ℂ) := {U | c ≤ f U}
  have hbad_meas : MeasurableSet bad := (isClosed_le continuous_const hf_cont).measurableSet
  have hle : ∀ U, bad.indicator (fun _ => c) U ≤ f U := by
    intro U
    by_cases hU : U ∈ bad
    · rw [Set.indicator_of_mem hU]
      exact hU
    · rw [Set.indicator_of_notMem hU]
      exact hf_nn U
  have hint_ind : Integrable (bad.indicator (fun _ => c)) μ :=
    (integrable_const c).indicator hbad_meas
  have hint_f : Integrable f μ :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmono := integral_mono hint_ind hint_f hle
  rw [MeasureTheory.integral_indicator_const c hbad_meas, smul_eq_mul,
    haar_integral_reduced_purity hd μ] at hmono
  rw [le_div_iff₀ (by positivity)]
  have hmul : μ.real bad * (((d : ℝ) ^ 2 + 1) * c) = ((d : ℝ) ^ 2 + 1) * (μ.real bad * c) := by
    ring
  rw [hmul]
  have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 + 1 := by positivity
  calc
    ((d : ℝ) ^ 2 + 1) * (μ.real bad * c)
        ≤ ((d : ℝ) ^ 2 + 1) * (2 * (d : ℝ) / ((d : ℝ) ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left hmono hd2_pos.le
    _ = 2 * (d : ℝ) := mul_div_cancel₀ _ hd2_pos.ne'

/-! ### Theorem 4 (`thm:product-testing-LB`): PPT-BOTH product-testing lower bound -/

/-- A two-outcome `n`-copy bipartite **product tester** with distance parameter `ε` on
`ℂ^d ⊗ ℂ^d` (`main.tex` lines 221, 235–237, 550–554): accepts every unit product state
`ψ = u ⊗ v` with probability at least `2 / 3`, and accepts every unit bipartite state `ψ`
whose trace distance to every unit product state is at least `ε` with probability at most
`1 / 3`. -/
structure IsProductTester (d n : ℕ) (ε : ℝ) (P : POVM Bool (Fin n → Fin d × Fin d)) : Prop where
  /-- Every unit product state `|u⟩ ⊗ |v⟩` is accepted with probability at least `2 / 3`. -/
  accept_product : ∀ (u v : EuclideanSpace ℂ (Fin d)), ‖u‖ = 1 → ‖v‖ = 1 →
    (2 / 3 : ℝ) ≤ P.densityProb (tensorPower n (pureState (prodState u v))) true
  /-- Every unit bipartite state `ε`-far in trace distance from all product states is accepted
  with probability at most `1 / 3`. -/
  reject_far : ∀ (ψ : EuclideanSpace ℂ (Fin d × Fin d)), ‖ψ‖ = 1 →
    (∀ (u v : EuclideanSpace ℂ (Fin d)), ‖u‖ = 1 → ‖v‖ = 1 →
      ε ≤ traceDistance (pureState ψ) (pureState (prodState u v))) →
    P.densityProb (tensorPower n (pureState ψ)) true ≤ (1 / 3 : ℝ)

/-- Every `ε`-product tester accepts the Haar-averaged product state `ρ_prod^(n)` with
probability at least `2 / 3` (`main.tex` line 583). -/
theorem IsProductTester.densityProb_bipartiteProdSymState_ge {d n : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    {P : POVM Bool (Fin n → Fin d × Fin d)} (hT : IsProductTester d n ε P) :
    (2 / 3 : ℝ) ≤ P.densityProb (bipartiteProdSymState d n) true := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
  have _ : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
  let μ := haarUnitary (Fin d)
  have _ : Measure.IsHaarMeasure μ := isHaarMeasure_haarUnitary (Fin d)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_haarUnitary (Fin d)
  let F : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ →
      Matrix (Fin n → Fin d × Fin d) (Fin n → Fin d × Fin d) ℂ :=
    fun p => tensorPower n (pureState (prodState (haarPureState p.1 ⟨0, hd⟩)
      (haarPureState p.2 ⟨0, hd⟩)))
  have hF_int : ∀ x y, Integrable (fun p => F p x y) (μ.prod μ) := by
    intro x y
    let f : Matrix.unitaryGroup (Fin d) ℂ → ℂ :=
      fun U => tensorPower n (pureState (haarPureState U ⟨0, hd⟩)) (Prod.fst ∘ x) (Prod.fst ∘ y)
    let g : Matrix.unitaryGroup (Fin d) ℂ → ℂ :=
      fun V => tensorPower n (pureState (haarPureState V ⟨0, hd⟩)) (Prod.snd ∘ x) (Prod.snd ∘ y)
    have hfn : (fun p => F p x y) = fun p => f p.1 * g p.2 := by
      funext p
      simp only [F, pureState_prodState, ← bipartiteTensor_tensorPower, bipartiteTensor_apply, f, g]
    rw [hfn]
    exact (integrable_tensorPower_pureState_haarPureState_entry (⟨0, hd⟩ : Fin d) μ n
        (Prod.fst ∘ x) (Prod.fst ∘ y)).mul_prod
      (integrable_tensorPower_pureState_haarPureState_entry (⟨0, hd⟩ : Fin d) μ n
        (Prod.snd ∘ x) (Prod.snd ∘ y))
  have havg : matrixIntegral (μ.prod μ) F = bipartiteProdSymState d n :=
    bipartiteProdSymState_eq_haar_average hd μ n
  rw [POVM.densityProb, ← havg, re_trace_mul_matrixIntegral (P.effect true) F hF_int]
  have hle_pt : ∀ p, (2 / 3 : ℝ) ≤ (P.effect true * F p).trace.re := fun p =>
    hT.accept_product (haarPureState p.1 ⟨0, hd⟩) (haarPureState p.2 ⟨0, hd⟩)
      (norm_haarPureState p.1 _) (norm_haarPureState p.2 _)
  have hint_rhs : Integrable (fun p => (P.effect true * F p).trace.re) (μ.prod μ) := by
    have hcx : Integrable (fun p => (P.effect true * F p).trace) (μ.prod μ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => ?_
      exact (hF_int y x).const_mul _
    exact Complex.reCLM.integrable_comp hcx
  have hmono := integral_mono (integrable_const (2 / 3 : ℝ)) hint_rhs hle_pt
  simpa only [integral_const, probReal_univ, one_smul] using hmono

/-- **Theorem 4 (`thm:product-testing-LB`, `main.tex` lines 235–237, 549–624)**:
for every `0 < ε < 1`, every `d ≥ 1` with `8 / (1 - ε²)² ≤ d`, and every PPT-BOTH
`ε`-product tester `P` on `n` copies of a bipartite pure state on `ℂ^d ⊗ ℂ^d`,
`√d / 3 ≤ n` (so `n = Ω(√d)`). -/
theorem pptBoth_product_testing_sample_lower_bound {d n : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hd_large : 8 / (1 - ε ^ 2) ^ 2 ≤ (d : ℝ))
    (P : POVM Bool (Fin n → Fin d × Fin d)) (hPPT : IsPPTBothPOVM P)
    (hT : IsProductTester d n ε P) :
    Real.sqrt (d : ℝ) / 3 ≤ (n : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have h1e_pos : 0 < 1 - ε ^ 2 := by nlinarith
  have hc_pos : 0 < (1 - ε ^ 2) ^ 2 := by positivity
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d × Fin d) ℂ) := borel _
  have _ : BorelSpace (Matrix.unitaryGroup (Fin d × Fin d) ℂ) := ⟨rfl⟩
  let μ := haarUnitary (Fin d × Fin d)
  have _ : Measure.IsHaarMeasure μ := isHaarMeasure_haarUnitary (Fin d × Fin d)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_haarUnitary (Fin d × Fin d)
  let i₀ : Fin d × Fin d := (⟨0, hd⟩, ⟨0, hd⟩)
  let F : Matrix.unitaryGroup (Fin d × Fin d) ℂ →
      Matrix (Fin n → Fin d × Fin d) (Fin n → Fin d × Fin d) ℂ :=
    fun U => tensorPower n (pureState (haarPureState U i₀))
  let bad : Set (Matrix.unitaryGroup (Fin d × Fin d) ℂ) :=
    {U | (1 - ε ^ 2) ^ 2 ≤ ((partialTraceRight (pureState (haarPureState U i₀)) ^ 2).trace).re}
  have hbad_meas : MeasurableSet bad := by
    have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin d × Fin d) ℂ =>
        ((partialTraceRight (pureState (haarPureState U i₀)) ^ 2).trace).re) := by
      have heq : (fun U : Matrix.unitaryGroup (Fin d × Fin d) ℂ =>
          ((partialTraceRight (pureState (haarPureState U i₀)) ^ 2).trace).re) =
          fun U => ((swapA d * tensorPower 2 (pureState (haarPureState U i₀))).trace).re := by
        funext U
        exact congrArg Complex.re (trace_swapA_mul_tensorPower_two _).symm
      rw [heq]
      refine Complex.continuous_re.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
      exact continuous_const.mul
        (continuous_tensorPower_pureState_haarPureState_entry i₀ 2 y x)
    exact (isClosed_le continuous_const hcont).measurableSet
  have hF_int : ∀ x y, Integrable (fun U => F U x y) μ :=
    fun x y => integrable_tensorPower_pureState_haarPureState_entry i₀ μ n x y
  have hacc : (2 / 3 : ℝ) ≤ P.densityProb (bipartiteProdSymState d n) true :=
    hT.densityProb_bipartiteProdSymState_ge hd
  have hrej_pt : ∀ U : Matrix.unitaryGroup (Fin d × Fin d) ℂ,
      (P.effect true * F U).trace.re ≤
        (1 / 3 : ℝ) + bad.indicator (fun _ => (2 / 3 : ℝ)) U := by
    intro U
    by_cases hU : U ∈ bad
    · rw [Set.indicator_of_mem hU]
      have hρ : IsDensityMatrix (F U) :=
        isDensityMatrix_tensorPower n (isDensityMatrix_pureState (norm_haarPureState U i₀))
      have h1M : (1 - P.effect true).PosSemidef :=
        ((isPPTBothPOVM_iff P).mp hPPT).one_sub_posSemidef
      have hnn := (Complex.le_def.mp (Matrix.PosSemidef.trace_mul_nonneg h1M hρ.posSemidef)).1
      rw [sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hρ.trace_eq_one,
        Complex.one_re, Complex.zero_re] at hnn
      linarith
    · rw [Set.indicator_of_notMem hU, add_zero]
      apply hT.reject_far (haarPureState U i₀) (norm_haarPureState U i₀)
      intro u v hu hv
      rw [traceDistance_pureState_pureState (norm_haarPureState U i₀)
        (by rw [norm_prodState, hu, hv, mul_one])]
      have hpur_lt :
          ((partialTraceRight (pureState (haarPureState U i₀)) ^ 2).trace).re <
            (1 - ε ^ 2) ^ 2 := not_le.mp hU
      have hov4 : ‖inner ℂ (prodState u v) (haarPureState U i₀)‖ ^ 4 < (1 - ε ^ 2) ^ 2 :=
        (norm_inner_prodState_pow_four_le_purity (haarPureState U i₀) hu hv).trans_lt hpur_lt
      have hov2 : ‖inner ℂ (prodState u v) (haarPureState U i₀)‖ ^ 2 < 1 - ε ^ 2 := by
        nlinarith [sq_nonneg (‖inner ℂ (prodState u v) (haarPureState U i₀)‖ ^ 2), h1e_pos]
      exact Real.le_sqrt_of_sq_le (by linarith)
  have hrej :
      P.densityProb (bipartiteFarSymState d n) true ≤ (1 / 3 : ℝ) + (2 / 3 : ℝ) * μ.real bad := by
    rw [POVM.densityProb, ← bipartiteFarSymState_eq_haar_average hd μ n,
      re_trace_mul_matrixIntegral (P.effect true) F hF_int]
    have hint_lhs : Integrable (fun U => (P.effect true * F U).trace.re) μ := by
      have hcont : Continuous (fun U => (P.effect true * F U).trace.re) := by
        refine Complex.continuous_re.comp ?_
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
        exact continuous_const.mul
          (continuous_tensorPower_pureState_haarPureState_entry i₀ n y x)
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_rhs : Integrable (fun U => (1 / 3 : ℝ) + bad.indicator (fun _ => (2 / 3 : ℝ)) U) μ :=
      (integrable_const (1 / 3 : ℝ)).add ((integrable_const (2 / 3 : ℝ)).indicator hbad_meas)
    have hmono := integral_mono hint_lhs hint_rhs hrej_pt
    rw [integral_add (integrable_const (1 / 3 : ℝ))
        ((integrable_const (2 / 3 : ℝ)).indicator hbad_meas),
      integral_const, probReal_univ, one_smul,
      MeasureTheory.integral_indicator_const (2 / 3 : ℝ) hbad_meas, smul_eq_mul, mul_comm] at hmono
    exact hmono
  have hbad_le : μ.real bad ≤ (1 / 4 : ℝ) := by
    refine (haar_prob_high_purity_le hd hε0 hε1 μ).trans ?_
    have h8 : (8 : ℝ) ≤ (d : ℝ) * (1 - ε ^ 2) ^ 2 := by
      rwa [div_le_iff₀ hc_pos] at hd_large
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hd_pos, hc_pos]
  have hbias_lb : (1 / 6 : ℝ) ≤
      ‖(P.effect true * (bipartiteProdSymState d n - bipartiteFarSymState d n)).trace‖ := by
    have hre : (P.effect true * (bipartiteProdSymState d n - bipartiteFarSymState d n)).trace.re =
        P.densityProb (bipartiteProdSymState d n) true -
          P.densityProb (bipartiteFarSymState d n) true := by
      simp [POVM.densityProb, mul_sub, trace_sub]
    have hHerm : (bipartiteProdSymState d n - bipartiteFarSymState d n).IsHermitian :=
      (isHermitian_bipartiteTensor (isHermitian_symState n) (isHermitian_symState n)).sub
        (isHermitian_symState n)
    rw [norm_trace_mul_eq_abs_re_of_isHermitian (P.posSemidef true).isHermitian hHerm, hre]
    exact (by linarith : (1 / 6 : ℝ) ≤ _).trans (le_abs_self _)
  have hbias_ub :
      ‖(P.effect true * (bipartiteProdSymState d n - bipartiteFarSymState d n)).trace‖ ≤
        3 * (n : ℝ) ^ 2 / (2 * (d : ℝ)) := by
    refine (pptBoth_product_testing_bias_le hd ((isPPTBothPOVM_iff P).mp hPPT)).trans ?_
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hnn_n : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      rcases n with _ | m
      · simp
      · push_cast
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
    have hle1 : (n : ℝ) * ((n : ℝ) - 1) / (2 * (d : ℝ) ^ 2) ≤
        (n : ℝ) * ((n : ℝ) - 1) / (2 * (d : ℝ)) := by
      refine div_le_div_of_nonneg_left hnn_n (by positivity) ?_
      nlinarith
    have hle2 : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hsum :
        (n : ℝ) * ((n : ℝ) - 1) / (d : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / (2 * (d : ℝ)) =
          3 * ((n : ℝ) * ((n : ℝ) - 1)) / (2 * (d : ℝ)) := by
      field_simp [hd_pos.ne']
      ring
    calc
      (n : ℝ) * ((n : ℝ) - 1) / (d : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / (2 * (d : ℝ) ^ 2)
          ≤ (n : ℝ) * ((n : ℝ) - 1) / (d : ℝ) + (n : ℝ) * ((n : ℝ) - 1) / (2 * (d : ℝ)) :=
            add_le_add le_rfl hle1
      _ = 3 * ((n : ℝ) * ((n : ℝ) - 1)) / (2 * (d : ℝ)) := hsum
      _ ≤ 3 * (n : ℝ) ^ 2 / (2 * (d : ℝ)) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            linarith
  have hsq : (d : ℝ) / 9 ≤ (n : ℝ) ^ 2 := by
    have h1 : (1 / 6 : ℝ) ≤ 3 * (n : ℝ) ^ 2 / (2 * (d : ℝ)) := hbias_lb.trans hbias_ub
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hsqrt : Real.sqrt ((d : ℝ) / 9) ≤ (n : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n, hsq⟩
  have hsq9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_div hd_pos.le, hsq9] at hsqrt
  exact hsqrt

end Papers.arxiv_2608_27217
