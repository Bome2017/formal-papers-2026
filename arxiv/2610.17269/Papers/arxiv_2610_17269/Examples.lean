module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Schlesinger, Wolfgang Gatterbauer,
   Robin Walters, "Measuring Learned Equivariance: An Information Theoretic Approach",
   arXiv:2610.17269 (v1), https://arxiv.org/abs/2610.17269v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17269.KernelAlignment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic

/-!
# Concrete $C_4$ and Euclidean Equivariance Witnesses for MIME and CKALE

This module formalizes concrete non-degenerate intended-domain instantiations and verification
benchmarks for the equivariance criteria in
Claire Schlesinger, Wolfgang Gatterbauer, and Robin Walters,
*Measuring Learned Equivariance: An Information Theoretic Approach* (`arXiv:2610.17269v1`).

## Main declarations

* `Papers.arxiv_2610_17269.rot90Grid4`, `Papers.arxiv_2610_17269.rot90Grid2`,
  `Papers.arxiv_2610_17269.quadrantSum`, `Papers.arxiv_2610_17269.isEquivariant_quadrantSum` —
  $90^\circ$ rotation action of $C_4 \cong \mathbb{Z}/4\mathbb{Z}$ on $4 \times 4$ images and
  $2 \times 2$ quadrant coarse-grained representations, proving that $2 \times 2$ quadrant
  summation commutes with the $C_4$ action.
* `Papers.arxiv_2610_17269.mime_equivariant_witness_eq_one` and
  `Papers.arxiv_2610_17269.mime_non_equivariant_witness_lt_one` — joint non-vacuity and
  non-equivariance detection witnesses for Proposition 1 (`\mime`) on the uniform distribution
  over $4$-bit circular states (`Fin 4 → Bool`).
* `Papers.arxiv_2610_17269.rot90Euclidean`, `Papers.arxiv_2610_17269.sampleBatch2D`,
  `Papers.arxiv_2610_17269.ckale_equivariant_witness_eq_one`, and
  `Papers.arxiv_2610_17269.ckale_non_equivariant_witness_lt_one` — joint non-vacuity and
  non-equivariance detection witnesses for Proposition 2 (`\ckale`) under $90^\circ$ orthogonal
  rotations in $\mathbb{R}^2$.

## Source correspondence

* Section 3.2 (`iclr2027_conference.tex:318`): $C_4$ group of $90^\circ$ image rotations.
* Section 4.1 (`iclr2027_conference.tex:382-392, 458-461`): $C_4$-equivariance of $2 \times 2$
  quadrant coarse-graining on $4 \times 4$ images and discrete `\mime` validation.
* Section 4.2 (`iclr2027_conference.tex:409-423`): orthogonal transformation invariance and
  non-equivariance detection for `\ckale`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory InformationTheory Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_17269

section QuadrantCoarseGraining

/-- Counterclockwise $90^\circ$ rotation of a $4 \times 4$ image:
$(R_{90} x)(i, j) = x(3 - j, i)$. -/
def rot90Grid4 (x : Fin 4 × Fin 4 → ℝ) (p : Fin 4 × Fin 4) : ℝ :=
  x (p.2.rev, p.1)

/-- Counterclockwise $90^\circ$ rotation of a $2 \times 2$ quadrant grid:
$(R_{90} y)(a, b) = y(1 - b, a)$. -/
def rot90Grid2 (y : Fin 2 × Fin 2 → ℝ) (q : Fin 2 × Fin 2) : ℝ :=
  y (q.2.rev, q.1)

/-- Four $90^\circ$ rotations return any $4 \times 4$ image to itself. -/
theorem rot90Grid4_iterate_four (x : Fin 4 × Fin 4 → ℝ) :
    rot90Grid4^[4] x = x := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> rfl

/-- Four $90^\circ$ rotations return any $2 \times 2$ grid to itself. -/
theorem rot90Grid2_iterate_four (y : Fin 2 × Fin 2 → ℝ) :
    rot90Grid2^[4] y = y := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> rfl

/-- Action of $C_4 \cong \mathbb{Z}/4\mathbb{Z}$ on $4 \times 4$ images via iterated $90^\circ$
rotations. -/
def c4ActionGrid4 (r : ZMod 4) (x : Fin 4 × Fin 4 → ℝ) : Fin 4 × Fin 4 → ℝ :=
  rot90Grid4^[r.val] x

/-- Action of $C_4 \cong \mathbb{Z}/4\mathbb{Z}$ on $2 \times 2$ quadrant grids via iterated
$90^\circ$ rotations. -/
def c4ActionGrid2 (r : ZMod 4) (y : Fin 2 × Fin 2 → ℝ) : Fin 2 × Fin 2 → ℝ :=
  rot90Grid2^[r.val] y

/-- Quadrant coarse-graining operator summing each $2 \times 2$ quadrant of a $4 \times 4$ image. -/
def quadrantSum (x : Fin 4 × Fin 4 → ℝ) (q : Fin 2 × Fin 2) : ℝ :=
  let i0 : Fin 4 := ⟨2 * q.1.val, by omega⟩
  let i1 : Fin 4 := ⟨2 * q.1.val + 1, by omega⟩
  let j0 : Fin 4 := ⟨2 * q.2.val, by omega⟩
  let j1 : Fin 4 := ⟨2 * q.2.val + 1, by omega⟩
  x (i0, j0) + x (i0, j1) + x (i1, j0) + x (i1, j1)

/-- A single $90^\circ$ rotation commutes with $2 \times 2$ quadrant coarse-graining. -/
theorem quadrantSum_rot90Grid4 (x : Fin 4 × Fin 4 → ℝ) :
    quadrantSum (rot90Grid4 x) = rot90Grid2 (quadrantSum x) := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp only [quadrantSum, rot90Grid4, rot90Grid2, Fin.rev] <;>
    ring

/-- $2 \times 2$ quadrant coarse-graining is globally $C_4$-equivariant on $4 \times 4$ images. -/
theorem isEquivariant_quadrantSum :
    IsEquivariant c4ActionGrid4 c4ActionGrid2 quadrantSum := by
  intro r x
  simp only [c4ActionGrid4, c4ActionGrid2]
  induction r.val with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [quadrantSum_rot90Grid4, ih]

end QuadrantCoarseGraining

section DiscreteMIMEWitness

/-- Cyclic shift action of the cyclic group $C_4 = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$
on $4$-bit states `Fin 4 → Bool`. -/
def c4ShiftBool (r : Multiplicative (ZMod 4)) (x : Fin 4 → Bool) (i : Fin 4) : Bool :=
  x ⟨(i.val + (Multiplicative.toAdd r).val) % 4, Nat.mod_lt _ (by omega)⟩

/-- Cyclic shift action of $C_4 = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ on
`Fin 4 → Bool`. -/
local instance instMulActionC4Bool : MulAction (Multiplicative (ZMod 4)) (Fin 4 → Bool) where
  smul := c4ShiftBool
  one_smul x := by
    ext i
    simp only [HSMul.hSMul, SMul.smul, c4ShiftBool, toAdd_one, ZMod.val_zero, add_zero,
      Nat.mod_eq_of_lt i.isLt]
  mul_smul r s x := by
    ext i
    simp only [HSMul.hSMul, SMul.smul, c4ShiftBool, toAdd_mul, ZMod.val_add]
    congr 1
    ext
    simp only [Nat.add_mod_mod, Nat.mod_add_mod]
    omega

/-- Trivial action of $C_4 = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ on `Bool` for
invariant readouts. -/
local instance instMulActionC4BoolTrivial : MulAction (Multiplicative (ZMod 4)) Bool where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Uniform probability measure on the $16$-element state space `Fin 4 → Bool`. -/
noncomputable def uniformBool4Measure : Measure (Fin 4 → Bool) :=
  (PMF.uniformFintype (Fin 4 → Bool)).toMeasure

local instance instIsProbabilityMeasureUniformBool4 :
    IsProbabilityMeasure uniformBool4Measure :=
  PMF.toMeasure.isProbabilityMeasure _

/-- First-coordinate readout `x ↦ x 0` on `Fin 4 → Bool`. -/
def firstCoordBool (x : Fin 4 → Bool) : Bool := x 0

private lemma shannonEntropyRVReal_id_uniformBool4 :
    shannonEntropyRVReal (id : (Fin 4 → Bool) → (Fin 4 → Bool)) uniformBool4Measure =
      Real.log 16 := by
  rw [shannonEntropyRVReal_def, Measure.map_id, uniformBool4Measure,
    shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

/-- **Intended-domain non-vacuity witness for Proposition 1 (`\mime`)**:
on the uniform distribution over `Fin 4 → Bool`, the $C_4$-equivariant identity representation
has positive marginal entropy $\log 16 > 0$ and satisfies $\mathrm{NMI}_P(X, r \cdot X) = 1$. -/
theorem mime_equivariant_witness_eq_one (r : Multiplicative (ZMod 4)) :
    0 < shannonEntropyRVReal (id : (Fin 4 → Bool) → (Fin 4 → Bool)) uniformBool4Measure ∧
      normalizedMutualInfoRV (id : (Fin 4 → Bool) → (Fin 4 → Bool))
        (id ∘ c4ShiftBool r) uniformBool4Measure = 1 := by
  have hpos : 0 < shannonEntropyRVReal (id : (Fin 4 → Bool) → (Fin 4 → Bool))
      uniformBool4Measure := by
    rw [shannonEntropyRVReal_id_uniformBool4]
    exact Real.log_pos (by norm_num)
  refine ⟨hpos, ?_⟩
  exact mime_normalizedMutualInfoRV_eq_one_of_isEquivariantAt
    (G := Multiplicative (ZMod 4)) (g := r)
    (measurable_of_finite _) measurable_id (fun _ ↦ measurable_of_finite _)
    aemeasurable_id hpos (fun _ ↦ rfl)

private lemma uniformBool4Measure_real_setOf (p : (Fin 4 → Bool) → Bool) :
    uniformBool4Measure.real {x : Fin 4 → Bool | p x = true} =
      ((Finset.univ.filter (fun x : Fin 4 → Bool ↦ p x = true)).card : ℝ) / 16 := by
  rw [uniformBool4Measure, Measure.real, PMF.toMeasure_apply_fintype]
  rw [ENNReal.toReal_sum (fun _ _ ↦ by simp only [Set.indicator_apply]; split_ifs <;> simp)]
  have hterm (x : Fin 4 → Bool) :
      (({x : Fin 4 → Bool | p x = true}.indicator
        (PMF.uniformFintype (Fin 4 → Bool))) x).toReal =
        if p x = true then (1 / 16 : ℝ) else 0 := by
    by_cases hx : p x = true
    · simp [Set.indicator_of_mem, hx, PMF.uniformFintype_apply]
    · simp [Set.indicator_of_notMem, hx]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul]

private lemma shannonEntropyRVReal_firstCoordBool :
    shannonEntropyRVReal firstCoordBool uniformBool4Measure = Real.log 2 := by
  rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_bool]
  have htrue : (uniformBool4Measure.map firstCoordBool).real {true} = 1 / 2 := by
    rw [Measure.real, Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
    have hset : firstCoordBool ⁻¹' {true} = {x : Fin 4 → Bool | firstCoordBool x = true} := rfl
    rw [hset]
    change uniformBool4Measure.real {x : Fin 4 → Bool | firstCoordBool x = true} = 1 / 2
    rw [uniformBool4Measure_real_setOf]
    have hc : (Finset.univ.filter (fun x : Fin 4 → Bool ↦
        firstCoordBool x = true)).card = 8 := by decide
    rw [hc]
    norm_num
  have hfalse : (uniformBool4Measure.map firstCoordBool).real {false} = 1 / 2 := by
    rw [Measure.real, Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
    have hset : firstCoordBool ⁻¹' {false} =
        {x : Fin 4 → Bool | (!firstCoordBool x) = true} := by
      ext x
      cases firstCoordBool x <;> simp
    rw [hset]
    change uniformBool4Measure.real {x : Fin 4 → Bool | (!firstCoordBool x) = true} = 1 / 2
    rw [uniformBool4Measure_real_setOf]
    have hc : (Finset.univ.filter (fun x : Fin 4 → Bool ↦
        (!firstCoordBool x) = true)).card = 8 := by decide
    rw [hc]
    norm_num
  rw [htrue, hfalse, Real.negMulLog_def]
  dsimp only
  rw [one_div, Real.log_inv]
  ring

private lemma shannonEntropyRVReal_shiftedCoordBool :
    shannonEntropyRVReal (firstCoordBool ∘ c4ShiftBool (Multiplicative.ofAdd 1))
      uniformBool4Measure = Real.log 2 := by
  rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_bool]
  have htrue :
      (uniformBool4Measure.map
        (firstCoordBool ∘ c4ShiftBool (Multiplicative.ofAdd 1))).real {true} = 1 / 2 := by
    rw [Measure.real, Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
    have hset : (firstCoordBool ∘ c4ShiftBool (Multiplicative.ofAdd 1)) ⁻¹' {true} =
        {x : Fin 4 → Bool | firstCoordBool (c4ShiftBool (Multiplicative.ofAdd 1) x) = true} := rfl
    rw [hset]
    change uniformBool4Measure.real
      {x : Fin 4 → Bool | firstCoordBool (c4ShiftBool (Multiplicative.ofAdd 1) x) = true} =
      1 / 2
    rw [uniformBool4Measure_real_setOf]
    have hc : (Finset.univ.filter (fun x : Fin 4 → Bool ↦
        firstCoordBool (c4ShiftBool (Multiplicative.ofAdd 1) x) = true)).card = 8 := by decide
    rw [hc]
    norm_num
  have hfalse :
      (uniformBool4Measure.map
        (firstCoordBool ∘ c4ShiftBool (Multiplicative.ofAdd 1))).real {false} = 1 / 2 := by
    rw [Measure.real, Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
    have hset : (firstCoordBool ∘ c4ShiftBool (Multiplicative.ofAdd 1)) ⁻¹' {false} =
        {x : Fin 4 → Bool |
          (!firstCoordBool (c4ShiftBool (Multiplicative.ofAdd 1) x)) = true} := by
      ext x
      cases firstCoordBool (c4ShiftBool (Multiplicative.ofAdd 1) x) <;> simp
    rw [hset]
    change uniformBool4Measure.real
      {x : Fin 4 → Bool | (!firstCoordBool (c4ShiftBool (Multiplicative.ofAdd 1) x)) = true} =
      1 / 2
    rw [uniformBool4Measure_real_setOf]
    have hc : (Finset.univ.filter (fun x : Fin 4 → Bool ↦
        (!firstCoordBool (c4ShiftBool (Multiplicative.ofAdd 1) x)) = true)).card = 8 := by decide
    rw [hc]
    norm_num
  rw [htrue, hfalse, Real.negMulLog_def]
  dsimp only
  rw [one_div, Real.log_inv]
  ring

private lemma shannonEntropyRVReal_pairCoordBool :
    shannonEntropyRVReal
      (fun ω ↦ (firstCoordBool ω, (firstCoordBool ∘ c4ShiftBool (Multiplicative.ofAdd 1)) ω))
      uniformBool4Measure = Real.log 4 := by
  rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have hcell (a b : Bool) :
      (uniformBool4Measure.map (fun ω ↦
        (firstCoordBool ω, (firstCoordBool ∘ c4ShiftBool (Multiplicative.ofAdd 1)) ω))).real
        {(a, b)} = 1 / 4 := by
    rw [Measure.real, Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
    have hset : (fun ω ↦
        (firstCoordBool ω, (firstCoordBool ∘ c4ShiftBool (Multiplicative.ofAdd 1)) ω)) ⁻¹'
        {(a, b)} =
        {x : Fin 4 → Bool | (decide (firstCoordBool x = a) &&
          decide (firstCoordBool (c4ShiftBool (Multiplicative.ofAdd 1) x) = b)) = true} := by
      ext x
      simp [Prod.mk.injEq]
    rw [hset]
    change uniformBool4Measure.real {x : Fin 4 → Bool |
      (decide (firstCoordBool x = a) &&
        decide (firstCoordBool (c4ShiftBool (Multiplicative.ofAdd 1) x) = b)) = true} = 1 / 4
    rw [uniformBool4Measure_real_setOf]
    have hc : (Finset.univ.filter (fun x : Fin 4 → Bool ↦
        (decide (firstCoordBool x = a) &&
          decide (firstCoordBool (c4ShiftBool (Multiplicative.ofAdd 1) x) = b)) = true)).card =
        4 := by
      fin_cases a <;> fin_cases b <;> decide
    rw [hc]
    norm_num
  rw [hcell true true, hcell true false, hcell false true, hcell false false,
    Real.negMulLog_def]
  dsimp only
  rw [one_div, Real.log_inv]
  ring

/-- **Non-equivariance detection witness for Proposition 1 (`\mime`)**:
for the non-equivariant readout `x ↦ x 0` under uniform $4$-bit inputs,
$\mathrm{NMI}_P(f(X), f(1 \cdot X)) = 0 < 1$, and Proposition 1 rules out $C_4$-equivariance
at step `1`. -/
theorem mime_non_equivariant_witness_lt_one :
    normalizedMutualInfoRV (firstCoordBool ∘ id)
        (firstCoordBool ∘ c4ShiftBool (Multiplicative.ofAdd 1) ∘ id)
        uniformBool4Measure < 1 ∧
      ¬ IsEquivariantAt c4ShiftBool (fun _ y ↦ y) firstCoordBool (Multiplicative.ofAdd 1) := by
  have hmi0 : (mutualInfoRV (firstCoordBool ∘ id)
      (firstCoordBool ∘ c4ShiftBool (Multiplicative.ofAdd 1) ∘ id)
      uniformBool4Measure).toReal = 0 := by
    rw [toReal_mutualInfoRV_eq_add_sub_joint (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aemeasurable]
    change shannonEntropyRVReal firstCoordBool uniformBool4Measure +
      shannonEntropyRVReal (firstCoordBool ∘ c4ShiftBool (Multiplicative.ofAdd 1))
        uniformBool4Measure -
      shannonEntropyRVReal (fun ω ↦ (firstCoordBool ω,
        (firstCoordBool ∘ c4ShiftBool (Multiplicative.ofAdd 1)) ω))
        uniformBool4Measure = 0
    rw [shannonEntropyRVReal_firstCoordBool, shannonEntropyRVReal_shiftedCoordBool,
      shannonEntropyRVReal_pairCoordBool]
    have hlog4 : Real.log 4 = Real.log 2 + Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hnmi0 : normalizedMutualInfoRV (firstCoordBool ∘ id)
      (firstCoordBool ∘ c4ShiftBool (Multiplicative.ofAdd 1) ∘ id) uniformBool4Measure = 0 := by
    rw [normalizedMutualInfoRV_def, hmi0, mul_zero, zero_div]
  have hlt : normalizedMutualInfoRV (firstCoordBool ∘ id)
      (firstCoordBool ∘ c4ShiftBool (Multiplicative.ofAdd 1) ∘ id) uniformBool4Measure < 1 := by
    rw [hnmi0]
    exact zero_lt_one
  refine ⟨hlt, ?_⟩
  have hpos : 0 < shannonEntropyRVReal (firstCoordBool ∘ id) uniformBool4Measure := by
    change 0 < shannonEntropyRVReal firstCoordBool uniformBool4Measure
    rw [shannonEntropyRVReal_firstCoordBool]
    exact Real.log_pos (by norm_num)
  exact mime_not_isEquivariantAt_of_lt_one (G := Multiplicative (ZMod 4))
    (g := Multiplicative.ofAdd 1)
    (measurable_of_finite _) (measurable_of_finite _)
    (fun _ ↦ measurable_of_finite _) aemeasurable_id hpos hlt

end DiscreteMIMEWitness

section OrthogonalCKALEWitness

/-- Counterclockwise $90^\circ$ rotation $(x_0, x_1) \mapsto (-x_1, x_0)$ on $\mathbb{R}^2$
as an orthogonal linear isometry equivalence. -/
noncomputable def rot90Euclidean : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[-x 1, x 0]
  invFun y := !₂[y 1, -y 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv y := by
    ext i
    fin_cases i <;> simp
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change (!₂[-x.ofLp 1, x.ofLp 0]).ofLp 0 ^ 2 + (!₂[-x.ofLp 1, x.ofLp 0]).ofLp 1 ^ 2 =
      x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- Centered $3$-point sample batch $v_0 = (1, 0), v_1 = (0, 1), v_2 = (-1, -1)$ in
$\mathbb{R}^2$. -/
noncomputable def sampleBatch2D : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 0]
  | 1 => !₂[0, 1]
  | 2 => !₂[-1, -1]

/-- First-coordinate orthogonal projection $(x_0, x_1) \mapsto (x_0, 0)$ on $\mathbb{R}^2$. -/
noncomputable def projXEuclidean (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[v 0, 0]

private lemma centeredGram_three_apply (K : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    centeredGram K i j =
      K i j - (K i 0 + K i 1 + K i 2) / 3 - (K 0 j + K 1 j + K 2 j) / 3 +
        (K 0 0 + K 0 1 + K 0 2 + K 1 0 + K 1 1 + K 1 2 + K 2 0 + K 2 1 + K 2 2) / 9 := by
  simp only [centeredGram_def, Matrix.mul_apply, centeringMatrix_apply,
    Fin.sum_univ_three, Nat.cast_ofNat]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma sampleBatch2D_gram_entries (i j : Fin 3) :
    kernelGramMatrix linearKernel sampleBatch2D i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 0, 2 => -1
      | 1, 0 => 0
      | 1, 1 => 1
      | 1, 2 => -1
      | 2, 0 => -1
      | 2, 1 => -1
      | 2, 2 => 2 := by
  fin_cases i <;> fin_cases j <;>
    simp only [kernelGramMatrix_apply, linearKernel_apply, sampleBatch2D, PiLp.inner_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial] <;>
    norm_num

/-- The centered linear Gram matrix of `sampleBatch2D` is nonzero. -/
theorem centeredGram_sampleBatch2D_ne_zero :
    centeredGram (kernelGramMatrix linearKernel sampleBatch2D) ≠ 0 := by
  intro h0
  have h := congr_fun (congr_fun h0 0) 0
  rw [centeredGram_three_apply, Matrix.zero_apply] at h
  simp only [sampleBatch2D_gram_entries] at h
  norm_num at h

/-- **Intended-domain non-vacuity witness for Proposition 2 (`\ckale`)**:
the orthogonal rotation $f = R_{90}$ is equivariant with respect to itself on $\mathbb{R}^2$
and yields
$\mathrm{CKA}(K_{\mathrm{lin}}(f(\mathbf{X})), K_{\mathrm{lin}}(f(R_{90}\mathbf{X}))) = 1$
on `sampleBatch2D`. -/
theorem ckale_equivariant_witness_eq_one :
    cka (kernelGramMatrix linearKernel (rot90Euclidean ∘ sampleBatch2D))
      (kernelGramMatrix linearKernel
        (rot90Euclidean ∘ rot90Euclidean ∘ sampleBatch2D)) = 1 := by
  have hgram : kernelGramMatrix linearKernel (rot90Euclidean ∘ sampleBatch2D) =
      kernelGramMatrix linearKernel sampleBatch2D := by
    ext i j
    exact rot90Euclidean.inner_map_map (sampleBatch2D i) (sampleBatch2D j)
  have hne :
      centeredGram (kernelGramMatrix linearKernel (rot90Euclidean ∘ sampleBatch2D)) ≠ 0 := by
    rw [hgram]
    exact centeredGram_sampleBatch2D_ne_zero
  exact ckale_cka_eq_one_of_isEquivariantAt (G := Unit) (g := ())
    (ρX := fun _ v ↦ rot90Euclidean v) (ρY := fun _ ↦ rot90Euclidean)
    isOrthogonallyInvariantKernel_linearKernel hne (fun _ ↦ rfl)

private lemma projX_gram_entries (i j : Fin 3) :
    kernelGramMatrix linearKernel (projXEuclidean ∘ sampleBatch2D) i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 0, 2 => -1
      | 1, 0 => 0
      | 1, 1 => 0
      | 1, 2 => 0
      | 2, 0 => -1
      | 2, 1 => 0
      | 2, 2 => 1 := by
  fin_cases i <;> fin_cases j <;>
    simp only [kernelGramMatrix_apply, linearKernel_apply, Function.comp_apply, projXEuclidean,
      sampleBatch2D, PiLp.inner_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial] <;>
    norm_num

private lemma projX_rot_gram_entries (i j : Fin 3) :
    kernelGramMatrix linearKernel (projXEuclidean ∘ rot90Euclidean ∘ sampleBatch2D) i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => 0
      | 0, 2 => 0
      | 1, 0 => 0
      | 1, 1 => 1
      | 1, 2 => -1
      | 2, 0 => 0
      | 2, 1 => -1
      | 2, 2 => 1 := by
  fin_cases i <;> fin_cases j <;>
    simp only [kernelGramMatrix_apply, linearKernel_apply, Function.comp_apply, projXEuclidean,
      rot90Euclidean, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, sampleBatch2D, PiLp.inner_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial] <;>
    norm_num

private lemma projX_centeredGram_eq :
    centeredGram (kernelGramMatrix linearKernel (projXEuclidean ∘ sampleBatch2D)) =
      kernelGramMatrix linearKernel (projXEuclidean ∘ sampleBatch2D) := by
  ext i j
  rw [centeredGram_three_apply]
  fin_cases i <;> fin_cases j <;> simp only [projX_gram_entries] <;> norm_num

private lemma projX_rot_centeredGram_eq :
    centeredGram (kernelGramMatrix linearKernel
      (projXEuclidean ∘ rot90Euclidean ∘ sampleBatch2D)) =
      kernelGramMatrix linearKernel (projXEuclidean ∘ rot90Euclidean ∘ sampleBatch2D) := by
  ext i j
  rw [centeredGram_three_apply]
  fin_cases i <;> fin_cases j <;> simp only [projX_rot_gram_entries] <;> norm_num

private lemma projX_centeredGram_ne_zero :
    centeredGram (kernelGramMatrix linearKernel (projXEuclidean ∘ sampleBatch2D)) ≠ 0 := by
  intro h0
  have h := congr_fun (congr_fun h0 0) 0
  rw [projX_centeredGram_eq, projX_gram_entries, Matrix.zero_apply] at h
  norm_num at h

/-- **Non-equivariance detection witness for Proposition 2 (`\ckale`)**:
for the coordinate projection $(x_0, x_1) \mapsto (x_0, 0)$ under $90^\circ$ rotation on
$\mathbb{R}^2$, linear CKA equals $1/4 < 1$, and Proposition 2 rules out equivariance. -/
theorem ckale_non_equivariant_witness_lt_one :
    cka (kernelGramMatrix linearKernel (projXEuclidean ∘ sampleBatch2D))
        (kernelGramMatrix linearKernel
          (projXEuclidean ∘ rot90Euclidean ∘ sampleBatch2D)) = 1 / 4 ∧
      ¬ IsEquivariantAt (G := Unit) (fun _ v ↦ rot90Euclidean v)
        (fun _ v ↦ rot90Euclidean v) projXEuclidean () := by
  have hinnerAB :
      ⟪centeredGram (kernelGramMatrix linearKernel (projXEuclidean ∘ sampleBatch2D)),
        centeredGram (kernelGramMatrix linearKernel
          (projXEuclidean ∘ rot90Euclidean ∘ sampleBatch2D))⟫_ℝ = 1 := by
    rw [projX_centeredGram_eq, projX_rot_centeredGram_eq]
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three,
      projX_gram_entries, projX_rot_gram_entries]
    norm_num
  have hnormA :
      ‖centeredGram (kernelGramMatrix linearKernel (projXEuclidean ∘ sampleBatch2D))‖ = 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [← real_inner_self_eq_norm_sq, projX_centeredGram_eq]
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three, projX_gram_entries]
    norm_num
  have hnormB :
      ‖centeredGram (kernelGramMatrix linearKernel
        (projXEuclidean ∘ rot90Euclidean ∘ sampleBatch2D))‖ = 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [← real_inner_self_eq_norm_sq, projX_rot_centeredGram_eq]
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three, projX_rot_gram_entries]
    norm_num
  have hcka : cka (kernelGramMatrix linearKernel (projXEuclidean ∘ sampleBatch2D))
      (kernelGramMatrix linearKernel
        (projXEuclidean ∘ rot90Euclidean ∘ sampleBatch2D)) = 1 / 4 := by
    rw [cka_eq_inner_div_norm_mul_norm, hinnerAB, hnormA, hnormB]
    norm_num
  refine ⟨hcka, ?_⟩
  apply ckale_not_isEquivariantAt_of_linear_lt_one projX_centeredGram_ne_zero
  rw [hcka]
  norm_num

end OrthogonalCKALEWitness

end Papers.arxiv_2610_17269
