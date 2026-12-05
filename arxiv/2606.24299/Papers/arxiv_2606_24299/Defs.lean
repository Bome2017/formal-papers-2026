module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elia Saini, "On the Euler-Poincaré
   characteristic of parallel toric arrangements", arXiv:2606.24299 (v5),
   https://arxiv.org/abs/2606.24299. Original paper copyright (c) 2026 Elia Saini, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Algebra.Module.Primitive
public import TauCeti.Geometry.Manifold.IsManifold.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.Geometry.Manifold.ContMDiff.Pi
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Toric Arrangements in `(ℂˣ)^n`

This module formalizes the ambient complex algebraic torus `(ℂˣ)^n`, algebraic torus characters,
coordinate-straightening smooth diffeomorphisms induced by `ℤ`-bases of `ℤ^n`, and toric
arrangements together with their subtori, complement manifolds, associated integer matrices, ranks,
and parallelism predicates under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.24299».ComplexTorus`: the `n`-dimensional complex algebraic torus
  `Fin n → ℂˣ`.
* `Papers.«arxiv-2606.24299».torusModel`: the smooth product model with corners on `(ℂˣ)^n` over
  `ℝ` with model vector space `Fin n → ℂ` of real dimension `2 * n`
  (`finrank_torusModel_space`).
* `Papers.«arxiv-2606.24299».complexExpUnits`, `Papers.«arxiv-2606.24299».torusExp`: the smooth
  surjective exponential homomorphisms `ℂ → ℂˣ` and `(Fin n → ℂ) → ComplexTorus n`.
* `Papers.«arxiv-2606.24299».torusChar`: the algebraic character
  `z ↦ ∏ j, z j ^ a j` associated to `a : Fin n → ℤ`.
* `Papers.«arxiv-2606.24299».basisTorusDiffeomorph`: the smooth coordinate-change diffeomorphism
  of `(ℂˣ)^n` straightening a `ℤ`-basis of `Fin n → ℤ` to the coordinate projections, together
  with `exists_basisTorusDiffeomorph_torusChar_eq_pow` and `surjective_torusChar_of_ne_zero`.
* `Papers.«arxiv-2606.24299».ToricArrangement`: a finite arrangement of `m` codimension-one
  translated subtori in `(ℂˣ)^n`, with `ToricArrangement.subtorus`,
  `ToricArrangement.complement`, `ToricArrangement.complementOpens`,
  `ToricArrangement.subtorusComplementOpens`, `ToricArrangement.singletonArrangement`,
  `ToricArrangement.initArrangement`, `ToricArrangement.lastSingletonArrangement`,
  `ToricArrangement.IsParallel`, `ToricArrangement.rank`, `ToricArrangement.RowsPrimitive`,
  `ToricArrangement.RowsPairwiseDivisible`, and `ToricArrangement.coordinateArrangement`.

## Source correspondence

* Ambient torus `(ℂˣ)^n`, subtori `T_i`, complement manifold `M(𝒜)`, associated matrix `M̃_𝒜`,
  rank `rk(𝒜)`, and parallel toric arrangements (`\label{TA}`, Section 1.1 of Elia Saini,
  *On the Euler-Poincaré characteristic of parallel toric arrangements*, `arXiv:2606.24299v5`).
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Papers.arxiv_2606_24299

/-! ### Ambient complex algebraic torus `(ℂˣ)^n` -/

/-- The `n`-dimensional complex algebraic torus `(ℂˣ)^n`, represented as `Fin n → ℂˣ`. -/
abbrev ComplexTorus (n : ℕ) : Type := Fin n → ℂˣ

/-- The boundaryless real model with corners for `ComplexTorus n`, given as the `Fin n`-indexed
product of `𝓘(ℝ, ℂ)` with model vector space `Fin n → ℂ`. -/
abbrev torusModel (n : ℕ) : ModelWithCorners ℝ (Fin n → ℂ) (ModelPi fun _ : Fin n ↦ ℂ) :=
  ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ, ℂ)

/-- The model vector space `Fin n → ℂ` of `torusModel n` has real dimension `2 * n`. -/
theorem finrank_torusModel_space (n : ℕ) : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

/-- The complex algebraic torus `ComplexTorus n` is a smooth manifold over `ℝ`. -/
theorem isManifold_complexTorus (n : ℕ) : IsManifold (torusModel n) ∞ (ComplexTorus n) :=
  inferInstance

/-- The complex algebraic torus `ComplexTorus n` is a Hausdorff topological space. -/
theorem t2Space_complexTorus (n : ℕ) : T2Space (ComplexTorus n) :=
  inferInstance

/-- The complex algebraic torus `ComplexTorus n` has a second-countable topology. -/
theorem secondCountableTopology_complexTorus (n : ℕ) :
    SecondCountableTopology (ComplexTorus n) := by
  have : SecondCountableTopology ℂˣ :=
    Units.isOpenEmbedding_val.isInducing.secondCountableTopology
  infer_instance

/-- The complex algebraic torus `ComplexTorus n` is locally compact. -/
theorem locallyCompactSpace_complexTorus (n : ℕ) : LocallyCompactSpace (ComplexTorus n) := by
  have : LocallyCompactSpace ℂˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  infer_instance

/-- The complex algebraic torus `ComplexTorus n` is σ-compact. -/
theorem sigmaCompactSpace_complexTorus (n : ℕ) : SigmaCompactSpace (ComplexTorus n) := by
  have := secondCountableTopology_complexTorus n
  have := locallyCompactSpace_complexTorus n
  infer_instance

/-- Scoped σ-compactness instance on `ComplexTorus n` for Mayer–Vietoris arguments. -/
scoped instance instSigmaCompactSpaceComplexTorus (n : ℕ) :
    SigmaCompactSpace (ComplexTorus n) :=
  sigmaCompactSpace_complexTorus n

/-! ### Exponential covering map into `ℂˣ` and `(ℂˣ)^n` -/

/-- The complex exponential viewed as a map into the multiplicative group `ℂˣ`. -/
def complexExpUnits (w : ℂ) : ℂˣ :=
  Units.mk0 (Complex.exp w) (Complex.exp_ne_zero w)

/-- Coercing `complexExpUnits w` to `ℂ` recovers `Complex.exp w`. -/
@[simp]
theorem val_complexExpUnits (w : ℂ) : (complexExpUnits w : ℂ) = Complex.exp w := by
  rfl

/-- `complexExpUnits` sends `0` to `1`. -/
@[simp]
theorem complexExpUnits_zero : complexExpUnits 0 = 1 := by
  ext
  simp

/-- `complexExpUnits` converts addition in `ℂ` into multiplication in `ℂˣ`. -/
theorem complexExpUnits_add (w₁ w₂ : ℂ) :
    complexExpUnits (w₁ + w₂) = complexExpUnits w₁ * complexExpUnits w₂ := by
  ext
  simp [Complex.exp_add]

/-- `complexExpUnits` converts negation in `ℂ` into inversion in `ℂˣ`. -/
theorem complexExpUnits_neg (w : ℂ) : complexExpUnits (-w) = (complexExpUnits w)⁻¹ := by
  ext
  simp [Complex.exp_neg]

/-- `complexExpUnits` converts finite sums in `ℂ` into finite products in `ℂˣ`. -/
theorem complexExpUnits_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    complexExpUnits (∑ i ∈ s, f i) = ∏ i ∈ s, complexExpUnits (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, complexExpUnits_add, Finset.prod_insert hi, ih]

/-- `complexExpUnits` converts integer scalar multiples in `ℂ` into integer powers in `ℂˣ`. -/
theorem complexExpUnits_zsmul (k : ℤ) (w : ℂ) :
    complexExpUnits (k • w) = complexExpUnits w ^ k := by
  ext
  simp [zsmul_eq_mul, Complex.exp_int_mul]

/-- The map `complexExpUnits : ℂ → ℂˣ` is smooth over `ℝ`. -/
theorem contMDiff_complexExpUnits : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ complexExpUnits := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  rw [contMDiff_iff_contDiff]
  exact Complex.contDiff_exp

/-- The map `complexExpUnits : ℂ → ℂˣ` is continuous. -/
theorem continuous_complexExpUnits : Continuous complexExpUnits :=
  contMDiff_complexExpUnits.continuous

/-- The exponential map `complexExpUnits : ℂ → ℂˣ` is surjective. -/
theorem surjective_complexExpUnits : Function.Surjective complexExpUnits := fun u ↦
  ⟨Complex.log (u : ℂ), Units.ext (Complex.exp_log u.ne_zero)⟩

/-- The multiplicative group `ℂˣ` is connected. -/
theorem connectedSpace_units_complex : ConnectedSpace ℂˣ :=
  surjective_complexExpUnits.connectedSpace continuous_complexExpUnits

/-- The complex algebraic torus `ComplexTorus n` is connected. -/
theorem connectedSpace_complexTorus (n : ℕ) : ConnectedSpace (ComplexTorus n) := by
  have := connectedSpace_units_complex
  infer_instance

/-- Scoped connectedness instance on `ComplexTorus n`. -/
scoped instance instConnectedSpaceComplexTorus (n : ℕ) : ConnectedSpace (ComplexTorus n) :=
  connectedSpace_complexTorus n

/-- Coordinatewise exponential covering map `(Fin n → ℂ) → ComplexTorus n`. -/
def torusExp {n : ℕ} (w : Fin n → ℂ) : ComplexTorus n :=
  fun j ↦ complexExpUnits (w j)

/-- Unfolding formula for `torusExp`. -/
theorem torusExp_def {n : ℕ} (w : Fin n → ℂ) :
    torusExp w = fun j ↦ complexExpUnits (w j) := by
  rfl

/-- Coordinatewise evaluation of `torusExp`. -/
@[simp]
theorem torusExp_apply {n : ℕ} (w : Fin n → ℂ) (j : Fin n) :
    torusExp w j = complexExpUnits (w j) := by
  rfl

/-- The coordinatewise exponential map `torusExp` is smooth from `Fin n → ℂ` to `ComplexTorus n`. -/
theorem contMDiff_torusExp {n : ℕ} :
    ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ, ℂ)) (torusModel n) ∞
      (torusExp (n := n)) :=
  ContMDiff.piMap fun _ ↦ contMDiff_complexExpUnits

/-- The coordinatewise exponential map `torusExp` is surjective. -/
theorem surjective_torusExp {n : ℕ} : Function.Surjective (torusExp (n := n)) := fun z ↦
  ⟨fun j ↦ Complex.log (z j : ℂ), funext fun j ↦ Units.ext (Complex.exp_log (z j).ne_zero)⟩

/-! ### Algebraic torus characters -/

/-- The algebraic character on `ComplexTorus n` with exponent vector `a : Fin n → ℤ`, sending
`z` to `∏ j, z j ^ a j`. -/
def torusChar {n : ℕ} (a : Fin n → ℤ) (z : ComplexTorus n) : ℂˣ :=
  ∏ j : Fin n, z j ^ a j

/-- Unfolding formula for `torusChar`. -/
theorem torusChar_def {n : ℕ} (a : Fin n → ℤ) (z : ComplexTorus n) :
    torusChar a z = ∏ j : Fin n, z j ^ a j := by
  rfl

/-- The zero exponent vector defines the trivial character equal to `1`. -/
@[simp]
theorem torusChar_zero {n : ℕ} (z : ComplexTorus n) : torusChar 0 z = 1 := by
  simp [torusChar]

/-- Every algebraic character sends the identity element `1` of `ComplexTorus n` to `1`. -/
@[simp]
theorem torusChar_one {n : ℕ} (a : Fin n → ℤ) : torusChar a 1 = 1 := by
  simp [torusChar]

/-- Every algebraic character `torusChar a` is multiplicative in the torus point `z`. -/
theorem torusChar_mul {n : ℕ} (a : Fin n → ℤ) (z w : ComplexTorus n) :
    torusChar a (z * w) = torusChar a z * torusChar a w := by
  simp only [torusChar, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

/-- Every algebraic character `torusChar a` commutes with inversion in `ComplexTorus n`. -/
theorem torusChar_inv {n : ℕ} (a : Fin n → ℤ) (z : ComplexTorus n) :
    torusChar a z⁻¹ = (torusChar a z)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← torusChar_mul, mul_inv_cancel, torusChar_one]

/-- Adding exponent vectors multiplies the corresponding torus characters. -/
theorem torusChar_add {n : ℕ} (a b : Fin n → ℤ) (z : ComplexTorus n) :
    torusChar (a + b) z = torusChar a z * torusChar b z := by
  simp only [torusChar, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

/-- Negating an exponent vector inverts the corresponding torus character. -/
theorem torusChar_neg {n : ℕ} (a : Fin n → ℤ) (z : ComplexTorus n) :
    torusChar (-a) z = (torusChar a z)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← torusChar_add, add_neg_cancel, torusChar_zero]

/-- Summing a finite family of exponent vectors multiplies the corresponding torus characters. -/
theorem torusChar_sum {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → Fin n → ℤ)
    (z : ComplexTorus n) :
    torusChar (∑ i ∈ s, f i) z = ∏ i ∈ s, torusChar (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, torusChar_add, Finset.prod_insert hi, ih]

/-- Scaling an exponent vector by an integer `k` raises `torusChar a z` to the `k`-th power. -/
theorem torusChar_zpow {n : ℕ} (a : Fin n → ℤ) (z : ComplexTorus n) (k : ℤ) :
    torusChar (k • a) z = torusChar a z ^ k := by
  simp only [torusChar, Pi.smul_apply, smul_eq_mul, mul_comm k, zpow_mul, Finset.prod_zpow]

/-- Scaling an exponent vector by a natural number `k` raises `torusChar a z` to the `k`-th
power. -/
theorem torusChar_nsmul {n : ℕ} (a : Fin n → ℤ) (z : ComplexTorus n) (k : ℕ) :
    torusChar (k • a) z = torusChar a z ^ k := by
  rw [← natCast_zsmul, torusChar_zpow, zpow_natCast]

/-- On a single-coordinate exponent vector `Pi.single j k`, `torusChar` extracts `z j ^ k`. -/
@[simp]
theorem torusChar_single {n : ℕ} (j : Fin n) (k : ℤ) (z : ComplexTorus n) :
    torusChar (Pi.single j k) z = z j ^ k := by
  rw [torusChar, Finset.prod_eq_single j]
  · simp
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Composing a torus character with a tuple of torus characters adds the weighted rows. -/
theorem torusChar_comp_torusChar {m n : ℕ} (c : Fin m → ℤ) (M : Fin m → Fin n → ℤ)
    (z : ComplexTorus n) :
    torusChar c (fun k ↦ torusChar (M k) z) = torusChar (∑ k : Fin m, c k • M k) z := by
  rw [torusChar_sum, torusChar_def]
  exact Finset.prod_congr rfl fun k _ ↦ (torusChar_zpow (M k) z (c k)).symm

/-- Evaluating `torusChar a` on `torusExp w` exponentiates the complex linear form
`∑ j, a j * w j`. -/
theorem torusChar_torusExp {n : ℕ} (a : Fin n → ℤ) (w : Fin n → ℂ) :
    torusChar a (torusExp w) = complexExpUnits (∑ j : Fin n, (a j : ℂ) * w j) := by
  rw [complexExpUnits_sum, torusChar_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [torusExp_apply, ← complexExpUnits_zsmul, zsmul_eq_mul]

private lemma contMDiff_natPow_units (k : ℕ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun u : ℂˣ ↦ u ^ k) := by
  induction k with
  | zero => simpa using contMDiff_const (c := (1 : ℂˣ))
  | succ k ih =>
    simp_rw [pow_succ]
    exact ih.mul contMDiff_id

private lemma contMDiff_zpow_units (k : ℤ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun u : ℂˣ ↦ u ^ k) := by
  cases k with
  | ofNat m => simpa using contMDiff_natPow_units m
  | negSucc m => simpa [zpow_negSucc] using (contMDiff_natPow_units (m + 1)).inv

private lemma contMDiff_finset_prod {ι M : Type*} [TopologicalSpace M]
    {H : Type*} [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] (s : Finset ι) (f : ι → M → ℂˣ)
    (hf : ∀ i ∈ s, ContMDiff I 𝓘(ℝ, ℂ) ∞ (f i)) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contMDiff_const (c := (1 : ℂˣ))
  | insert i s hi ih =>
    have hmem : ContMDiff I 𝓘(ℝ, ℂ) ∞ (f i) := hf i (Finset.mem_insert_self i s)
    have hrest : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x ↦ ∏ j ∈ s, f j x) :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.prod_insert hi]
    exact hmem.mul hrest

/-- Every algebraic torus character `torusChar a` is smooth from `ComplexTorus n` to `ℂˣ`. -/
theorem contMDiff_torusChar {n : ℕ} (a : Fin n → ℤ) :
    ContMDiff (torusModel n) 𝓘(ℝ, ℂ) ∞ (torusChar a) :=
  contMDiff_finset_prod Finset.univ (fun j (z : ComplexTorus n) ↦ z j ^ a j) fun j _ ↦
    (contMDiff_zpow_units (a j)).comp (contMDiff_apply (Ii := fun _ : Fin n ↦ 𝓘(ℝ, ℂ)) (i := j))

/-- Every algebraic torus character `torusChar a` is continuous. -/
theorem continuous_torusChar {n : ℕ} (a : Fin n → ℤ) : Continuous (torusChar a) :=
  (contMDiff_torusChar a).continuous

/-- Every translated subtorus `{z | torusChar a z = α}` is closed in `ComplexTorus n`. -/
theorem isClosed_eq_torusChar {n : ℕ} (a : Fin n → ℤ) (α : ℂˣ) :
    IsClosed {z : ComplexTorus n | torusChar a z = α} :=
  isClosed_eq (continuous_torusChar a) continuous_const

/-- The complement `{z | torusChar a z ≠ α}` of a translated subtorus is open in
`ComplexTorus n`. -/
theorem isOpen_ne_torusChar {n : ℕ} (a : Fin n → ℤ) (α : ℂˣ) :
    IsOpen {z : ComplexTorus n | torusChar a z ≠ α} :=
  (isClosed_eq_torusChar a α).isOpen_compl

/-! ### Coordinate-straightening diffeomorphism on `(ℂˣ)^n` -/

private lemma sum_zsmul_basis_coord_single {n : ℕ}
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (i : Fin n) :
    (∑ j : Fin n, b i j • (fun k : Fin n ↦ b.coord k (Pi.single j (1 : ℤ)))) =
      Pi.single i (1 : ℤ) := by
  ext k
  calc
    (∑ j : Fin n, b i j • (fun k : Fin n ↦ b.coord k (Pi.single j (1 : ℤ)))) k
      = ∑ j : Fin n, b i j • b.coord k (Pi.single j (1 : ℤ)) := by simp
    _ = b.coord k (∑ j : Fin n, b i j • Pi.single j (1 : ℤ)) := by
      simp_rw [← map_zsmul, ← map_sum]
    _ = b.coord k (b i) := by
      congr 1
      ext j'
      simp [Pi.single_apply]
    _ = (Pi.single i (1 : ℤ) : Fin n → ℤ) k := by
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        Pi.single_apply, eq_comm]

/-- Smooth automorphism of `ComplexTorus n` associated to a `ℤ`-basis `b` of `Fin n → ℤ`, chosen
so that `torusChar (b i)` pulls back to the `i`-th coordinate projection `w ↦ w i`. -/
def basisTorusDiffeomorph {n : ℕ} (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) :
    ComplexTorus n ≃ₘ⟮torusModel n, torusModel n⟯ ComplexTorus n where
  toFun w j := torusChar (fun k ↦ b.coord k (Pi.single j 1)) w
  invFun z k := torusChar (b k) z
  left_inv w := by
    funext i
    dsimp only
    rw [torusChar_comp_torusChar, sum_zsmul_basis_coord_single, torusChar_single, zpow_one]
  right_inv z := by
    funext j
    dsimp only
    rw [torusChar_comp_torusChar]
    have hsum : ∑ k : Fin n, b.coord k (Pi.single j 1) • b k = Pi.single j 1 :=
      b.sum_repr (Pi.single j 1)
    rw [hsum, torusChar_single, zpow_one]
  contMDiff_toFun := contMDiff_pi_iff.2 fun _ ↦ contMDiff_torusChar _
  contMDiff_invFun := contMDiff_pi_iff.2 fun _ ↦ contMDiff_torusChar _

/-- Coordinatewise formula for `basisTorusDiffeomorph`. -/
theorem basisTorusDiffeomorph_apply {n : ℕ} (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (w : ComplexTorus n) (j : Fin n) :
    basisTorusDiffeomorph b w j = torusChar (fun k ↦ b.coord k (Pi.single j 1)) w := by
  rfl

/-- Coordinatewise formula for `(basisTorusDiffeomorph b).symm`. -/
@[simp]
theorem basisTorusDiffeomorph_symm_apply {n : ℕ} (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (z : ComplexTorus n) (k : Fin n) :
    (basisTorusDiffeomorph b).symm z k = torusChar (b k) z := by
  rfl

/-- Pulling back the `i`-th basis character `torusChar (b i)` along `basisTorusDiffeomorph b`
gives the `i`-th coordinate projection. -/
@[simp]
theorem torusChar_basisTorusDiffeomorph_basis {n : ℕ}
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (i : Fin n) (w : ComplexTorus n) :
    torusChar (b i) (basisTorusDiffeomorph b w) = w i := by
  rw [← basisTorusDiffeomorph_symm_apply, Diffeomorph.symm_apply_apply]

/-- Pulling back an integer multiple `d • b i` of a basis vector along `basisTorusDiffeomorph b`
raises the `i`-th coordinate to the `d`-th power. -/
theorem torusChar_basisTorusDiffeomorph_zsmul {n : ℕ}
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (i : Fin n) (d : ℤ) (w : ComplexTorus n) :
    torusChar (d • b i) (basisTorusDiffeomorph b w) = w i ^ d := by
  rw [torusChar_zpow, torusChar_basisTorusDiffeomorph_basis]

/-- Pulling back a natural multiple `d • b i` of a basis vector along `basisTorusDiffeomorph b`
raises the `i`-th coordinate to the `d`-th power. -/
theorem torusChar_basisTorusDiffeomorph_nsmul {n : ℕ}
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (i : Fin n) (d : ℕ) (w : ComplexTorus n) :
    torusChar (d • b i) (basisTorusDiffeomorph b w) = w i ^ d := by
  rw [torusChar_nsmul, torusChar_basisTorusDiffeomorph_basis]

/-- Every nonzero exponent vector `a : Fin n → ℤ` can be straightened by a smooth automorphism `Φ`
of `ComplexTorus n` so that `torusChar a (Φ w) = (w ⟨0, hn⟩) ^ d` for some `1 ≤ n` and `1 ≤ d`. -/
theorem exists_basisTorusDiffeomorph_torusChar_eq_pow {n : ℕ} {a : Fin n → ℤ} (ha : a ≠ 0) :
    ∃ (hn : 1 ≤ n) (d : ℕ)
      (Φ : ComplexTorus n ≃ₘ⟮torusModel n, torusModel n⟯ ComplexTorus n),
      1 ≤ d ∧ ∀ w : ComplexTorus n, torusChar a (Φ w) = (w ⟨0, hn⟩) ^ d := by
  have hn : 1 ≤ n := by
    by_contra! h0
    interval_cases n
    exact ha (Subsingleton.elim a 0)
  obtain ⟨dℤ, p, hdℤ, hp, hap⟩ := TauCeti.exists_eq_zsmul_isPrimitive ha
  lift dℤ to ℕ using hdℤ.le
  have hd : 1 ≤ dℤ := by exact_mod_cast hdℤ
  obtain ⟨m', b', j₀, hbj₀⟩ := hp.exists_basis
  let σ₁ : Fin m' ≃ Fin n := b'.indexEquiv (Pi.basisFun ℤ (Fin n))
  let σ : Fin m' ≃ Fin n := σ₁.trans (Equiv.swap (σ₁ j₀) ⟨0, hn⟩)
  let b : Module.Basis (Fin n) ℤ (Fin n → ℤ) := b'.reindex σ
  have hb0 : b ⟨0, hn⟩ = p := by
    simpa [b, σ] using hbj₀
  refine ⟨hn, dℤ, basisTorusDiffeomorph b, hd, fun w ↦ ?_⟩
  rw [hap, natCast_zsmul, ← hb0, torusChar_basisTorusDiffeomorph_nsmul]

/-- Every nontrivial algebraic torus character `torusChar a` (`a ≠ 0`) is surjective onto `ℂˣ`. -/
theorem surjective_torusChar_of_ne_zero {n : ℕ} {a : Fin n → ℤ} (ha : a ≠ 0) :
    Function.Surjective (torusChar a) := by
  intro α
  obtain ⟨hn, d, Φ, hd, hΦ⟩ := exists_basisTorusDiffeomorph_torusChar_eq_pow ha
  have hdℂ : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let u : ℂˣ := complexExpUnits (Complex.log (α : ℂ) / (d : ℂ))
  refine ⟨Φ (fun _ ↦ u), ?_⟩
  rw [hΦ]
  ext
  simp only [u, Units.val_pow_eq_pow_val, val_complexExpUnits, ← Complex.exp_nat_mul]
  rw [mul_div_cancel₀ _ hdℂ, Complex.exp_log α.ne_zero]

/-- Every translated subtorus defined by a nonzero exponent vector `a ≠ 0` is nonempty. -/
theorem subtorus_nonempty_of_ne_zero {n : ℕ} {a : Fin n → ℤ} (ha : a ≠ 0) (α : ℂˣ) :
    {z : ComplexTorus n | torusChar a z = α}.Nonempty :=
  let ⟨z, hz⟩ := surjective_torusChar_of_ne_zero ha α
  ⟨z, hz⟩

/-! ### Toric arrangements, subtori, complements, rank, and parallelism -/

/-- A toric arrangement of `m` subtori in `ComplexTorus n`, specified by its `m × n` integer
exponent matrix `associatedMatrix`, right-hand sides `rhs : Fin m → ℂˣ`, and the nondegeneracy
condition that every row of `associatedMatrix` is nonzero. -/
@[ext]
structure ToricArrangement (m n : ℕ) where
  /-- The `m × n` integer matrix of character exponents defining the subtori. -/
  associatedMatrix : Matrix (Fin m) (Fin n) ℤ
  /-- The nonzero complex right-hand constants `α_i ∈ ℂˣ` defining `T_i`. -/
  rhs : Fin m → ℂˣ
  /-- Every defining character row is nonzero, so each `T_i` is a codimension-one subtorus. -/
  row_ne_zero : ∀ i : Fin m, associatedMatrix i ≠ 0

namespace ToricArrangement

section SubtoriAndComplement

variable {m n : ℕ}

/-- The `i`-th translated subtorus `T_i = {z ∈ (ℂˣ)^n | z_1^{a_{i,1}} ⋯ z_n^{a_{i,n}} = α_i}` of a
toric arrangement `A`. -/
def subtorus (A : ToricArrangement m n) (i : Fin m) : Set (ComplexTorus n) :=
  {z | torusChar (A.associatedMatrix i) z = A.rhs i}

/-- Unfolding formula for `ToricArrangement.subtorus`. -/
theorem subtorus_def (A : ToricArrangement m n) (i : Fin m) :
    A.subtorus i = {z | torusChar (A.associatedMatrix i) z = A.rhs i} := by
  rfl

/-- Membership in `A.subtorus i` reduces to the defining character equation. -/
@[simp]
theorem mem_subtorus_iff (A : ToricArrangement m n) (i : Fin m) (z : ComplexTorus n) :
    z ∈ A.subtorus i ↔ torusChar (A.associatedMatrix i) z = A.rhs i := by
  rfl

/-- Every subtorus `A.subtorus i` of a toric arrangement is nonempty. -/
theorem subtorus_nonempty (A : ToricArrangement m n) (i : Fin m) :
    (A.subtorus i).Nonempty :=
  subtorus_nonempty_of_ne_zero (A.row_ne_zero i) (A.rhs i)

/-- Every subtorus `A.subtorus i` of a toric arrangement is closed in `ComplexTorus n`. -/
theorem isClosed_subtorus (A : ToricArrangement m n) (i : Fin m) :
    IsClosed (A.subtorus i) :=
  isClosed_eq_torusChar (A.associatedMatrix i) (A.rhs i)

/-- The complement manifold `M(A) = (ℂˣ)^n \ ⋃ i, T_i` of a toric arrangement `A` as a subset of
`ComplexTorus n`. -/
def complement (A : ToricArrangement m n) : Set (ComplexTorus n) :=
  (⋃ i : Fin m, A.subtorus i)ᶜ

/-- Unfolding formula for `ToricArrangement.complement`. -/
theorem complement_def (A : ToricArrangement m n) :
    A.complement = (⋃ i : Fin m, A.subtorus i)ᶜ := by
  rfl

/-- A point belongs to `A.complement` if and only if it avoids every subtorus of `A`. -/
@[simp]
theorem mem_complement_iff (A : ToricArrangement m n) (z : ComplexTorus n) :
    z ∈ A.complement ↔ ∀ i : Fin m, z ∉ A.subtorus i := by
  simp [complement]

/-- The complement `A.complement` is open in `ComplexTorus n`. -/
theorem isOpen_complement (A : ToricArrangement m n) : IsOpen A.complement :=
  (isClosed_iUnion_of_finite A.isClosed_subtorus).isOpen_compl

/-- The complement manifold `M(A)` bundled as an open subset `Opens (ComplexTorus n)`. -/
def complementOpens (A : ToricArrangement m n) : Opens (ComplexTorus n) :=
  ⟨A.complement, A.isOpen_complement⟩

/-- The underlying set of `A.complementOpens` is `A.complement`. -/
@[simp]
theorem coe_complementOpens (A : ToricArrangement m n) :
    (A.complementOpens : Set (ComplexTorus n)) = A.complement := by
  rfl

/-- Membership in `A.complementOpens` avoids every subtorus of `A`. -/
@[simp]
theorem mem_complementOpens_iff (A : ToricArrangement m n) (z : ComplexTorus n) :
    z ∈ A.complementOpens ↔ ∀ i : Fin m, z ∉ A.subtorus i :=
  A.mem_complement_iff z

/-- The complement `(ℂˣ)^n \ T_i` of the single `i`-th subtorus bundled as an open subset
`Opens (ComplexTorus n)`. -/
def subtorusComplementOpens (A : ToricArrangement m n) (i : Fin m) : Opens (ComplexTorus n) :=
  ⟨(A.subtorus i)ᶜ, (A.isClosed_subtorus i).isOpen_compl⟩

/-- The underlying set of `A.subtorusComplementOpens i` is `(A.subtorus i)ᶜ`. -/
@[simp]
theorem coe_subtorusComplementOpens (A : ToricArrangement m n) (i : Fin m) :
    (A.subtorusComplementOpens i : Set (ComplexTorus n)) = (A.subtorus i)ᶜ := by
  rfl

/-- Membership in `A.subtorusComplementOpens i` means avoiding `A.subtorus i`. -/
@[simp]
theorem mem_subtorusComplementOpens_iff (A : ToricArrangement m n) (i : Fin m)
    (z : ComplexTorus n) :
    z ∈ A.subtorusComplementOpens i ↔ z ∉ A.subtorus i := by
  rfl

/-- The one-element toric arrangement `{T_i}` consisting solely of the `i`-th subtorus of `A`. -/
def singletonArrangement (A : ToricArrangement m n) (i : Fin m) : ToricArrangement 1 n where
  associatedMatrix := Matrix.of fun _ ↦ A.associatedMatrix i
  rhs _ := A.rhs i
  row_ne_zero _ := A.row_ne_zero i

/-- Row evaluation of `(A.singletonArrangement i).associatedMatrix`. -/
@[simp]
theorem associatedMatrix_singletonArrangement (A : ToricArrangement m n) (i : Fin m) :
    (A.singletonArrangement i).associatedMatrix 0 = A.associatedMatrix i := by
  rfl

/-- Right-hand side of `A.singletonArrangement i`. -/
@[simp]
theorem rhs_singletonArrangement (A : ToricArrangement m n) (i : Fin m) :
    (A.singletonArrangement i).rhs 0 = A.rhs i := by
  rfl

/-- The unique subtorus of `A.singletonArrangement i` is `A.subtorus i`. -/
@[simp]
theorem subtorus_singletonArrangement (A : ToricArrangement m n) (i : Fin m) :
    (A.singletonArrangement i).subtorus 0 = A.subtorus i := by
  rfl

/-- The complement of `A.singletonArrangement i` is `(A.subtorus i)ᶜ`. -/
@[simp]
theorem complement_singletonArrangement (A : ToricArrangement m n) (i : Fin m) :
    (A.singletonArrangement i).complement = (A.subtorus i)ᶜ := by
  ext z
  simp

/-- The bundled open complement of `A.singletonArrangement i` is `A.subtorusComplementOpens i`. -/
@[simp]
theorem complementOpens_singletonArrangement (A : ToricArrangement m n) (i : Fin m) :
    (A.singletonArrangement i).complementOpens = A.subtorusComplementOpens i := by
  ext z
  simp

/-- Restriction of a toric arrangement of `m + 1` subtori to its first `m` subtori. -/
def initArrangement (A : ToricArrangement (m + 1) n) : ToricArrangement m n where
  associatedMatrix := Matrix.of fun i ↦ A.associatedMatrix i.castSucc
  rhs i := A.rhs i.castSucc
  row_ne_zero i := A.row_ne_zero i.castSucc

/-- Row evaluation of `A.initArrangement.associatedMatrix`. -/
@[simp]
theorem associatedMatrix_initArrangement (A : ToricArrangement (m + 1) n) (i : Fin m) :
    A.initArrangement.associatedMatrix i = A.associatedMatrix i.castSucc := by
  rfl

/-- Right-hand side of `A.initArrangement`. -/
@[simp]
theorem rhs_initArrangement (A : ToricArrangement (m + 1) n) (i : Fin m) :
    A.initArrangement.rhs i = A.rhs i.castSucc := by
  rfl

/-- The `i`-th subtorus of `A.initArrangement` is `A.subtorus i.castSucc`. -/
@[simp]
theorem subtorus_initArrangement (A : ToricArrangement (m + 1) n) (i : Fin m) :
    A.initArrangement.subtorus i = A.subtorus i.castSucc := by
  rfl

/-- The singleton arrangement consisting of the last subtorus `T_{m+1}` of an `(m + 1)`-subtorus
arrangement `A`. -/
def lastSingletonArrangement (A : ToricArrangement (m + 1) n) : ToricArrangement 1 n :=
  A.singletonArrangement (Fin.last m)

/-- The bundled open complement of `A.lastSingletonArrangement` is
`A.subtorusComplementOpens (Fin.last m)`. -/
@[simp]
theorem complementOpens_lastSingletonArrangement (A : ToricArrangement (m + 1) n) :
    A.lastSingletonArrangement.complementOpens = A.subtorusComplementOpens (Fin.last m) :=
  A.complementOpens_singletonArrangement (Fin.last m)

/-- The complement of an `(m + 1)`-subtorus arrangement is the intersection of the complement of
its last subtorus with the complement of its first `m` subtori. -/
theorem complementOpens_succ_eq_inf (A : ToricArrangement (m + 1) n) :
    A.complementOpens =
      A.subtorusComplementOpens (Fin.last m) ⊓ A.initArrangement.complementOpens := by
  apply Opens.ext
  ext z
  simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, mem_complementOpens_iff,
    mem_subtorusComplementOpens_iff, subtorus_initArrangement, Fin.forall_fin_succ', and_comm]

end SubtoriAndComplement

/-! ### Parallelism and open-cover decomposition -/

section Parallel

variable {m n : ℕ}

/-- A toric arrangement `A` is parallel when distinct subtori `A.subtorus i` and `A.subtorus j`
(`i ≠ j`) are pairwise disjoint. -/
def IsParallel (A : ToricArrangement m n) : Prop :=
  ∀ i j : Fin m, i ≠ j → Disjoint (A.subtorus i) (A.subtorus j)

/-- Unfolding formula for `ToricArrangement.IsParallel`. -/
theorem isParallel_def (A : ToricArrangement m n) :
    A.IsParallel ↔ ∀ i j : Fin m, i ≠ j → Disjoint (A.subtorus i) (A.subtorus j) := by
  rfl

/-- `A` is parallel if and only if `A.subtorus i ∩ A.subtorus j = ∅` for all `i ≠ j`. -/
theorem isParallel_iff_inter_eq_empty (A : ToricArrangement m n) :
    A.IsParallel ↔ ∀ i j : Fin m, i ≠ j → A.subtorus i ∩ A.subtorus j = ∅ := by
  simp only [IsParallel, disjoint_iff_inter_eq_empty]

/-- In a parallel toric arrangement, no subtorus is contained in another subtorus of distinct
index. -/
theorem IsParallel.not_subset {A : ToricArrangement m n} (h : A.IsParallel) {i j : Fin m}
    (hij : i ≠ j) : ¬ A.subtorus i ⊆ A.subtorus j := by
  intro hsub
  obtain ⟨z, hz⟩ := A.subtorus_nonempty i
  exact Set.disjoint_left.mp (h i j hij) hz (hsub hz)

/-- Restricting a parallel toric arrangement of `m + 1` subtori to its first `m` subtori preserves
parallelism. -/
theorem IsParallel.initArrangement {A : ToricArrangement (m + 1) n} (h : A.IsParallel) :
    A.initArrangement.IsParallel := fun i j hij ↦ by
  simpa using h i.castSucc j.castSucc (Fin.castSucc_inj.not.mpr hij)

/-- For a parallel toric arrangement of `m + 1` subtori, the complement of the last subtorus and
the complement of the first `m` subtori cover all of `ComplexTorus n`. -/
theorem IsParallel.sup_subtorusComplementOpens_initArrangement {A : ToricArrangement (m + 1) n}
    (h : A.IsParallel) :
    A.subtorusComplementOpens (Fin.last m) ⊔ A.initArrangement.complementOpens = ⊤ := by
  apply Opens.ext
  ext z
  simp only [Opens.coe_sup, Set.mem_union, SetLike.mem_coe, mem_subtorusComplementOpens_iff,
    mem_complementOpens_iff, subtorus_initArrangement, Opens.coe_top, Set.mem_univ, iff_true]
  by_cases hz : z ∈ A.subtorus (Fin.last m)
  · right
    intro j hj
    exact Set.disjoint_left.mp
      (h (Fin.last m) j.castSucc (Fin.castSucc_lt_last j).ne') hz hj
  · exact Or.inl hz

end Parallel

/-! ### Rank of a toric arrangement and scalar extensions -/

section Rank

private def intToRatPiLinearMap (m : ℕ) : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℚ) where
  toFun v i := (v i : ℚ)
  map_add' u v := by ext i; simp
  map_smul' r v := by ext i; simp

private instance isLocalizedModule_intToRatPiLinearMap (m : ℕ) :
    IsLocalizedModule (nonZeroDivisors ℤ) (intToRatPiLinearMap m) where
  map_units s := by
    rw [Module.End.isUnit_iff]
    have hs : ((s : ℤ) : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp s.2)
    refine ⟨fun u v huv ↦ ?_, fun y ↦ ⟨((s : ℤ) : ℚ)⁻¹ • y, ?_⟩⟩
    · ext i
      exact mul_left_cancel₀ hs (by simpa [Pi.smul_apply, zsmul_eq_mul] using congrFun huv i)
    · ext i
      simp [Pi.smul_apply, zsmul_eq_mul, hs]
  surj y := by
    classical
    let sNat : ℕ := ∏ i : Fin m, (y i).den
    have hsNat : 0 < sNat := Finset.prod_pos fun i _ ↦ (y i).pos
    let s : nonZeroDivisors ℤ := ⟨(sNat : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩
    let x : Fin m → ℤ := fun i ↦
      ((Finset.univ.erase i).prod fun j ↦ ((y j).den : ℤ)) * (y i).num
    refine ⟨⟨x, s⟩, ?_⟩
    ext i
    simp only [intToRatPiLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Submonoid.smul_def,
      Pi.smul_apply, zsmul_eq_mul, s, x, sNat]
    have hprod : (∏ j : Fin m, ((y j).den : ℤ)) =
        ((y i).den : ℤ) * (Finset.univ.erase i).prod (fun j ↦ ((y j).den : ℤ)) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ ((y j).den : ℤ)) (Finset.mem_univ i)).symm
    push_cast [hprod]
    calc
      ((y i).den : ℚ) * (∏ x ∈ Finset.univ.erase i, ((y x).den : ℚ)) * y i
        = (∏ x ∈ Finset.univ.erase i, ((y x).den : ℚ)) * (y i * (y i).den) := by ring
      _ = (∏ x ∈ Finset.univ.erase i, ((y x).den : ℚ)) * (y i).num := by
        rw [Rat.mul_den_eq_num]
  exists_of_eq {u v} huv := by
    refine ⟨1, ?_⟩
    ext i
    simpa [intToRatPiLinearMap] using congrFun huv i

private lemma matrix_rank_map_intCast_rat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    (M.map (Int.castRingHom ℚ)).rank = M.rank := by
  let f := intToRatPiLinearMap m
  let W : Submodule ℤ (Fin m → ℤ) := Submodule.span ℤ (Set.range M.col)
  have hspan : W.localized' ℚ (nonZeroDivisors ℤ) f =
      Submodule.span ℚ (Set.range (M.map (Int.castRingHom ℚ)).col) := by
    rw [Submodule.localized'_span]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, by ext i; simp [f, intToRatPiLinearMap]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨M.col j, ⟨j, rfl⟩, by ext i; simp [f, intToRatPiLinearMap]⟩
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, ← hspan]
  exact (IsFractionRing.finrank_right_eq ℤ ℚ _).trans
    (IsLocalizedModule.finrank_eq (nonZeroDivisors ℤ)
      (W.toLocalized' ℚ (nonZeroDivisors ℤ) f) le_rfl)

variable {m n : ℕ}

/-- The rank `rk(A)` of a toric arrangement `A`, defined as the rank of its associated integer
matrix `A.associatedMatrix`. -/
def rank (A : ToricArrangement m n) : ℕ :=
  A.associatedMatrix.rank

/-- Unfolding formula for `ToricArrangement.rank`. -/
theorem rank_def (A : ToricArrangement m n) : A.rank = A.associatedMatrix.rank := by
  rfl

/-- The rank of `A` agrees with the rank of `A.associatedMatrix` after scalar extension from `ℤ`
to `ℚ`. -/
theorem rank_eq_rat_rank (A : ToricArrangement m n) :
    A.rank = (A.associatedMatrix.map (Int.castRingHom ℚ)).rank :=
  (matrix_rank_map_intCast_rat A.associatedMatrix).symm

/-- The rank of `A` agrees with the rank of `A.associatedMatrix` after scalar extension from `ℤ`
to `ℂ`. -/
theorem rank_eq_complex_rank (A : ToricArrangement m n) :
    A.rank = (A.associatedMatrix.map (Int.castRingHom ℂ)).rank := by
  have hmap : (A.associatedMatrix.map (Int.castRingHom ℚ)).map (Rat.castHom ℂ) =
      A.associatedMatrix.map (Int.castRingHom ℂ) := by
    ext i j
    simp
  rw [A.rank_eq_rat_rank, ← Matrix.rank_map _ (Rat.castHom ℂ), hmap]

/-- Any toric arrangement with at least one subtorus (`1 ≤ m`) has rank at least `1`. -/
theorem rank_pos (hm : 1 ≤ m) (A : ToricArrangement m n) : 1 ≤ A.rank := by
  rw [A.rank_eq_rat_rank, Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  let i₀ : Fin m := ⟨0, hm⟩
  have hne : A.associatedMatrix i₀ ≠ 0 := A.row_ne_zero i₀
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, A.associatedMatrix i₀ j ≠ 0 := by
    by_contra! hall
    exact hne (funext hall)
  refine ⟨⟨fun _ ↦ i₀, fun a b _ ↦ Subsingleton.elim a b⟩,
    ⟨fun _ ↦ j₀, fun a b _ ↦ Subsingleton.elim a b⟩, ?_⟩
  rw [Matrix.det_fin_one]
  dsimp only [Matrix.submatrix_apply, Matrix.map_apply]
  exact Int.cast_ne_zero.mpr hj₀

/-! ### Primitive-row and pairwise-divisible-row arrangements -/

/-- A toric arrangement has primitive rows when every row of `A.associatedMatrix` is a primitive
vector in `Fin n → ℤ`. -/
def RowsPrimitive (A : ToricArrangement m n) : Prop :=
  ∀ i : Fin m, TauCeti.IsPrimitive (A.associatedMatrix i)

/-- Unfolding formula for `ToricArrangement.RowsPrimitive`. -/
theorem rowsPrimitive_def (A : ToricArrangement m n) :
    A.RowsPrimitive ↔ ∀ i : Fin m, TauCeti.IsPrimitive (A.associatedMatrix i) := by
  rfl

/-- A toric arrangement has pairwise divisible rows when for every pair of distinct indices
`i ≠ j`, one of the rows `A.associatedMatrix i` and `A.associatedMatrix j` is an integer multiple
of the other. -/
def RowsPairwiseDivisible (A : ToricArrangement m n) : Prop :=
  ∀ i j : Fin m, i ≠ j →
    (∃ k : ℤ, A.associatedMatrix i = k • A.associatedMatrix j) ∨
      (∃ k : ℤ, A.associatedMatrix j = k • A.associatedMatrix i)

/-- Unfolding formula for `ToricArrangement.RowsPairwiseDivisible`. -/
theorem rowsPairwiseDivisible_def (A : ToricArrangement m n) :
    A.RowsPairwiseDivisible ↔
      ∀ i j : Fin m, i ≠ j →
        (∃ k : ℤ, A.associatedMatrix i = k • A.associatedMatrix j) ∨
          (∃ k : ℤ, A.associatedMatrix j = k • A.associatedMatrix i) := by
  rfl

/-- In a toric arrangement of rank at most `1` whose rows are primitive, any two rows are equal up
to sign. -/
theorem RowsPrimitive.eq_or_eq_neg_of_rank_le_one {A : ToricArrangement m n}
    (hprim : A.RowsPrimitive) (hrk : A.rank ≤ 1) (i j : Fin m) :
    A.associatedMatrix i = A.associatedMatrix j ∨
      A.associatedMatrix i = -A.associatedMatrix j := by
  have : HasUniqueDiv (Fin n → ℤ) := .of_isTorsionFree ℤ _
  let Mℚ := A.associatedMatrix.map (Int.castRingHom ℚ)
  have hrkℚ : Mℚ.rank ≤ 1 := by rwa [← A.rank_eq_rat_rank]
  have hdet := Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mp hrkℚ
  have hne : A.associatedMatrix j ≠ 0 := A.row_ne_zero j
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin n, A.associatedMatrix j k ≠ 0 := by
    by_contra! hall
    exact hne (funext hall)
  have hcol : ∀ k : Fin n,
      A.associatedMatrix i k * A.associatedMatrix j k₀ =
        A.associatedMatrix i k₀ * A.associatedMatrix j k := by
    intro k
    by_cases hij : i = j
    · subst hij; ring
    by_cases hkk : k = k₀
    · subst hkk; ring
    let r : Fin 2 ↪ Fin m :=
      ⟨![i, j], by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp_all⟩
    let c : Fin 2 ↪ Fin n :=
      ⟨![k, k₀], by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp_all [Ne.symm hkk]⟩
    have h0 := hdet r c
    rw [Matrix.det_fin_two] at h0
    dsimp [r, c, Mℚ] at h0
    rw [sub_eq_zero] at h0
    exact_mod_cast h0
  set a : ℤ := A.associatedMatrix i k₀
  set b : ℤ := A.associatedMatrix j k₀
  have hb_ne : b ≠ 0 := hk₀
  have hrel : b • A.associatedMatrix i = a • A.associatedMatrix j := by
    ext k
    simpa [Pi.smul_apply, zsmul_eq_mul, a, b, mul_comm] using hcol k
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_smul] at hrel
    have hi0 : A.associatedMatrix i = 0 := by
      ext k
      exact mul_left_cancel₀ hb_ne
        (by simpa [Pi.smul_apply, zsmul_eq_mul] using congrFun hrel k)
    exact A.row_ne_zero i hi0
  rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
  · rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
    · left
      exact (hprim i).eq_of_pos_zsmul_eq (hprim j) (neg_pos.mpr hb_neg) (neg_pos.mpr ha_neg)
        (by rw [neg_zsmul, neg_zsmul, hrel])
    · right
      exact (hprim i).eq_of_pos_zsmul_eq (hprim j).neg (neg_pos.mpr hb_neg) ha_pos
        (by rw [neg_zsmul, smul_neg, hrel])
  · rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
    · right
      exact (hprim i).eq_of_pos_zsmul_eq (hprim j).neg hb_pos (neg_pos.mpr ha_neg)
        (by rw [neg_zsmul, smul_neg, neg_neg, hrel])
    · left
      exact (hprim i).eq_of_pos_zsmul_eq (hprim j) hb_pos ha_pos hrel

/-- Every toric arrangement of rank at most `1` with primitive rows has pairwise divisible rows. -/
theorem RowsPrimitive.rowsPairwiseDivisible_of_rank_le_one {A : ToricArrangement m n}
    (hprim : A.RowsPrimitive) (hrk : A.rank ≤ 1) : A.RowsPairwiseDivisible := by
  intro i j _
  rcases hprim.eq_or_eq_neg_of_rank_le_one hrk i j with heq | hneg
  · exact Or.inl ⟨1, by simp [heq]⟩
  · exact Or.inl ⟨-1, by simp [hneg]⟩

end Rank

/-! ### Canonical coordinate toric arrangements -/

section CoordinateArrangement

/-- The canonical coordinate toric arrangement `{z_{j₀} = α_i}_{i < m}` in `ComplexTorus n`,
where every subtorus is defined by the `j₀`-th coordinate character `Pi.single j₀ 1`. -/
def coordinateArrangement {m n : ℕ} (j₀ : Fin n) (α : Fin m → ℂˣ) : ToricArrangement m n where
  associatedMatrix := Matrix.of fun _ ↦ Pi.single j₀ 1
  rhs := α
  row_ne_zero _ := Pi.single_ne_zero_iff.mpr one_ne_zero

/-- Row evaluation of `(coordinateArrangement j₀ α).associatedMatrix`. -/
@[simp]
theorem associatedMatrix_coordinateArrangement {m n : ℕ} (j₀ : Fin n) (α : Fin m → ℂˣ)
    (i : Fin m) :
    (coordinateArrangement j₀ α).associatedMatrix i = Pi.single j₀ 1 := by
  rfl

/-- Right-hand side evaluation of `coordinateArrangement j₀ α`. -/
@[simp]
theorem rhs_coordinateArrangement {m n : ℕ} (j₀ : Fin n) (α : Fin m → ℂˣ) (i : Fin m) :
    (coordinateArrangement j₀ α).rhs i = α i := by
  rfl

/-- Membership in the `i`-th subtorus of `coordinateArrangement j₀ α` means `z j₀ = α i`. -/
theorem mem_subtorus_coordinateArrangement {m n : ℕ} (j₀ : Fin n) (α : Fin m → ℂˣ)
    (i : Fin m) (z : ComplexTorus n) :
    z ∈ (coordinateArrangement j₀ α).subtorus i ↔ z j₀ = α i := by
  simp

/-- Every row of `coordinateArrangement j₀ α` is primitive in `Fin n → ℤ`. -/
theorem rowsPrimitive_coordinateArrangement {m n : ℕ} (j₀ : Fin n) (α : Fin m → ℂˣ) :
    (coordinateArrangement j₀ α).RowsPrimitive := fun i ↦ by
  simpa using (Pi.basisFun ℤ (Fin n)).isPrimitive j₀

/-- `coordinateArrangement j₀ α` is parallel if and only if the constants `α : Fin m → ℂˣ` are
pairwise distinct. -/
theorem isParallel_coordinateArrangement_iff {m n : ℕ} (j₀ : Fin n) (α : Fin m → ℂˣ) :
    (coordinateArrangement j₀ α).IsParallel ↔ Function.Injective α := by
  refine ⟨fun h i₁ i₂ hα ↦ ?_, fun hinj i₁ i₂ hij ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_⟩
  · by_contra hij
    let z₀ : ComplexTorus n := fun _ ↦ α i₁
    have hz₁ : z₀ ∈ (coordinateArrangement j₀ α).subtorus i₁ := by simp [z₀]
    have hz₂ : z₀ ∈ (coordinateArrangement j₀ α).subtorus i₂ := by simp [z₀, hα]
    exact Set.disjoint_left.mp (h i₁ i₂ hij) hz₁ hz₂
  · rw [mem_subtorus_coordinateArrangement] at hz₁ hz₂
    exact hij (hinj (hz₁.symm.trans hz₂))

/-- When `1 ≤ m`, `coordinateArrangement j₀ α` has rank `1`. -/
theorem rank_coordinateArrangement {m n : ℕ} (hm : 1 ≤ m) (j₀ : Fin n) (α : Fin m → ℂˣ) :
    (coordinateArrangement j₀ α).rank = 1 := by
  refine le_antisymm ?_ (rank_pos hm (coordinateArrangement j₀ α))
  rw [rank_eq_rat_rank, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
  intro r c
  rw [Matrix.det_fin_two]
  dsimp [coordinateArrangement]
  ring

end CoordinateArrangement

end ToricArrangement

end Papers.arxiv_2606_24299
